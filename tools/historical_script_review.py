"""Detached reader for the text-only historical Script distribution.

Execute the trusted checkout's reader, never the received copy. This verifies
recorded observations, not the excluded producers or a public chain.
"""
from __future__ import annotations

import argparse
from copy import deepcopy
import json
from pathlib import Path
import tempfile

import concrete_blake_sessions as paired
from historical_capture import records, require
from historical_v5_bytes import _strict_equal as equal
import historical_script_branch as branch
import historical_script_composed as composed
import historical_script_faults as faults
import historical_script_history as old
import historical_script_history_runner as history
import historical_script_mutations as mutations
import historical_script_qualification as q
import historical_script_zcashd as cpp
from integrity import read_contract
from observations import source_digest
import review_transport as transport
import script_vm_capsule as capsule
import script_vm_qualification as gate

MANIFEST = 'historical-script.json'
SCHEMA = 'zpoon.historical-script.review.v2'
ROOT = Path(__file__).resolve().parents[1]
RUNS = {'fast': ('fast-run-final-02', 110), 'nu5': ('nu5-run-final', 34), 'nu7': ('nu7-run-final', 482)}
STATE = {'height','historyBranch','historyLeaves','historyRoot','profile','profileSha256','tip'}


def same_source(manifest, root):
    # Verify a real, independently installed vendor and current reader. Neither
    # an archive-supplied digest nor an arbitrary copy of the checker suffices.
    pin = capsule.vendor_pin(ROOT, ROOT/'vendor/zebra')
    rows, paths = capsule.inventory(ROOT, pin['contentSha256'])
    equal(manifest['sourceSha256'], source_digest(rows), 'current source closure')
    equal(manifest['sources'], rows, 'source paths and hashes')
    for name, path in paths.items():
        if name in manifest['externalFixtures']:
            require(name.startswith('fixtures/') and b'\x00' in path.read_bytes(), 'invalid fixture exclusion')
        else:
            equal(capsule.content(root/'source'/name), capsule.content(path), name)
    contract = read_contract(root/'source/requirements/current-contract.json')
    equal(contract['digest'], manifest['contractDigest'], 'selected contract')
    return contract['digest']


def probe(folder, report, label):
    command, = [c for c in report['probes'] if c['label'] == label]
    require(command['exitCode'] == 0, 'not executed: '+label)
    init, = command['inputs']
    require(Path(init['path']).name == 'initialize.jsonl', label + ': wrong initialization role')
    equal(capsule.content(folder/'initialize.jsonl'), capsule.identity(init), label + ': genesis input')
    exe = {name: item['path'] for name, item in report['executables'].items()}
    argv = ([exe['branch'], exe['sha'], exe['blake'], exe['native'], init['path'], 'native']
            if label == 'retained-branch' else
            [exe['probe'], exe['sha'], exe['blake'], '--script-history', init['path'], '--note-tree', exe['native']])
    equal(command['command'], argv, label + ': actor launch')
    for key, suffix in (('stdin','input.jsonl'),('stdout','stdout.jsonl'),('stderr','stderr.log')):
        item = command[key]
        path = folder/Path(item['path']).name
        require(path.name == label+'.'+suffix, label+': stream role')
        equal(capsule.content(path), capsule.identity(item), label+': stream content')
    sent, received = (folder/f'{label}.{suffix}.jsonl' for suffix in ('input', 'stdout'))
    if label == 'retained-branch':
        from branch_sessions import BranchRows, read_rows
        requests = read_rows(sent)
        return requests, BranchRows(received, requests, status=command['exitCode'])
    return records(sent.read_bytes()), records(received.read_bytes())


def checked(frame, row, state, h, trace, consensus, manifest):
    block = trace.blocks[h]
    equal(row['before'], state, 'actual parent')
    equal(row['request'], frame['request'], 'original input')
    require(set(row['installed']) == STATE and row['installed']['height'] == h and
            row['installed']['tip'] == block.block_hash and row['status'] == 'ok', 'missing installed state')
    receipts = frame['finalize']['receipts']
    jobs = row['preparedJobs']
    equal(jobs, [r['job'] for r in receipts], 'ordered receipt association')
    history._check_jobs(jobs, dict(transactions=block.transactions, hash=block.block_hash, parentHash=state['tip'],
                                  rawSha256=old.sha(block.raw)), h, manifest, trace)
    history._check_script(row, receipts, trace, consensus, h)
    return row['installed']


def lane(linux, name, challenges):
    directory, last = RUNS[name]
    folder = linux/'final'/directory
    report = transport.load(folder/'report.json')
    index = linux/'authority'/name
    profile = ROOT/'profiles'/Path(report['profile']).name
    manifest = transport.load(index/'manifest.json')
    require(transport.digest(index/'manifest.json') == old.MANIFESTS[name] and
            transport.digest(index/'prefix.index.jsonl') == manifest['indexSha256'] and
            transport.digest(profile) == manifest['profileSha256'], 'foreign history authority')
    pinned = records((index/'prefix.index.jsonl').read_bytes())
    deployment = branch.deployment(transport.load(profile), manifest)
    consensus = deployment['consensus']
    genesis = bytes.fromhex(consensus['genesis']['rawHex'])
    init, = records((folder/'initialize.jsonl').read_bytes())
    equal({k: init[k] for k in deployment}, deployment, 'actor deployment')
    equal([init['command'], init['block']['hash'], init['block']['rawSha256']],
          ['initialize', pinned[0]['blockHash'], pinned[0]['rawSha256']], 'actor genesis')
    def rebuild(blocks):
        return old.replay_original(blocks, genesis=genesis, maturity=consensus['subsidy']['coinbaseMaturity'],
                                   max_money=consensus['subsidy']['maxMoney'])
    frames, rows = probe(folder, report, 'original-history' if name == 'fast' else 'checked-history')
    require(len(frames) == last and len(rows) == last+1, 'omitted required height')
    originals = [genesis]+[bytes.fromhex(f['request']['sourceHex']) for f in frames]
    equal([old.sha(b) for b in originals], [b['rawSha256'] for b in pinned[:last+1]], 'original prefix')
    trace = rebuild(originals)
    tip = [b.block_hash for b in trace.blocks]
    equal(tip, [b['blockHash'] for b in pinned[:last+1]], 'original tip inventory')
    state = rows[0]['installed']
    require(state['tip'] == tip[0] and set(state) == STATE, 'wrong genesis')
    for h, (frame, row) in enumerate(zip(frames, rows[1:], strict=True), 1):
        state = checked(frame, row, state, h, trace, consensus, manifest)
    for h, ordinal, fmt, txid in old.OCCURRENCES[name]:
        tx = trace.blocks[h].transactions[ordinal]
        require((tx.format, tx.txid) == (fmt, txid), 'foreign mandatory spend')
    alternative, fork = None, ()
    if name == 'fast':
        siblings, observed = probe(folder, report, 'sibling-history')
        bad, positive = observed[-2:]
        equal(siblings[:-2], frames[:101], 'original sibling ancestry')
        fork = siblings[-2:]
        require(len(observed) == 104 and observed[:102] == rows[:102], 'unrelated sibling prefix')
        require(bad['status'] == 'refused' and bad['retained'] is True and bad['scriptCheck'] is None
                and (bad['kind'], bad['code']) == ('complete', 'historical-receipts')
                and bad['request'] == fork[0]['request']
                and bad['installed'] == bad['before'] == rows[101]['installed'], 'invalid sibling published')
        candidate = bytes.fromhex(siblings[-1]['request']['sourceHex'])
        alternative = rebuild([*originals[:102], candidate])
        valid = checked(siblings[-1], positive, bad['installed'], 102, alternative, consensus, manifest)['tip']
        require(valid == report['result']['validBlock'] and valid != tip[102], 'wrong valid sibling')
        oracle, answer = [records((linux/'final'/f'source-oracle-{suffix}.jsonl').read_bytes())
                          for suffix in ('input','output')]
        equal([e['rawBlock'] for e in oracle[-3:-1]], [s['request']['sourceHex'] for s in siblings[-2:]], 'zcashd sibling')
        require('mandatory-script-verify-flag-failed' in answer[-3]['code'] and
                answer[-2]['outcome'] == 'accepted' and answer[-2]['blockHash'] == valid, 'zcashd sibling result')
        changed = deepcopy(report)
        next(c for c in changed['probes'] if c['label'] == 'sibling-history')['exitCode'] = 1
        reject(challenges,'false-execution',lambda: probe(folder, changed, 'sibling-history'))
        def challenge(altered):
            checked(siblings[-1], altered, bad['installed'], 102, alternative, consensus, manifest)
        changed = deepcopy(positive)
        del changed['installed']['historyRoot']
        reject(challenges,'omitted-state',lambda: challenge(changed))
        changed = deepcopy(positive)
        changed['before']['tip'] = valid
        reject(challenges,'foreign-parent',lambda: challenge(changed))
        changed = deepcopy(positive)
        changed['scriptTrace'][1]['inputs'] = []
        reject(challenges,'missing-accepted-v1',lambda: challenge(changed))
        changed = deepcopy(positive)
        changed['scriptTrace'][1]['inputs'][0]['sha256d'][0]['output'] = '00'*32
        reject(challenges,'wrong-signing-digest',lambda: challenge(changed))
    if name != 'nu5':
        retry, observed = probe(folder, report, 'retirement-history')
        retired = []
        state = observed[0]['installed']
        for frame, row in zip(retry, observed[1:], strict=True):
            equal(row['before'], state, 'retirement parent')
            equal(row['request'], frame['request'], 'retired occurrence')
            if frame['request']['id'].startswith('retired-'):
                retired.append(frame['request']['id'])
                require(row['status'] == 'refused' and row['kind'] == 'prepare' and row['code'] == 'transaction-version'
                        and row['retained'] is True and row['installed'] == state, 'wrong retirement boundary')
            else:
                require(row['status'] == 'ok' and row['installed'] == rows[state['height']+1]['installed'], 'bad retry')
            state = row['installed']
        equal(retired, ['retired-v1','retired-v2','retired-v3'] if name == 'fast' else ['retired-v4'], 'retirement inventory')
        equal(state, rows[-1]['installed'], 'restored tip')
    requests, answers = probe(folder, report, 'retained-branch')
    def verify_retained(commands, responses):
        branch.check(commands, responses, name, frames, trace, deployment, manifest['receivedAt'], fork, alternative)
    verify_retained(requests, answers)
    if name == 'fast':
        challenges.update(branch.controls(requests, answers, verify_retained))
    return last


def reject(challenges, label, action):
    try:
        action()
    except ValueError as exc:
        challenges[label] = str(exc)[:180]
    else:
        raise ValueError('accepted substitution: '+label)


def _mutations(root, original):
    count = 0
    report = transport.load(root/'report.json')
    cases = {r['id']:r for r in original}
    for (name,path,before,after,_,key), row in zip(mutations.MUTANTS, report['cases'], strict=True):
        require(row['id'] == name and row['case'] == key, 'mutant identity')
        source = (ROOT/'lean'/path).read_text()
        require((root/name/'mutant.lean').read_text() == source.replace(before,after), 'wrong changed source')
        for entry in row['modules']:
            for version in ('original','rebuilt'):
                if entry[version] is not None:
                    require(set(entry[version]) == {'.ir','.ir.sig','.olean','.olean.server','.olean.private'},
                            'partial Lean mutation closure')
        if key is not None:
            request, want = mutations.witness(cases[key])
            equal(transport.load(root/name/'request.json'), request, 'mutation input')
            equal(transport.load(root/name/'baseline.stdout'), want, 'baseline observation')
            mutations.expected_mutant(name, cases[key], want, transport.load(root/name/'changed.stdout'))
            if name == 'coupled-tag':
                require(row['correspondenceRebuilt'] and any(e['module'] == str(mutations.BRIDGE)
                        for e in row['modules']) and all(c['exit'] == 0 for c in row['commands']), 'coupled proof missing')
        else:
            text = (root/name/f"compile-{len(row['modules'])-1}.stdout").read_text()
            require('unsolved goals' in text and 'view.version.original' in text and 'appendUInt32' in text and
                    row['commands'][-1]['exit'] == 1, 'wrong source-only diagnosis')
        count += 1
    return count


def _retained_cases(path):
    # This is the reviewed request inventory, not authentication of the
    # omitted upstream vectors. Recompute its results from the included bytes.
    require(transport.digest(path) == '6a69a28823784e736f3b47a99459d2f4d45051b2c242929302a1b56f7e4471cd',
            'changed retained case inventory')
    cases = records(path.read_bytes())
    for row in cases:
        if row['family'] == 'raw':
            result = q.ref.raw_digest(row['format'], bytes.fromhex(row['raw']), row['target'],
                                      bytes.fromhex(row['scriptCode']), row['amount'], row['hashType'], row['branch'])
            equal(list(result), [row['preimage'], row['digest'], row['error']], row['id'])
        else:
            mode = row['family'] == 'mode'
            execution = q.ref.execution_case(row['format'], 'p2pkh' if mode else row['case'],
                                             int(row['case']) if mode else 1, row['family'], row['branch'])
            if row['id'] == 'execution-v4-p2pkh-later-branch':
                execution['id'] += '-later-branch'
            equal(row, execution, 'retained signed input')
    return cases


def _composed(linux):
    signed, actors = linux/'signed', linux/'composed'
    capture, launch = transport.load(signed/'capture.json'), transport.load(actors/'launch.json')
    fast = linux/'final'/RUNS['fast'][0]
    images = transport.load(fast/'report.json')['executables']
    for name in ('worker', 'legacy', 'modern', 'blake', 'env'):
        equal(capture['sha256'][name], images[name]['sha256'], 'signed '+name)
    for name in ('probe', 'branch', 'sha', 'blake', 'native'):
        equal(launch['executables'][name], images[name], 'composed '+name)
    equal([capture['architecture'], launch['architecture']], ['x86_64', 'x86_64'], 'Linux producers')
    for name in ('initialize.jsonl', 'original-history.input.jsonl'):
        equal(capsule.content(signed/name), capsule.content(fast/name), 'original fast '+name)
    # Use the actual modern failing transactions, not just version edits.
    modern = {r['request']['id']:r['scriptCheck']['checked'][-1]
              for r in paired.lines(linux/'paired/native.stdout.log') if 'request' in r
              and r['request']['id'] in paired.FORK[:2]}
    targets = {v: modern[f'fork-bad-v{v}-vm'] for v in (5, 6)}
    standalone = {row['execution']['id']: row for row in paired.lines(linux.parent/'comparison/output.jsonl')
                  if row.get('execution', {}).get('status') == 'falseTop'}
    for version in range(1, 5):
        targets[version] = standalone[f'execution-v{version}-later-input-failure-input-1']
    result = composed.verify(signed, actors, targets)
    equal(result, transport.load(actors/'readback.json'), 'composed families')
    return result


def verify(root, expected):
    return _review(root, expected, retained_only=False)


def _review(root, expected, *, retained_only):
    require(transport.digest(root/MANIFEST) == expected, 'wrong detached manifest')
    meta = transport.load(root/MANIFEST)
    require(meta['schema'] == SCHEMA and meta['scope'] == capsule.SCOPE, 'wrong reader scope')
    roles = meta['roles']
    equal(transport.archive_files(root), set(roles) | {MANIFEST}, 'archive inventory')
    for role, record in roles.items():
        equal(capsule.content(root/transport.relative(role)), record, role)
    data = root/'evidence'
    if retained_only:
        original = _retained_cases(data/'PinnedCpp/requests.jsonl')
        comparison = q._check(data/'comparison', q._schedule(original))
        scope = dict(mode='retained-only', omitted=[
            'Independent source, selected contract, real Zebra and external fixture authentication',
            'Regeneration of original upstream raw vectors and the standalone modern component gate',
            'Producer execution, mutation builds and Lean proof checking'])
    else:
        scope = dict(mode='trusted-checkout', contract=same_source(meta, root))
        comparison = q.check(data/'comparison')
        original = records((data/'PinnedCpp/requests.jsonl').read_bytes())
        equal(original, q.ref.cases(), 'pinned observer cases')
    replies = {name:records((data/'PinnedCpp'/f'{name}-results.jsonl').read_bytes()) for name in ('plain','instrumented')}
    for run in replies.values():
        equal([x['id'] for x in run], [x['id'] for x in original], 'observer request order')
    report = cpp.observations(original, replies)
    equal(report, transport.load(data/'PinnedCpp/comparison.json'), 'zcashd readback')
    require(not report['failures'], 'zcashd discrepancy')
    challenges = {}
    if not retained_only:
        inputs, want, fixtures, refusals, inventory = gate._schedule()
        component = data/'components'
        equal(records((component/'input.jsonl').read_bytes()), inputs, 'modern inputs')
        equal(records((component/'component.stdout.log').read_bytes()), want, 'modern responses')
        current = transport.load(component/'component.json')
        build = transport.load(data/'comparison/producer.json')['instrumentation']
        gate._check_native(current, fixtures, refusals, current['programs'], build)
        scope['modernRequests'] = len(inputs)
        changed = deepcopy(current['programs'])
        changed['observer']['sha256'] = '00'*32
        reject(challenges,'reference-binary',lambda: gate._check_native(current, fixtures, refusals, changed, build))
        reject(challenges,'stale-contract',lambda: same_source(dict(meta, contractDigest='00'*32), root))
        reject(challenges,'stale-source',lambda: same_source(dict(meta, sourceSha256='00'*32), root))
        equal(transport.load(component/'inventory.json'), [list(row) for row in inventory], 'required Script case inventory')
    def bind(rows):
        equal([r['id'] for r in rows], [r['id'] for r in original], 'original signed case identities')
    reject(challenges,'missing-case',lambda: bind(original[1:]))
    reject(challenges,'swapped-case',lambda: bind([original[1], original[0], *original[2:]]))
    lanes = {name:lane(data/'linux', name, challenges) for name in RUNS}
    folder = data/'linux/paired'
    frames = [r for r in paired.lines(folder/'script-fork.input.jsonl')
              if r['request']['id'].startswith('original-') or r['request']['id'] in paired.FORK]
    equal([r['request']['id'] for r in frames], [*(f'original-{n}' for n in range(1,478)),*paired.FORK], 'paired inventory')
    results = {m:paired.session(folder,m,frames,ROOT/'profiles/configured-regtest-nu7.json') for m in paired.MODES}
    paired.compare(results)
    equal(json.loads(json.dumps(results)), transport.load(folder/'readback.json'), 'paired local and native history')
    return dict(**scope, historical=comparison, zcashd=report['cases'], composed=_composed(data/'linux'),
                configuredThrough=lanes, pairedInstalled=results['local']['accepted'],
                mutations=_mutations(data/'old-mutants', original),
                callbackControls=faults.check(data/'faults'), refused=challenges)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--retained-only', action='store_true',
                        help='check included observations only; no independent source or external fixture gate')
    parser.add_argument('archive', type=Path)
    parser.add_argument('manifest_sha256')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        # macOS returns /var/folders via the /var -> /private/var alias.
        # Canonicalize only the trusted parent, never a package member.
        destination = Path(tmp).resolve(strict=True)/'relocated'
        transport.unpack(args.archive, destination, MANIFEST, args.manifest_sha256)
        print(json.dumps(_review(destination, args.manifest_sha256, retained_only=args.retained_only), indent=2))
