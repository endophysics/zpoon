"""Detached reader for the text-only historical Script distribution.

Execute the trusted checkout's reader, never the received copy. This verifies
recorded observations, not the excluded producers or a public chain.
"""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile

import concrete_blake_sessions as paired
from historical_capture import records, require
from historical_v5_bytes import _strict_equal as equal
import historical_script_faults as faults
import historical_script_history as old
import historical_script_history_runner as history
import historical_script_mutations as mutations
import historical_script_qualification as q
import historical_script_zcashd as cpp
from integrity import read_contract
from observations import canonical_hash
import review_transport as transport
import script_vm_capsule as capsule
import script_vm_qualification as gate

MANIFEST = 'historical-script.json'
SCHEMA = 'zpoon.historical-script.review.v1'
ROOT = Path(__file__).resolve().parents[1]
RUNS = {'fast': ('fast-run-final-02', 110), 'nu5': ('nu5-run-final', 34), 'nu7': ('nu7-run-final', 482)}
STATE = {'height','historyBranch','historyLeaves','historyRoot','profile','profileSha256','tip'}


def same_source(manifest, root):
    # Verify a real, independently installed vendor and current reader. Neither
    # an archive-supplied digest nor an arbitrary copy of the checker suffices.
    pin = capsule.vendor_pin(ROOT, ROOT/'vendor/zebra')
    rows, paths = capsule.inventory(ROOT, pin['contentSha256'])
    equal(manifest['sourceSha256'], canonical_hash(rows), 'current source closure')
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
    for key, suffix in (('stdin','input.jsonl'),('stdout','stdout.jsonl'),('stderr','stderr.log')):
        item = command[key]
        path = folder/Path(item['path']).name
        require(path.name == label+'.'+suffix, label+': stream role')
        equal(capsule.content(path), capsule.identity(item), label+': stream content')
    return tuple(records((folder/f'{label}.{suffix}.jsonl').read_bytes()) for suffix in ('input','stdout'))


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


def branch(frames, rows, tip, valid, name):
    height = 102 if name == 'fast' else 423 if name == 'nu7' else 34
    require(len(rows) == len(frames)+1 and rows[0]['status'] == 'initialized', 'retained genesis')
    for n, (frame, row) in enumerate(zip(frames, rows[1:], strict=True)):
        require(frame['generation'] == n and row['generation'] == n+1, 'substituted generation')
        if n < height:
            require(row['status'] == 'ok' and row['height'] == n+1, 'bad retained prefix')
    if name == 'fast':
        equal([(r['status'], r['tip']) for r in rows[height+1:]],
              [('ok',valid),('refused',valid),('ok',tip[height])], 'switch, rejection and restore')
    else:
        equal([(r['status'], r['tip']) for r in rows[height+1:]],
              [('ok',tip[height-1]),('ok',tip[height])], 'detach and replay')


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
    consensus = transport.load(profile)['consensus']
    genesis = bytes.fromhex(consensus['genesis']['rawHex'])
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
    valid = None
    if name == 'fast':
        siblings, observed = probe(folder, report, 'sibling-history')
        bad, positive = observed[-2:]
        require(len(observed) == 104 and observed[:102] == rows[:102], 'unrelated sibling prefix')
        require(bad['status'] == 'refused' and bad['retained'] is True and bad['scriptCheck'] is None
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
    branch(requests, answers, tip, valid, name)
    if name == 'fast':
        requests[-1]['generation'] -= 1
        reject(challenges,'foreign-generation',lambda: branch(requests, answers, tip, valid, name))
    return last


def reject(challenges, label, action):
    try:
        action()
    except ValueError as exc:
        challenges[label] = str(exc)[:180]
    else:
        raise ValueError('accepted substitution: '+label)


def controls(root):
    count = 0
    report = transport.load(root/'report.json')
    cases = {r['id']:r for r in q.ref.cases()}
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


def verify(root, expected):
    require(transport.digest(root/MANIFEST) == expected, 'wrong detached manifest')
    meta = transport.load(root/MANIFEST)
    require(meta['schema'] == SCHEMA and meta['scope'] == capsule.SCOPE, 'wrong reader scope')
    roles = meta['roles']
    equal(transport.archive_files(root), set(roles) | {MANIFEST}, 'archive inventory')
    for role, record in roles.items():
        equal(capsule.content(root/transport.relative(role)), record, role)
    contract = same_source(meta, root)
    data = root/'evidence'
    comparison = q.check(data/'comparison')
    original = records((data/'PinnedCpp/requests.jsonl').read_bytes())
    equal(original, q.ref.cases(), 'pinned observer cases')
    replies = {name:records((data/'PinnedCpp'/f'{name}-results.jsonl').read_bytes()) for name in ('plain','instrumented')}
    for run in replies.values():
        equal([x['id'] for x in run], [x['id'] for x in original], 'observer request order')
    report = cpp.observations(original, replies)
    equal(report, transport.load(data/'PinnedCpp/comparison.json'), 'zcashd readback')
    require(not report['failures'], 'zcashd discrepancy')
    inputs, want, fixtures, refusals, inventory = gate._schedule()
    component = data/'components'
    equal(records((component/'input.jsonl').read_bytes()), inputs, 'modern inputs')
    equal(records((component/'component.stdout.log').read_bytes()), want, 'modern responses')
    current = transport.load(component/'component.json')
    build = transport.load(data/'comparison/producer.json')['instrumentation']
    gate._check_native(current, fixtures, refusals, current['programs'], build)
    challenges = {}
    def bind(rows):
        equal([r['id'] for r in rows], [r['id'] for r in original], 'original signed case identities')
    reject(challenges,'missing-case',lambda: bind(original[1:]))
    reject(challenges,'swapped-case',lambda: bind([original[1], original[0], *original[2:]]))
    changed = deepcopy(current['programs'])
    changed['observer']['sha256'] = '00'*32
    reject(challenges,'reference-binary',lambda: gate._check_native(current, fixtures, refusals, changed, build))
    reject(challenges,'stale-contract',lambda: same_source(dict(meta, contractDigest='00'*32), root))
    reject(challenges,'stale-source',lambda: same_source(dict(meta, sourceSha256='00'*32), root))
    equal(transport.load(component/'inventory.json'), [list(row) for row in inventory], 'required Script case inventory')
    lanes = {name:lane(data/'linux', name, challenges) for name in RUNS}
    folder = data/'linux/paired'
    frames = [r for r in paired.lines(folder/'script-fork.input.jsonl')
              if r['request']['id'].startswith('original-') or r['request']['id'] in paired.FORK]
    equal([r['request']['id'] for r in frames], [*(f'original-{n}' for n in range(1,478)),*paired.FORK], 'paired inventory')
    results = {m:paired.session(folder,m,frames,ROOT/'profiles/configured-regtest-nu7.json') for m in paired.MODES}
    paired.compare(results)
    equal(json.loads(json.dumps(results)), transport.load(folder/'readback.json'), 'paired local and native history')
    return dict(contract=contract, historical=comparison, zcashd=report['cases'], modernRequests=len(inputs),
                configuredThrough=lanes, pairedInstalled=results['local']['accepted'], mutations=controls(data/'old-mutants'),
                callbackControls=faults.check(data/'faults'), refused=challenges)


if __name__ == '__main__':
    archive, digest = sys.argv[1:]
    with tempfile.TemporaryDirectory() as tmp:
        # macOS returns /var/folders via the /var -> /private/var alias.
        # Canonicalize only the trusted parent, never a package member.
        destination = Path(tmp).resolve(strict=True)/'relocated'
        transport.unpack(Path(archive), destination, MANIFEST, digest)
        print(json.dumps(verify(destination, digest), indent=2))
