"""Capture and independently reconsume the genesis-derived Script history.

This is evidence about the configured off-chain corpus, not chain authentication.
"""
from __future__ import annotations

from contextlib import contextmanager
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path

from branch_sessions import BranchRows
from historical_capture import records, require
from historical_native_mutation import _provider_argv
from historical_v5_bytes import _strict_equal
from observations import identity
from script_sigops_exchange import Exchanges, RecordedSession, SCHEMA, wire
from script_sigops_jobs import execute, projection
from script_sigops_route import (CONTROL, MANIFESTS, prefix_projection, source_counts,
                                 source_request, typed_refusal)
from utxo_provenance_reference import read_original, replay_original
import script_vm_composed as composed
import script_vm_native as native
import script_vm_reference as reference
import historical_script_history as old
import historical_script_reference as signing

# This configured lane includes the NU6.3 fixtures and a V5 spend beside V6 at NU7.
STOP = 483
CHALLENGES = ('missing', 'surplus', 'foreign-key', 'wrong-digest', 'wrong-result',
              'wrong-digest-false', 'wrong-branch', 'wrong-source', 'wrong-index')
CASES = {
    'history-v5-h300-1': 'script-history-v5',
    'history-v5-h414-2': 'script-history-v5',
    'history-v6-h425-1': 'script-history-v6',
    'history-v6-h426-2': 'script-history-v6',
    'history-v5-h482-2': 'script-history-v5',
    'history-modern-inventories': 'script-history-inventories',
    'history-invalid-script-retry': 'script-history-rejection',
    **{'history-' + name: 'script-history-transcript-controls' for name in CHALLENGES},
    **{f'fork-v{v}-v4-same-block-p2sh': f'script-composed-v{v}' for v in (5, 6)},
    **{f'fork-v{v}-input-1-native': 'script-fork-native-refusal' for v in (5, 6)},
    **{f'fork-v{v}-input-1-vm': 'script-fork-vm-refusal' for v in (5, 6)},
    **{f'fork-v{v}-earlier-digest': 'script-prefix-controls' for v in (5, 6)},
    **{f'prefix-{name}': 'script-prefix-controls' for name in ('returned', 'der', 'hashType')},
    **{f'fork-v{v}-replace-{name}': 'script-fork-substitution'
       for v in (5, 6) for name in ('older-p2sh', 'early-native')},
}
OCCURRENCES = ((300, 1, 5), (414, 2, 5), (425, 1, 6), (426, 2, 6), (482, 2, 5))


def stage(name):
    if name == 'history-invalid-script-retry' or name.endswith('-input-1-native'):
        return 'early-native'
    if '-replace-' in name:
        return 'reader'
    if name.endswith('-input-1-vm'):
        return 'isolated-vm'
    if name.endswith('-earlier-digest') or name.startswith('prefix-'):
        return 'prefix-control'
    if name.removeprefix('history-') in CHALLENGES:
        return 'injected-transcript'
    return 'checked-history'


def _get(item, resolve):
    path = Path(resolve(item['path']))
    actual = identity(path)
    require((actual['bytes'], actual['sha256']) == (item['bytes'], item['sha256']),
            'history dependency changed: ' + item['path'])
    return path


def _load(report, resolve):
    inputs = report['inputs']
    profile = json.loads(_get(inputs['profile'], resolve).read_bytes())
    manifest_bytes = _get(inputs['manifest'], resolve).read_bytes()
    manifest = json.loads(manifest_bytes)
    require(manifest['profileId'] == 'configured-regtest-nu7' and
            sha256(manifest_bytes).hexdigest() == MANIFESTS['configured-regtest-nu7'], 'foreign history manifest')
    require(inputs['profile']['sha256'] == manifest['profileSha256'], 'foreign history profile')
    index_bytes = _get(inputs['index'], resolve).read_bytes()
    require(sha256(index_bytes).hexdigest() == manifest['indexSha256'], 'foreign history index')
    index = [json.loads(line) for line in index_bytes.splitlines()]
    require(len(index) > STOP and [x['height'] for x in index] == list(range(len(index)))
            and len(inputs['blocks']) == STOP + 1, 'incomplete history corpus')
    blocks = []
    for row, item in zip(index[:STOP + 1], inputs['blocks'], strict=True):
        data = _get(item, resolve).read_bytes()
        require(sha256(data).hexdigest() == row['rawSha256'], 'different original block')
        blocks.append(data)
    controls_bytes = _get(inputs['controls'], resolve).read_bytes()
    require(sha256(controls_bytes).hexdigest() == manifest['controlsSha256'], 'foreign control index')
    controls = [json.loads(line) for line in controls_bytes.splitlines()]
    matches = [row for row in controls if row.get('name') == CONTROL]
    require(len(matches) == 1, 'missing invalid Script control')
    control = matches[0]
    require(control['parentHeight'] == 299 and control['parentHash'] == index[299]['blockHash']
            and control['targetedNativeKind'] == 1, 'different invalid Script parent')
    bad = _get(inputs['invalid'], resolve).read_bytes()
    require(sha256(bad).hexdigest() == control['rawSha256'], 'different invalid Script bytes')
    consensus = profile['consensus']
    trace = replay_original(blocks, genesis=bytes.fromhex(consensus['genesis']['rawHex']),
                            maturity=consensus['subsidy']['coinbaseMaturity'],
                            max_money=consensus['subsidy']['maxMoney'])
    return profile, manifest, index, blocks, bad, trace


class Replay(Exchanges):
    """Replay with original path names on the wire and relocated file contents."""
    def __init__(self, root, out, saved, resolve):
        super().__init__(root, out, saved)
        self.resolve = resolve

    @contextmanager
    def session(self, label, argv, *, env=None):
        saved = next(s for s in self.saved['sessions'] if s['label'] == label)
        _strict_equal(saved['command'], argv, label + ' launch')
        with _get(saved['stdin'], self.resolve).open('rb') as requests, _get(saved['stdout'], self.resolve).open('rb') as responses:
            _get(saved['stderr'], self.resolve)
            actor = RecordedSession(label, requests, responses)
            yield actor
            closed, _ = actor.call({**SCHEMA, 'command': 'close'})
            _strict_equal(closed, {**SCHEMA, 'outcome': 'closed'}, label + ' close')
            require(not requests.read(1) and not responses.read(1), label + ': trailing session')
            _strict_equal([dict(actor.calls), dict(actor.replies), actor.jobs_submitted, actor.receipts_observed],
                          [saved['calls'], saved['replies'], saved['jobsSubmitted'], saved['receiptsObserved']],
                          label + ' counters')
        require(saved['exitCode'] == 0 and type(saved['pid']) is int and saved['pid'] > 0, 'bad session exit')
        self.sessions.append(saved)

    def artifact(self, name, data):
        path = self.out / name
        require(Path(self.resolve(str(path))).read_bytes() == data, name + ': changed input')
        return path

    def probe(self, label, command, frames, inputs, *, historical=False):
        saved = next(p for p in self.saved['probes'] if p['label'] == label)
        _strict_equal(saved['command'], command, label + ' launch')
        require(type(saved['exitCode']) is int and saved['exitCode'] == 0, label + ' failed')
        for item, path in zip(saved['inputs'], inputs, strict=True):
            require(item['path'] == str(path), label + ' input path')
            _get(item, self.resolve)
        with _get(saved['stdin'], self.resolve).open('rb') as requests:
            for frame in frames:
                require(requests.readline() == wire(frame), label + ' input')
            require(not requests.read(1), label + ': surplus commands')
        _get(saved['stderr'], self.resolve)
        stdout = _get(saved['stdout'], self.resolve)
        rows = BranchRows(stdout, frames, status=saved['exitCode']) if historical else records(stdout.read_bytes())
        self.probes.append(saved)
        return rows


def _era(activations, height):
    eras = ('nu5', 'nu6', 'nu6_1', 'nu6_2', 'nu6_3', 'nu7')
    return [e for e in eras if e in activations and height >= activations[e]][-1]


def _observe(report, io, block, txindex, inputindex, previous, era, name, results=None, valid=True):
    request = native.original_request(block, txindex, inputindex, previous, era, id=name)
    path = io.out / (name + '.json')
    if io.saved is None:
        a = native.run_observations(report['executables']['observer']['path'], [request])
        b = native.run_observations(report['executables']['instrumented']['path'], [request], trace=True)
        path.write_bytes(wire({'plain': a, 'instrumented': b}))
        item = identity(path)
        report['observations'].append(item)
    else:
        item = next(x for x in report['observations'] if x['path'] == str(path))
        a_b = json.loads(_get(item, io.resolve).read_bytes())
        a, b = a_b['plain'], a_b['instrumented']
    require(a['binary'] == report['executables']['observer']['path'] and
            b['binary'] == report['executables']['instrumented']['path'] and
            a['binarySha256'] == report['executables']['observer']['sha256'] and
            b['binarySha256'] == report['executables']['instrumented']['sha256'], 'foreign native observation')
    response = a['observations'][0]['response']
    require(not a['observations'][0]['events'], 'plain observer returned a trace')
    raw = block[request['start']:request['limit']]
    version = int.from_bytes(raw[:4], 'little') & 0x7fffffff
    if results is None:
        trials = [(e['tag'], e['result']) for e in b['observations'][0]['events'] if e['kind'] == 'verify']
    else:
        trials = [(1, result) for result in results]
    def v4_trial(site, sig, key):
        _, digest, error = signing.raw_digest('v4', raw, inputindex, bytes.fromhex(site['program']),
                                              previous[inputindex]['value'], sig[-1], dict(old.BRANCHES)[era])
        require(error is None, name + ': V4 signing request refused')
        return dict(digest=digest, result=signing.verify(bytes.fromhex(digest), sig, key))
    schedule = [] if version == 4 else [
        {'digest': native._digest(raw, version, tag, previous, inputindex), 'result': result} for tag, result in trials]
    expected = reference.expected(dict(id=name, unlock=response['unlock'], lock=response['lock'],
                                       inputIndex=inputindex, outputCount=response['outputCount'],
                                       lockTime=response['lockTime'], sequence=response['sequence'], results=schedule),
                                  historical_trial=v4_trial if version == 4 else None)
    require(expected['status'] == ('ok' if valid else 'falseTop'), name + ': independent Script outcome differs')
    native.compare_original(request, valid, expected['events'], a, b, report['buildIdentity'])
    return expected['events']


def _schedule(root, out, report, io, resolve):
    profile, manifest, index, blocks, bad, trace = _load(report, resolve)
    consensus, active = profile['consensus'], profile['consensus']['activations']
    received = manifest['receivedAt']
    exe = {name: item['path'] for name, item in report['executables'].items()}
    for item in report['executables'].values(): _get(item, resolve)
    argv = _provider_argv(Path(exe['native']), Path(report['inputs']['profile']['path']),
                          Path(report['inputs']['index']['path']), None)
    env = {**os.environ, 'ZPOON_HISTORY_BLAKE2B': exe['blake']}
    frames, finals, worker_prefix = [], {}, []
    solutions = json.loads(_get(report['inputs']['solutions'], resolve).read_bytes())
    with (io.session('worker', [exe['worker']], env=env) as worker,
          io.session('prefix', [argv[0], '--sigops-prefix', *argv[2:]]) as early,
          io.session('native', argv) as provider):
        hello, _ = early.call({**SCHEMA, 'command': 'hello'})
        _strict_equal(hello, dict(**SCHEMA, outcome='ok', prefixBlocks=active['nu5'],
                                  profileSha256=manifest['profileSha256'], sourcePin=manifest['sourcePin']), 'prefix identity')
        hello, _ = provider.call({**SCHEMA, 'command': 'hello'})
        require(hello.get('outcome') == 'ok' and hello.get('profileSha256') == manifest['profileSha256']
                and hello.get('sourcePin') == manifest['sourcePin'] and hello.get('profileId') == manifest['profileId'],
                'native identity')
        projected, _ = early.call({**SCHEMA, 'command': 'project', 'rawBlock': blocks[0].hex()})
        genesis = projection(projected, trace.blocks[0])
        job = dict(kind=0, height=0, parentHash=genesis['parentHash'], blockHash=index[0]['blockHash'],
                   rawSha256=index[0]['rawSha256'], profileSha256=manifest['profileSha256'], txIndex=0,
                   joinSplitIndex=0, previousOutputs=[], sproutFrontier='', saplingFrontier='',
                   sproutAnchorTrees=[], history=None)
        receipt = execute(early, worker, [job], genesis, 0, manifest, active, trace)[0]
        init = {**SCHEMA, 'command': 'initialize', 'profileId': manifest['profileId'],
                'profileSha256': manifest['profileSha256'], 'consensus': consensus,
                'zebraCompatible': profile['network']['zebraCompatible'],
                'block': prefix_projection(genesis), 'receipt': receipt}
        initial, _ = worker.call(init)
        _strict_equal(initial, dict(**SCHEMA, outcome='initialized', height=0, blockHash=index[0]['blockHash']), 'genesis')
        for height in range(1, STOP + 1):
            if height == 300:
                truncated, _ = provider.call({**SCHEMA, 'command': 'project', 'rawBlock': blocks[height][:-1].hex()})
                typed_refusal(truncated)
                projected, _ = provider.call({**SCHEMA, 'command': 'project', 'rawBlock': bad.hex()})
                invalid = projection(projected, read_original(bad))
                planned, _ = worker.call({**SCHEMA, 'command': 'prepare', 'block': invalid, 'receivedAt': received})
                require(planned.get('outcome') == 'prepared', 'invalid control did not prepare')
                receipts = execute(provider, worker, planned['jobs'], invalid, height, manifest, active, trace, invalid=True)
                invalid_final = {**SCHEMA, 'command': 'finalize', 'receipts': receipts}
                rejected, _ = worker.call(invalid_final)
                _strict_equal(rejected, dict(**SCHEMA, outcome='rejected', stage='finalize', reasonCode='native_invalid'), 'invalid rejection')
                frames.append(dict(request=source_request('invalid-script', len(frames)+1, bad), receivedAt=received, finalize=invalid_final))
            current = early if height < active['nu5'] else provider
            projected, _ = current.call({**SCHEMA, 'command': 'project', 'rawBlock': blocks[height].hex()})
            block = projection(projected, trace.blocks[height])
            if height < active['nu5']: prefix_projection(block)
            planned, _ = worker.call({**SCHEMA, 'command': 'prepare', 'block': block, 'receivedAt': received})
            require(planned.get('outcome') == 'prepared', f'H{height}: prepare failed')
            receipts = execute(current, worker, planned['jobs'], block, height, manifest, active, trace)
            source_counts(trace, height, receipts, block)
            final = {**SCHEMA, 'command': 'finalize', 'receipts': receipts}
            accepted, _ = worker.call(final)
            require(accepted.get('outcome') == 'accepted' and accepted.get('height') == height
                    and accepted.get('blockHash') == index[height]['blockHash'], f'H{height}: worker rejected')
            finals[height] = final
            if height < composed.HEIGHT:
                worker_prefix.append((block, final))
            if height == 426:
                for challenge in CHALLENGES:
                    frames.append(dict(request=source_request('challenge-' + challenge, len(frames)+1, blocks[height]),
                                       receivedAt=received, finalize=final, challenge=challenge))
            frames.append(dict(request=source_request(f'original-{height}', len(frames)+1, blocks[height]),
                               receivedAt=received, finalize=final))
        # A separate worker and probe start at the genuine initialization.
        # Neither the successful sibling nor any fault alters the indexed lane.
        split = next(i for i, f in enumerate(frames) if f['request']['id'] == f'original-{composed.HEIGHT}')
        with io.session('fork-worker', [exe['worker']], env=env) as fork:
            _strict_equal(fork.call(init)[0], initial, 'fork genesis')
            for height, (block, final) in enumerate(worker_prefix, 1):
                planned, _ = fork.call(dict(**SCHEMA, command='prepare', block=block, receivedAt=received))
                require(planned.get('outcome') == 'prepared', 'fork prefix planning')
                _strict_equal(planned['jobs'], [r['job'] for r in final['receipts']], 'fork prefix jobs')
                fork.jobs_submitted += len(planned['jobs'])
                fork.receipts_observed += len(final['receipts'])
                accepted, _ = fork.call(final)
                require(accepted.get('outcome') == 'accepted' and accepted['height'] == height and
                        accepted['blockHash'] == index[height]['blockHash'], 'wrong fork prefix')
            siblings, scenarios = composed.schedule(provider, fork, manifest, consensus, blocks, solutions, split)
    init_path = io.artifact('initialize.jsonl', wire(init))
    command = [exe['probe'], exe['sha'], exe['blake'], '--script-history', str(init_path), '--note-tree', exe['native']]
    rows = io.probe('script-history', command, frames, [init_path])
    require(len(rows) == len(frames)+1 and rows[0]['initialization'] == initial, 'incomplete checked history')
    previous_state = rows[0]['installed']
    by_id = {row['request']['id']: row for row in rows[1:]}
    challenges = by_id['original-426']['scriptTrace']
    seen, observations = set(), set()
    inventory = {'coinbase': [], 'emptyInputs': [], 'sameBlock': [], 'p2sh': []}
    for height in range(1, STOP + 1):
        for txindex, tx in enumerate(trace.blocks[height].transactions):
            if tx.coinbase:
                continue
            for i, coin in enumerate(trace.contexts[height, txindex]):
                if coin.origin[0] == height:
                    inventory['sameBlock'].append([height, txindex, i, *coin.origin])
                lock = coin.output[1]
                if len(lock) == 23 and lock[:2] == b'\xa9\x14' and lock[-1] == 0x87:
                    inventory['p2sh'].append([height, txindex, i, *coin.origin])
    for frame, row in zip(frames, rows[1:], strict=True):
        request = frame['request']
        _strict_equal([row['request'], row['receivedAt'], row['provider'], row['before']],
                      [request, received, 'lean-staged', previous_state], 'history request/parent')
        if 'challenge' in frame or request['id'] == 'invalid-script':
            if request['id'] == 'invalid-script': expected = ('complete', 'historical-receipts')
            elif frame['challenge'] == 'wrong-result': expected = ('script', 'evaluation')
            else: expected = ('provider', 'script-transcript')
            require(row.get('status') == 'refused' and (row.get('kind'), row.get('code')) == expected
                    and row.get('retained') is True and row['installed'] == previous_state,
                    f"{request['id']}: incorrect rejection: {row.get('kind')} {row.get('code')}")
            if request['id'] == 'invalid-script':
                require(row['scriptCheck'] is None, 'early native control reached VM')
            else:
                verdict = {'wrong-result': dict(transaction=2, input=0, failure='falseTop'),
                           'wrong-digest': 'message-disagreement',
                           'wrong-digest-false': 'message-disagreement'}.get(frame['challenge'], 'structural')
                composed.consumer(row, challenges, verdict, challenge=frame['challenge'])
            continue
        height = int(request['id'].removeprefix('original-'))
        receipts = finals[height]['receipts']
        require(row.get('status') == 'ok' and row['installed']['height'] == height
                and row['installed']['tip'] == trace.blocks[height].block_hash, f'H{height}: checked installation')
        _strict_equal(row['preparedJobs'], [r['job'] for r in receipts], f'H{height}: checked jobs')
        expected_trace = []
        for receipt in receipts:
            job = receipt['job']
            if job['kind'] != 1: continue
            txindex = job['txIndex']
            tx = trace.blocks[height].transactions[txindex]
            branch = old.branch(active, height)
            version = 2 if tx.format == 'effective-v2' else tx.version
            inputs = []
            occurrence = [height, txindex]
            if tx.coinbase:
                inventory['coinbase'].append(occurrence)
            elif not tx.inputs:
                inventory['emptyInputs'].append(occurrence)
            if not tx.coinbase and tx.inputs and height < active['nu5']:
                case, messages = old.occurrence(trace, consensus, height, txindex)
                _strict_equal(job['previousOutputs'], case['previousOutputs'], 'early historical resolution')
                for item in case['inputs']:
                    i, events = item['inputIndex'], item['events']
                    value = dict(inputIndex=i, events=events)
                    if version <= 2:
                        value['sha256d'] = [dict(kind='hash', algorithm='hash256', input=m['preimage'],
                            output=m['digest'], **{k:e[k] for k in ('phase','program','pc','ordinal','opcode')})
                            for m,e in zip((m for m in messages if m['inputIndex'] == i),
                                           (e for e in events if e['kind'] == 'verify'), strict=True)]
                    inputs.append(value)
            elif not tx.coinbase:
                for i, coin in enumerate(trace.contexts[height, txindex]):
                    name = f'original-{height}-{txindex}-{i}'
                    events = _observe(report, io, blocks[height], txindex, i, job['previousOutputs'],
                                      _era(active, height), name)
                    observations.add(name)
                    inputs.append(dict(inputIndex=i, events=events))
            expected_trace.append(dict(job=job, version=version, branch=branch, inputs=inputs))
            if (height, txindex, tx.version) in OCCURRENCES:
                require(inputs and any(e['kind'] == 'verify' for x in inputs for e in x['events']),
                        'required original has no signature request')
                seen.add((height, txindex, tx.version))
        _strict_equal(row['scriptTrace'], expected_trace, f'H{height}: exact Script trace')
        composed.consumer(row, expected_trace, 'ok')
        previous_state = row['installed']
    require(seen == set(OCCURRENCES), 'missing required original occurrences')
    fork_rows = io.probe('script-fork', command, frames[:split] + siblings, [init_path])
    require(len(fork_rows) == split+1+len(siblings) and fork_rows[:split+1] == rows[:split+1],
            'sibling prefix not identical to checked history')
    def observe(block, tx, i, previous, name, results, valid):
        return _observe(report, io, block, tx, i, previous, _era(active, composed.HEIGHT), name, results, valid)
    coverage = composed.check(scenarios, siblings, fork_rows[split+1:], rows[split]['installed'], observe,
                              observations, trace, inventory, by_id['invalid-script'])
    require(len(report['observations']) == len(observations) and
            {Path(x['path']).stem for x in report['observations']} == observations, 'observation inventory differs')
    require(inventory['coinbase'] and inventory['emptyInputs'], 'missing modern empty execution inventories')
    require(inventory['sameBlock'] and inventory['p2sh'], 'missing historical resolver witnesses')
    require({tx.format for tx in trace.blocks[482].transactions} >= {'v5', 'v6'},
            'missing mixed-format neighbors at the NU7 spend')
    if io.saved is None:
        report['inventory'] = inventory
        report['composed'] = coverage
    else:
        _strict_equal(report['inventory'], inventory, 'original history inventory')
        _strict_equal(report['composed'], coverage, 'modern execution matrix')
    return dict(CASES)


def run(root, output, args):
    root, output = Path(root).resolve(strict=True), Path(output).resolve()
    output.mkdir(parents=True, exist_ok=False)
    corpus = Path(args.inputs).resolve(strict=True) / 'corpora/nu7'
    manifest = json.loads((corpus / 'manifest.json').read_bytes())
    index = [json.loads(line) for line in (corpus / 'prefix.index.jsonl').read_bytes().splitlines()]
    controls = [json.loads(line) for line in (corpus / 'controls.index.jsonl').read_bytes().splitlines()]
    control, = [x for x in controls if x.get('name') == CONTROL]
    profile = root / 'profiles' / (manifest['profileId'] + '.json')
    paths = dict(native=Path(args.native_dir) / 'historical-canopy-reference',
                 observer=Path(args.native_dir) / 'script-vm-observe', instrumented=Path(args.instrumented),
                 worker=Path(args.worker), probe=Path(args.mixed_probe), sha=Path(args.sha_backend), blake=Path(args.blake_backend))
    report = dict(inputs=dict(profile=identity(profile), manifest=identity(corpus / 'manifest.json'),
                              index=identity(corpus / 'prefix.index.jsonl'), controls=identity(corpus / 'controls.index.jsonl'),
                              invalid=identity(corpus / control['path']), solutions=identity(root / composed.POW),
                              blocks=[identity(corpus / x['path']) for x in index[:STOP+1]]),
                  executables={k: identity(p.resolve(strict=True), executable=True) for k, p in paths.items()},
                  buildIdentity=deepcopy(args.build_identity), observations=[], cases=CASES)
    io = Exchanges(root, output, probe_timeout=3600)
    _schedule(root, output, report, io, lambda p: Path(p))
    report.update(sessions=io.sessions, probes=io.probes)
    (output / 'report.json').write_bytes(wire(report))
    return dict(CASES)


def check(output, resolve=lambda path: Path(path)):
    output = Path(output)
    report, = records((output / 'report.json').read_bytes())
    _strict_equal(report['cases'], CASES, 'history case inventory')
    _strict_equal([x['label'] for x in report['sessions']], ['fork-worker', 'native', 'prefix', 'worker'], 'history sessions')
    _strict_equal([x['label'] for x in report['probes']], ['script-history', 'script-fork'], 'history probe inventory')
    root = Path(__file__).resolve().parents[1]
    original_output = Path(report['probes'][0]['inputs'][0]['path']).parent
    io = Replay(root, original_output, report, resolve)
    return _schedule(root, original_output, report, io, resolve)
