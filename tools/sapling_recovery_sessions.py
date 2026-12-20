"""One fixed schedule for live SDK/worker/mixed/branch calls and cold reconsumption."""
from contextlib import contextmanager
from copy import deepcopy
import os
from pathlib import Path
import subprocess

import branch_native as pinned
import branch_replay as journal
import branch_sessions as branch
from historical_capture import records
from historical_v5_bytes import _strict_equal as equal
from orchard_action_context import _session
from review_transport import require, load
from sapling_recovery_reference import source_outputs
from sapling_recovery_transport import expected_recovery
from script_sigops_exchange import RecordedSession, SCHEMA, wire
from script_sigops_jobs import projection, roles, context, check_receipt, EMPTY
from script_sigops_route import prefix_projection
from utxo_provenance_reference import read_original

PARENT = 424
MODERN = (108, 280, 412)
PURE = (105, 106, *MODERN, 413, 424)
FIXTURES = {'positive': 'h425-sapling-zero-ovk.raw', 'wrongOvk': 'h425-sapling-wrong-ovk.raw'}


def inputs(folder):
    require(pinned.identity(folder / 'script-vm-capsule.json')['sha256'] == pinned.AUTHORITY, 'stale Script authority')
    signed = load(folder / 'script-vm-capsule.json')['roles']
    for name in pinned.FILES[:2]:
        require(pinned.identity(folder / name) == signed['output/history/' + name], 'changed historical input: ' + name)
    for name, digest in [('manifest.json', pinned.MANIFEST_SHA256), ('prefix.index.jsonl', pinned.INDEX_SHA256),
                         ('profile.json', pinned.MANIFEST_SHA_PROFILE)]:
        require(pinned.identity(folder / name)['sha256'] == digest, 'foreign ' + name)
    manifest = load(folder / 'manifest.json')
    init, = branch.read_rows(folder / 'initialize.jsonl')
    require(init['profileSha256'] == manifest['profileSha256'] == pinned.MANIFEST_SHA_PROFILE and
            init['consensus'] == load(folder / 'profile.json')['consensus'], 'profile mismatch')
    index = branch.read_rows(folder / 'prefix.index.jsonl')[:PARENT + 1]
    require(init['block']['hash'] == index[0]['blockHash'], 'genesis anchor')
    frames = [f for f in branch.read_rows(folder / 'script-history.input.jsonl')
              if f['request']['id'].startswith('original-')][:PARENT]
    for h, (f, row) in enumerate(zip(frames, index[1:], strict=True), 1):
        require(f['request']['id'] == f'original-{h}' and f['receivedAt'] == manifest['receivedAt'] and
                pinned.digest(pinned.frame_raw(f)) == row['rawSha256'] and row['height'] == h, f'foreign prefix H{h}')
    fixture = load(folder / 'fixture.json')
    require(fixture['parentHash'] == index[PARENT]['blockHash'] and fixture['parentHeight'] == PARENT and
            fixture['height'] == PARENT + 1 and fixture['profileSha256'] == pinned.MANIFEST_SHA_PROFILE,
            'different fixture parent')
    siblings = {}
    for name, filename in FIXTURES.items():
        raw = (folder / filename).read_bytes()
        original = read_original(raw)
        require(fixture[name]['file'] == filename and original.raw_sha256 == fixture[name]['rawSha256'] and
                original.parent_hash == fixture['parentHash'] and len(original.transactions) == 1 and
                original.transactions[0].version == 6 and len(source_outputs(raw)) == 3, 'wrong V6 fixture ' + name)
        siblings[name] = raw
    traces, outputs = expected_recovery(siblings['positive'])
    require(sorted(r['value'] for r in outputs) == [0, 100000, 200000] and
            len({r['recipient'] for r in outputs}) == 3, 'missing distinct/zero occurrence')
    equal([dict(outputIndex=i, recipient=r['recipient'], value=r['value'], memo=t['sdkPlaintext'][104:])
           for i, (t, r) in enumerate(zip(traces, outputs, strict=True))], fixture['positive']['recoveredOutputs'],
          'fixture SDK record')
    try:
        expected_recovery(siblings['wrongOvk'])
    except ValueError as error:
        require('AEAD authentication' in str(error), 'wrong-OVK fixture failed before authentication')
    else:
        raise ValueError('wrong-OVK fixture recovered')
    return init, index, frames, siblings


def _recovery(receipts):
    r, = [r for r in receipts if r['job']['kind'] == 10]
    return r


def compare(raw, receipt):
    traces, records = expected_recovery(raw)
    equal(receipt['saplingRecovery'], traces, 'source-bound primitive calls and full SDK plaintext')
    equal(receipt['recoveredOutputs'], records, 'source-bound recovered outputs')


def _flip(data):
    return data[:-2] + f'{int(data[-2:], 16) ^ 1:02x}'


def false_memo(receipts):
    changed = deepcopy(receipts)
    trace = _recovery(changed)['saplingRecovery'][0]
    call, = [c for c in trace['calls'] if c['role'] == 'note']
    trace['sdkPlaintext'] = call['output'] = _flip(call['output'])
    return changed


def challenges(receipts):
    """Change only the named input. Never relabel a transcript error a later-rule kill."""
    def fresh():
        rows = deepcopy(receipts)
        r = _recovery(rows)
        return rows, r, r['saplingRecovery']

    for name in ('missing', 'surplus', 'duplicate', 'reorder', 'copied-ordinal', 'swapped-ordinals', 'no-trace'):
        rows, r, ts = fresh()
        if name == 'missing': ts.pop()
        if name == 'surplus': ts.append(ts[0])
        if name == 'duplicate': ts[1] = ts[0]
        if name == 'reorder': ts.reverse()
        if name == 'copied-ordinal': ts[0]['outputIndex'] = 1
        if name == 'swapped-ordinals': ts[0]['outputIndex'], ts[1]['outputIndex'] = ts[1]['outputIndex'], ts[0]['outputIndex']
        if name == 'no-trace': del r['saplingRecovery']
        yield name, rows, 'cardinality' if name in ('missing', 'surplus', 'no-trace') else 'association'
    for key in ('rawSha256', 'branchId', 'format', 'start', 'output'):
        rows, _, ts = fresh()
        value = ts[0][key]
        ts[0][key] = _flip(value) if isinstance(value, str) else value + 1
        yield 'foreign-' + key, rows, 'association'
    for name in ('omit-call', 'extra-call', 'duplicate-call', 'call-role', 'call-input', 'foreign-nonce',
                 'ock', 'kdf', 'shared', 'out-width', 'note-width', 'short-prf', 'pkd', 'old', 'esk', 'commit', 'epk'):
        rows, _, ts = fresh()
        calls = ts[0]['calls']
        by_role = {c['role']: c for c in calls}
        failure = 'transcript'
        if name == 'omit-call': calls.pop()
        elif name == 'extra-call': calls.append(calls[-1])
        elif name == 'duplicate-call': calls[6] = calls[7]
        elif name == 'call-role': calls[3]['role'] = 'epk'
        elif name == 'call-input': calls[0]['input'] = _flip(calls[0]['input'])
        elif name == 'foreign-nonce':
            c = by_role['note']
            c['input'] = c['input'][:64] + '01' + c['input'][66:]
        elif name in ('out-width', 'note-width', 'short-prf'):
            c = by_role['esk' if name == 'short-prf' else name.split('-')[0]]
            c['output'] = c['output'][:64] if name == 'short-prf' else c['output'][:-2]
        elif name == 'old':
            c = by_role['note']
            c['output'] = '01' + c['output'][2:]
            failure = 'plaintextVersion'
        else:
            c = by_role[name]
            c['output'] = _flip(c['output'])
            failure = {'pkd': 'outgoingPoint', 'esk': 'eskMismatch', 'commit': 'commitmentMismatch',
                       'epk': 'ephemeralKeyMismatch'}.get(name, failure)
        yield name, rows, failure
    rows, _, ts = fresh()
    ts[0]['sdkPlaintext'] = _flip(ts[0]['sdkPlaintext'])
    yield 'sdk-memo', rows, 'plaintext'
    for key in ('recipient', 'value', 'plaintextVersion'):
        rows, r, _ = fresh()
        o = r['recoveredOutputs'][0]
        o[key] = {'recipient': _flip(o['recipient']), 'value': 2**64 - 1, 'plaintextVersion': 1}[key]
        yield 'summary-' + key, rows, 'summary'
    for name in ('missing-receipt', 'duplicate-receipt', 'receipt-parent', 'receipt-profile'):
        rows, r, _ = fresh()
        if name == 'missing-receipt': rows.remove(r)
        elif name == 'duplicate-receipt': rows.insert(rows.index(r), r)
        else:
            key = 'parentHash' if name == 'receipt-parent' else 'profileSha256'
            r['job'][key] = _flip(r['job'][key])
        yield name, rows, 'receipt-association'


@contextmanager
def _actor(root, output, label, command, issue):
    if issue:
        launches = []
        with _session(root, output, label, command, launches, env={k: v for k, v in os.environ.items()
                                                                  if k != 'ZPOON_HISTORY_BLAKE2B'}) as actor:
            yield actor
        (output / (label + '.launch.json')).write_bytes(branch.encode(launches[0]))
    else:
        with (output / (label + '.stdin.raw')).open('rb') as req, (output / (label + '.stdout.raw')).open('rb') as res:
            actor = RecordedSession(label, req, res)
            yield actor
            equal(actor.call(dict(**SCHEMA, command='close'))[0], dict(**SCHEMA, outcome='closed'), label + ' close')
            require(not req.read(1) and not res.read(1), 'surplus ' + label + ' exchanges')
    launch = load(output / (label + '.launch.json'))
    equal([launch['command'], launch['calls'], launch['replies']], [command, dict(actor.calls), dict(actor.replies)],
          label + ' launch identity')
    for stream in ('stdin', 'stdout', 'stderr'):
        path = output / f'{label}.{stream}.raw'
        require(pinned.identity(path)['sha256'] == launch[stream]['sha256'], 'changed ' + label + ' ' + stream)


def _execute(native, block, raw, jobs, height, activations, invalid):
    base = context(pinned.MANIFEST_SHA_PROFILE, height, block)
    for job, (kind, tx, sub) in zip(jobs, roles(block, height, activations), strict=True):
        for k, v in dict(**base, kind=kind, txIndex=tx, joinSplitIndex=sub).items():
            equal(job[k], v, f'job {kind}: {k}')
    result, _ = native.call(dict(**SCHEMA, command='execute', jobs=jobs))
    require(result['outcome'] == 'ok', 'native transport failed')
    receipts = result['receipts']
    last = next(i for i, j in enumerate(jobs) if j['kind'] == 10)
    for i, (receipt, job) in enumerate(zip(receipts, jobs[:last+1] if invalid else jobs, strict=True)):
        if invalid and i == last:
            equal(receipt, dict(**EMPTY, job=job, ok=False, code='coinbase_recovery', sigops=0), 'wrong-OVK refusal')
        else:
            check_receipt(receipt, job, block, False, raw)
    require(any(r['job']['kind'] == 6 and r['saplingAuthorization']['validated'] is True
                for r in receipts[:last]), 'Sapling proof did not precede recovery')
    if not invalid:
        compare(raw, receipts[last])
    return receipts


def _codec(worker, final):
    for name, reason in [('negative', 'unsigned integer expected'), ('overflow', 'u64 out of range'),
                         ('other-kind', 'foreign Sapling recovery trace'), ('ordinary', 'foreign Sapling recovery trace')]:
        f = deepcopy(final)
        r = _recovery(f['receipts'])
        if name == 'other-kind': f['receipts'][0]['saplingRecovery'] = r['saplingRecovery']
        elif name == 'ordinary': r['job']['txIndex'] = 1
        else: r['recoveredOutputs'][0]['value'] = -1 if name == 'negative' else 2**64
        equal(worker.call(f)[0], dict(**SCHEMA, outcome='operational', reason=reason), name)


def prepare(root, output, deps, issue):
    """Only the original-byte actor below proves mixed consumption. This DTO
    worker independently supplies the job schedule and exercises the codec."""
    init, index, frames, siblings = inputs(output / 'inputs')
    _, _, _, native_path, _, worker_path = [p['path'] for p in deps['programs']]
    folder = Path(deps['output']) / 'inputs'
    argv = [native_path, '--primitives', '--profile', str(folder / 'profile.json'), '--prefix-index', str(folder / 'prefix.index.jsonl')]
    with _actor(root, output, 'native', argv, issue) as native, _actor(root, output, 'worker', [worker_path], issue) as worker:
        hello, _ = native.call(dict(**SCHEMA, command='hello'))
        require(hello['outcome'] == 'ok' and hello['sourcePin'] == pinned.SOURCE_PIN and
                hello['profileSha256'] == pinned.MANIFEST_SHA_PROFILE, 'invalid SDK selection')
        equal(worker.call(init)[0], dict(**SCHEMA, outcome='initialized', height=0, blockHash=index[0]['blockHash']), 'genesis')
        def plan(raw):
            original = read_original(raw)
            response, _ = native.call(dict(**SCHEMA, command='project', rawBlock=raw.hex()))
            block = prefix_projection(projection(response, original))
            request = dict(**SCHEMA, command='prepare', block=block, receivedAt=frames[0]['receivedAt'])
            prepared, _ = worker.call(request)
            require(prepared['outcome'] == 'prepared', f'worker refused preparation: {prepared}')
            return block, request, prepared['jobs']

        for h, f in enumerate(frames, 1):
            raw = pinned.frame_raw(f)
            block, _, jobs = plan(raw)
            final = f['finalize']
            equal(jobs, [r['job'] for r in final['receipts']], f'H{h} prepared jobs')
            if h in MODERN:
                final['receipts'] = _execute(native, block, raw, jobs, h, init['consensus']['activations'], False)
            elif h in (105, 106):
                legacy = _recovery(final['receipts'])
                require('saplingRecovery' not in legacy and block['transactions'][0]['version'] == 4 and
                        legacy['recoveredOutputs'][0]['plaintextVersion'] == (1 if h == 105 else 2), 'legacy policy')
            equal(worker.call(final)[0], dict(**SCHEMA, outcome='accepted', height=h, blockHash=index[h]['blockHash']),
                  f'worker prefix H{h}')
        for key in ('wrongOvk', 'positive'):
            raw = siblings[key]
            block, req, jobs = plan(raw)
            receipts = _execute(native, block, raw, jobs, PARENT+1, init['consensus']['activations'], key == 'wrongOvk')
            final = dict(**SCHEMA, command='finalize', receipts=receipts)
            if key == 'wrongOvk':
                wrong = final
                equal(worker.call(final)[0], dict(**SCHEMA, outcome='rejected', stage='finalize', reasonCode='native_invalid'),
                      'genuine recovery failure')
            else:
                _codec(worker, final)
                high = deepcopy(final)
                _recovery(high['receipts'])['recoveredOutputs'][0]['value'] = 2**64 - 1
                equal(worker.call(high)[0], dict(**SCHEMA, outcome='rejected', stage='finalize', reasonCode='coinbase'),
                      'lossless u64 then consensus money rejection')
                equal(worker.call(req)[0], dict(**SCHEMA, outcome='prepared', jobs=jobs), 'healthy retry')
                equal(worker.call(final)[0], dict(**SCHEMA, outcome='accepted', height=PARENT+1, blockHash=block['hash']),
                      'worker publication')
    return init, index, frames, siblings, wrong, final


def _frame(name, raw, final, received):
    return dict(request=dict(id=name, job=0, sourceHex=raw.hex(), start=0, limit=len(raw), parentHistoryRoot=None),
                receivedAt=received, finalize=final)


def _verdict(row, expected, parent):
    name = row['request']['id']
    if expected in ('wrong-ovk', 'receipt-association'):
        kind, code = ('complete', 'historical-receipts') if expected == 'wrong-ovk' else ('provider', expected)
        detail = None
    else:
        kind, code = 'provider', 'sapling-recovery'
        detail = 'Zcash.Validation.Historical.SaplingRecovery.Error.'
        if expected in ('association', 'cardinality', 'summary', 'plaintext'):
            detail += expected
        else:
            detail += 'primitive (Zcash.Pools.Sapling.Recovery.Error.' + expected + ')'
    equal([row.get(k) for k in ('status', 'kind', 'code', 'detail', 'retained')],
          ['refused', kind, code, detail, True], name + ' refusal')
    equal(row['installed'], parent, name + ' nonpublication')
    equal(row['pureFinish'], dict(status='refused', retained=True, kind=kind, code=code), name + ' pure refusal')


def _mixed(root, output, deps, issue, prefix, candidates, index):
    _, sha, blake, native, probe, _ = [p['path'] for p in deps['programs']]
    command = [probe, sha, blake, '--sapling-recovery-history', str(Path(deps['output']) / 'inputs/initialize.jsonl'),
               '--note-tree', native]
    path = output / 'mixed.input.jsonl'
    raw_out = output / 'mixed.output.jsonl'
    schedule = [(f, None) for f in prefix] + candidates
    selected = ','.join(f['request']['id'] for i, (f, _) in enumerate(schedule, 1) if i in PURE or i > PARENT)
    with path.open('xb' if issue else 'rb') as stream:
        for i, (f, _) in enumerate(schedule, 1):
            f['request']['job'] = i
            if issue:
                stream.write(wire(f))
            else:
                require(stream.readline() == wire(f), 'substituted mixed frame: ' + f['request']['id'])
        if not issue:
            require(not stream.read(1), 'surplus mixed input')
    launch = dict(command=command, pure=selected, status=0)
    if issue:
        with path.open('rb') as source, raw_out.open('xb') as sink, (output / 'mixed.stderr.log').open('xb') as log:
            subprocess.run(command, cwd=root, stdin=source, stdout=sink, stderr=log, check=True, timeout=600,
                           env={**os.environ, 'ZPOON_SAPLING_PURE_REPLAY': selected})
        (output / 'mixed.launch.json').write_bytes(branch.encode(launch))
    equal(load(output / 'mixed.launch.json'), launch, 'mixed launch')
    with raw_out.open('rb') as responses:
        genesis, = records(responses.readline())
        state = genesis['installed']
        require(state['height'] == 0 and state['tip'] == index[0]['blockHash'], 'wrong mixed genesis')
        for i, (frame, expected) in enumerate(schedule, 1):
            row, = records(responses.readline())
            name = frame['request']['id']
            equal([row['request'], row['receivedAt'], row['before'], row['provider']],
                  [frame['request'], frame['receivedAt'], state, 'lean-staged'], name + ' scope')
            receipts = frame['finalize']['receipts']
            if i <= PARENT or name == 'healthy':
                equal(row['preparedJobs'], [r['job'] for r in receipts], name + ' mixed jobs')
            elif name == 'wrong-ovk':
                equal(row['preparedJobs'][:len(receipts)], [r['job'] for r in receipts], name + ' prefix jobs')
            else:
                equal(row['preparedJobs'], [r['job'] for r in candidates[-1][0]['finalize']['receipts']], name + ' jobs')
            if expected:
                _verdict(row, expected, state)
            else:
                height = state['height'] + 1
                tip = index[height]['blockHash'] if height <= PARENT else read_original(pinned.frame_raw(frame)).block_hash
                equal([row['status'], row['installed']['height'], row['installed']['tip']], ['ok', height, tip], name)
                recovery = [r for r in receipts if r['job']['kind'] == 10]
                equal(row['saplingRecovered'], recovery[0]['recoveredOutputs'] if recovery else [], name + ' completion')
                if i in PURE or i > PARENT:
                    equal(row['pureFinish'], dict(status='ok', completionEqual=True, stateEqual=True, headerEqual=True),
                          name + ' pure publication')
                if height in (413, 424):
                    require(not recovery and not source_outputs(pinned.frame_raw(frame)) and
                            all('saplingRecovery' not in r for r in receipts), 'hidden recovery on empty head')
                state = row['installed']
        require(not responses.read(1), 'surplus mixed response')
    return state


def _branch(root, output, deps, issue, init, index, frames, wrong, bad, healthy, untruthful, installed):
    schedule = journal._Schedule(PARENT, 'parent')
    original_head = schedule.stack[-1][0]
    # Rewind the published H424 edge privately, then validate H424 again
    # before the H425 recovery fails. Neither private edge may be published.
    for frame, label, code in ((wrong, 'suffix-wrong-ovk', 'finish'),
                               (bad, 'suffix-association', 'sapling-recovery-provider')):
        private_head = schedule.generation + 1
        schedule.refuse(journal._command('switch', schedule.generation, [frames[-1], frame], undo=[original_head]),
                        label, code, progress=1)
        schedule.refuse(journal._command('detach', schedule.generation, [], undo=[private_head]),
                        label + '-private-handle', 'record')
    retry_heads = schedule.switch(1, [frames[-1], healthy], ['h424', 'healthy'], 'suffix-healthy-retry')
    schedule.detach(1, 'suffix-detach-retry-child')
    schedule.refuse(journal._command('detach', schedule.generation, [], undo=[original_head]),
                    'suffix-retired-original-handle', 'record')
    require(schedule.stack[-1][0] == retry_heads[0], 'retry did not retain replacement H424 handle')
    schedule.refuse(journal._command('advance', schedule.generation, [bad]), 'association', 'sapling-recovery-provider')
    schedule.advance(healthy, 'healthy', 'after-refusal')
    schedule.detach(1, 'restore')
    schedule.advance(healthy, 'healthy', 'reapply')
    schedule.detach(1, 'restore-for-primitive-control')
    # A *supplied* well-associated false external AEAD memo is outside the
    # theorem's truth premise. This is not a native producer observation.
    schedule.advance(untruthful, 'healthy', 'untruthful-primitive')
    commands = journal._prefix(frames, PARENT) + schedule.commands
    folder = output / 'branch'
    programs = [p['path'] for p in deps['programs'][:4]]
    rows = (branch.run(root, programs[:1], folder, 'local', init, commands) if issue else
            branch.consume(folder, 'local', init, commands))
    equal(load(folder / 'launch.json')['argv'], [*programs, str(Path(deps['output']) / 'branch/initialize.jsonl'), 'local'],
          'branch launch')
    for h, row in enumerate(rows[:PARENT+1]):
        journal._row(row, label=f'branch H{h}', status='ok' if h else 'initialized', generation=h, height=h,
                     tip=index[h]['blockHash'], progress=int(h > 0), code='ok', head=h or None, observe=h in (0, PARENT))
    parent = rows[PARENT]['state']
    retry = next(row for event, row in zip(schedule.events, rows[PARENT+1:], strict=True)
                 if event['label'] == 'suffix-healthy-retry')
    child = retry['state']
    for event, row in zip(schedule.events, rows[PARENT+1:], strict=True):
        is_child = event['key'] == 'healthy'
        journal._row(row, label=event['label'], status='ok' if event['code'] == 'ok' else 'refused',
                     generation=event['generation'], height=PARENT + int(is_child),
                     tip=installed['tip'] if is_child else index[PARENT]['blockHash'], progress=event['progress'],
                     code=event['code'], head=event['head'], observe=True)
        equal(row['state'], child if is_child else parent, 'complete retained state ' + event['label'])
    return [event['label'] for event in schedule.events]


def observe(root, output, deps, *, issue=False):
    init, index, frames, siblings, wrong, final = prepare(root, output, deps, issue)
    raw = siblings['positive']
    received = frames[0]['receivedAt']
    candidates = [(_frame('wrong-ovk', siblings['wrongOvk'], wrong, received), 'wrong-ovk')]
    groups = {'native-v5': [f'H{h}' for h in MODERN], 'native-v6': ['H425-multi-zero'],
              'wrong-ovk': ['H425-authenticated-bundle'], 'absence': ['V5-H413', 'V6-H424'],
              'continuation': ['pure', 'staged', 'worker'], 'association': ['negative', 'overflow', 'other-kind', 'ordinary'],
              'late-check': ['u64-money', 'legacy-v1-H105', 'legacy-v2-H106']}
    for name, rows, error in challenges(final['receipts']):
        candidates.append((_frame(name, raw, dict(final, receipts=rows), received), error))
        groups['late-check' if error in ('commitmentMismatch', 'ephemeralKeyMismatch', 'eskMismatch', 'plaintextVersion')
               else 'association'].append(name)
    healthy = _frame('healthy', raw, final, received)
    candidates.append((healthy, None))
    installed = _mixed(root, output, deps, issue, frames, candidates, index)
    false = false_memo(final['receipts'])
    try:
        compare(raw, _recovery(false))
    except ValueError as exc:
        require('source-bound primitive' in str(exc), 'wrong independent distinction')
    else:
        raise ValueError('independent reader missed untruthful AEAD')
    forged = _frame('false-memo', raw, dict(final, receipts=false), received)
    bad = next(f for f, _ in candidates if f['request']['id'] == 'copied-ordinal')
    groups['branch'] = _branch(root, output, deps, issue, init, index, frames, candidates[0][0], bad, healthy, forged, installed)
    return dict(groups=groups, installed=installed, expectations={str(h): list(expected_recovery(pinned.frame_raw(frames[h-1])))
                for h in MODERN} | {'425': list(expected_recovery(raw))})
