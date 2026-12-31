#!/usr/bin/env python3
"""Issue or check the compiled NU8 serial/width-one/width-two precedence lane.

`--prior` names the original detached review root. `run` reads release provider
paths from the earlier exact identity, but takes the rebuilt Lean workers
explicitly. `check` needs neither executables nor their original paths. If
the original members are repackaged, pass their original `--prior-manifest`.
"""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import time

from bonsai_session import Session
from nu8_reports import report_file
from bonsai_state import compare
from nu8_acceptance_exact import exact
import nu8_parallel_history as history
import nu8_parallel_model as model
from nu8_parallel_precedence_provider import POOLS, reissue, reply, wire
from nu8_parallel_schedule import EvidenceError, MARKS, ShieldedSlot, check_schedule
import typed_coin_reference as coins
from review_transport import digest, load, require
from v7_digest_json import loads
from v7_legacy_qualification import primitive_records
import v7_legacy_reference

ROOT = Path(__file__).resolve().parents[1]
PROFILE = ROOT / 'profiles/configured-regtest-nu7.json'
LOCK = ROOT / 'crates/bonsai-native/Cargo.lock'
PROVIDER = Path(__file__).with_name('nu8_parallel_precedence_provider.py')
PRIOR = '3061b4325fb34e2033b80096528583750955a1c99a607d4c1d0c659c66824c2d'
# This module both issued the retained run and reads it. Do not relabel the
# original producer when using the strengthened, separately selected reader.
ISSUED_PROBE = '4f6a6a31c27e91ef9a46119f4f58a6f092c45c5254627759e91512f2db367504'
WIDTHS = {'serial': None, 'parallel-1': 1, 'parallel-2': 2}
NATIVE = ('sha', 'blake', 'native', 'pq', 'shielded')
VM_VECTORS = ('legacy-prefix-first', 'legacy-prefix-retry')
STATE = ('session', 'basis', 'phase', 'height', 'issued', 'observed')
PLANNED = ['admitted', 'prepared', 'planned']
FINISHED = PLANNED + ['collected', 'authorized', 'built', 'constructed']


@dataclass(frozen=True)
class Step:
    name: str
    original: str
    verdict: tuple = ('ok', '')
    actions: tuple = ()
    first: int | None = None


def steps(width):
    yield Step('h600', 'h600')
    yield Step('native-vm-negative', 'h601-bad-legacy-auth', ('rejected', 'legacyScript'))
    yield Step('h601', 'h601')
    yield Step('h602', 'h602')
    for kind in ('foreign', 'malformed'):
        for fault_slot, actions in enumerate(((kind, 'process'), ('process', kind))):
            for first in (0, 1) if width == 2 else (None,):
                order = '' if first is None else f'-finish-{POOLS[first]}'
                name = f'{kind}-{POOLS[fault_slot]}-process{order}'
                yield Step(name, 'h603', ('provider', 'shielded: provider'), actions, first)
                yield Step('healthy-' + name, 'h603')
        name = f'{kind}-alone'
        want = ('stale', 'shielded association') if kind == 'foreign' else ('provider', 'shielded: provider')
        yield Step(name, 'h603', want, (kind, 'received'))
        yield Step('healthy-' + name, 'h603')
    yield Step('native-binding-negative', 'h603-bad-old-binding', ('rejected', 'shielded authorization'))
    yield Step('healthy-native-binding', 'h603')


@dataclass(frozen=True)
class Original:
    frame: dict
    result: dict
    plan: dict


def _original(frame, parent, result):
    # Both the exact history and the negative transport reference have
    # independent readers. Bind their reached paths to the actual predecessor
    # once, including H602 recovery and the H602 parent of every replacement.
    attempt, = result['attempts']
    plan = model.plan(frame, parent)
    require(plan['inventoryComplete'], 'incomplete original precedence inventory')
    owner = model._owner(plan, attempt)
    model._paths(plan, attempt, owner, bytes.fromhex(frame['sourceHex']), 'collected' in attempt['stages'])
    exact(len(attempt['old']), len(plan['jobs']['oldScript']), 'original historical inputs')
    return Original(frame, result, plan)


def prior(root, seal=None):
    seal = seal or root / 'manifest.json'
    exact(digest(seal), PRIOR, 'selected original review seal')
    manifest = load(seal)

    def member(name):
        path = root / name
        pin = manifest['files'][name]
        exact((path.stat().st_size, digest(path)), (pin['bytes'], pin['sha256']), name + ': original review member')
        return path

    prefix = {role: member('evidence/inputs/Prefix-complete/' + file) for role, file in
              (('init', 'initialize.jsonl'), ('advance', 'advance.jsonl'))}
    base = 'evidence/exact/older-native-serial/'
    initial = load(member(base + '0.json'))
    originals = {}
    parent = initial['observed']
    for index, name in enumerate(('h600', 'h601', 'h602', 'h603-bad-old-binding', 'h603'), 1):
        frame, = load(member(base + f'{index}.request.json'))['blocks']
        result = load(member(base + f'{index}.json'))
        originals[name] = _original(frame, parent, result)
        if result['status'] == 'ok':
            parent = result['observed']
    transport = 'evidence/transport/bad-legacy-auth'
    frame, = load(member(transport + '.request.json'))['blocks']
    originals['h601-bad-legacy-auth'] = _original(frame, originals['h600'].result['observed'],
                                                 load(member(transport + '.json')))
    corpus = read_lines(member('evidence/legacy.jsonl'))
    vectors = {r['id']: r for r in corpus}
    realization = load(member('evidence/exact/identity.json'))['realization']
    release_pins = {role: {k: realization[role][k] for k in ('sha256', 'bytes')} for role in NATIVE}
    return prefix, initial, originals, [vectors[i] for i in VM_VECTORS], release_pins


def read_lines(path):
    with path.open('rb') as f:
        for line in f:
            require(line.endswith(b'\n'), 'unterminated record: ' + path.name)
            yield loads(line.decode())


def command(before, step, originals):
    # A refused replacement must not publish the private detach. Every H603
    # attempt (including the immediate healthy retry) uses the known H602 parent.
    detach = before['issued'][:1] if before['height'] == 603 else []
    return dict(session=before['session'], generation=before['generation'], op='switch',
                detach=detach, blocks=[originals[step.original].frame])


def templates(originals):
    rows = originals['h603'].result['attempts'][0]['shielded']
    exact([r['request']['pool'] for r in rows], list(POOLS), 'original two-bundle inventory')
    return rows


def validate_fault(step, a, ledger, width, generation, originals, *, reviewed):
    # The reviewed client stopped at a foreign echo. Only its distinguishing
    # rebuild uses that cut and its old zero-byte failed-response convention.
    cut = step.actions.index('process') + 1 if 'process' in step.actions else len(originals)
    if reviewed:
        exact([width, step.actions], [2, ('foreign', 'process')], 'reviewed fault cut')
        cut = 1
    issued = len(originals) if width == 2 else cut
    exact(len(ledger), issued, 'provider invocation inventory')
    rows = [reissue(r, generation) for r in originals]
    for action, seen, original in zip(step.actions[:issued], ledger, rows[:issued], strict=True):
        raw, code = reply(action, original)
        exact(set(seen), {'request', 'stdout', 'exit', 'startedNs', 'finishedNs'}, 'provider observation fields')
        exact([seen['request'], seen['stdout'], seen['exit']], [original['request'], raw.decode(), code],
              'controlled original request, exact reply and provider exit')
        require(type(seen['startedNs']) is type(seen['finishedNs']) is int
                and 0 < seen['startedNs'] <= seen['finishedNs'], 'provider clock')
    if width != 2:
        require(all(x['finishedNs'] <= y['startedNs'] for x, y in zip(ledger, ledger[1:])), 'unexpected provider overlap')
    elif step.first is not None:
        first, later = ledger[step.first], ledger[1-step.first]
        require(max(first['startedNs'], later['startedNs']) < first['finishedNs'] < later['finishedNs'],
                'provider did not rendezvous and finish in the specified order')
    if reviewed:
        exact(a['shielded'], [dict(request=rows[0]['request'], response=loads(ledger[0]['stdout']))],
              'reviewed foreign echo')
    elif 'process' in step.actions:
        require('shielded' not in a, 'failed process did not discard entire serial transcript')
    else:
        raw = ledger[0]['stdout']
        rhs = raw.rstrip('\n') if step.actions[0] == 'malformed' else json.loads(raw)
        exact(a['shielded'], [dict(request=rows[0]['request'], response=rhs), rows[1]], 'association/framing trace')
    exact(a['stages'], PLANNED, 'shielded failure escaped collection')
    require('recovery' not in a, 'recovery invoked after collection failure')
    if width is None:
        require('parallel' not in a, 'serial route scheduled work')
        return
    slots = []
    for i, (seen, row) in enumerate(zip(ledger, rows[:issued], strict=True)):
        action = step.actions[i]
        status = 'provider' if action == 'process' else action
        n = 0 if reviewed else len(seen['stdout'].encode())
        ops = len(row['response']['calls']) if status == 'received' else 0
        extra = None
        if i >= cut:
            if status == 'provider':
                extra = []
            else:
                value = seen['stdout'].rstrip('\n') if status == 'malformed' else loads(seen['stdout'])
                extra = [dict(request=row['request'], response=value)]
        q = row['request']
        slots.append(ShieldedSlot((q['scope']['ordinal'], 0, ops, len(wire(q)), n, n), status, i >= cut, extra))
    check_schedule(a, width, fault_shielded=slots)
    exact([mark for mark, _ in a['parallel']['stages']], MARKS[:3], 'fault barriers')
    if step.first is not None:
        observed = a['parallel']['tasks']
        first, later = observed[step.first], observed[1-step.first]
        require(max(first['startNs'], later['startNs']) < first['endNs'] < later['endNs'], 'wrong Lean completion order')


def _inventory(step, a, original, plan, generation):
    # The reference, never the candidate's list lengths, selects the logical
    # prefix. All resolved inputs (including zero-event jobs) keep their sites.
    compare(a['resolution'], original['resolution'], a['scope']['session'], original['scope']['session'],
            path=('resolution',), jobs=(original['generation'], generation, original['treeJob'], generation + 1))
    exact(a['treeJob'], generation + 1, 'tree owner')
    exact(a.get('transparent'), original['transparent'], 'original legacy and PQ paths')
    exact(a.get('old'), original['old'], 'original historical input paths')
    if step.actions:
        return  # The controlled provider ledger selects the reached bundle prefix.
    if 'shielded' in original:
        rows = [reissue(row, str(generation) if job['version'] == 7 else generation)
                for job, row in zip(plan['jobs']['shielded'], original['shielded'], strict=True)]
        exact(a.get('shielded'), rows, 'original scoped bundle receipts')
        exact(a.get('recovery'), original['recovery'], 'original recovery paths')
    else:
        require('shielded' not in a and 'recovery' not in a, 'native VM failure reached shielded work')
    if 'charges' in original:
        exact(a.get('charges'), original['charges'], 'authorization charges')


class PublicMismatch(ValueError):
    """The reviewed rebuild must fail the same public verdict comparison."""


def validate_reply(step, before, request, result, source, width, ledger, *, reviewed=False):
    name = step.name
    status, _ = step.verdict
    raw_orig = source.result
    original, = raw_orig['attempts']
    a, = result['attempts']
    generation = before['generation']
    if (result['status'], result['reason']) != step.verdict:
        raise PublicMismatch(name + ': public failure classification')
    exact((a['status'], a.get('reason', '')), step.verdict, name + ': attempted failure classification')
    fields = set(original) - {'parallel'}
    if step.actions:
        fields = (fields - {'charges', 'history', 'recovery'}) | {'reason'}
        if not reviewed and 'process' in step.actions:
            fields.remove('shielded')
    if width is not None:
        fields.add('parallel')
    exact(set(a), fields, name + ': attempted work fields')
    exact([result['generation'], a['generation'], a['scope']['generation'], a['scope']['session'], result['announced']],
          [generation + 1, generation, generation, before['session'], None], name + ': retired/fresh owner')
    for key in ('height', 'profile', 'receivedAt', 'parent'):
        exact(a[key], original[key], name + ': original attempt ' + key)
    for key in ('block', 'fingerprint'):
        exact(a['scope'][key], original['scope'][key], name + ': original scoped ' + key)
    if status == 'ok':
        handles = before['issued'][len(request['detach']):]
        exact([result['session'], result['basis'], result['phase'], result['height'], result['issued'], result['progress'], result['observed']],
              [before['session'], raw_orig['basis'], raw_orig['phase'], raw_orig['height'], [generation, *handles], 1, raw_orig['observed']],
              name + ': healthy publication differed from independent serial state')
        exact(a['stages'], FINISHED, name + ': healthy stages')
    else:
        exact([result[k] for k in STATE] + [result['progress']], [before[k] for k in STATE] + [0], name + ': refusal changed published state')
        exact([a['sapling'], a['action']], [[], []], name + ': tree providers were reached')
    try:
        _inventory(step, a, original, source.plan, generation)
    except ValueError as exc:
        raise EvidenceError('inventory', f'{name}: {exc}') from exc
    if step.actions:
        validate_fault(step, a, ledger, width, generation, original['shielded'], reviewed=reviewed)
        return
    exact(ledger, [], name + ': native case used the fault provider')
    if width is None:
        require('parallel' not in a, name + ': serial route scheduled work')
    else:
        check_schedule(a, width)
        history._dispatch(source.plan, a, a['parallel'], width)
    if name == 'native-vm-negative':
        exact(a['stages'], PLANNED, 'native VM escaped transparent check')
        if width is not None:
            exact(a['parallel']['stages'], [], 'native VM crossed a collection barrier')
    elif name == 'native-binding-negative':
        exact(a['stages'], PLANNED + ['collected'], 'genuine native binding escaped authorization')
        exact([(r['request']['pool'], call['role'], call['index']) for r in a['shielded']
               for call in r['response']['calls'] if call['accepted'] is False],
              [('orchard', 'binding', None)], 'genuine Orchard binding negative site')


def _vm_wave(wave, session, generation, records):
    # A component has a separate pool session and no block barriers. Its
    # completed rows use exactly the collector's ordinary legacy accounting.
    scope = dict(session=session, generation=generation)
    check_schedule(dict(scope=scope, generation=generation, parallel=wave, transparent={'legacy': records}), 2)
    exact(wave['stages'], [], 'component barriers')


def check_vm(folder, vectors, generation):
    report = load(folder / 'vm.json')
    failed, healthy = map(v7_legacy_reference.expected, vectors)
    exact([report['serial'], report['parallel'], report['healthy']], [failed, failed, healthy],
          'real VM verdict, site, reached native events and healthy retry')
    failed_row, = failed['attempts']
    exact([failed_row['occurrence'], failed_row['index'], failed_row['outcome']], [1, 0, 'falseTop'], 'first negative site')
    exact([(r['occurrence'], r['index']) for r in healthy['coverage']], [(1, 0), (1, 1), (1, 2)], 'retry sites')

    # Only the first operand changed. Bind the pending native request to the
    # original negative input and signing rows, not a purported successful reply.
    negative = vectors[0]
    tx = negative['transactions'][1]
    row = coins.expected(negative)['rows'][1]
    inputs = coins._frame(negative, tx)[-1]['inputs']
    exact([row['spent'], row['signing']['signatures']], [healthy['proposal']['rows'][1]['spent'],
          healthy['proposal']['rows'][1]['signing']['signatures']], 'speculative coins and messages')
    exact([i['auth']['scriptSig'][2] for i in inputs[1:]], [r['unlock'] for r in healthy['coverage'][1:]],
          'speculative source operands')
    _, (request, _), _ = primitive_records([(negative['id'], 'prefix', negative)], [healthy])
    exact(load(folder / 'vm-provider.json'), dict(exit=7, request=request), 'interrupted second VM request')
    context = request[0]['context']
    marked, fresh = report['wave'], report['healthyWave']
    owner = marked['session']
    _vm_wave(marked, owner, generation, failed['attempts'])
    first, later = marked['tasks']
    # The provider exited before answering event N. Only the preceding N
    # events completed; there is no retained row or measured provider work.
    try:
        exact([later[k] for k in ('occurrence', 'input', 'status', 'operations', 'requestBytes',
                                  'responseBytes', 'retainedBytes', 'extra')],
              [context['occurrence'], context['index'], 'provider', context['event'], 0, 0, 0, None],
              'interrupted VM site, completed prefix or diagnostic')
    except ValueError as exc:
        raise EvidenceError('interruption', str(exc)) from exc
    require(max(first['startNs'], later['startNs']) < min(first['endNs'], later['endNs']),
            'speculative VM invocation did not overlap')
    _vm_wave(fresh, owner, generation, healthy['coverage'])
    require(later['joinNs'] <= fresh['startedNs'], 'retry before speculative retirement')


def check(prior_root, out, *, prior_manifest=None):
    """Detached readback over the original frames and the new raw lane records."""
    _, initial_ref, originals, vectors, release_pins = prior(prior_root, prior_manifest)
    identity = load(out / 'identity.json')
    exact(identity['prior'], PRIOR, 'issued original-review identity')
    pins = source_pins()
    issuer = 'tools/nu8_parallel_precedence.py'
    if identity['sources'][issuer] == ISSUED_PROBE:
        pins[issuer] = ISSUED_PROBE
    exact(identity['sources'], pins, 'issued source identity')
    exact(set(identity['realization']), {*NATIVE, 'worker', 'vm-worker'}, 'issued binary role inventory')
    exact({role: identity['realization'][role] for role in NATIVE}, release_pins, 'retained release identities')
    for role in ('worker', 'vm-worker'):
        pin = identity['realization'][role]
        require(set(pin) == {'sha256', 'bytes'} and len(bytes.fromhex(pin['sha256'])) == 32 and
                type(pin['bytes']) is int and pin['bytes'] > 0, 'issued binary identity')
    summary, sessions = {}, set()
    for lane, width in WIDTHS.items():
        folder = out / lane
        responses = (report.body for report in report_file(folder / 'stdout.jsonl'))
        initial = next(responses)
        exact([initial[k] for k in ('status', 'height', 'phase', 'basis', 'generation', 'issued', 'attempts', 'observed')],
              ['initialized', 599, 'historical', 'historical', 0, [], [], initial_ref['observed']], 'genuine replayed H599')
        require(type(initial['session']) is int and initial['session'] >= 0 and initial['session'] not in sessions,
                'invalid or reused controller session')
        sessions.add(initial['session'])
        before = initial
        failures = []
        for step, request, result in zip(steps(width), read_lines(folder / 'stdin.jsonl'), responses, strict=True):
            exact(request, command(before, step, originals), step.name + ': original frame/active handles')
            ledger = load(folder / (step.name + '.providers.json')) if step.actions else []
            validate_reply(step, before, request, result, originals[step.original], width, ledger)
            if step.verdict[0] != 'ok':
                failures.append(step.name)
            if width == 2 and step.name == 'native-vm-negative':
                check_vm(folder, vectors, before['generation'])
            before = result
        summary[lane] = failures
    return {'compiledCases': summary, 'vmComponent': 'native first rejection and later speculative process exit',
            'healthyContinuation': 'fresh generation from same parent; full published state equals original serial'}


def put(path, data):
    path.write_bytes(wire(data))


def wrapper(path, *args):
    argv = [sys.executable, '-I', '-S', '-B', str(PROVIDER), *map(str, args)]
    path.write_text(f'#!{sys.executable}\nimport os, sys\nos.execv({sys.executable!r}, {argv!r} + sys.argv[1:])\n')
    path.chmod(0o700)


def source_pins():
    paths = (Path(__file__).resolve(), PROVIDER, PROFILE, LOCK, ROOT / 'lean/Tests/NU8ParallelFaults.lean',
             ROOT / 'tools/nu8_transport_exchange.py', *(ROOT / f'lean/Zcash/Runtime/{name}.lean' for name in
             ('NU8Acceptance', 'NU8MixedShieldedWire', 'NU8ParallelWire', 'NU8ParallelPool', 'NU8ParallelVM')))
    return {str(p.relative_to(ROOT)): digest(p) for p in paths}


def issue(prior_root, identity_path, worker, vm_worker, out, *, prior_manifest=None):
    prefix, _, originals, vectors, release_pins = prior(prior_root, prior_manifest)
    prior_ids = load(identity_path)['realization']
    programs = {r: Path(prior_ids[r]['path']).resolve(strict=True) for r in NATIVE}
    def info(path):
        return dict(sha256=digest(path), bytes=path.stat().st_size)
    ids = {role: info(path) for role, path in {**programs, 'worker': worker, 'vm-worker': vm_worker}.items()}
    for role in NATIVE:
        exact(ids[role], release_pins[role], role + ': retained release provider')
    out.mkdir(parents=True, exist_ok=False)
    put(out / 'identity.json', dict(prior=PRIOR, realization=ids, sources=source_pins()))
    with TemporaryDirectory(prefix='nu8-precedence-') as tmp:
        tmp = Path(tmp)
        put(tmp / 'templates', templates(originals))
        put(tmp / 'vm-vectors', vectors)
        wrapper(tmp / 'provider', 'shielded', programs['shielded'], tmp / 'mode', tmp / 'templates')
        for lane, width in WIDTHS.items():
            print('executing', lane, flush=True)
            folder = out / lane
            folder.mkdir()
            put(tmp / 'mode', None)
            cmd = [worker]
            if width == 2:
                wrapper(tmp / 'legacy-fault', 'legacy-fault', folder / 'vm-provider.json')
                cmd = [vm_worker, '--precedence-vm', tmp / 'vm-vectors', tmp / 'legacy-fault', folder / 'vm.json']
            if width is not None:
                cmd += ['--parallel', str(width)]
            cmd += ['--legacy-h600', PROFILE, prefix['init'], prefix['advance'], programs['sha'], programs['blake'],
                    programs['native'], programs['pq'], ids['pq']['sha256'], digest(LOCK), tmp / 'provider']
            start = time.monotonic_ns()
            elapsed = {}
            with (folder / 'stdin.jsonl').open('xb') as sent, Session(cmd, cwd=ROOT, timeout=600, step_timeout=240,
                    stdout_path=folder / 'stdout.jsonl', stderr_path=folder / 'stderr') as child:
                before = child.receive()
                elapsed['boot'] = time.monotonic_ns() - start
                for step in steps(width):
                    ledger = tmp / f'{lane}-{step.name}'
                    mode = None
                    if step.actions:
                        ledger.mkdir()
                        mode = dict(actions=step.actions, first=step.first, generation=before['generation'], ledger=str(ledger))
                    put(tmp / 'mode', mode)
                    request = command(before, step, originals)
                    data = wire(request)
                    sent.write(data)
                    start = time.monotonic_ns()
                    result = child.exchange(data)
                    elapsed[step.name] = time.monotonic_ns() - start
                    records = [load(p) for p in sorted(ledger.glob('*.json'))]
                    if step.actions:
                        put(folder / (step.name + '.providers.json'), records)
                    validate_reply(step, before, request, result, originals[step.original], width, records)
                    if width == 2 and step.name == 'native-vm-negative':
                        check_vm(folder, vectors, before['generation'])
                    before = result
                child.finish()
            put(folder / 'timing.json', elapsed)
    result = check(prior_root, out, prior_manifest=prior_manifest)
    put(out / 'comparison.json', result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('run', 'check'))
    for role in ('prior', 'out', 'prior-manifest', 'identity', 'worker', 'vm-worker'):
        parser.add_argument('--' + role, type=lambda s: Path(s).resolve(), required=role in ('prior', 'out'))
    a = parser.parse_args()
    if a.mode == 'run':
        if not (a.identity and a.worker and a.vm_worker):
            parser.error('run needs --identity, --worker and --vm-worker')
        result = issue(a.prior, a.identity, a.worker, a.vm_worker, a.out, prior_manifest=a.prior_manifest)
    else:
        result = check(a.prior, a.out, prior_manifest=a.prior_manifest)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
