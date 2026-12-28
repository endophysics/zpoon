#!/usr/bin/env python3
"""Capture scoped current NU8 production actors and independent recovery inputs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import islice
import os
from pathlib import Path
import shutil
import signal
import subprocess as sp
import sys
import threading
import time

from nu8_local_recovery_cases import (
    BASE, COMPARISON_FAULTS, HELPERS, OLD_SEALS, OVERLAY_NOTICES, PROTOCOL, RETAINED,
    decode, distort, emit, frame, identity, launch_options, load, need, rows, same, source,
    tip, vectors, wire,
)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LAKE_TARGETS = ('nu8_acceptance', 'nu8_selection')
WORKERS = {'sha': (1, 'sha256-batch'), 'blake': (1, 'blake2b256-batch'),
           'native': (2, 'historical-canopy-reference'), 'pq': (3, 'bonsai-native'),
           'shielded': (4, 'shielded-native')}
TOOLS = ('nu8_transport_exchange.py', 'nu8_recovery_exchange.py', 'nu8_redjubjub_run.py')
LANES = {
    'serial': ('funded', 'local', False, False),
    'parallel': ('funded', 'local', True, False),
    'native': ('funded', 'native', False, False),
    'comparison': ('funded', 'comparison', True, False),
    'selection': ('overlay', 'local', True, True),
    'funded-selection': ('funded', 'local', True, True),
}
PROBE = 'examples/downstream/NU8RecoveryAction.lean'
LOCK = 'crates/bonsai-native/Cargo.lock'
MAX_FRAME = 64 * 1024 * 1024
TIMEOUT = 1200


def copy(src, dest, pin=None):
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dest)
    if pin:
        got = identity(dest)
        same(got if isinstance(pin, dict) else got['sha256'], pin, 'pinned source: ' + dest.name)


def binary(path):
    need(path.is_file() and os.access(path, os.X_OK), 'unavailable executable ' + str(path))
    return identity(path) | {'name': path.name, 'architecture': sp.check_output(['file', '-b', path], text=True).strip()}


def prepare(out, prior, originals):
    out.mkdir()
    fs = out / 'fixtures'
    old = prior / 'evidence/04/live'
    for key in ('producer.json', 'serial/stdout.jsonl', 'selection/stdout.jsonl', 'source/profiles/configured-regtest-nu7.json'):
        name = {'serial/stdout.jsonl': 'prior-serial.jsonl', 'selection/stdout.jsonl': 'prior-selection.jsonl',
                'source/profiles/configured-regtest-nu7.json': 'profile.json'}.get(key, key)
        dest = 'overlay/' + name
        copy(old/key, fs/dest, OLD_SEALS[dest])
    predecessor = load(fs/'overlay/producer.json')
    for name, pin in predecessor['inputs'].items():
        copy(old/'inputs'/name, fs/'overlay'/name, pin)
    for name in ('initialize.jsonl', 'advance.jsonl', 'h599.json', 'report.json'):
        target = 'funded/' + {'h599.json': 'h599-state.json', 'report.json': 'prefix-report.json'}.get(name, name)
        copy(originals/'LivePrefix'/name, fs/target, OLD_SEALS[target])
    with (fs/'funded/advance.jsonl').open('rb') as adv, (fs/'funded/through598.jsonl').open('xb') as prefix:
        prefix.writelines(islice(adv, 598))
        line = decode(next(adv))
        same(adv.read().hex(), '', 'funded historical input cut')
    h599, = line['blocks']
    emit(fs/'funded/h599.json', h599)
    copy(ROOT/'fixtures/nu8-acceptance/configured-regtest-nu8-history.json', fs/'funded/profile.json', OLD_SEALS['funded/profile.json'])
    for key, pin in OLD_SEALS.items():
        if key.startswith('funded/live-') or key == 'funded/suffix.json':
            copy(originals/'LiveFixtures/suffix'/Path(key).name, fs/key, pin)
        elif key.startswith('funded/v6-'):
            copy(originals/'LiveFixtures/v6'/Path(key).name.removeprefix('v6-'), fs/key, pin)
        elif key.startswith('authorities/'):
            name = Path(key).name
            old_path = {'nu8-selection.json': prior/'final/delivery/nu8/selection.json',
                        'prior-semantic-readback.json': prior/'revision/semantics/readback.json'}
            copy(old_path.get(name, ROOT/'decisions'/name), fs/key, pin)
    deploy = out / 'deployment'
    for rel in (*('tools/'+n for n in TOOLS), LOCK):
        copy(ROOT/rel, deploy/rel, predecessor['source'].get(rel))
    for n in ('nu8_local_recovery_run.py', 'nu8_local_recovery_cases.py', *HELPERS):
        copy(HERE/n, deploy/'tools'/n, HELPERS.get(n))
    # The helper is an intentional test interposer. All actual SDK bytes are recorded before any change.
    shim = deploy/'recovery-worker'
    shim.write_text('#!/bin/sh\nexec "$NU8_ROUTE_PYTHON" -B "$NU8_ROUTE_DEPLOY/tools/nu8_local_recovery_run.py" proxy\n')
    shim.chmod(0o755)
    (deploy/'tools/nu8_redjubjub_run.py').chmod(0o755)


def proxy():
    """One actual SDK process; record framing before transmitting a control."""
    out = Path(os.environ['NU8_ROUTE_CAPTURE'])
    program = os.environ['NU8_RED_JUBJUB_NATIVE']
    fault = load(out/'fault.json')
    raw = sys.stdin.buffer.read(MAX_FRAME + 1)
    need(raw.endswith(b'\n') and len(raw) <= MAX_FRAME, 'recovery test request framing')
    q = decode(raw)
    mode = fault['mode'] if fault['digest'] == q['rawSha256'] else None
    capture = out/'recovery-native'/f'{time.monotonic_ns()}-{os.getpid()}'
    capture.mkdir()
    (capture/'stdin').write_bytes(raw)
    if mode == 'unavailable':
        # A non-native failed handoff is an operational/provider observation, not SDK invalidity.
        emit(capture/'exit.json', dict(nativeExit=None, shimExit=65, mode=mode, label=fault['label']))
        return 65
    run = sp.run([program], input=raw, capture_output=True, timeout=50)
    (capture/'stdout').write_bytes(run.stdout)
    (capture/'stderr').write_bytes(run.stderr)
    passed = run.stdout
    if run.returncode == 0 and not run.stderr and mode:
        passed = wire(distort(mode, q, decode(run.stdout), load(Path(os.environ['NU8_ROUTE_DONOR']))))
    (capture/'transmitted').write_bytes(passed)
    emit(capture/'exit.json', dict(nativeExit=run.returncode, shimExit=run.returncode, mode=mode, label=fault['label']))
    sys.stdout.buffer.write(passed)
    sys.stderr.buffer.write(run.stderr)
    return run.returncode


def capture_actors(out, prior, built):
    """Reuse the existing source-cone and Lake link receipt owners without rebuilding."""
    helpers = prior / 'final/qualification'
    sys.path[:0] = [str(helpers), str(HERE)]
    import actors
    actors.setup(ROOT)
    a = out/'actors'
    a.mkdir()
    graph, paths = actors.cone(ROOT, 'nu8')
    for key in paths | {PROBE}:
        copy(ROOT/key, a/'source'/key)
    # Capture the compiler/link origin separately from portable source and linked identity.
    for name in ('build.stdout', 'build.stderr', 'build.exit', 'initial-runtime.patch', 'initial-status', 'base'):
        copy(built/name, a/name)
    same((a/'build.exit').read_text().strip(), '0', 'current scoped actor build')
    same((a/'base').read_text().strip(), BASE, 'source branch at build cut')
    version = sp.check_output(['lake', 'env', 'lean', '--version'], cwd=ROOT/'lean', text=True).strip()
    compiler = Path(sp.check_output(['lake', 'env', 'lean', '--print-prefix'], cwd=ROOT/'lean', text=True).strip())/'bin/lean'
    groups = {}
    result = {}
    for target in LAKE_TARGETS:
        result[target], inputs = actors.link(ROOT, a, target)
        for path, stamp in inputs:
            name = str(Path(path).relative_to(ROOT/'lean/.lake/build/ir')).removesuffix('.c.o.export').replace('/', '.') if not Path(path).is_relative_to(ROOT/'lean/.lake/packages') else None
            if name is None or name in groups:
                continue
            member = ROOT/'lean/.lake/build/lib/lean'/Path(*name.split('.')).with_suffix('.olean')
            trace = load(member.with_suffix('.trace'))
            src = graph['modules'][name]
            source_hash, = (value for path, value in trace['inputs'] if path.endswith('/' + src['source']))
            obj = Path(path)
            group = actors.group(member, src['modular'])
            groups[name] = dict(sourceHash=source_hash, linkedHash=stamp, objectIdentity=identity(obj),
                                objectTrace=identity(Path(str(obj)+'.trace')), compilerTrace=identity(member.with_suffix('.trace')),
                                parts={k: identity(p) for k, p in group.items()})
    emit(a/'measured.json', dict(sourceBase=BASE, protocol=PROTOCOL, graph=graph,
        workers=result, groups=groups, compiler=binary(compiler) | {'version': version},
        command=['lake', 'build', '-v', *LAKE_TARGETS], leanThreads=2,
        claimedScope='runtime only; linked objects and Lean group identities recorded, proof custody separate',
        sourceIdentity=identity(a/'initial-runtime.patch'), path=str(ROOT)))


def plan_retained(name, send, raw, first):
    last = first
    def step(label, blocks, detach, status, reason, fault=None, owner=None):
        nonlocal last
        cmd = dict(op='switch', session=last['session'], generation=last['generation'] if owner is None else owner,
                   detach=last['issued'][:detach], blocks=[frame(raw[b]) for b in blocks])
        last = send(label, cmd, status, reason, fault, blocks)
    for label, blocks, detach, status, reason in RETAINED:
        if name == 'comparison' and label == 'healthy-v6':
            for ctrl in COMPARISON_FAULTS:
                expected = 'malformed recovery' if ctrl == 'wrong-generation' else 'recovery process' if ctrl == 'unavailable' else 'recovery comparison'
                step(ctrl, blocks, 0, 'provider', expected, ctrl)
            step('lie-positive', ('live-h602-invalid-note',), 0, 'provider', 'recovery comparison', 'lie-positive')
            step('stale-attempt', blocks, 0, 'stale', 'session/generation', owner=last['generation']-1)
        step(label, blocks, detach, status, reason)
        if name == 'native' and label == 'healthy-v6':
            # Negative control for the composition: accepting native-only would accept memo-only disagreement.
            step('native-memo-counterexample', blocks, 1, 'ok', '', 'changed-memo')


def plan_selection(kind, send, raw, first, historical):
    last = first
    rank = {None: 0}
    def call(label, op, status, blocks=(), **kw):
        nonlocal last
        last = send(label, dict(op=op, owner=last['owner'], observe=True, **kw), status, None, None, blocks)
        return last
    def admit(name, parent, status):
        block = historical if name == 'h599' else frame(raw[name])
        notice = dict(sourceHex=block['request']['sourceHex'], receivedAt=block['receivedAt']) if name == 'h599' else block
        rank[name] = call('receive-'+name, 'receive', 'pending', parent=rank[parent], notice=notice)['rank']
        call('check-'+name, 'check', status, (name,), rank=rank[name], block=block, budget=1)
    def publish(name, count, blocks):
        plan = call('plan-'+name, 'plan', 'checked')
        installed = call('publish-'+name, 'publish', 'published', blocks, ticket=plan['ticket']['owner'], budget=1024)
        same([installed['rank'], installed['progress']], [rank[name], count], 'greatest work publication')
    call('settle', 'policy', 'checked', limits=dict(anchor=dict(height=598, block=first['tip']), retainedFrom=598, maxUndo=None))
    if kind == 'overlay':
        for name, parent, status in OVERLAY_NOTICES:
            admit(name, parent, status)
            if name == 'h603-v7':
                publish(name, 5, ('h599','h600','h601','h602','h603-v7'))
        publish('h604-zero', 2, ('h603-v6','h604-zero'))
    else:
        admit('h599', None, 'checked')
        admit('live-h600', 'h599', 'checked')
        admit('live-h601', 'live-h600', 'checked')
        publish('live-h601', 3, ('h599','live-h600','live-h601'))
        admit('live-h602-invalid-note', 'live-h601', 'rejected')
        admit('live-h602', 'live-h601', 'checked')
        admit('live-h603', 'live-h602', 'checked')
        publish('live-h603', 2, ('live-h602','live-h603'))


def capture_lane(out, backend, name):
    deployment, mode, parallel, selector = LANES[name]
    fs = out/'fixtures'/deployment
    folder = out/'lanes'/name
    folder.mkdir(parents=True)
    (folder/'native').mkdir()
    (folder/'recovery-native').mkdir()
    shadow = out/'deployment'
    native = {n: backend/f'target-{i}/release'/program for n, (i, program) in WORKERS.items()}
    prior = load(out/'fixtures/overlay/producer.json')
    for key, path in native.items():
        same(binary(path), prior['programs'][key], 'selected retained native actor ' + key)
    actor = LAKE_TARGETS[selector]
    exe = ROOT/'lean/.lake/build/bin'/actor
    actor_id = load(out/'actors/measured.json')['workers'][actor]
    same(identity(exe), actor_id['binary'], 'actual current actor')
    raw = {p.stem: p.read_bytes() for p in fs.glob('*.raw')}
    historical = load(fs/'h599.json')
    paths = native | dict(actor=exe, initialize=fs/'initialize.jsonl', profile=fs/'profile.json',
        advance=fs/('through598.jsonl' if selector else 'advance.jsonl'), recovery=shadow/'recovery-worker',
        missing=shadow/'absent-recovery-worker', shielded=shadow/'tools/nu8_redjubjub_run.py')
    need(not paths['missing'].exists() and not (shadow/'tools/nu8_header_provider.py').exists(), 'local-only capability check')
    # This foreign reply is a genuine SDK observation from a different V6/V7 Action inventory.
    funded = load(out/'fixtures/funded/v6-receipts.json')['cases']['valid']['calls'][-1]['response']
    overlay, = (r['response'] for item in rows(out/'fixtures/overlay/prior-serial.jsonl')
                for a in item['attempts'] for r in a.get('recovery', []))
    emit(folder/'donors.json', {'positive': funded, 'foreign': overlay})
    argv = ['@actor', *launch_options(mode, parallel, deployment == 'overlay'), '@profile', '@initialize', '@advance',
            '@sha', '@blake', '@native', '@pq', prior['programs']['pq']['sha256'], identity(shadow/LOCK)['sha256'],
            '@shielded', *(['598'] if selector else [])]
    cmd = [str(paths[x[1:]]) if x.startswith('@') else x for x in argv]
    env = {k: os.environ[k] for k in ('PATH','HOME','TMPDIR') if k in os.environ}
    env |= dict(LEAN_NUM_THREADS='2', PYTHONDONTWRITEBYTECODE='1', NU8_RED_JUBJUB_CAPTURE=str(folder),
        NU8_RED_JUBJUB_NATIVE=str(native['shielded']), NU8_ROUTE_CAPTURE=str(folder),
        NU8_ROUTE_DEPLOY=str(shadow), NU8_ROUTE_PYTHON=sys.executable, NU8_ROUTE_DONOR=str(folder/'donor.json'))
    emit(folder/'command.json', dict(actor=actor, argv=argv, realArgv=cmd, cwd=str(shadow), environment=env,
        mode=mode, deployment=deployment, parent='replayed-original-prefix', workerMissing=not paths['missing'].exists(),
        actorIdentity=actor_id['binary'], providerIdentities={k: prior['programs'][k] for k in native},
        inputs={k: identity(paths[k]) for k in ('initialize','advance','profile')}, timeout=TIMEOUT))
    emit(folder/'fault.json', dict(mode=None, digest=None, label='initialize'))
    started = time.monotonic_ns()
    fd = lambda n: (folder/n).open('xb')
    with fd('requests.jsonl') as stdin, fd('stdout.jsonl') as stdout, fd('stderr') as stderr, fd('steps.jsonl') as steps, \
         sp.Popen(cmd, stdin=sp.PIPE, stdout=sp.PIPE, stderr=stderr, cwd=shadow, env=env, start_new_session=True) as child:
        def stop():
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        timeout = threading.Timer(TIMEOUT, stop)
        timeout.start()
        def receive():
            line = child.stdout.readline(MAX_FRAME + 1)
            stdout.write(line)
            stdout.flush()
            need(line.endswith(b'\n') and len(line) <= MAX_FRAME, name + ': missing/bad actor result; see stderr')
            return decode(line)
        def send(label, command, status, reason, fault, blocks):
            tested = raw[blocks[-1]] if fault else None
            emit(folder/'fault.json', dict(mode=fault, digest=identity(fs/(blocks[-1]+'.raw'))['sha256'] if tested is not None else None, label=label))
            if fault:
                emit(folder/'donor.json', overlay if fault == 'foreign' else funded)
            row = wire(command)
            stdin.write(row); stdin.flush()
            steps.write(wire(dict(label=label, blocks=list(blocks), status=status, reason=reason, fault=fault))); steps.flush()
            child.stdin.write(row); child.stdin.flush()
            reply = receive()
            print(name, label, reply['height'], reply['status'], reply.get('reason'), flush=True)
            same(reply['status'], status, name + ':' + label + ' status')
            if reason is not None:
                same(reply['reason'], reason, name + ':' + label + ' first failure')
            return reply
        try:
            init = receive()
            same([init['height'], init['status']], [598, 'checked'] if selector else [599, 'initialized'], name + ': replay anchor')
            if selector:
                plan_selection(deployment, send, raw, init, historical)
            else:
                plan_retained(name, send, raw, init)
            child.stdin.close()
            same(child.stdout.read(1).hex(), '', name + ': extra actor result')
            same(child.wait(), 0, name + ': actor exit')
        finally:
            timeout.cancel()
            if child.poll() is None:
                stop()
            emit(folder/'exit.json', dict(exit=child.wait(), elapsedNs=time.monotonic_ns()-started,
                workerMissing=not paths['missing'].exists(), nativeHeaderMissing=not (shadow/'tools/nu8_header_provider.py').exists()))
    same(identity(exe), actor_id['binary'], 'actor changed during execution')
    for key, path in native.items():
        same(identity(path), {k: prior['programs'][key][k] for k in ('sha256','bytes')}, 'provider changed during execution ' + key)


def capture_probe(out):
    folder = out/'probe'
    folder.mkdir()
    inputs = vectors(out/'fixtures')
    emit(folder/'plan.json', [dict(label=n, stage=s, operation=op, completed=count) for n, _, s, op, count in inputs])
    argv = ['lake','env','lean','--run','../'+PROBE]
    emit(folder/'command.json', dict(argv=argv, runtime='interpreted raw-action only', source=identity(ROOT/PROBE),
         leanThreads=2, cwd='lean', compiler=load(out/'actors/measured.json')['compiler']))
    with (folder/'stdin').open('xb') as sent:
        sent.writelines(wire(a.hex()) for _, a, _, _, _ in inputs)
    start = time.monotonic_ns()
    with (folder/'stdin').open('rb') as sent, (folder/'stdout').open('xb') as recv, (folder/'stderr').open('xb') as err:
        ran = sp.run(argv, cwd=ROOT/'lean', env=os.environ | {'LEAN_NUM_THREADS':'2'}, stdin=sent, stdout=recv,
                     stderr=err, timeout=120)
    emit(folder/'exit.json', dict(exit=ran.returncode, elapsedNs=time.monotonic_ns()-start))
    same(ran.returncode, 0, 'scoped Action probe execution')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest='op', required=True)
    sub.add_parser('proxy')
    init = sub.add_parser('prepare')
    run = sub.add_parser('run')
    probe = sub.add_parser('probe')
    for analyzer in (init, run, probe):
        analyzer.add_argument('out', type=lambda x: Path(x).resolve())
    for key in ('prior', 'originals', 'built'):
        init.add_argument(key, type=lambda x: Path(x).resolve())
    run.add_argument('backend', type=lambda x: Path(x).resolve())
    run.add_argument('lanes', choices=tuple(LANES), nargs='+')
    a = p.parse_args()
    if a.op == 'proxy':
        sys.exit(proxy())
    if a.op == 'prepare':
        prepare(a.out, a.prior, a.originals)
        capture_actors(a.out, a.prior, a.built)
    elif a.op == 'probe':
        capture_probe(a.out)
    else:
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(lambda n: capture_lane(a.out, a.backend, n), a.lanes))


if __name__ == '__main__':
    main()
