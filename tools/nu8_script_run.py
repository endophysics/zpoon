#!/usr/bin/env python3
"""Capture the deployed NU8 actors; there is deliberately no build or signer step."""
import argparse
from pathlib import Path
import os
import subprocess as sp
import sys
import time

from bonsai_session import Session
from nu8_local_recovery_cases import (OLD_SEALS, emit, frame, identity, launch_options,
                                     load, need, same, wire)
from nu8_local_recovery_run import LOCK, MAX_FRAME, WORKERS, binary, copy
from nu8_reports import report_file
from nu8_script_mixed import GOOD, BAD
from nu8_script_vectors import FLAGS, vectors

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
VECTOR_ACTOR = 'v7_legacy_probe'
BOUND = 720
AUTHORITY = 'retained-producer.json'
ORIGINALS = ('initialize.jsonl', 'advance.jsonl', 'through598.jsonl', 'h599.json',
             'h600.raw', 'h601.raw', 'h602.raw', 'h603-v7.raw')
HISTORY_LANES = {'retained-serial': (False, False), 'retained-parallel': (True, False),
                 'selection': (True, True)}
MIXED_PINS = {GOOD: 'ec85f6313edb3890c7c69ca74a228a66dff84392630540799de04f2c3b6c231e',
              BAD: '4acd2d02da54de1eccd4a5ec539cfe247e58b9bb5c14e087f3ef30c5270b0f37'}
REFUSAL = 'legacyScript'
REUSED_STATES = {
    'h598': ('prior-selection.jsonl', 0, 'e104d6ef8d82cd98aaa3dbce00e705c29a3e572bbeb89277caa59a82a9d33830'),
    'h599': ('prior-serial.jsonl', 0, '4b30d81d699d6f8a165a82ebfaf03497100946f5c3f8fae72ff87474feb5632b'),
    'h600': ('prior-serial.jsonl', 1, 'a1c2883435fc2f7a0655a640ae1ca067006a947046658596a6bb3cd0fda62b15'),
    'h601': ('prior-serial.jsonl', 2, '107068a09039c0fd0a042bd4b9b1b6035dfbc023b1c97e5f3bab4bd0ffba8d8c'),
    'h602': ('prior-serial.jsonl', 3, 'b7c457204fe87840d64c4ae726db29490f46363a510e180e586de446a50c7d51'),
    'h603-v7': ('prior-selection.jsonl', 15, 'dc0fc5d3587a912f33d2de6ddb4d2bc86174102274f0ac4922d9c0954750c27f'),
}
PROXY = '''#!/bin/sh
exec "$NU8_SCRIPT_PYTHON" -B "$NU8_SCRIPT_SOURCE" proxy "$@"
'''
SHIELDED_PROXY = '''#!/bin/sh
exec "$NU8_SCRIPT_PYTHON" -B "$NU8_SCRIPT_SOURCE" shielded-proxy "$@"
'''
TRANSPORT = 'tools/nu8_transport_exchange.py'


def prepare(out, prior, mixed):
    overlay = prior / 'evidence/01/ordered/fixtures/overlay'
    fs = out / 'inputs'
    copy(overlay / 'producer.json', fs / AUTHORITY, OLD_SEALS['overlay/producer.json'])
    retained = load(fs / AUTHORITY)
    for key in ORIGINALS:
        copy(overlay / key, fs / key, retained['inputs'][key])
    copy(overlay / 'profile.json', fs / 'profile.json', OLD_SEALS['overlay/profile.json'])
    copy(ROOT / 'fixtures/v7-legacy/controls.json', fs / 'v7-original-controls.json')
    (fs / 'reconsumed').mkdir()
    for source in {name for name, _, _ in REUSED_STATES.values()}:
        path = overlay / source
        same(identity(path)['sha256'], OLD_SEALS['overlay/' + source], 'full retained state authority')
        wanted = {i: (name, pin) for name, (entry, i, pin) in REUSED_STATES.items() if entry == source}
        # This source is a pinned legacy packet; report_file enforces its
        # per-frame and total legacy bounds and preserves the exact bytes.
        for i, report in enumerate(report_file(path)):
            need(report.outcome is None, 'unexpected streamed retained authority')
            if i in wanted:
                name, pin = wanted[i]
                with (fs / 'reconsumed' / (name + '.json')).open('xb') as retained_state:
                    same(report.copy_logical(retained_state), pin, 'prior original record')
    for name, pin in MIXED_PINS.items():
        path = mixed / (name + '.raw')
        same(identity(path)['sha256'], pin, 'selected mined candidate')
    for relative in ('construction.json', *(f'{name}.{suffix}' for name in MIXED_PINS
                       for suffix in ('candidate', 'raw', 'mining.json', 'stdout', 'stderr'))):
        copy(mixed / relative, fs / 'mixed' / relative)
    for path in (mixed / 'miner-source').rglob('*'):
        if path.is_file():
            copy(path, fs / 'mixed' / path.relative_to(mixed))
    prepare_deployment(out, retained)


def reuse_inputs(out, packet, pin):
    """Reuse only authenticated fixture material, never old actor observations or metadata."""
    from nu8_script_read import check_seal, inputs, mining
    check_seal(packet, pin)
    retained, _ = inputs(packet)
    mining(packet)
    out.mkdir()
    for path in (packet / 'inputs').rglob('*'):
        if path.is_file():
            copy(path, out / path.relative_to(packet))
    same(identity(out / 'inputs/v7-original-controls.json'), identity(ROOT / 'fixtures/v7-legacy/controls.json'),
         'reused V7 fixture is the current actor input')
    prepare_deployment(out, retained)


def prepare_deployment(out, retained):
    copy(out / 'inputs/profile.json', out / 'deployment/profiles/configured-regtest-nu7.json',
         OLD_SEALS['overlay/profile.json'])
    copy(ROOT / LOCK, out / 'deployment' / LOCK, retained['source'][LOCK])
    copy(ROOT / TRANSPORT, out / 'deployment' / TRANSPORT, retained['source'][TRANSPORT])
    for name, body in [('native-spy', PROXY), ('shielded-spy', SHIELDED_PROXY)]:
        wrapper = out / 'deployment' / name
        wrapper.write_text(body)
        wrapper.chmod(0o700)
    (out / 'deployment/lean').mkdir()


def raw_inputs(root):
    fs = root / 'inputs'
    static = {Path(n).stem: (fs / n).read_bytes() for n in ORIGINALS if n.endswith('.raw')}
    return static | {n: (fs / 'mixed' / (n + '.raw')).read_bytes() for n in MIXED_PINS}


def schedule(selector, initial, send, raw, historical):
    """The reader replays this exact request grammar against captured replies."""
    last = initial
    if not selector:
        for name, blocks, detach, status in (
                ('activation', ('h600',), 0, 'ok'),
                ('signed-parent', ('h601',), 0, 'ok'),
                ('mixed', (GOOD,), 0, 'ok'),
                ('late-refusal', (BAD,), 1, 'rejected'),
                ('healthy-replacement', ('h602', 'h603-v7'), 1, 'ok')):
            request = dict(op='switch', session=last['session'], generation=last['generation'],
                           detach=last['issued'][:detach], blocks=[frame(raw[b]) for b in blocks])
            last = send(name, request, status, blocks)
        return
    rank = {None: 0}

    def call(label, op, status, blocks=(), **kw):
        nonlocal last
        last = send(label, dict(op=op, owner=last['owner'], observe=True, **kw), status, blocks)
        return last

    def admit(name, parent, status='checked'):
        block = historical if name == 'h599' else frame(raw[name])
        notice = (dict(sourceHex=block['request']['sourceHex'], receivedAt=block['receivedAt'])
                  if name == 'h599' else block)
        result = call('receive-' + name, 'receive', 'pending', parent=rank[parent], notice=notice)
        rank[name] = len(rank)
        same(result['rank'], rank[name], 'received source occurrence rank')
        result = call('check-' + name, 'check', status, (name,), rank=rank[name], block=block, budget=1)
        same(result['rank'], rank[name], 'checked source occurrence rank')

    def publish(name, blocks, challenge=False):
        plan = call('plan-' + name, 'plan', 'checked')
        ticket = plan['ticket']
        same(ticket['rank'], rank[name], 'greatest work plan target')
        if challenge:
            stale = [*ticket['owner'][:2], ticket['owner'][2] + 1]
            call('foreign-publication-ticket', 'publish', 'stale', ticket=stale, budget=1024)
        result = call('publish-' + name, 'publish', 'published', blocks, ticket=ticket['owner'], budget=1024)
        same([result['rank'], result['progress']], [rank[name], len(blocks)], 'greatest work replacement')

    call('settle', 'policy', 'checked', limits=dict(anchor=dict(height=598, block=initial['tip']),
                                                    retainedFrom=598, maxUndo=None))
    admit('h599', None)
    admit('h600', 'h599')
    admit('h601', 'h600')
    admit(GOOD, 'h601')
    publish(GOOD, ('h599', 'h600', 'h601', GOOD), challenge=True)
    admit(BAD, 'h601', 'rejected')
    admit('h602', 'h601')
    admit('h603-v7', 'h602')
    publish('h603-v7', ('h602', 'h603-v7'))


def proxy(args):
    """Pass all unrelated native invocations unchanged; capture actual primitive pipes."""
    p = Path(os.environ['NU8_SCRIPT_LOG']) / f'{time.monotonic_ns()}-{os.getpid()}'
    p.mkdir()
    native = os.environ['NU8_SCRIPT_NATIVE']
    capture = args == ['--script-primitive-lines']
    deny = capture and os.environ['NU8_SCRIPT_DENY'] == '1'
    emit(p / 'launch.json', {'argv': [native, *args], 'script': capture, 'denied': deny})
    if deny:
        return 2
    if not capture:
        os.execv(native, [native, *args])
    with (p / 'stdin').open('wb', buffering=0) as sent, (p / 'stdout').open('wb', buffering=0) as received:
        child = sp.Popen([native, *args], stdin=sp.PIPE, stdout=sp.PIPE)
        try:
            for line in sys.stdin.buffer:
                sent.write(line)
                child.stdin.write(line)
                child.stdin.flush()
                reply = child.stdout.readline(MAX_FRAME + 1)
                received.write(reply)
                if not reply:
                    return child.wait() or 2
                sys.stdout.buffer.write(reply)
                sys.stdout.buffer.flush()
            child.stdin.close()
            return child.wait()
        finally:
            if child.poll() is None:
                child.terminate()
                child.wait()


def shielded_proxy(args):
    p = Path(os.environ['NU8_SCRIPT_SHIELDED_LOG']) / f'{time.monotonic_ns()}-{os.getpid()}'
    p.mkdir()
    command = [os.environ['NU8_SCRIPT_SHIELDED'], *args]
    raw = sys.stdin.buffer.read(MAX_FRAME + 1)
    need(raw.endswith(b'\n') and len(raw) <= MAX_FRAME, 'actual shielded request framing')
    (p / 'stdin').write_bytes(raw)
    result = sp.run(command, input=raw, capture_output=True, timeout=60)
    (p / 'stdout').write_bytes(result.stdout)
    (p / 'stderr').write_bytes(result.stderr)
    emit(p / 'launch.json', {'argv': command, 'exit': result.returncode})
    sys.stdout.buffer.write(result.stdout)
    sys.stderr.buffer.write(result.stderr)
    return result.returncode


def history_anchor(row, selector, name):
    same([row['height'], row['status']], [598, 'checked'] if selector else [599, 'initialized'],
         name + ': replay anchor')


def capture(root, name, actor, paths, flags, selector=False):
    d = root / 'lanes' / name
    d.mkdir(parents=True)
    (d / 'native').mkdir()
    (d / 'shielded').mkdir()
    deploy, fs = root / 'deployment', root / 'inputs'
    vector = actor.name == VECTOR_ACTOR
    role = VECTOR_ACTOR if vector else ('nu8_selection' if selector else 'nu8_acceptance')
    same(actor.name, role, 'executable role')
    expected_providers = load(fs / AUTHORITY)['programs']
    used = ('native',) if vector else tuple(WORKERS)
    ids = {k: binary(paths[k]) for k in used}
    same(ids, {k: expected_providers[k] for k in used}, 'unchanged pinned providers')
    actor_id = binary(actor)
    absent = deploy / 'absent-worker'
    need(not absent.exists(), 'alternate absent worker must not exist')
    command_inputs = {k: fs / n for k, n in [('profile', 'profile.json'), ('initialize', 'initialize.jsonl'),
                      ('advance', 'through598.jsonl' if selector else 'advance.jsonl')]}
    labels = {'@actor': actor, '@spy': deploy / 'native-spy', '@missing': absent, '@shielded-spy': deploy / 'shielded-spy',
              **{'@'+k: v for k, v in paths.items()}, **{'@'+k: v for k, v in command_inputs.items()}}
    deny = not vector or name in ('combined', 'hashes-ecdsa', 'ecdsa-hashes')
    if vector:
        abstract = ['@actor', *flags, '@missing' if deny else '@spy']
        cwd = deploy / 'lean'
        dataset = vectors(load(fs / 'v7-original-controls.json'))
    else:
        abstract = ['@actor', *flags, '@profile', '@initialize', '@advance', '@sha', '@blake', '@spy', '@pq',
                    ids['pq']['sha256'], identity(deploy / LOCK)['sha256'], '@shielded-spy', *(['598'] if selector else [])]
        cwd = deploy
    argv = [str(labels.get(arg, arg)) for arg in abstract]
    env = {k: os.environ[k] for k in ('PATH', 'HOME', 'TMPDIR') if k in os.environ}
    env |= dict(LEAN_NUM_THREADS='2', PYTHONDONTWRITEBYTECODE='1', NU8_SCRIPT_PYTHON=sys.executable,
                NU8_SCRIPT_SOURCE=str(Path(__file__)), NU8_SCRIPT_LOG=str(d / 'native'),
                NU8_SCRIPT_DENY=str(int(deny)), NU8_SCRIPT_NATIVE=str(paths['native']),
                NU8_SCRIPT_SHIELDED=str(paths['shielded']), NU8_SCRIPT_SHIELDED_LOG=str(d / 'shielded'))
    emit(d / 'command.json', {'actor': actor_id, 'providers': ids, 'argv': argv, 'roles': abstract, 'cwd': str(cwd),
         'environment': env, 'stdinRoles': {} if vector else {k: identity(v) for k,v in command_inputs.items()},
         'timeout': BOUND, 'python': binary(Path(sys.executable)), 'paths': {k: str(v) for k,v in labels.items()}})
    reports = []
    worker = Session(argv, cwd=cwd, env=env, timeout=BOUND, step_timeout=BOUND, streaming_start=not vector,
                     stdout_path=d / 'stdout.jsonl', stderr_path=d / 'stderr')
    try:
        with (d / 'requests.jsonl').open('xb') as sent, (d / 'steps.jsonl').open('xb') as steps, worker:
            def send(label, request, status, blocks):
                steps.write(wire(dict(label=label, status=status, sources=list(blocks))))
                steps.flush()
                if vector:
                    # The standalone vector probe has only bounded legacy replies.
                    command = wire(request)
                    sent.write(command)
                    sent.flush()
                    reply = worker.exchange(command)
                    need(worker.last_report.outcome is None, name + ': unexpected streamed vector reply')
                else:
                    reply = worker.exchange_json(request, capture=sent)
                    reports.append(worker.copy_logical())
                    print(name, label, reply['height'], reply['status'], reply.get('reason'), flush=True)
                    same(reply['status'], status, name + ': ' + label + ' status')
                return reply

            if vector:
                for label, _, request in dataset:
                    send(label, request, None, ())
            else:
                init = worker.receive()
                reports.append(worker.copy_logical())
                history_anchor(init, selector, name)
                schedule(selector, init, send, raw_inputs(root), load(fs / 'h599.json'))
            worker.finish()
    finally:
        if worker.proc is not None:
            exit_row = {'exit': worker.proc.returncode}
            if not vector:
                exit_row['reports'] = reports
            emit(d / 'exit.json', exit_row)
    same(binary(actor), actor_id, 'actor bytes unchanged')
    same({k: binary(paths[k]) for k in used}, ids, 'provider bytes unchanged')


def main():
    if sys.argv[1:2] == ['proxy']:
        raise SystemExit(proxy(sys.argv[2:]))
    if sys.argv[1:2] == ['shielded-proxy']:
        raise SystemExit(shielded_proxy(sys.argv[2:]))
    p = argparse.ArgumentParser(description=__doc__)
    for k in ('packet', 'workers', 'actors'):
        p.add_argument('--' + k, type=lambda s: Path(s).resolve(), required=True)
    for k in ('prior', 'mixed', 'reuse-inputs'):
        p.add_argument('--' + k, type=lambda s: Path(s).resolve())
    p.add_argument('--reuse-pin', help='external seal digest for the extracted --reuse-inputs packet')
    p.add_argument('--prepare', action='store_true')
    p.add_argument('lane', choices=(*FLAGS, *HISTORY_LANES), nargs='*')
    a = p.parse_args()
    if a.prepare:
        if a.reuse_inputs is not None:
            need(a.reuse_pin is not None and a.prior is None and a.mixed is None,
                 '--reuse-inputs needs --reuse-pin and replaces --prior/--mixed')
            reuse_inputs(a.packet, a.reuse_inputs, a.reuse_pin)
        else:
            need(a.prior is not None and a.mixed is not None and a.reuse_pin is None,
                 '--prepare requires --prior/--mixed or --reuse-inputs/--reuse-pin')
            a.packet.mkdir()
            prepare(a.packet, a.prior, a.mixed)
    else:
        need(a.prior is a.mixed is a.reuse_inputs is a.reuse_pin is None, 'fixture options require --prepare')
    paths = {n: a.workers / f'target-{i}' / 'release' / exe for n, (i, exe) in WORKERS.items()}
    for name in a.lane:
        if name in FLAGS:
            capture(a.packet, name, a.actors / VECTOR_ACTOR, paths, FLAGS[name])
        else:
            parallel, selector = HISTORY_LANES[name]
            actor = a.actors / ('nu8_selection' if selector else 'nu8_acceptance')
            flags = ['--local-script', *launch_options('local', parallel, legacy=True)]
            capture(a.packet, name, actor, paths, flags, selector)


if __name__ == '__main__':
    main()
