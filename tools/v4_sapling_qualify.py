"""Capture selected V4 verification and live historical-worker continuations."""
from contextlib import ExitStack
from pathlib import Path
import argparse
import ast
import os
import platform
import shutil
import subprocess

from orchard_action_context import _session
from v4_sapling_read import (ABSOLUTE, ADAPTER, FIELD, PARENT, PROFILE, RECEIVED, SELECTED, TARGETED,
    attempt, bad_native, check_actor, check_bundles, checked_controls, dump, exact, fixture, frame, identity,
    check_history_source, load, material, original, poisoned, read_targeted, success, target_plan, wire,
    worker_projection, worker_tree)
from v4_sapling_reference import check_job
from utxo_provenance_reference import read_original

NATIVE_REVISION = '134e13ffe33c63047529ece3f3e2de3928e3c4d5'
NATIVE_RUN_SHA256 = '1e91f709581afded6197ac6e8bf8f43a3290f9e697c6910480da08422f0d2088'


def native_argv(native, mode, packet):
    return [str(native), mode, '--profile', str(packet / 'original/profile.json'),
            '--prefix-index', str(packet / 'original/prefix.index.jsonl')]


def targeted(packet, native, blocks, bad, consensus, trace, env):
    for index, (tag, mode) in enumerate((('indexed', '--sigops-prefix'), ('selected', '--primitives'))):
        sent = packet / f'{tag}-native.stdin.raw'
        got = packet / f'{tag}-native.stdout.raw'
        err = packet / f'{tag}-native.stderr.raw'
        with sent.open('xb') as out:
            out.write(wire(frame('hello')))
            for height in TARGETED:
                if bool(index) != (height >= consensus['activations']['nu5']):
                    continue
                raw = blocks[height]
                jobs, v4, _, _ = target_plan(raw, height, consensus, trace)
                for candidate in ([bad, raw] if height == 431 else [raw]):
                    out.write(wire(frame('project', rawBlock=candidate.hex())))
                    info = read_original(candidate).record(height)
                    out.write(wire(frame('execute', jobs=[job | info for job in jobs])))
                    if height == 431 and candidate is raw:
                        plan, = v4
                        bad_job = plan.job | {'previousOutputs': [{'value': 1, 'scriptPubKey': '51'}]}
                        out.write(wire(frame('execute', jobs=[bad_job])))
                        out.write(wire(frame('execute', jobs=jobs)))
            out.write(wire(frame('close')))
        argv = native_argv(native, mode, packet)
        with sent.open('rb') as i, got.open('xb') as o, err.open('xb') as e:
            result = subprocess.run(argv, stdin=i, stdout=o, stderr=e, env=env, timeout=60, check=True)
        program = identity(native)
        dump(packet / f'{tag}-native.launch.json', dict(argv=argv, exit=result.returncode,
             program=program, arch=platform.machine(),
             revision=NATIVE_REVISION if program['sha256'] == NATIVE_RUN_SHA256 else None,
             streams={p.name: identity(p) for p in (sent, got, err)}))
    dump(packet / 'selected.json', read_targeted(packet))


def execute(session, jobs, *, invalid=False):
    reply, _ = session.call(frame('execute', jobs=jobs))
    exact(reply['outcome'], 'ok', 'native', 'worker-job-transport')
    receipts = reply['receipts']
    session.jobs_submitted += len(jobs)
    session.receipts_observed += len(receipts)
    if not invalid:
        success(receipts, jobs)
    return receipts


def worker_capture(packet, native, worker_dir, sha, blake, actor, blocks, bad, document, meta, consensus, trace, env):
    directory = packet / 'checked'
    directory.mkdir()
    attempts, launches = [], []
    profile_sha = identity(packet / 'original/profile.json')['sha256']
    with ExitStack() as stack:
        def session(name, argv):
            return stack.enter_context(_session(packet, directory, name, argv, launches, env=env))
        worker = session('worker', [str(worker_dir / 'historical_worker')])
        old, modern = [session(name, native_argv(native, mode, packet)) for name, mode in
                       (('indexed', '--sigops-prefix'), ('modern', '--primitives'))]
        for provider in (old, modern):
            hello, _ = provider.call(frame('hello'))
            exact([hello['outcome'], hello['profileSha256']], ['ok', profile_sha], 'seal', 'live-provider')
        genesis = read_original(blocks[0]).record(0)
        def prepare(raw, height, provider):
            info = read_original(raw).record(height)
            response, _ = provider.call(frame('project', rawBlock=raw.hex()))
            exact(response['outcome'], 'ok', 'source', 'live-project')
            block = worker_projection(response['block'], read_original(raw))
            if height == 0:
                jobs = [info | dict(kind=0, profileSha256=profile_sha, txIndex=0, joinSplitIndex=0,
                                    previousOutputs=[], sproutFrontier='', saplingFrontier='', sproutAnchorTrees=[], history=None)]
            else:
                prepared, _ = worker.call(frame('prepare', block=block, receivedAt=RECEIVED))
                exact(prepared['outcome'], 'prepared', 'worker', f'H{height}.prepare')
                jobs = prepared['jobs']
                for job in jobs:
                    check_job(job, info | {'profileSha256': profile_sha})
            return block, jobs
        block, jobs = prepare(blocks[0], 0, old)
        receipt, = execute(old, jobs)
        init = frame('initialize', profileId=document['profileId'], profileSha256=profile_sha, consensus=consensus,
                     zebraCompatible=document['network']['zebraCompatible'], block=block, receipt=receipt)
        initial, _ = worker.call(init)
        exact([initial.get(k) for k in ('outcome', 'height', 'blockHash')],
              ['initialized', 0, genesis['blockHash']], 'worker', 'genesis')
        dump(directory / 'initialize.jsonl', init)
        parent_snapshot = None
        for height, raw in enumerate(blocks[1:], 1):
            provider = old if height < consensus['activations']['nu5'] else modern
            if bad is not None and height == 431:
                parent_snapshot, _ = worker.call(frame('snapshot'))
                _, jobs = prepare(bad, height, provider)
                receipts = execute(provider, jobs, invalid=True)
                bad_native(raw, bad, receipts, jobs, consensus)
                step = attempt('zero-balance-binding', len(attempts) + 1, bad, receipts)
                attempts.append(step)
                result, _ = worker.call(step['finalize'])
                exact([result['outcome'], result['stage'], result['reasonCode']],
                      ['rejected', 'finalize', 'native_invalid'], 'worker', 'binding-failure')
                retained, _ = worker.call(frame('snapshot'))
                exact(retained, parent_snapshot, 'worker', 'binding-retained-exact-state')
            _, jobs = prepare(raw, height, provider)
            receipts = execute(provider, jobs)
            if bad is not None and (height in SELECTED or height in (4, 101, 281)):
                _, v4, v56, joins = target_plan(raw, height, consensus, trace)
                check_bundles(raw, receipts, v4, v56, joins)
            if bad is not None and height == 431:
                plan, = v4
                prior = next(a for a in attempts if a['request']['id'] == 'h430')
                stale, = [r[FIELD] for r in prior['finalize']['receipts'] if FIELD in r]
                variants = [(name, poisoned(name, receipts, plan, raw)) for name in ADAPTER]
                variants.extend(checked_controls(receipts, stale))
                for name, changed in variants:
                    attempts.append(attempt(name, len(attempts) + 1, raw, changed))
            step = attempt(f'h{height}', len(attempts) + 1, raw, receipts)
            attempts.append(step)
            accepted, _ = worker.call(step['finalize'])
            exact([accepted['outcome'], accepted['height'], accepted['blockHash']],
                  ['accepted', height, trace.blocks[height].block_hash], 'worker', f'H{height}.installed')
            native_state = next((s for s in meta['observedStates'] if s['height'] == height), None) if height > PARENT else None
            if native_state is not None:
                snapshot, _ = worker.call(frame('snapshot'))
                observed = snapshot[0]['state']
                exact(worker_tree(observed), worker_tree(native_state), 'worker', 'installed-sapling-tree-and-value')
    staged_path = directory / 'attempts.jsonl'
    with staged_path.open('xb') as output:
        output.writelines(map(wire, attempts))
    if actor is None:
        dump(directory / 'launches.json', {'sessions': launches, 'arch': platform.machine(),
            'executables': {p.name: identity(p) for p in (native, worker_dir / 'historical_worker', blake)}})
        return
    with staged_path.open('rb') as i, (directory / 'actor.stdout.jsonl').open('xb') as o, (directory / 'actor.stderr.raw').open('xb') as e:
        command = [str(actor), str(sha), str(blake), '--local-redjubjub', '--local-sprout',
                   str(directory / 'initialize.jsonl'), '--note-tree', str(native)]
        subprocess.run(command, cwd=packet, stdin=i, stdout=o, stderr=e, env=env, timeout=240, check=True)
    dump(directory / 'launches.json', {'sessions': launches, 'checkedActor': command, 'arch': platform.machine(),
        'executables': {p.name: identity(p) for p in (actor, native, worker_dir / 'historical_worker', sha, blake)}})
    dump(directory / 'readback.json', check_actor(packet, blocks, bad, meta, consensus, trace))


def transition(packet, profile_path, document, prefix, fixture_path, native, worker, blake):
    deployment = load(profile_path)
    proposed = deployment['consensus']['activations']
    base = document['consensus']['activations']
    exact(deployment, document | {'consensus': document['consensus'] |
          {'activations': base | {'nu7': 432, 'nu8': 433}}}, 'deployment', 'nu7-a432-sibling')
    shutil.copyfile(profile_path, packet / 'original/profile.json')
    meta = load(fixture_path / 'fixture.json')
    exact(meta['profileSha256'], identity(profile_path)['sha256'], 'deployment', 'fixture-profile')
    exact([entry['height'] for entry in meta['blocks']], list(range(PARENT + 1, proposed['nu7'] + 1)),
          'deployment', 'fixture-extent')
    raw = [(fixture_path / f"blocks/{entry['height']:010}.raw").read_bytes() for entry in meta['blocks']]
    check_history_source(raw, meta['blocks'], read_original(prefix[-1]).block_hash, PARENT + 1)
    shutil.copytree(fixture_path, packet / 'fixture')
    blocks = (*prefix, *raw)
    consensus, trace = material(deployment, blocks)
    env = os.environ | {'RAYON_NUM_THREADS': '2', 'TOKIO_WORKER_THREADS': '2', 'LEAN_NUM_THREADS': '1',
                        'ZPOON_HISTORY_BLAKE2B': str(blake)}
    worker_capture(packet, native, worker, None, blake, None, blocks, None, deployment, meta, consensus, trace, env)


def seal(packet, role):
    """Include the static local Python import closure of the relocation reader."""
    source = Path(__file__).resolve().parent
    destination = packet / 'tools'
    pending = ['v4_sapling_read.py']
    seen = set()
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        original_path = source / path
        copied = destination / path
        copied.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(original_path, copied)
        for node in ast.walk(ast.parse(original_path.read_bytes())):
            if isinstance(node, ast.Import):
                imports = [alias.name for alias in node.names]
            elif isinstance(node, ast.ImportFrom) and node.level == 0:
                imports = [node.module, *(f'{node.module}.{alias.name}' for alias in node.names)]
            else:
                continue
            for name in imports:
                module = name.replace('.', '/')
                for candidate in (module + '.py', module + '/__init__.py'):
                    if (source / candidate).is_file():
                        pending.append(candidate)
    dump(packet / 'manifest.json', {'schemaVersion': 1, 'role': role,
        'artifacts': {p.relative_to(packet).as_posix(): identity(p)
                      for p in sorted(packet.rglob('*')) if p.is_file() and p.name != 'manifest.json'}})


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--prefix', type=Path, required=True, help='retained original/ directory with blocks.jsonl')
    cli.add_argument('--fixture', type=Path, required=True)
    cli.add_argument('--native', type=Path, required=True)
    cli.add_argument('--packet', type=Path, required=True, help='fresh output directory')
    cli.add_argument('--worker-dir', type=Path)
    cli.add_argument('--nu7-transition-profile', type=Path,
                     help='replay only the exact H432 NU7 / H433 NU8 sibling predecessor')
    cli.add_argument('--redjubjub-history', type=Path)
    cli.add_argument('--sha', type=Path)
    cli.add_argument('--blake', type=Path)
    args = cli.parse_args()
    worker = (args.worker_dir, args.sha, args.blake, args.redjubjub_history)
    if args.nu7_transition_profile:
        if not (args.worker_dir and args.blake):
            cli.error('transition mode needs --worker-dir and --blake')
    elif any(p is not None for p in worker) and not all(p is not None for p in worker):
        cli.error('production worker mode needs --worker-dir, --redjubjub-history, --sha and --blake')
    packet = args.packet.resolve()
    packet.mkdir()
    keep = packet / 'original'
    keep.mkdir()
    for role in ABSOLUTE:
        shutil.copyfile(args.prefix / role, keep / role)
    document, prefix = original(keep)
    native = args.native.resolve(strict=True)
    if args.nu7_transition_profile:
        transition(packet, args.nu7_transition_profile, document, prefix, args.fixture, native,
                   args.worker_dir.resolve(strict=True), args.blake.resolve(strict=True))
        print(packet)
        return
    shutil.copytree(args.fixture, packet / 'fixture')
    meta, blocks, bad = fixture(packet / 'fixture', document, prefix)
    consensus, trace = material(document, blocks)
    env = os.environ | {'RAYON_NUM_THREADS': '2', 'TOKIO_WORKER_THREADS': '2', 'LEAN_NUM_THREADS': '1'}
    if args.blake:
        env['ZPOON_HISTORY_BLAKE2B'] = str(args.blake.resolve(strict=True))
    targeted(packet, native, blocks, bad, consensus, trace, env)
    if args.worker_dir:
        worker_capture(packet, native, args.worker_dir.resolve(strict=True), args.sha.resolve(strict=True),
                       args.blake.resolve(strict=True), args.redjubjub_history.resolve(strict=True),
                       blocks, bad, document, meta, consensus, trace, env)
    seal(packet, 'v4-sapling-checked-history' if args.worker_dir else 'v4-sapling-targeted-production')
    print(packet)


if __name__ == '__main__':
    main()
