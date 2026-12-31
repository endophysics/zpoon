"""Paired same-input observations of the maintained NU8 workers (not build timing)."""
import argparse
import json
import os
import platform
import resource
import subprocess
import time
from pathlib import Path

from bonsai_programs import LOCK, PROFILE, ROOT, NATIVE, programs
from bonsai_session import Session
from integrity import read_contract
from nu8_acceptance_campaign import Step
from nu8_acceptance_projection import LIVE_PROFILE
from nu8_equihash_accounting import HEADER_FLAGS
from nu8_selection_campaign import request as selection_request
from nu8_selection_scenarios import originals, scenario, wire
from observations import identity, sha256, source_digest, source_inventory

A, B, C = 'h600', 'h601', 'h602'
PROVIDERS = {'sha': 'target-1/release', 'blake': 'target-1/release', 'native': 'target-2/release',
             'pq': 'target-3/release', 'shielded': 'target-4/debug'}


def acceptance(origin):
    if origin == 'header-sample':
        invalid = 'h600-invalid-equihash'
        return [Step(invalid, (invalid,), status='rejected'), Step(A, (A,))]
    if origin == 'limits':
        # Replace the PQ sibling privately with H601–602; failure on H603
        # must retire both private edges without exposing either child.
        return [Step(A, (A,)), Step('h601-old-bad', ('h601-old-bad',), status='rejected'),
                Step('h601-old-good', ('h601-old-good',)), Step('old-warm', ('h601-old-good',), 1),
                Step('pq20-late-invalid', ('pq20-late-invalid',), 1, 'rejected'),
                Step('pq20', ('pq20',), 1),
                Step('costly-prefix', (B, C, 'h603-bad-old-binding'), 1, 'rejected'),
                Step('healthy-rebuild', (B, C), 1), Step('bytes-shielded', ('bytes-shielded',)),
                Step('utxo-growth', ('utxo-growth',), 1)]
    if origin == 'signing':
        return [Step(A, (A,)), Step('h601-bad-legacy-auth', ('h601-bad-legacy-auth',), status='rejected'),
                Step(B, (B,)), Step('h602-bad-pq-signature', ('h602-bad-pq-signature',), status='rejected'),
                Step(C, (C,)), Step('signed-retry', (C,), 1)]
    if origin == 'funded':
        return [Step('new-funded', ('new-funded',)), Step('live-h600', ('live-h600',), 1),
                Step('live-h601-wrong-claim', ('live-h601-wrong-claim',), status='rejected'),
                Step('live-h601', ('live-h601',)),
                Step('live-h602-invalid-note', ('live-h602-invalid-note',), status='rejected'),
                Step('live-h602-bad-binding', ('live-h602-bad-binding',), status='rejected'),
                Step('live-h602', ('live-h602',)), Step('live-h603', ('live-h603',)),
                Step('live-competing', ('live-competing-h600', 'live-competing-h601'), 4),
                Step('live-restore', tuple('live-h' + str(i) for i in range(600, 604)), 2)]
    if origin != 'expired':
        raise ValueError('unknown history')
    def bad(name):
        return Step(name, (name,), status='rejected')
    return [bad('h600-noncanonical-count'), bad('h600-invalid-equihash'), bad('h600-sigops-excess'),
            Step('h600-sigops-limit', ('h600-sigops-limit',)),
            Step('new-first', ('new-first',), 1), Step('new-second', ('new-second',), 1),
            Step('failed-replacement', (A, 'h601-bad-legacy-auth'), 1, 'rejected'),
            Step(A, (A,), 1), bad('h601-forward-reference'), bad('h601-bad-legacy-auth'),
            Step(B, (B,)), bad('h602-bad-pq-signature'), bad('new-spend-wrong'),
            Step('new-spend', ('new-spend',)), Step('new-repair-wrong', ('new-repair-wrong',), 1, 'rejected'),
            Step('new-repair', ('new-repair',), 1), Step(C, (C,), 1), bad('h603-bad-old-binding'),
            bad('h603-bad-orchard'), bad('h603-bad-sapling'), bad('h603-duplicate-nullifiers'),
            Step('new-older', ('new-older',)), Step('h603-v7', ('h603-v7',), 1),
            Step('h603', ('h603',), 1), bad('h604-duplicate-nullifiers'),
            Step('h604-continuation', ('h604-continuation',)), Step('competitor', ('h600-competing',), 5),
            Step('warm-replay', (A, B, C, 'h603', 'h604-continuation'), 1)]


def steps(inputs, origin):
    if origin == 'selection':
        script = scenario(originals(ROOT, inputs, 'legacy'), 'legacy')
        return script.steps
    return acceptance(origin)


def workers(root, optimized):
    paths = {k: root / v / NATIVE[k] for k, v in PROVIDERS.items()}
    if optimized:
        paths['shielded'] = root / 'target-4/release' / NATIVE['shielded']
    return programs(paths)


def worker_options(origin, mode, header_mode):
    if header_mode not in HEADER_FLAGS or mode not in ('native', 'local'):
        raise ValueError('unknown header or Bonsai mode')
    return [*HEADER_FLAGS[header_mode], *(['--local-bonsai'] if mode == 'local' else []),
            *(['--legacy-h600'] if origin != 'funded' else [])]


def launch(executable, providers, inputs, origin, mode, header_mode='native'):
    funded = origin == 'funded'
    profile = LIVE_PROFILE if funded else ROOT / PROFILE
    history = inputs / ('LivePrefix' if funded else 'Prefix-complete')
    paths = [profile, history / 'initialize.jsonl', history / 'advance.jsonl']
    cmd = [str(executable), *worker_options(origin, mode, header_mode)]
    cmd.extend(str(p) for p in paths)
    cmd.extend(providers[k]['path'] for k in ('sha', 'blake', 'native', 'pq'))
    cmd.extend([providers['pq']['sha256'], sha256(LOCK), providers['shielded']['path']])
    if origin == 'selection':
        cmd.append('599')
    return cmd, [identity(p) for p in paths]


def claim_session(seen, nonce):
    """Claim the worker's original startup identity, never a repetition label."""
    if type(nonce) is not int or not 0 <= nonce < 2**64:
        raise ValueError('invalid execution session')
    if nonce in seen:
        raise ValueError('duplicate execution session')
    seen.add(nonce)


def cpu(r):
    return r.ru_utime + r.ru_stime


def observe(out, executable, providers, inputs, origin, mode, probed, *, header_mode='native'):
    seq = steps(inputs, origin)
    cases = json.loads((inputs / 'cases.json').read_bytes())
    command, sources = launch(executable, providers, inputs, origin, mode, header_mode)
    selection = origin == 'selection'
    out.mkdir()
    timestamps = []
    tickets = {}
    def record(label, start, status, reply=None):
        elapsed = time.monotonic_ns() - start
        if reply is not None and reply['status'] != status:
            raise ValueError((label, 'expected', status, 'got', reply['status'], reply.get('reason'), reply.get('detail')))
        timestamps.append({'case': label, 'wallNs': elapsed, 'status': status})
    if 'ZPOON_NU8_COST_FILE' in os.environ:
        raise ValueError('unexpected inherited cost output')
    if probed:
        os.environ['ZPOON_NU8_COST_FILE'] = str(out / 'counters.jsonl')
    try:
        with (out / 'requests.jsonl').open('xb') as sent:
            before = resource.getrusage(resource.RUSAGE_CHILDREN)
            start = time.monotonic_ns()
            with Session(command, stdout_path=out / 'responses.jsonl', stderr_path=out / 'diagnostics.log') as worker:
                prev = worker.receive()
                record('startup', start, 'checked' if selection else 'initialized', prev)
                for step in seq:
                    if selection:
                        label = step.label
                        saved = (prev['ticket'] or {}).get('owner')
                        req = selection_request(step, prev['owner'], saved, tickets)
                    else:
                        label = step.name
                    t = time.monotonic_ns()
                    if selection:
                        sent.write(req)
                        prev = worker.exchange(req)
                    else:
                        prev = worker.exchange_json(step.request(cases, prev), capture=sent)
                    record(label, t, step.status, prev)
                    if selection and step.request['op'] == 'plan' and prev['ticket']:
                        tickets[label] = prev['ticket']['owner']
                t = time.monotonic_ns()
                worker.finish()
                record('shutdown', t, 'exit0')
                transport = {'transport': worker.observation} if worker.reports.streamed else {}
            end = time.monotonic_ns()
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
    finally:
        if probed:
            del os.environ['ZPOON_NU8_COST_FILE']
    return {'origin': origin, 'backend': mode, 'headerMode': header_mode,
            'tracing': 'operations' if probed else 'standard',
            'inputs': sources, 'executable': identity(executable, executable=True), 'argv': command,
            'wallNs': end - start, 'wallSeconds': (end - start) / 1e9,
            'reapedChildCpuSeconds': cpu(after) - cpu(before),
            'frames': timestamps, 'files': {p.name: sha256(p) for p in sorted(out.iterdir())}, **transport}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs', type=Path)
    parser.add_argument('providers', type=Path)
    parser.add_argument('out', type=Path)
    parser.add_argument('--probe', type=Path, required=True)
    parser.add_argument('--base', type=Path, default=ROOT / 'lean/.lake/build/bin')
    parser.add_argument('--mode', choices=['native', 'local'], required=True, help='Bonsai backend')
    parser.add_argument('--header-mode', choices=HEADER_FLAGS, default='native',
                        help='Equihash backend, independent of --mode')
    parser.add_argument('--origin', choices=['expired', 'funded', 'selection', 'signing', 'limits', 'header-sample'],
                        required=True, help='header-sample runs only the invalid and valid H600 siblings')
    parser.add_argument('--samples', type=int, default=3)
    parser.add_argument('--release-shielded', action='store_true',
                        help='same locked no-default-features provider, compiled with --release')
    parser.add_argument('--concurrency', required=True, help='concurrent external workload, not thread count')
    args = parser.parse_args()
    inputs, out = args.inputs.resolve(), args.out.resolve()
    if args.samples < 1:
        raise ValueError('positive sample count required')
    providers = workers(args.providers.resolve(), args.release_shielded)
    name = 'nu8_selection' if args.origin == 'selection' else 'nu8_acceptance'
    base, probe = args.base.resolve() / name, args.probe.resolve() / name
    sites = json.loads((probe.parent / 'sites.json').read_bytes())
    if sites['modules'][name] != {'base': sha256(base), 'worker': sha256(probe)}:
        raise ValueError('unpaired workers')
    out.mkdir(parents=True, exist_ok=False)
    sources = source_inventory(ROOT)
    (out / 'producer.json').write_bytes(wire(sources))
    baseline = args.base.resolve() != ROOT / 'lean/.lake/build/bin'
    original = args.base.resolve() / 'SigningExec.lean' if baseline else ROOT / 'lean/Zcash/Experimental/NU8/Coins/SigningExec.lean'
    inventory = {'schema': 'nu8-cost/1', 'producer': 'nu8_resource_campaign', 'sourceSha256': source_digest(sources),
                 'origin': args.origin, 'headerMode': args.header_mode,
                 'signing': sha256(original), 'baseline': baseline,
                 'build': 'Lake release; provider profiles per executable path',
                 'rayonThreads': os.environ.get('RAYON_NUM_THREADS'),
                 'contractDigest': read_contract(ROOT / 'requirements/current-contract.json')['digest'],
                 'providers': providers, 'sitesSha256': sha256(probe.parent / 'sites.json'), 'cases': sha256(inputs / 'cases.json'),
                 'compiler': subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=ROOT / 'lean', text=True).strip(),
                 'host': {'system': platform.system(), 'release': platform.release(), 'machine': platform.machine(),
                          'cpus': os.cpu_count(), 'python': platform.python_version(),
                          'hardware': subprocess.check_output(['sysctl', '-n', 'machdep.cpu.brand_string',
                                                              'hw.memsize'], text=True).splitlines()},
                 'concurrency': args.concurrency, 'cache': 'fresh process; one historical replay per sample; warm suffix; OS cache uncontrolled',
                 'leanThreads': os.environ.get('LEAN_NUM_THREADS'), 'samples': args.samples}
    (out / 'run.json').write_bytes(wire(inventory))
    for i in range(args.samples):
        for active in ((True, False) if i % 2 == 0 else (False, True)):
            path = out / (str(i) + ('-probed' if active else '-plain'))
            result = observe(path, probe if active else base, providers, inputs, args.origin, args.mode, active,
                             header_mode=args.header_mode)
            (path / 'sample.json').write_bytes(wire(dict(result, sample=i)))
            print(path.name, result['wallSeconds'], flush=True)


if __name__ == '__main__':
    main()
