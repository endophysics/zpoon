#!/usr/bin/env python3
"""Capture the original block bytes, native dispatch and both live NU8 workers."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / 'crates/bonsai-native/Cargo.lock'
PINS = {'h603-v6': '9d1f46a534ed16c2db876b3852c871f498e99645c0215f67ad6409051fe3e73f',
        'h604-swapped': '540b7377a070c76a56082a89936e5f08fac97037cf12d2676acdce90c41ef928'}


def wire(obj):
    return (json.dumps(obj, sort_keys=True, separators=(',', ':')) + '\n').encode()


def emit(path, value):
    path.write_bytes(wire(value))


def read(path):
    return json.loads(path.read_bytes())


def info(path):
    with path.open('rb') as stream:
        h = hashlib.file_digest(stream, 'sha256').hexdigest()
    return {'sha256': h, 'bytes': path.stat().st_size}


def binary(path):
    return info(path) | {'name': path.name, 'architecture': subprocess.check_output(
        ['file', '-b', path], text=True).strip()}


def check(got, expected, label):
    if got != expected:
        raise ValueError(f'{label}: got {got!r}, expected {expected!r}')


def proxy():
    out = Path(os.environ['NU8_RED_JUBJUB_CAPTURE'])
    # The transport wrapper invokes this executable once per native process.
    # Pre-call log and unmodified return are distinct from each injected result.
    f = out / 'native' / f'{time.monotonic_ns()}-{os.getpid()}'
    raw = sys.stdin.buffer.read()
    f.with_suffix('.request').write_bytes(raw)
    result = subprocess.run([os.environ['NU8_RED_JUBJUB_NATIVE']], input=raw, capture_output=True)
    f.with_suffix('.response').write_bytes(result.stdout)
    f.with_suffix('.stderr').write_bytes(result.stderr)
    fault = read(out / 'fault.json')
    try:
        q = json.loads(raw)
        slot = q.get('scope', {}).get('owner', {}).get('jobIndex')
        body = json.loads(result.stdout)
    except (ValueError, AttributeError):
        body, slot = None, None
    if result.returncode == 0 and slot is not None and slot == fault.get('slot'):
        mode = fault['mode']
        if mode == 'later':
            sys.stderr.write('injected later provider refusal\n')
            return 65
        if mode == 'foreign':
            owner = body['request']['scope']['owner']
            owner['spent'][0]['value'] = str(int(owner['spent'][0]['value']) + 1)
        elif mode == 'binding':
            row, = [r for r in body['calls'] if r['role'] == 'binding']
            check(row['accepted'], True, 'positive native binding prerequisite')
            row['accepted'] = False
        elif mode == 'omit-spend':
            body['calls'].pop(next(i for i, r in enumerate(body['calls']) if r['role'] == 'spendSignature'))
        elif mode == 'omit-binding':
            body['calls'].pop()
        elif mode == 'coordinate':
            row = body['calls'][0]['args']['instances'][0]
            row[:2] = row[2:4]  # Other genuine point, inconsistent with this original rk.
        elif mode == 'transplant':
            # Leave the full request/owner and call roster intact. Spend 1's
            # already successful proof and signature are returned at Spend 0.
            for role in ('spendProof', 'spendSignature'):
                target, donor = (i for i,c in enumerate(body['calls']) if c['role'] == role)
                a, b = body['calls'][target], body['calls'][donor]
                check((a['index'], b['index'], a['accepted'], b['accepted']),
                      (0, 1, True, True), 'positive donor and target prerequisites')
                check(a['args'] != b['args'], True, 'distinct donor and target operands')
                body['calls'][target] = {**b, 'index':a['index']}
        else:
            raise ValueError(mode)
        transmitted = wire(body)
        f.with_suffix('.transmitted').write_bytes(transmitted)
        sys.stdout.buffer.write(transmitted)
    else:
        sys.stdout.buffer.write(result.stdout)
    sys.stderr.buffer.write(result.stderr)
    return result.returncode


def setup(out, parent, siblings):
    for key, pin in PINS.items():
        check(info(siblings / f'{key}.raw')['sha256'], pin, key)
    check(info(siblings / 'index.json')['sha256'],
          'f2b8ec9d0cf6eb5cde1f89d8819e68c3804a7b6d558eddb972eb2870dc018394', 'issuer index')
    cases = out / 'cases'
    cases.mkdir()
    for name in ('h600', 'h601', 'h602', 'h603', 'h603-v7'):
        shutil.copyfile(parent / 'MixedFixtures' / f'{name}.raw', cases / f'{name}.raw')
    for name in ('h603-v6', 'h604-zero', 'h604-swapped'):
        shutil.copyfile(siblings / f'{name}.raw', cases / f'{name}.raw')
    alt = read(ROOT / 'fixtures/nu8-acceptance/alt-spends.json')
    (cases / 'h603-bad-sapling.raw').write_bytes(bytes.fromhex(alt['cases']['h603-bad-sapling']['rawHex']))
    for name in ('h603-v7', 'h603-bad-sapling'):
        check(info(cases / f'{name}.raw')['sha256'], alt['cases'][name]['sha256'], name)
    for name in ('h603-v6.json', 'h604-zero.json', 'native.requests.jsonl', 'native.replies.jsonl', 'index.json'):
        shutil.copyfile(siblings / name, cases / ('issuer-' + name))
    shutil.copyfile(ROOT / 'fixtures/nu8-acceptance/alt-spends.json', cases / 'alt-spends.json')
    return cases


def frame(raw):
    return {'sourceHex': raw.hex(), 'receivedAt': int.from_bytes(raw[100:104], 'little')}


PLAN = (
    ('h600','h600',0,'ok',None), ('h601','h601',0,'ok',None), ('h602','h602',0,'ok',None),
    ('earlier-signature','h603-bad-sapling',0,'rejected',{'mode':'later','slot':1}),
    ('h603-v7','h603-v7',0,'ok',None), ('replace-v5','h603',1,'ok',None),
    ('replace-v6','h603-v6',1,'ok',None),
    ('foreign-positive','h604-zero',0,'provider',{'mode':'foreign','slot':0}),
    ('foreign-negative','h604-swapped',0,'provider',{'mode':'foreign','slot':0}),
    ('swapped','h604-swapped',0,'rejected',None),
    ('omitted-spend','h604-zero',0,'provider',{'mode':'omit-spend','slot':0}),
    ('omitted-binding','h604-zero',0,'provider',{'mode':'omit-binding','slot':0}),
    ('coordinate-substitute','h604-zero',0,'provider',{'mode':'coordinate','slot':0}),
    ('late-disagreement','h604-zero',0,'provider',{'mode':'binding','slot':0}),
    ('healthy','h604-zero',0,'ok',None),
)


REDUCED = frozenset(('h600','h601','h602','earlier-signature','h603-v7','replace-v6','late-disagreement','healthy'))
TRANSPLANT_PLAN = (
    *PLAN[:3],
    ('h603-v6','h603-v6',0,'ok',None),
    ('corrected-ordinal-transplant','h604-zero',0,'provider',{'mode':'transplant','slot':0}),
    PLAN[-1],
)


def capture(out, cases, parent, programs, mode, action, plan, *, cwd=ROOT, reuse=None):
    folder = out / mode
    folder.mkdir()
    (folder / 'native').mkdir()
    emit(folder / 'fault.json', {})
    env = os.environ | {'NU8_RED_JUBJUB_CAPTURE': str(folder), 'NU8_RED_JUBJUB_NATIVE': str(programs['shielded'])}
    opts = ((['--parallel','2'] if mode == 'parallel' else []) +
            ['--local-' + action,'--local-redjubjub','--local-bonsai','--legacy-h600'])
    source = {'profile': cwd / 'profiles/configured-regtest-nu7.json',
              **{name: parent / 'Prefix-complete' / f'{name}.jsonl' for name in ('initialize','advance')}}
    ids = {key: binary(path) for key, path in programs.items()}
    lock = info(cwd / LOCK.relative_to(ROOT))
    roles = ['@worker', *opts, '@profile', '@initialize', '@advance', '@sha', '@blake', '@native', '@pq',
             ids['pq']['sha256'], lock['sha256'], '@observationProxy']
    paths = programs | source | {'observationProxy': Path(__file__).resolve()}
    args = [paths[r[1:]] if r.startswith('@') else r for r in roles]
    identity = {'command': roles, 'programs': ids, 'inputs': {k: info(path) for k,path in source.items()},
                'observer': info(Path(__file__)), 'bonsaiLock': lock,
                'leanToolchain': (cwd / 'lean/lean-toolchain').read_text().strip(),
                'contractBaseline': info(cwd / 'requirements/current-contract.json')}
    if reuse is None:
        identity['sourceRevision'] = subprocess.check_output(['git','-C',cwd,'rev-parse','HEAD'], text=True).strip()
    else:
        original = read(reuse)
        for key in ('command','programs','inputs','bonsaiLock','leanToolchain'):
            check(identity[key],original[key],'retained ' + key)
        identity['sourceRevision'] = original['sourceRevision']
        identity['reusedIdentity'] = info(reuse)
    emit(folder / 'identity.json', identity)
    with (folder / 'stderr').open('wb') as err, (folder / 'requests.jsonl').open('wb') as sent, \
            (folder / 'stdout.jsonl').open('wb') as recv, \
            subprocess.Popen(args, cwd=cwd, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err) as child:
        def receive():
            line = child.stdout.readline()
            if not line.endswith(b'\n'):
                raise ValueError(f'{mode} stopped: {child.poll()}')
            recv.write(line)
            recv.flush()
            return json.loads(line)
        previous = receive()
        check((previous['status'],previous['height']), ('initialized',599), mode)
        for name, block, detach, status, fault in plan:
            emit(folder / 'fault.json', fault or {})
            req = {'session':previous['session'], 'generation':previous['generation'], 'op':'switch',
                   'detach':previous['issued'][:detach], 'blocks':[frame((cases / f'{block}.raw').read_bytes())]}
            data = wire(req)
            sent.write(data)
            sent.flush()
            child.stdin.write(data)
            child.stdin.flush()
            current = receive()
            print(mode, name, current['status'], current['reason'], current['height'], flush=True)
            check(current['status'], status, name)
            if fault and fault['mode'] == 'transplant':
                check(current['reason'], 'shielded: RedJubjub association', name + ' refusal boundary')
                check(current['attempts'][0]['redjubjub'], [], name + ' did not attribute a local verdict')
            if status != 'ok':
                check(current['observed'], previous['observed'], name + ' unchanged complete state')
            previous = current
        child.stdin.close()
        check(child.stdout.read(), b'', 'extra worker output')
        check(child.wait(), 0, 'worker exit')
    emit(folder / 'steps.json', plan)
    for k,path in programs.items():
        check(binary(path), ids[k], k + ' changed during execution')


def retained_main(argv, *, transplant):
    a = argparse.ArgumentParser(description=('Live same-owner, corrected-ordinal H604 response transplant' if transplant
                                             else 'Reduced changed-collector replay on retained original inputs'))
    for name in ('output','selected','runtime','parent','worker','sha','blake','native','pq','shielded'):
        a.add_argument(name, type=lambda s: Path(s).resolve())
    if not transplant:
        a.add_argument('--mode',choices=('serial','parallel'),required=True)
    o = a.parse_args(argv)
    o.output.mkdir(exist_ok=not transplant)
    programs = {k:getattr(o,k) for k in ('worker','sha','blake','native','pq','shielded')}
    if transplant:
        capture(o.output,o.selected/'cases',o.parent,programs,'parallel','sinsemilla',TRANSPLANT_PLAN,
                cwd=o.runtime,reuse=o.selected/'parallel/identity.json')
    else:
        capture(o.output,o.selected/'cases',o.parent,programs,o.mode,'sinsemilla',
                tuple(step for step in PLAN if step[0] in REDUCED),cwd=o.runtime)
    return 0


def main():
    a = argparse.ArgumentParser(description=__doc__)
    for name in ('output','parent','siblings','worker','sha','blake','native','pq','shielded'):
        a.add_argument(name, type=lambda s: Path(s).resolve())
    a.add_argument('--mode', choices=('serial','parallel','both'), default='both')
    a.add_argument('--action', choices=('redpallas','sinsemilla'), default='redpallas')
    a.add_argument('--reduced', action='store_true', help='only changed callers and late disagreement plus retry')
    o = a.parse_args()
    plan = tuple(step for step in PLAN if step[0] in REDUCED) if o.reduced else PLAN
    cases = setup(o.output,o.parent,o.siblings)
    programs = {k:getattr(o,k) for k in ('worker','sha','blake','native','pq','shielded')}
    for mode in ('serial','parallel') if o.mode == 'both' else (o.mode,):
        capture(o.output,cases,o.parent,programs,mode,o.action,plan)
    return 0


if __name__ == '__main__':
    if 'NU8_RED_JUBJUB_CAPTURE' in os.environ:
        raise SystemExit(proxy())
    if sys.argv[1:2] in (['transplant'],['collected']):
        raise SystemExit(retained_main(sys.argv[2:],transplant=sys.argv[1]=='transplant'))
    raise SystemExit(main())
