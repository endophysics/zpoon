"""Component-only V7 authorization observations; detached readback uses only JSONL files."""
import argparse
from copy import deepcopy
import hashlib
import json
import os
import platform
import resource
import statistics
import subprocess
import time
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEGACY_IDS = ['legacy-multisig-later-key', 'legacy-arbitrary-dummy', 'legacy-late-failure',
              'legacy-prefix-last', 'legacy-prefix-retry', 'legacy-two-inputs-p2sh']
PQ_IDS = ['pq-signed-single', 'pq-signed-repeated', 'pq-late-refusal', 'pq-signed-cap-20',
          'pq-threshold-swapped', 'pq-invalid-width', 'pq-commitment-mismatch',
          'pq-body-10000', 'pq-script-174080', 'pq-script-174081']
LEGACY_SOURCE = '21d91da316bbea2bc647258e0c7b99f20d8eac3512b2203c698c316dd06909af'
MODES = ('legacy', 'native', 'untraced', 'local')


def digest(path):
    with open(path, 'rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def encoded(obj):
    return (json.dumps(obj, sort_keys=True, separators=(',', ':')) + '\n').encode()


def frames(path):
    raw = path.read_bytes()
    if raw and not raw.endswith(b'\n'):
        raise ValueError('truncated JSONL')
    return [json.loads(x) for x in raw.splitlines()]


def records(response):
    return response.get('coverage', response.get('attempts', []))


def counts(kind, request, response):
    if request['id'] != response['id']:
        raise ValueError('request association')
    rows = records(response)
    last = (-1, -1)
    result = Counter()
    for r in rows:
        loc = (r['occurrence'], r['index'])
        if loc <= last or loc[0] >= len(request['transactions']):
            raise ValueError('input order or occurrence')
        last = loc
        events = r['events']
        result['inputs'] += 1
        if kind == 'legacy':
            result['scriptBytes'] += (len(r['unlock']) + len(r['lock'])) // 2
            previous = previous_event = site = None
            for e in events:
                op = e['kind']
                result[op] += 1
                if op == 'attempt':
                    current = (e['phase'], e['program'], e['pc'], e['ordinal'])
                    pair = (e['signatureIndex'], e['keyIndex'])
                    if e['opcode'] in (174, 175):
                        if not (0 <= pair[0] <= pair[1] < 20):
                            raise ValueError('multisig trial range')
                        if current == site and (pair[1] != previous[1] + 1 or pair[0] not in (previous[0], previous[0] + 1)):
                            raise ValueError('multisig trial ordering')
                        site, previous = current, pair
                    elif e['opcode'] not in (172, 173) or pair != (0, 0):
                        raise ValueError('invalid trial site')
                elif op == 'verify':
                    if not previous_event or previous_event['kind'] != 'attempt' or any(e[k] != previous_event[k] for k in ('phase', 'program', 'pc', 'ordinal', 'signatureIndex', 'keyIndex', 'operand', 'key')):
                        raise ValueError('unassociated verify')
                    result['verifyTrue' if e['result'] else 'verifyFalse'] += 1
                elif op != 'hash':
                    raise ValueError('unknown legacy event')
                previous_event = e
            # Each executed check opcode can visit at most 20 ordered keys; script bytes
            # conservatively upper-bound opcode sites, including pushes and skipped code.
            if sum(e['kind'] == 'attempt' for e in events) > 20 * (len(r['unlock']) + len(r['lock'])) // 2:
                raise ValueError('legacy coarse source bound')
        else:
            script = bytes.fromhex(r['script'])
            source = bytes.fromhex(request['transactions'][loc[0]]['source']['bytes'])
            if source[r['start']:r['stop']] != script:
                raise ValueError('PQ original interval')
            result['scriptBytes'] += len(script)
            verifications = 0
            for e in events:
                op = e['operation']
                result[op] += 1
                if op == 'verify':
                    if e['ordinal'] != verifications:
                        raise ValueError('PQ verification ordinal')
                    verifications += 1
                    result['verifyTrue' if e['accepted'] else 'verifyFalse'] += 1
                elif op not in ('sha256', 'hash256'):
                    raise ValueError('unknown PQ operation')
            if r['budget'] != min(len(script) // 7812, 20) or r['dynamic'] != verifications or verifications > r['budget']:
                raise ValueError('PQ dynamic/budget prefix')
            result['dynamic'] += r['dynamic']
            result['budget'] += r['budget']
        if r['outcome'] != 'ok' and r is not rows[-1]:
            raise ValueError('records after failure')
    # A decoded input necessarily occupies source bytes; this deliberately loose
    # byte bound does not mistake a transaction count for an input count.
    result['sourceBytesBound'] = sum(len(tx['source']['bytes']) // 2 for tx in request['transactions'])
    if len(rows) > result['sourceBytesBound']:
        raise ValueError('input bound')
    result['records'] = len(rows)
    result['failed'] = int('error' in response)
    return dict(result)


def run(out, original, native_legacy, native_pq, repetitions):
    from observations import identity, sha256
    from bonsai_session import Session
    import v7_pq_cases
    out.mkdir(parents=True, exist_ok=False)
    if digest(original) != LEGACY_SOURCE:
        raise ValueError('legacy checked-prefix input identity')
    legacy = {x['id']: x for x in frames(original)}
    pq = {i: q for i, _, q in v7_pq_cases.rows()}
    selected = {'legacy': [legacy[i] for i in LEGACY_IDS], 'pq': [pq[i] for i in PQ_IDS]}
    native_legacy, native_pq = Path(native_legacy).resolve(), Path(native_pq).resolve()
    lp = ROOT / 'lean/.lake/build/bin/v7_legacy_probe'
    pp = ROOT / 'lean/.lake/build/bin/v7_pq_probe'
    lock = ROOT / 'crates/bonsai-native/Cargo.lock'
    for kind, rows in selected.items():
        (out / (kind + '.jsonl')).write_bytes(b''.join(map(encoded, rows)))
    (out / 'producer.py').write_bytes(Path(__file__).read_bytes())
    actors = {k: identity(p, executable=True) for k, p in {'legacy_probe': lp, 'pq_probe': pp, 'legacy_native': native_legacy, 'pq_native': native_pq}.items()}
    scripts = ['tools/nu8_resource_script.py', 'tools/v7_pq_cases.py', 'tools/v7_legacy_cases.py', 'tools/bonsai_session.py', 'lean/Zcash/Runtime/V7LegacyProbe.lean', 'lean/Zcash/Runtime/V7PQProbe.lean', 'lean/Zcash/Runtime/V7PQDriver.lean', 'lean/Zcash/Runtime/V7LegacyDriver.lean']
    metadata = {'scope': 'component only; supplied original requests, not accepted blocks',
                'host': {'platform': platform.platform(), 'machine': platform.machine(), 'processor': platform.processor(), 'concurrency': 'concurrent shared Mac workload; no isolation', 'lean_threads': '1'},
                'lean_version': subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=ROOT / 'lean', text=True).strip(),
                'actors': actors, 'sources': {s: sha256(ROOT / s) for s in scripts},
                'pins': {s: sha256(ROOT / s) for s in ['lean/lean-toolchain', 'lean/lake-manifest.json', 'toolchains.lock.toml', 'crates/bonsai-native/Cargo.lock', 'Cargo.lock', 'fixtures/v7-pq/signatures.json', 'fixtures/v7-legacy/controls.json']},
                'legacy_original': identity(original), 'cache': 'cold = fresh probe process; warm = subsequent requests in same process; OS and executable caches uncontrolled',
                'measurement': 'monotonic seconds; exchange includes serialization; startup = spawn, not initialization; reaped process CPU; cumulative child high-water RSS',
                'repetitions': repetitions, 'runs': []}
    os.environ['LEAN_NUM_THREADS'] = '1'
    for rep in range(repetitions):
        for mode in MODES if rep % 2 == 0 else reversed(MODES):
            kind = 'legacy' if mode == 'legacy' else 'pq'
            argv = [str(lp), str(native_legacy)] if mode == 'legacy' else [str(pp), str(native_pq), sha256(native_pq), sha256(lock)]
            if mode == 'native':
                argv.append('--trace')
            if mode == 'local':
                argv.append('--local-bonsai')
            tag = f'{mode}-{rep}'
            usage = resource.getrusage(resource.RUSAGE_CHILDREN)
            before = time.perf_counter()
            with Session(argv, cwd=ROOT / 'lean', timeout=3600, step_timeout=600, stdout_path=out / (tag + '.stdout.jsonl'), stderr_path=out / (tag + '.stderr')) as session:
                started = time.perf_counter()
                samples = []
                # Repeat the heaviest signed case within the process to expose warm reuse.
                rows = selected[kind] + ([pq['pq-signed-cap-20']] if kind == 'pq' else [legacy['legacy-multisig-later-key']])
                (out / (tag + '.stdin.jsonl')).write_bytes(b''.join(map(encoded, rows)))
                for q in rows:
                    t = time.perf_counter()
                    session.exchange(encoded(q))
                    samples.append(time.perf_counter() - t)
                t = time.perf_counter()
                session.finish()
                shutdown = time.perf_counter() - t
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            metadata['runs'].append({'tag': tag, 'kind': kind, 'mode': mode, 'argv': argv,
                                     'startupSeconds': started-before, 'exchangeSeconds': samples,
                                     'shutdownSeconds': shutdown, 'exit': 0, 'childPeakCumulative': after.ru_maxrss,
                                     'cpuSeconds': after.ru_stime + after.ru_utime - usage.ru_stime - usage.ru_utime})
            print(tag, 'seconds', round(sum(samples), 3), flush=True)
    files = sorted(p for p in out.iterdir() if p.is_file())
    metadata['files'] = {p.name: digest(p) for p in files}
    (out / 'metadata.json').write_bytes(encoded(metadata))
    print(json.dumps(verify(out), sort_keys=True))


def verify(out):
    meta = json.loads((out / 'metadata.json').read_text())
    for name, h in meta['files'].items():
        if Path(name).name != name or digest(out / name) != h:
            raise ValueError('file identity: ' + name)
    expected = {f'{mode}-{i}' for mode in MODES for i in range(meta['repetitions'])}
    if not expected or len(meta['runs']) != len(expected) or {r['tag'] for r in meta['runs']} != expected:
        raise ValueError('component run inventory')
    if meta['legacy_original']['sha256'] != LEGACY_SOURCE or meta['files']['producer.py'] != meta['sources']['tools/nu8_resource_script.py']:
        raise ValueError('producer or legacy source')
    baseline = {}
    requests = {}
    timing = {}
    maxima = Counter()
    for run in meta['runs']:
        tag, kind = run['tag'], run['kind']
        req = frames(out / (tag + '.stdin.jsonl'))
        res = frames(out / (tag + '.stdout.jsonl'))
        ids = LEGACY_IDS if kind == 'legacy' else PQ_IDS
        selected = frames(out / (kind + '.jsonl'))
        repeat = 0 if kind == 'legacy' else ids.index('pq-signed-cap-20')
        if [q['id'] for q in selected] != ids or req != selected + [selected[repeat]]:
            raise ValueError('original request selection')
        if ('--trace' in run['argv']) != (run['mode'] == 'native') or ('--local-bonsai' in run['argv']) != (run['mode'] == 'local'):
            raise ValueError('provider trace mode')
        if len(req) != len(res) or len(req) != len(run['exchangeSeconds']) or run['exit'] != 0:
            raise ValueError('frame/timing cardinality')
        for q, r, t in zip(req, res, run['exchangeSeconds']):
            c = counts(kind, q, r)
            key = (kind, q['id'])
            if key in baseline and baseline[key] != r:
                raise ValueError('changed result across runs or modes: ' + q['id'])
            baseline[key] = r
            requests[key] = q
            for name, value in c.items():
                maxima[name] = max(maxima[name], value)
            timing.setdefault((run['mode'], q['id']), []).append(t)
        stderr = (out / (tag + '.stderr')).read_bytes()
        if kind == 'pq' and run['mode'] == 'native':
            traces = frames(out / (tag + '.stderr'))
            expected = [(q['id'], row['occurrence'], row['index'], e['pc'], e['ordinal'],
                         e['operation'], e.get('key'), e.get('signature'), e.get('accepted'),
                         e.get('input'), e.get('output'))
                        for q, r in zip(req, res) for row in records(r) for e in row['events']]
            seen = [(x['request']['binding']['id'], x['request']['binding']['occurrence'],
                     x['request']['binding']['index'], x['request']['binding']['pc'],
                     x['request']['binding']['ordinal'], x['request']['operation'],
                     x['request'].get('key'), x['request'].get('signature'), x.get('accepted'),
                     x['request'].get('input'), x.get('output')) for x in traces]
            if seen != expected:
                raise ValueError('native trace not reconciled')
        elif stderr:
            raise ValueError('unexpected untraced diagnostics')
    # Challenge the readback using altered copies, never the recorded files.
    controls = []
    def rejects(label, kind, q, r):
        try:
            counts(kind, q, r)
        except ValueError:
            controls.append(label)
        else:
            raise ValueError('readback accepted ' + label)
    key = ('pq', 'pq-signed-cap-20')
    q, r = requests[key], deepcopy(baseline[key])
    records(r)[0]['dynamic'] -= 1
    rejects('dropped dynamic event', 'pq', q, r)
    r = deepcopy(baseline[key])
    records(r)[0]['start'] += 1
    rejects('shifted source interval', 'pq', q, r)
    key = ('legacy', 'legacy-multisig-later-key')
    q, r = requests[key], deepcopy(baseline[key])
    events = records(r)[0]['events']
    attempts = [e for e in events if e['kind'] == 'attempt']
    attempts[1]['keyIndex'] = attempts[0]['keyIndex']
    rejects('repeated multisig key', 'legacy', q, r)
    if counts('pq', requests[('pq', 'pq-signed-cap-20')], baseline[('pq', 'pq-signed-cap-20')]).get('verify') != 20:
        raise ValueError('missing cap-20 witness')
    for key in (('pq', 'pq-late-refusal'), ('legacy', 'legacy-prefix-last')):
        if baseline[key].get('error') != 'script':
            raise ValueError('missing late failure')
    stats = {mode + ':' + ident: {'n': len(v), 'median': statistics.median(v), 'min': min(v), 'max': max(v)} for (mode, ident), v in timing.items()}
    return {'verifiedRuns': len(meta['runs']), 'uniqueCases': len(baseline), 'observedMaxima': dict(maxima), 'negativeControls': controls, 'seconds': stats}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest='command', required=True)
    a = sub.add_parser('run'); a.add_argument('out', type=Path); a.add_argument('--legacy-native', required=True); a.add_argument('--pq-native', required=True); a.add_argument('--repetitions', type=int, default=3)
    a.add_argument('--legacy-requests', type=Path, required=True)
    b = sub.add_parser('verify'); b.add_argument('out', type=Path)
    args = p.parse_args()
    if args.command == 'run':
        if args.repetitions < 1: p.error('repetitions must be positive')
        run(args.out, args.legacy_requests, args.legacy_native, args.pq_native, args.repetitions)
    else:
        print(json.dumps(verify(args.out), sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
