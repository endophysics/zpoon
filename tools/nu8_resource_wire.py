"""Synthetic component-only wire cost observations; not block validation."""
import argparse
import copy
import hashlib
import json
import math
import os
import platform
import resource
import statistics
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def line(obj):
    return (json.dumps(obj, separators=(',', ':'), sort_keys=True) + '\n').encode()

def cases():
    import v7_cases as c
    import v7_reference as ref
    import v7_shielded_cases as s
    import v7_shielded_reference as sr
    budget = {'perMap': '2000', 'entries': '4000', 'payload': '2000000', 'totalPayload': '2000000'}
    rows = []
    def outer(name, raw, b=budget, claim=None):
        req = c.request(raw, budget=b, queries=())
        rows.append(dict(name=name, actor='envelope', request=req, expected=ref.observe(req), candidateCount=claim))
    for name, n, size in [('many-small', 100, 32), ('few-large', 4, 800)]:
        raw = ref.encode(c.value(es=[(str(i), '0', ('a5' * size)) for i in range(n)]))
        outer(name, raw, claim=0)
        rows[-1]['sourceCounts'] = {'effects': n, 'payloadBytes': n * size, 'rawBytes': len(raw)}
    raw = bytes.fromhex(c.HEADER) + b'\x00' + ref.compact(1000)
    outer('truncated-before-loop', raw, claim=0)
    raw = ref.encode(c.value(es=[(str(i), '0', '') for i in range(10)]))
    outer('capacity-refusal', raw, {**budget, 'perMap': '9'}, claim=0)
    # Deterministic dummy bytes, not proofs or an accepted transaction/block.
    for n in (60, 632):
        e, a = s.orchard(n)
        raw = s.envelope(pairs=[(3, 0, e, a)])
        sb = {**budget, 'items': str(n)}
        req = s.request(raw, budget=sb)
        rows.append(dict(name=('shielded-near-2mb-632-actions' if n == 632 else f'shielded-{n}-actions'), actor='shielded', request=req,
                         expected=sr.observe(req), candidateCount=0,
                         sourceCounts={'actions': n, 'effectBytes': len(e), 'authBytes': len(a), 'rawBytes': len(raw)}))
    return rows

def run(out):
    from observations import identity, sha256
    out = Path(out); out.mkdir(parents=True, exist_ok=False)
    rows = cases()
    actors = {a: ROOT / 'lean/.lake/build/bin' / ('v7_' + a + '_probe') for a in ('envelope', 'shielded')}
    identities = {a: {k: v for k, v in identity(p, executable=True).items() if k != 'path'} for a, p in actors.items()}
    sources = ['tools/nu8_resource_wire.py', 'tools/v7_reference.py', 'tools/v7_cases.py', 'tools/v7_shielded_cases.py', 'tools/v7_shielded_reference.py', 'tools/bonsai_session.py', 'lean/lean-toolchain', 'lean/lake-manifest.json']
    meta = {'scope': 'synthetic component-only, not accepted blocks', 'host': platform.platform(), 'machine': platform.machine(), 'processor': platform.processor(), 'python': platform.python_version(), 'leanVersion': subprocess.check_output(['lean', '--version'], text=True).strip(), 'leanThreads': '1', 'concurrency': 'concurrent Mac workload; no isolation', 'cache': 'cold includes startup and batch input, first response in fresh process; warm is next response in same batch; OS and build caches uncontrolled', 'actors': identities, 'argv': {a: [str(p)] for a,p in actors.items()}, 'sources': {p: sha256(ROOT / p) for p in sources}, 'samples': []}
    (out / 'cases.jsonl').write_bytes(b''.join(line(r) for r in rows))
    for row in rows:
        for repetition in range(3):
            prefix = f"{row['name']}-{repetition}"
            req = line(row['request'])
            (out / (prefix + '.in.jsonl')).write_bytes(req * 2)
            before = resource.getrusage(resource.RUSAGE_CHILDREN)
            start = time.monotonic_ns()
            with (out / (prefix + '.in.jsonl')).open('rb') as inp, (out / (prefix + '.out.jsonl')).open('wb') as output, (out / (prefix + '.stderr')).open('wb') as err:
                proc = subprocess.Popen([str(actors[row['actor']])], stdin=inp, stdout=subprocess.PIPE, stderr=err)
                times = []
                for _ in range(2):
                    response = proc.stdout.readline()
                    now = time.monotonic_ns(); times.append(now - start); start = now
                    output.write(response)
                if proc.stdout.read() or proc.wait(timeout=300):
                    raise ValueError('extra output or nonzero exit')
                shutdown = time.monotonic_ns() - start
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            meta['samples'].append({'case': row['name'], 'repetition': repetition, 'coldNs': times[0], 'warmNs': times[1], 'shutdownNs': shutdown, 'childCpuSeconds': (after.ru_utime + after.ru_stime) - (before.ru_utime + before.ru_stime), 'childMaxRssCumulative': after.ru_maxrss, 'inputBytes': len(req), 'outputBytes': (out / (prefix + '.out.jsonl')).stat().st_size, 'prefix': prefix})
    meta['files'] = {p.name: digest(p) for p in sorted(out.iterdir()) if p.is_file()}
    (out / 'manifest.json').write_bytes(line(meta))
    verify(out)

def validate_samples(out, rows, meta):
    """Validate completed paired samples; inputBytes counts one request, outputBytes the file."""
    expected = {(name, repetition) for name in rows for repetition in range(3)}
    seen = set()
    prefixes = set()
    for sample in meta['samples']:
        name, repetition, prefix = sample['case'], sample['repetition'], sample['prefix']
        if type(repetition) is not int or (name, repetition) not in expected:
            raise ValueError('foreign or invalid sample identity')
        if (name, repetition) in seen:
            raise ValueError('duplicate sample identity')
        seen.add((name, repetition))
        if not isinstance(prefix, str) or prefix != f'{name}-{repetition}' or prefix in prefixes:
            raise ValueError('sample prefix mismatch or reuse')
        prefixes.add(prefix)
        for key in ('coldNs', 'warmNs', 'shutdownNs', 'childCpuSeconds',
                    'childMaxRssCumulative', 'inputBytes', 'outputBytes'):
            value = sample[key]
            if type(value) not in (int, float) or not math.isfinite(value) or value < 0:
                raise ValueError('invalid measurement: ' + key)
            if key != 'childCpuSeconds' and type(value) is not int:
                raise ValueError('invalid measurement type: ' + key)
        row = rows[name]
        paths = [prefix + suffix for suffix in ('.in.jsonl', '.out.jsonl', '.stderr')]
        if any(path not in meta['files'] for path in paths):
            raise ValueError('unsealed sample transcript: ' + prefix)
        input_data = (out / paths[0]).read_bytes()
        output_data = (out / paths[1]).read_bytes()
        ins, outs = input_data.splitlines(keepends=True), output_data.splitlines()
        if (len(ins) != 2 or len(outs) != 2 or
            any(json.loads(x) != row['request'] for x in ins) or
            any(json.loads(x) != row['expected'] for x in outs)):
            raise ValueError('transcript mismatch: ' + prefix)
        if sample['inputBytes'] != len(ins[0]) or sample['inputBytes'] != len(ins[1]):
            raise ValueError('inputBytes mismatch: ' + prefix)
        if sample['outputBytes'] != len(output_data):
            raise ValueError('outputBytes mismatch: ' + prefix)
        if (out / paths[2]).read_bytes():
            raise ValueError('unexpected diagnostics: ' + prefix)
    if seen != expected:
        raise ValueError('missing sample identity')
    summary = {}
    for name in rows:
        samples = [s for s in meta['samples'] if s['case'] == name]
        summary[name] = {
            key: {'median': statistics.median(s[key] for s in samples),
                  'min': min(s[key] for s in samples),
                  'max': max(s[key] for s in samples)}
            for key in ('coldNs', 'warmNs')
        }
    if 'summary' in meta and meta['summary'] != summary:
        raise ValueError('stored summary mismatch')
    return summary

def verify(out):
    out = Path(out)
    meta = json.loads((out / 'manifest.json').read_bytes())
    for name, expected in meta['files'].items():
        if Path(name).name != name or digest(out / name) != expected:
            raise ValueError('evidence digest mismatch: ' + name)
    if 'cases.jsonl' not in meta['files']:
        raise ValueError('unsealed cases')
    case_rows = list(map(json.loads, (out / 'cases.jsonl').read_text().splitlines()))
    rows = {r['name']: r for r in case_rows}
    expected_cases = {'many-small', 'few-large', 'truncated-before-loop',
                      'capacity-refusal', 'shielded-60-actions',
                      'shielded-near-2mb-632-actions'}
    if len(rows) != len(case_rows) or set(rows) != expected_cases:
        raise ValueError('case inventory mismatch')
    summary = validate_samples(out, rows, meta)
    for name in ('many-small', 'few-large'):
        row = rows[name]; v = row['expected']; counts = row['sourceCounts']
        entries = v['value']['effects']
        if len(entries) != counts['effects'] or sum(len(e[2]) // 2 for e in entries) != counts['payloadBytes'] or len(bytes.fromhex(row['request']['bytes'])) != counts['rawBytes'] or int(v['stop']) != counts['rawBytes']:
            raise ValueError('source extent mismatch')
        poisoned = copy.deepcopy(v); poisoned['value']['effects'].pop()
        if poisoned == v or len(poisoned['value']['effects']) == counts['effects'] or row['candidateCount'] == counts['effects']:
            raise ValueError('count challenge failed')
    truncated = rows['truncated-before-loop']
    refused = rows['capacity-refusal']
    if (truncated['request']['bytes'] != '0700008020a387875b16a5370000000000fde803' or
        (truncated['expected']['error'], truncated['expected']['position']) != ('truncated', '17') or
        bytes.fromhex(refused['request']['bytes'])[17] != 10 or
        refused['request']['budget']['perMap'] != '9' or
        (refused['expected']['error'], refused['expected']['position']) != ('resourceRefused', '17')):
        raise ValueError('refusal classification mismatch')
    def compact_width(n):
        return 1 if n < 253 else 3 if n <= 65535 else 5 if n <= 4294967295 else 9
    for n in (60, 632):
        r = rows['shielded-near-2mb-632-actions' if n == 632 else f'shielded-{n}-actions']; pool = r['expected']['pools'][1]
        effect = compact_width(n) + 820 * n + 1
        proof = 2720 + 2272 * n
        auth = 32 + compact_width(proof) + proof + 66 * (n + 1)
        raw = 16 + 1 + 1 + 2 + compact_width(effect) + effect + 1 + 2 + compact_width(auth) + auth
        if (len(pool['actions']) != n or len(pool['signatures']) != n or
            r['candidateCount'] == n or r['sourceCounts'] !=
            {'actions': n, 'effectBytes': effect, 'authBytes': auth, 'rawBytes': raw} or
            len(bytes.fromhex(r['request']['bytes'])) != raw):
            raise ValueError('shielded count or independent extent mismatch')
    for name, measurements in summary.items():
        print(name, ' '.join(f"{key} median={v['median']/1e6:.3f}ms range={v['min']/1e6:.3f}..{v['max']/1e6:.3f}ms" for key, v in measurements.items()))
    print('verified synthetic component evidence; no wall-time thresholds')
    return summary

def main():
    parser = argparse.ArgumentParser(); parser.add_argument('action', choices=['run', 'verify']); parser.add_argument('output')
    args = parser.parse_args(); globals()[args.action](args.output)

if __name__ == '__main__': main()
