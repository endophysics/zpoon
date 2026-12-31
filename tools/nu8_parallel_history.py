"""Issue or reconsume real NU8 acceptance histories. Never accept a cached tip."""
import argparse
from itertools import islice
import json
import os
from pathlib import Path
import platform
import resource
import subprocess
import sys

from bonsai_state import compare
from nu8_acceptance_exact import exact
import nu8_acceptance_identity as identity
import nu8_generated_acceptance as acceptance
import nu8_generated_evidence as evidence
import nu8_generated_recipe as grammar
import nu8_parallel_model as model
from nu8_parallel_schedule import check_schedule
from nu8_reports import canonical_sha, logical_file
import nu8_transition as t
import v7_legacy_reference as legacy
from observations import canonical_hash
from review_transport import archive_files, digest, load, require

ROLES = ('worker', 'controls', 'sha', 'blake', 'native', 'pq', 'shielded')
# Fixed case inventory. Width one tests the same isolated providers without overlap.
MATRIX = [('mixed', 'native', (None, 2)), ('older', 'native', (None, 1, 2)),
          ('operational', 'native', (None, 2)), ('mixed', 'local', (None, 2))]


def workloads(inputs, products):
    data, originals = grammar.consume(inputs, products)
    def lane(name, cases, **opts):
        return grammar.lane(inputs, originals, name, cases, **opts)
    cases = [t.extras.MEDIAN, t.CLOCK, t.A, grammar.FORWARD, grammar.AUTH, t.B,
             (grammar.WRONG, 'spend-wrong'), (t.C, 'spend'), t.DETACH, t.RESTORE]
    return {'grammar': grammar.blocks.REVISION, 'seed': data['seed'],
            'products': {name: digest(products / name) for name in sorted(archive_files(products))},
            'lanes': {'mixed': lane('mixed', cases),
                      'older': lane('older', [t.A, t.B, t.C, 'h603-bad-old-binding', (t.D, 'older')]),
                      'operational': lane('operational', [t.A, t.B, (t.C, 'spend'), 'stale', (t.C, 'spend')], late=True)}}


def _name(lane, mode, workers):
    return lane + '-' + mode + '-' + ('serial' if workers is None else 'parallel-' + str(workers))


def _host():
    return {'system': platform.platform(), 'machine': platform.machine(), 'cpuCount': os.cpu_count(),
            'python': sys.version, 'lean': subprocess.check_output(['lean', '--version'], cwd=t.ROOT / 'lean', text=True).strip(),
            'rustc': subprocess.check_output(['rustc', '-Vv'], cwd=t.ROOT, text=True).strip(),
            'nativeThreads': os.environ.get('RAYON_NUM_THREADS'), 'leanThreads': os.environ.get('LEAN_NUM_THREADS')}


def _specification(issued_contract=None):
    contract = 'requirements/current-contract.json'
    return {contract: digest(issued_contract or t.ROOT / contract),
            **{p: digest(t.ROOT / p) for p in (t.CONFIGURED, 'fixtures/nu8-acceptance/suffix.json')}}


def _issue(inputs, programs, folder, lane, mode, workers):
    clock = []
    used = resource.getrusage(resource.RUSAGE_CHILDREN)
    acceptance.run(inputs, lane, programs, mode, folder, workers=workers, timing=clock)
    done = resource.getrusage(resource.RUSAGE_CHILDREN)
    identity.dump(folder / 'timing.json', {'coldBootNs': clock[0], 'warmRoundTripsNs': clock[1:],
                  'reapedChildCpuSeconds': (done.ru_utime-used.ru_utime) + (done.ru_stime-used.ru_stime),
                  'processGroupHighWater': done.ru_maxrss, 'rssUnit': 'bytes' if sys.platform == 'darwin' else 'KiB',
                  'scope': 'boot includes historical replay; warm includes command IPC, publication and JSON read; '
                           'RSS is cumulative RUSAGE_CHILDREN high-water, not summed live heap'})


def run(inputs, products, programs, out):
    out.mkdir(parents=True, exist_ok=False)
    exact(set(programs), set(ROLES), 'program roles')
    ids = evidence.programs({k: p.resolve(strict=True) for k, p in programs.items()})
    workload = workloads(inputs, products)
    identity.dump(out / 'workload.json', workload)
    identity.dump(out / 'identity.json', {'specification': _specification(), 'realization': ids, 'host': _host(),
                  'source': identity.source_inventory(t.ROOT), 'workload': canonical_hash(workload),
                  'execution': {'matrix': MATRIX, 'order': 'legacy/pq/old/check/bundles/recovery/authorize',
                                'dispatch': 'drained waves; no queue, no retry', 'fallback': 'serial explicit only'},
                  'prefix': {f: identity.info(inputs / 'Prefix-complete' / f)
                             for f in ('initialize.jsonl', 'advance.jsonl', 'h599.json')}})
    for key, mode, widths in MATRIX:
        for width in widths:
            name = _name(key, mode, width)
            print('executing', name, flush=True)
            _issue(inputs, programs, out / name, workload['lanes'][key], mode, width)
    exact(ids, evidence.programs({k: p.resolve(strict=True) for k, p in programs.items()}), 'binary drift')
    result = check(inputs, products, out)
    identity.dump(out / 'comparison.json', result)
    return result


def _dispatch(plan, attempt, schedule, width):
    """The actual wave is determined by the source and logical stop, not the trace.

    This reader covers the successful exchanges and ordinary refusal histories.
    An interrupted provider is a separate, explicitly censored fault experiment.
    """
    jobs = plan['jobs']
    by_family = {'legacy': 'legacyV7', 'pq': 'pqV7', 'old': 'oldScript',
                 'shielded': 'shielded', 'recovery': 'recovery'}
    records = {**attempt.get('transparent', {}), **{k: attempt.get(k, []) for k in ('old', 'shielded', 'recovery')}}
    tasks = iter(schedule['tasks'])
    task = next(tasks, None)
    for family, kind in by_family.items():
        members = jobs[kind]
        n = len(records.get(family, ()))
        count = min(len(members), ((n + width - 1) // width) * width)
        for source in islice(members, count):
            require(task is not None and task['family'] == family, 'missing or extra wave member')
            current, task = task, next(tasks, None)
            exact([current['occurrence'], current['input']], [source['occurrence'], source.get('index', 0)],
                  'scheduled foreign input')
            if not current['speculative']:
                continue
            # The retained failing H601 has a second legacy input after the
            # first logical negative. Its private receipt is not a consensus log.
            require(family == 'legacy', 'unqualified speculative family')
            env = dict(unlock=source['script'], lock=source['coin']['script'], inputIndex=source['index'],
                       **{k: source[k] for k in ('lockTime', 'sequence', 'outputCount', 'message')})
            answer = legacy.execute(env)
            exact(current['extra'], dict(occurrence=source['occurrence'], index=source['index'],
                  **{k: env[k] for k in ('unlock', 'lock', 'lockTime', 'sequence', 'message')},
                  events=answer['events'], outcome=answer['status']), 'speculative script or message')
            exact(current['status'], 'ok' if answer['status'] == 'ok' else 'rejected', 'speculative result')
    require(task is None, 'missing or extra wave member')


def _pair(lane, serial, folder, width):
    a0, b0 = logical_file(serial / '0.json'), logical_file(folder / '0.json')
    compare(a0, b0, a0['session'], b0['session'])
    rows = []
    for i, step in enumerate(lane['steps'], 1):
        a, b = (logical_file(path / f'{i}.json') for path in (serial, folder))
        qa, qb = [load(path / f'{i}.request.json') for path in (serial, folder)]
        compare(qa, qb, a0['session'], b0['session'])
        row = {'case': step['case'], 'status': a['status'], 'reason': a['reason'], 'generation': a['generation'],
               'state': canonical_sha(a['observed'], lf=False), 'attempts': []}
        for s, p, frame in zip(a['attempts'], b['attempts'], qa['blocks'], strict=True):
            require('parallel' not in s, 'serial dispatched')
            record = {'generation': p['generation'], 'charges': p.get('charges'), 'stages': p['stages']}
            if 'scope' in p:
                record['schedule'] = check_schedule(p, width)
                schedule = p['parallel']
                projection = model.project(frame, a0['observed'], s)
                _dispatch(projection['plan'], p, schedule, width)
                record.update(roles=projection['instances'], observed=projection['observed']['callsByPrimitive'],
                              models=projection['costComparison'], source=projection['plan']['binding']['sourceSha256'])
            else:
                require('parallel' not in p, 'preflight dispatched')
            row['attempts'].append(record)
        compare(a, b, a0['session'], b0['session'], ignore_parallel=True)
        rows.append(row)
        a0, b0 = a, b
    return rows


def check(inputs, products, out, *, issued_contract=None):
    workload = workloads(inputs, products)
    exact(load(out / 'workload.json'), workload, 'workload omitted or changed')
    record = load(out / 'identity.json')
    exact(record['workload'], canonical_hash(workload), 'run workload')
    exact(record['specification'], _specification(issued_contract), 'selected profile and contract')
    exact(record['execution'], {'matrix': json.loads(json.dumps(MATRIX)),
          'order': 'legacy/pq/old/check/bundles/recovery/authorize',
          'dispatch': 'drained waves; no queue, no retry', 'fallback': 'serial explicit only'}, 'strategy matrix')
    ids = record['realization']
    exact(set(ids), set(ROLES), 'missing provider role')
    exact(record['prefix'], {f: identity.info(inputs / 'Prefix-complete' / f)
                             for f in ('initialize.jsonl', 'advance.jsonl', 'h599.json')}, 'historical source')
    sessions, overlap = {}, 0
    for key, mode, widths in MATRIX:
        lane = workload['lanes'][key]
        for width in widths:
            name = _name(key, mode, width)
            folder = out / name
            summary = acceptance.check(inputs, lane, ids, mode, folder, workers=width)
            timing = load(folder / 'timing.json')
            require(len(timing['warmRoundTripsNs']) == len(lane['steps']) and
                    all(type(n) is int and n > 0 for n in [timing['coldBootNs'], *timing['warmRoundTripsNs']]),
                    'timing sample inventory')
            sessions[name] = {'observations': summary, 'timing': timing, 'process': load(folder / 'result.json')}
            if width is None:
                serial, expected = folder, summary
            else:
                exact(expected, summary, 'semantic status or costs')
                rows = _pair(lane, serial, folder, width)
                sessions[name]['pairs'] = rows
                overlap = max([overlap] + [a['schedule']['maxLive'] for r in rows for a in r['attempts'] if 'schedule' in a])
    require(overlap >= 2, 'no independent jobs overlapped')
    result = {'sessions': sessions, 'maximumObservedLive': overlap, 'origin': 'configured_checkpoint_origin',
              'scope': 'real individual providers; task overlap is not CPU utilization or throughput'}
    if (out / 'comparison.json').exists():
        exact(load(out / 'comparison.json'), result, 'retained comparison')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='operation', required=True)
    for op in ('run', 'check'):
        cmd = sub.add_parser(op)
        if op == 'check':
            cmd.add_argument('--issued-contract', type=Path, help='historical contract bytes, not a new selection')
        for field in ('inputs', 'products', 'out', *(ROLES if op == 'run' else ())):
            cmd.add_argument('--' + field, type=Path, required=True)
    args = parser.parse_args()
    if args.operation == 'run':
        data = run(args.inputs, args.products, {k: getattr(args, k) for k in ROLES}, args.out)
    else:
        data = check(args.inputs, args.products, args.out, issued_contract=args.issued_contract)
    print(json.dumps({'checked': list(data['sessions']), 'maxLive': data['maximumObservedLive']}))


if __name__ == '__main__':
    main()
