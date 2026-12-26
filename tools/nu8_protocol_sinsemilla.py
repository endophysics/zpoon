#!/usr/bin/env python3
"""Issue or reconsume NU8 protocol-Sinsemilla acceptance observations.

The local replies are never used as expected nodes. A separately built native
compressor serves an interval-tree oracle; detached mode uses its exact saved
transcript and reads the original source again. No binaries are copied.
"""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys

import nu8_acceptance_projection as projection
from bonsai_session import Session
from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, HistorySource
from review_transport import digest, require
from v7_state_tree_reference import Trees, verify_runtime_trace

ROOT = Path(__file__).resolve().parents[1]
# Import the same independent RedPallas source/message/receipt checker as the
# individual-signature lane, not the worker's local verifier.
sys.path.insert(0, str(ROOT / 'tools' / 'redpallas'))
from nu8_route_compare import compare_attempt, header, wire
from nu8_route_inputs import ROLE_LAYOUT, file_info, new_cases, program

RETAINED = ('h600', 'h601', 'h602', 'h603-v7')
FUNDED = ('live-h600', 'live-h601', 'live-h602', 'live-h603')
POSITIVE = ['admitted', 'prepared', 'planned', 'collected', 'authorized', 'built', 'constructed']
FORMAT = 'nu8-protocol-sinsemilla-v1'


def load(path):
    return json.loads(path.read_bytes())


def save(path, value):
    with path.open('xb') as f:
        f.write(wire(value))


def meta(state):
    return state['historical']['snapshot'][0]['state']


def exact(actual, expected, label):
    projection._eq(label, actual, expected)


def selected_trace(attempt):
    require(attempt['actionMode'] == 'local-sinsemilla', 'wrong Action mode')
    local = attempt['action']
    require(local and all(row.get('source') == 'local-sinsemilla' for row in local),
            'local compression not observed')
    return [{k: v for k, v in row.items() if k != 'source'} for row in local]


def independent_receipts(attempt, expected):
    def operands(receipt):
        request = receipt['request']
        return request['pool'], int(request['scope']['ordinal']), request['bundle'], receipt['derived'], receipt['calls']
    exact(sorted(operands(row['response']) for row in attempt['shielded']),
          sorted(map(operands, expected)), 'independently issued proof and signature operands')

def tree_and_cache(oracle, before, raw, attempt, prior, parallel=None, *, late=False):
    """Use independently parsed original commitments and the retained frontier."""
    parsed = projection._parsed(raw)
    effects, counts = projection._note_effects(parsed)
    current = meta(before)
    prior_trees = projection._pool_trees(current)
    child = {p: oracle.append(p, prior_trees[p], effects[p]['leaves']) for p in projection.POOLS}
    expected = [(p, prior_trees[p], effects[p]['leaves'], child[p]) for p in projection.POOLS]
    local = selected_trace(attempt)
    if oracle.executable is not None:
        # The bounded staged plan walks all shared padding levels, including
        # levels not needed by a nonempty parent's independent interval model.
        oracle.record_runtime_inputs(attempt['sapling'] + local)
    context = dict(job=attempt['treeJob'], candidate=header(raw), parent=current['tip'],
                   raw_sha256=sha256(raw).hexdigest(), transcript=oracle.export())
    verify_runtime_trace(attempt['sapling'], expected[:1], **context)
    verify_runtime_trace(local, expected[1:], **context)
    epoch = HistoryEpoch(3, projection.BRANCH)
    source = HistorySource(bytes.fromhex(header(raw))[::-1], raw[100:108], tuple(counts), (0, 0))
    frontier = prior.append(source.leaf(current['height'] + 1,
                tuple(bytes.fromhex(child[p]['root']) for p in projection.POOLS), epoch))
    cache = frontier.cache()
    exact(attempt['history'], {'root': cache['root'], 'branch': cache['branchId'],
                               'nodes': cache['nodeCount'], 'leaves': cache['leafCount']}, 'local roots in MMR')
    require(attempt['stages'][:len(POSITIVE)] == POSITIVE, 'wrong construction barrier')
    roles = compare_attempt(attempt, raw, attempt['receivedAt'], attempt['generation'], enabled=True,
                            expected='operational' if late else 'ok', postconstruction=late)
    if parallel is None:
        require('parallel' not in attempt, 'serial attempt entered the isolated scheduler')
    else:
        jobs = attempt['parallel']
        exact((jobs['session'], jobs['generation'], jobs['workers']),
              (attempt['scope']['session'], attempt['generation'], parallel), 'isolated worker ownership/width')
    return parsed, effects, child, frontier, roles


def cases(inputs, mode, fresh, pin):
    prefix = FUNDED if mode == 'funded' else RETAINED[:3]
    more = ('h603-v7',) if mode == 'retained' else ()
    result = {}
    for height, name in enumerate((*prefix, *more), 600):
        raw = (inputs / 'MixedFixtures' / (name + '.raw')).read_bytes()
        result[name] = {'frame': {'sourceHex': raw.hex(), 'receivedAt': int.from_bytes(raw[100:104], 'little')},
                        'tip': header(raw), 'height': height}
    if mode == 'mixed':
        require(fresh is not None and pin is not None, 'bind the genuine fresh manifest')
        result, _ = new_cases(fresh, result, pin)
        wanted = (*prefix, 'mixed', 'successor', 'replacement', 'replacement-successor', 'action-repeated')
        result = {name: {k: v for k, v in result[name].items() if k in ('frame', 'native', 'history', 'failure')}
                  for name in wanted}
    return result


def setup(out, args):
    funded = args.mode == 'funded'
    basis = 'LivePrefix' if funded else 'Prefix-complete'
    profile = projection.LIVE_PROFILE if funded else ROOT / 'profiles/configured-regtest-nu7.json'
    prefix = args.inputs / basis
    providers = {k: args.providers / f'target-{slot}' / 'release' / exe for k, (slot, exe) in ROLE_LAYOUT.items()}
    binaries = {k: program(v) for k, v in providers.items()}
    lock = ROOT / 'crates/bonsai-native/Cargo.lock'
    frames = cases(args.inputs, args.mode, args.fresh, args.manifest_sha256)
    late = ['historical', '2:late'] if args.late else []
    options = ([] if args.width is None else ['--parallel', str(args.width)]) + ['--local-sinsemilla']
    if args.bonsai:
        options += ['--local-bonsai']
    if not funded:
        options += ['--legacy-h600']
    cmd = [str(args.worker), *late, *options, str(profile), str(prefix / 'initialize.jsonl'),
           str(prefix / 'advance.jsonl'), *(str(providers[k]) for k in ('sha', 'blake', 'native', 'pq')),
           binaries['pq']['sha256'], digest(lock), str(providers['shielded'])]
    identity = {'schema': FORMAT, 'revision': args.revision, 'mode': args.mode, 'late': args.late,
                'options': late + options, 'width': args.width, 'worker': program(args.worker), 'programs': binaries,
                'inputs': {k: file_info(v) for k, v in {'profile': profile, 'initialize': prefix / 'initialize.jsonl',
                    'advance': prefix / 'advance.jsonl', 'parent': prefix / 'h599.json', 'bonsaiLock': lock}.items()},
                'fixtureManifest': args.manifest_sha256}
    save(out / 'identity.json', identity)
    save(out / 'cases.json', frames)
    (out / 'parent.json').write_bytes((prefix / 'h599.json').read_bytes())
    return identity, providers, frames, cmd


def checks(out, attempt, oracle, identity, cases):
    """Single causal script for a running worker and a detached tape."""
    funded = identity['mode'] == 'funded'
    before = attempt()
    require(before['status'] == 'initialized' and before['height'] == 599, 'missing replayed prefix')
    head = deepcopy(load(out / 'parent.json')['state'])
    if not funded:
        head['profile']['consensus']['activations']['nu8'] = 600
    exact(before['observed']['historical'], head, 'complete initial parent')
    exact(before['observed']['entries'], [projection._typed_legacy(c) for _, c in head['maps']['utxos']],
          'initial typed inventory')
    require(before['observed']['fdldf'] == 0 and before['issued'] == [], 'initial funding and handles')
    epoch = HistoryEpoch(3, projection.BRANCH)
    frontier = HistoryFrontier(epoch)
    installed, records = [], {}
    widths = identity['width']

    def step(name, compare=True, late=False, negative=False, detach=0):
        nonlocal before, frontier
        frame = cases[name]['frame']
        raw = bytes.fromhex(frame['sourceHex'])
        req = dict(op='switch', session=before['session'], generation=before['generation'],
                   detach=before['issued'][:detach], blocks=[frame])
        next_ = attempt(req)
        exact((next_['session'], next_['generation']), (before['session'], before['generation'] + 1), 'new owner')
        a, = next_['attempts']
        exact((a['generation'], a['receivedAt']), (req['generation'], frame['receivedAt']), 'source owner')
        if 'native' in cases[name]:
            independent_receipts(a, cases[name]['native'])
        work_before, work_frontier = ((installed[len(installed) - 1 - detach][1:]) if detach else
                                       (before['observed'], frontier))
        if negative:
            require(a['status'] == 'rejected' and not a['action'] and 'authorized' not in a['stages'],
                    'source-negative Action advanced to compression')
            compare_attempt(a, raw, frame['receivedAt'], req['generation'], enabled=True, expected='rejected',
                            failed_site=cases[name]['failure'])
        else:
            parsed, events, trees, cache, roles = tree_and_cache(oracle, work_before, raw, a, work_frontier, widths,
                                                               late=late)
            if compare:
                require(a['status'] == 'ok' and next_['status'] == 'ok' and next_['progress'] == 1,
                        f'{name}: checked child not issued')
                projection.check_child(out, work_before, next_['observed'], name, raw, a['height'], cache.cache(),
                                       parsed=parsed, child_trees=trees)
                if 'history' in cases[name] and cases[name]['history'] is not None:
                    exact(cache.cache()['root'], cases[name]['history'], 'independently issued source root')
                if detach:
                    del installed[-detach:]
                installed.append((name,next_['observed'],cache))
                frontier = cache
            records[name + ('-late' if late else '')] = {'outcome': a['status'], 'height': a['height'],
                'state': sha256(wire(next_['observed'])).hexdigest(), 'roles': roles,
                'leaves': {k: len(v['leaves']) for k, v in events.items()},
                'mmr': cache.cache()['root'], 'rounds': len(a['action'])}
        if late or negative:
            exact((next_['observed'], next_['issued'], next_['progress']),
                  (before['observed'], before['issued'], 0), 'failed attempt mutated published state or history')
        if late:
            require(a['status'] == 'operational' and a['stages'][-1] == 'comparison:late', 'late failure did not enter')
        before = next_

    for name in FUNDED if funded else RETAINED[:3]:
        if identity['late'] and name == 'h602':
            step(name, compare=False, late=True)
            stale = attempt(dict(op='switch', session=before['session'], generation=before['generation'] - 1,
                                 detach=[], blocks=[cases[name]['frame']]))
            exact((stale['status'], stale['attempts'], stale['observed'], stale['generation']),
                  ('stale', [], before['observed'], before['generation']), 'retired generation went live')
        step(name)
    if identity['mode'] == 'mixed':
        step('action-repeated', negative=True)
        step('mixed')
        step('successor')
        step('replacement', detach=2)
        step('replacement-successor')
    elif not funded:
        step('h603-v7')
    return records


def issue(args):
    out = args.out.resolve()
    out.mkdir()
    identity, providers, source, cmd = setup(out, args)
    with Session(cmd, cwd=ROOT, timeout=args.timeout, step_timeout=args.timeout,
                 stdout_path=out / 'stdout.jsonl', stderr_path=out / 'stderr') as child, \
         (out / 'requests.jsonl').open('xb') as requests, Trees(providers['native']) as oracle:
        def attempt(req=None):
            if req is None:
                return child.receive()
            row = wire(req)
            requests.write(row)
            requests.flush()
            return child.exchange(row)
        result = checks(out, attempt, oracle, identity, source)
        child.finish()
        save(out / 'compressions.json', oracle.export())
    save(out / 'readback.json', result)
    save(out / 'seal.json', {p.name: file_info(p) for p in sorted(out.iterdir())})


def read(out):
    seal = load(out / 'seal.json')
    exact({p.name: file_info(p) for p in sorted(out.iterdir()) if p.name != 'seal.json'}, seal, 'campaign members')
    identity = load(out / 'identity.json')
    require(identity['schema'] == FORMAT, 'foreign evidence schema')
    exact(file_info(out / 'parent.json'), identity['inputs']['parent'], 'independent parent observation')
    with (out / 'requests.jsonl').open('rb') as qs, (out / 'stdout.jsonl').open('rb') as rs, \
         Trees(transcript=load(out / 'compressions.json')) as oracle:
        def attempt(req=None):
            if req is not None:
                exact(next(qs), wire(req), 'detached original request')
            return json.loads(next(rs))
        result = checks(out, attempt, oracle, identity, load(out / 'cases.json'))
        require(not qs.read(1) and not rs.read(1), 'surplus end of causal tape')
    exact(wire(result), wire(load(out / 'readback.json')), 'detached state and trace readback')
    print(json.dumps({'entrypoint': 'acceptance', 'mode': identity['mode'], 'states': list(result),
                      'width': identity['width'], 'revision': identity['revision']}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest='operation', required=True)
    runner = actions.add_parser('run')
    for path in ('out', 'inputs', 'providers', 'worker'):
        runner.add_argument('--' + path, type=Path, required=True)
    runner.add_argument('--mode', choices=('retained', 'mixed', 'funded'), required=True)
    runner.add_argument('--revision', required=True)
    runner.add_argument('--width', type=int, choices=range(1,9))
    runner.add_argument('--bonsai', action='store_true')
    runner.add_argument('--fresh', type=Path)
    runner.add_argument('--manifest-sha256')
    runner.add_argument('--late', action='store_true', help='use nu8_acceptance_controls late-MMR lane')
    runner.add_argument('--timeout', type=float, default=900)
    reader = actions.add_parser('read')
    reader.add_argument('out', type=Path)
    args = parser.parse_args()
    if args.operation == 'run':
        require(not args.late or args.mode != 'funded', 'late control needs the retained H602 case')
        issue(args)
    else:
        read(args.out)


if __name__ == '__main__':
    main()
