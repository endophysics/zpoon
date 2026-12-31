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
import nu8_parallel_model as demand
from nu8_parallel_schedule import MARKS, check_schedule
from bonsai_session import Session
from nu8_reports import array, canonical_sha, captured, iter_wire
from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, HistorySource
from review_transport import digest, require
from v7_state_tree_reference import Trees, _hex, _module, verify_runtime_trace

ROOT = Path(__file__).resolve().parents[1]
# Import the same independent RedPallas source/message/receipt checker as the
# individual-signature lane, not the worker's local verifier.
sys.path.insert(0, str(ROOT / 'tools' / 'redpallas'))
from nu8_route_compare import compare_attempt, header, wire
from nu8_route_inputs import ROLE_LAYOUT, file_info, new_cases, program

RETAINED = ('h600', 'h601', 'h602', 'h603-v7')
FUNDED = ('live-h600', 'live-h601', 'live-h602', 'live-h603')
DISABLED = ('live-h603-mixed', 'live-h604-continuation')
POSITIVE = ['admitted', 'prepared', 'planned', 'collected', 'authorized', 'built', 'constructed']
FORMAT = 'nu8-protocol-sinsemilla-v1'


def load(path):
    return json.loads(path.read_bytes())


def save(path, value):
    with path.open('xb') as f:
        for data in iter_wire(value):
            f.write(data)


def meta(state):
    return state['historical']['snapshot'][0]['state']


def exact(actual, expected, label):
    projection._eq(label, actual, expected)


def historical_state(state, prior):
    """The retained cut embeds *all* legacy coins, not just the historical projection."""
    exact(state['entries'], [projection._typed_legacy(c) for _, c in prior['maps']['utxos']],
          'initial typed inventory')
    exact({k:v for k,v in state.items() if k != 'entries'},
          dict(historical=prior, fdldf=0, decision=projection.DECISION, nu8Activation=600,
               stop=prior['profile']['consensus'].get('nu8Stop')), 'historical state and deployment')


def active_report(reply, funded=False):
    height = meta(reply['observed'])['height']
    exact((reply['height'],reply['phase'],reply['basis'],reply['announced']),
          (height,'modern' if height >= 600 else 'historical','funded-history' if funded else 'historical',None),
          'active acceptance report')


def selected_trace(attempt):
    require(attempt['actionMode'] == 'local-sinsemilla', 'wrong Action mode')
    local = attempt['action']
    require(local and all(row.get('source') == 'local-sinsemilla' for row in local),
            'local compression not observed')
    return [{k: v for k, v in row.items() if k != 'source'} for row in local]


def verify_tree_trace(oracle, trace, operations, **owner):
    """Supply only this attempt's independent primitive inputs to the retained reader."""
    pool = operations[0][0]
    mod = _module(pool)
    kind = 'sapling' if pool == 'sapling' else 'sinsemilla'
    records = {}
    if array(trace):
        for row in trace:
            request = row.get('request') if isinstance(row, dict) else None
            if not isinstance(request, dict):
                continue
            level = request.get('level')
            if type(level) is not int or not 0 <= level < 32:
                continue
            left, right = request.get('left'), request.get('right')
            try:
                key = kind, level, mod.read_node(_hex(left)), mod.read_node(_hex(right))
            except (TypeError, ValueError):
                # The retained schedule reader owns the request diagnostic.
                continue
            if key in records:
                continue
            if key not in oracle._values:
                if oracle.executable is None:
                    continue
                oracle._compress(pool, level, key[2], key[3])
            records[key] = dict(primitive=kind, level=level, left=left, right=right,
                                result=oracle._values[key])
    verify_runtime_trace(trace, operations, transcript=list(records.values()), **owner)


def independent_receipts(attempt, expected):
    def operands(receipt):
        request = receipt['request']
        return request['pool'], int(request['scope']['ordinal']), request['bundle'], receipt['derived'], receipt['calls']
    exact(sorted(operands(row['response']) for row in attempt['shielded']),
          sorted(map(operands, expected)), 'independently issued proof and signature operands')


def _authorization_shape(attempt, raw, generation, width, refusal):
    exact(attempt.get('equihash'), {'request': {'job': generation, 'n': 200, 'k': 9, 'raw': raw[:1487].hex()},
                                   'valid': True}, 'Equihash request and verdict')
    fields = {'generation','height','parent','profile','receivedAt','scope','revision','resolution','equihash',
              'stages','status','actionMode','sapling','action','treeJob','old','transparent','shielded',
              'redpallas','deferred','fdldf'}
    if width is not None:
        fields.add('parallel')
    if refusal != 'shielded association':
        fields.add('recovery')
    if refusal:
        fields.add('reason')
        stages = POSITIVE[:3]
        if refusal == 'shielded concrete correspondence':
            stages.append('injected:messages')
        exact((attempt.get('reason'),attempt['sapling'],attempt['action']), (refusal,[],[]),
              'preauthorization refusal entered note work')
    else:
        fields.add('history')
        late = attempt['status'] == 'operational'
        fields.add('reason' if late else 'charges')
        stages = POSITIVE + (['comparison:late'] if late else [])
    exact(set(attempt),fields,'authorization stage fields')
    exact((attempt['stages'],attempt['actionMode'],attempt['revision']),
          (stages,'local-sinsemilla','a2273ec795575a5d2e509fedec37b771c610b598'), 'authorization stage prefix')


def source_authorization(before, raw, received_at, attempt, *, session, generation, job, width, original=None,
                         refusal=None):
    """Reconstruct complete source demand at the actual predecessor.

    The registered attempt lanes reach every collected job, even when the
    later local signature or comparison gate refuses. For intercepted native
    packets, ``original`` is the physically recorded reply before intervention.
    """
    exact((attempt['generation'],attempt['treeJob']), (generation,job), 'allocated modern generation and tree job')
    exact(attempt['scope']['session'], session, 'outer checker session')
    _authorization_shape(attempt,raw,generation,width,refusal)
    plan = demand.plan({'sourceHex': raw.hex(), 'receivedAt': received_at}, before)
    require(plan['inventoryComplete'], f'incomplete original demand: {plan["sourceProblem"]}')
    owner = demand._owner(plan, attempt)
    rows = attempt['shielded'] if original is None else original
    exact(len(rows), len(plan['jobs']['shielded']), 'complete original shielded receipt inventory')
    source_attempt = attempt if original is None else {**attempt,'shielded':rows}
    paths = demand._paths(plan, source_attempt, owner, raw, completed=True)
    require(all(p['state'] == 'observed' for p in paths.values()), 'complete original native call observations')
    if width is None:
        require('parallel' not in attempt, 'serial attempt entered the isolated scheduler')
        return
    summary = check_schedule(attempt,width)
    exact([mark for mark,_ in attempt['parallel']['stages']],MARKS,'complete entered collector stages')
    require(not summary['speculativeTasks'], 'extra task outside the complete original jobs')
    return summary


def tree_and_cache(oracle, before, raw, received_at, attempt, prior, *, session, generation, job, width,
                   late=False, exchanges=None):
    """Use independently parsed original authorization, commitments and retained frontier."""
    source_authorization(before,raw,received_at,attempt,session=session,generation=generation,job=job,width=width)
    parsed = projection._parsed(raw)
    effects, counts = projection._note_effects(parsed)
    current = meta(before)
    prior_trees = projection._pool_trees(current)
    child = {p: oracle.append(p, prior_trees[p], effects[p]['leaves']) for p in projection.POOLS}
    expected = [(p, prior_trees[p], effects[p]['leaves'], child[p]) for p in projection.POOLS]
    local = selected_trace(attempt)
    context = dict(job=job, candidate=header(raw), parent=current['tip'], raw_sha256=sha256(raw).hexdigest())
    verify_tree_trace(oracle, attempt['sapling'], expected[:1], **context)
    verify_tree_trace(oracle, local, expected[1:], **context)
    epoch = HistoryEpoch(3, projection.BRANCH)
    source = HistorySource(bytes.fromhex(header(raw))[::-1], raw[100:108], tuple(counts), (0, 0))
    frontier = prior.append(source.leaf(current['height'] + 1,
                tuple(bytes.fromhex(child[p]['root']) for p in projection.POOLS), epoch))
    cache = frontier.cache()
    exact(attempt['history'], {'root': cache['root'], 'branch': cache['branchId'],
                               'nodes': cache['nodeCount'], 'leaves': cache['leafCount']}, 'local roots in MMR')
    roles = compare_attempt(attempt, raw, received_at, generation, exchanges, enabled=True,
                            expected='operational' if late else 'ok', postconstruction=late)
    return parsed, effects, child, frontier, roles


def cases(inputs, mode, fresh, pin):
    prefix = FUNDED if mode == 'funded' else FUNDED[:3] if mode == 'disabled' else RETAINED[:3]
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
    if mode == 'disabled':
        require(fresh is not None and pin is not None and digest(fresh / 'manifest.json') == pin,
                'bind the genuine disabled-output manifest')
        fixture = load(fresh / 'manifest.json')
        exact(file_info(fresh / 'native.json'), fixture['evidence']['native.json'], 'disabled native issuer')
        for name in DISABLED:
            witness = fixture['cases'][name]
            raw = (fresh / witness['file']).read_bytes()
            exact((header(raw), sha256(raw).hexdigest()), (witness['tip'], witness['sha256']), 'disabled original')
            result[name] = {'frame': {'sourceHex': raw.hex(), 'receivedAt': witness['receivedAt']},
                            'tip': witness['tip'], 'height': witness['height'], 'history': witness['historyChild']}
        result[DISABLED[0]]['native'] = load(fresh / 'native.json')
    return result


def setup(out, args):
    funded = args.mode in ('funded', 'disabled')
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
    if args.mode == 'disabled':
        (out / 'disabled.json').write_bytes((args.fresh / 'manifest.json').read_bytes())
    save(out / 'cases.json', frames)
    (out / 'parent.json').write_bytes((prefix / 'h599.json').read_bytes())
    return identity, providers, frames, cmd


def checks(out, attempt, oracle, identity, cases):
    """Single causal script for a running worker and a detached tape."""
    disabled = identity['mode'] == 'disabled'
    funded = identity['mode'] in ('funded', 'disabled')
    witness = None
    if disabled:
        manifest = out / 'disabled.json'
        exact(digest(manifest), identity['fixtureManifest'], 'disabled-output issuer identity')
        witness = load(manifest)
        native = cases[DISABLED[0]]['native']
        exact(sha256(wire(native)).hexdigest(), witness['evidence']['native.json']['sha256'], 'disabled native observations')
        for name in DISABLED:
            frame = cases[name]['frame']
            w = witness['cases'][name]
            exact((sha256(bytes.fromhex(frame['sourceHex'])).hexdigest(), frame['receivedAt']),
                  (w['sha256'], w['receivedAt']), 'disabled signed original and reception clock')
    before = attempt()
    require(before['status'] == 'initialized' and before['height'] == 599, 'missing replayed prefix')
    head = deepcopy(load(out / 'parent.json')['state'])
    if not funded:
        head['profile']['consensus']['activations']['nu8'] = 600
    historical_state(before['observed'],head)
    active_report(before,funded)
    exact((before['issued'],before['attempts'],before['progress'],before['reason']), ([],[],0,''), 'initial report')
    epoch = HistoryEpoch(3, projection.BRANCH)
    frontier = HistoryFrontier(epoch)
    installed, records = [], {}
    session = before['session']
    exact(before['generation'],0,'initial acceptance generation')
    issued = []
    tree_jobs = 0
    widths = identity['width']

    def step(name, compare=True, late=False, negative=False, detach=0):
        nonlocal before, frontier, issued, tree_jobs
        frame = cases[name]['frame']
        raw = bytes.fromhex(frame['sourceHex'])
        generation = before['generation']
        req = dict(op='switch', session=session, generation=generation,
                   detach=issued[:detach], blocks=[frame])
        next_ = attempt(req)
        active_report(next_,funded)
        exact((next_['session'], next_['generation']), (session,generation + 1), 'new owner')
        a, = next_['attempts']
        tree_jobs += 1
        owner = dict(session=session,generation=generation,job=tree_jobs,width=widths)
        if 'native' in cases[name]:
            independent_receipts(a, cases[name]['native'])
        work_before, work_frontier = ((installed[len(installed) - 1 - detach][1:]) if detach else
                                       (before['observed'], frontier))
        if negative:
            source_authorization(work_before,raw,frame['receivedAt'],a,refusal='RedPallas signature',**owner)
            exact((next_['status'], next_['reason']), ('rejected', 'RedPallas signature'), 'outer signature refusal')
            compare_attempt(a, raw, frame['receivedAt'], req['generation'], enabled=True, expected='rejected',
                            failed_site=cases[name]['failure'])
        else:
            parsed, events, trees, cache, roles = tree_and_cache(oracle,work_before,raw,frame['receivedAt'],
                                                               a,work_frontier,**owner,late=late)
            if compare:
                exact((next_['status'],next_['reason'],next_['progress']), ('ok','',1), f'{name}: checked child not issued')
                projection.check_child(out, work_before, next_['observed'], name, raw, a['height'], cache.cache(),
                                       parsed=parsed, child_trees=trees)
                if 'history' in cases[name] and cases[name]['history'] is not None:
                    exact(cache.cache()['root'], cases[name]['history'], 'independently issued source root')
                if disabled and name in DISABLED:
                    w = witness['cases'][name]
                    exact((a['height'],a['parent'],header(raw),events,{p: r['root'] for p,r in trees.items()}),
                          (w['height'],w['parent'],w['tip'],w['effects'],w['treeRoots']), 'disabled issuance readback')
                    if name == DISABLED[0]:
                        donor = parsed['occurrences'][1]
                        orchard = projection._modern_pools(projection._source(bytes.fromhex(donor['rawHex'])))[1]
                        exact(orchard['flags'][2], '01', 'original spends-enabled outputs-disabled flags')
                        cmx = events['orchard']['leaves']
                        require(len(set(cmx)) == len(cmx) == 2, 'distinct disabled-output commitments')
                        roots = projection._pool_trees(meta(work_before))
                        exact(trees['orchard']['count'], roots['orchard']['count'] + 2, 'disabled leaves installed')
                        require(trees['orchard']['root'] != roots['orchard']['root'], 'disabled root unchanged')
                        selected = [r for r in roles['redpallas'] if r['pool'] == 'orchard']
                        exact([(r['transaction'],r['index'],r['accepted']) for r in selected],
                              [(1,0,True),(1,1,True),(1,None,True)], 'disabled original signature and binding')
                if detach:
                    del installed[-detach:]
                installed.append((name,next_['observed'],cache))
                frontier = cache
                issued = [generation,*issued[detach:]]
            records[name + ('-late' if late else '')] = {'outcome': a['status'], 'height': a['height'],
                'state': canonical_sha(next_['observed']), 'roles': roles,
                'leaves': {k: len(v['leaves']) for k, v in events.items()},
                'mmr': cache.cache()['root'], 'rounds': len(a['action'])}
        exact(next_['issued'],issued,'complete successful issuance and retained ancestry')
        if late or negative:
            exact((next_['observed'],next_['progress']),(before['observed'],0),'failed attempt changed published state')
        if late:
            exact((next_['status'], next_['reason'], a['status'], a['reason'], a['stages'][-1]),
                  ('operational','late comparison unavailable','operational','late comparison unavailable','comparison:late'),
                  'late outer and inner refusal after construction')
        before = next_

    for name in FUNDED[:3] if disabled else FUNDED if funded else RETAINED[:3]:
        if identity['late'] and name == 'h602':
            step(name, compare=False, late=True)
            stale = attempt(dict(op='switch', session=before['session'], generation=before['generation'] - 1,
                                 detach=[], blocks=[cases[name]['frame']]))
            active_report(stale,funded)
            exact((stale['status'],stale['reason'],stale['attempts'],stale['observed'],stale['generation'],
                   stale['issued'],stale['session'],stale['progress']),
                  ('stale','session/generation',[],before['observed'],before['generation'],issued,session,0),
                  'retired generation went live')
        step(name)
    if identity['mode'] == 'mixed':
        step('action-repeated', negative=True)
        step('mixed')
        step('successor')
        step('replacement', detach=2)
        step('replacement-successor')
    elif disabled:
        for name in DISABLED:
            step(name)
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
            return child.exchange_json(req, capture=requests)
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
        reports = captured(rs)
        def attempt(req=None):
            if req is not None:
                exact(next(qs), wire(req), 'detached original request')
            return next(reports).body
        result = checks(out, attempt, oracle, identity, load(out / 'cases.json'))
        require(not qs.read(1) and next(reports, None) is None, 'surplus end of causal tape')
    exact(wire(result), wire(load(out / 'readback.json')), 'detached state and trace readback')
    print(json.dumps({'entrypoint': 'acceptance', 'mode': identity['mode'], 'states': list(result),
                      'width': identity['width'], 'revision': identity['revision']}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest='operation', required=True)
    runner = actions.add_parser('run')
    for path in ('out', 'inputs', 'providers', 'worker'):
        runner.add_argument('--' + path, type=Path, required=True)
    runner.add_argument('--mode', choices=('retained', 'mixed', 'funded', 'disabled'), required=True)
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
        require(not args.late or args.mode == 'retained', 'late control needs the retained H602 case')
        issue(args)
    else:
        read(args.out)


if __name__ == '__main__':
    main()
