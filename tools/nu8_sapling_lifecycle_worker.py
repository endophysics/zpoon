#!/usr/bin/env python3
"""Capture/reconsume original NU8 selection commands without witness transport."""
import argparse
import json
import os
from pathlib import Path

from bonsai_session import Session
from nu8_reports import report_file
from nu8_funded_prefix_mine import decode
import nu8_acceptance_projection as projection
import nu8_parallel_model as demand
from nu8_redjubjub_read import independent, sapling_calls
from nu8_sapling_lifecycle_issue import BASELINE_CASES, FIRST, HEALTHY, HISTORICAL, NEXT, REPEAT, ROOT, SUFFIX, V4, load, save
from nu8_sapling_lifecycle_reference import frame, header, need, reverse, same, sha, wire
import nu8_shielded_fixtures as shielded
from nu8_route_inputs import ROLE_LAYOUT, program

STAGES = ['admitted', 'prepared', 'planned', 'collected', 'authorized', 'built', 'constructed']
LOCK = Path('crates/bonsai-native/Cargo.lock')


def lines(path):
    for report in report_file(path):
        yield report.body


def meta(state):
    return state['historical']['snapshot'][0]['state']


def raw_case(inputs, name):
    return (inputs / f'{name}.raw').read_bytes()


def native_plan(raw, case, profile, *, spent=()):
    version = int(case['spans']['format'][1])
    start, stop = case['spans']['txSpan']
    ordinal = case['spans']['ordinal']
    owner = dict(transaction=ordinal, original=raw[start:stop].hex(), version=version, spent=list(spent),
                 cut=dict(height=str(case['height'])))
    b, site_calls = independent(owner, raw)
    derived, calls = sapling_calls(b)
    if site_calls is not None:
        same(calls, site_calls, 'independent V7 verification operands')
    return dict(pool='sapling', revision='Sapling', bundle=b, calls=calls), derived, dict(
        case=case['sourceSha256'], sourceSpan=[str(start), str(stop)], tip=header(raw).hex(),
        previous=raw[4:36].hex(), profile=profile, height=str(case['height']), ordinal=str(ordinal))


def compare_native(request, response, plan, derived, rejected=None):
    calls = plan['calls']
    if rejected is not None:
        need(sum((c['role'], c['index']) == rejected for c in calls) == 1, 'unique negative proof site')
        calls = [c | {'accepted': (c['role'], c['index']) != rejected} for c in calls]
    same(response, dict(request=request, derived=derived, calls=calls), 'native source-bound proof and signature call inventory')


def native_checks(inputs, transcript, executable=None):
    """Verify/consume exact primitive calls only, not a block acceptance claim."""
    expected = load(inputs / 'expected.json')
    profile = sha((inputs / 'profile.json').read_bytes())
    names = (V4,) if V4 in expected else (HISTORICAL, SUFFIX, FIRST, NEXT, REPEAT)
    def run(exchange):
        for name in names:
            raw = raw_case(inputs, name)
            plan, derived, scope = native_plan(raw, expected[name], profile)
            request = dict(scope=scope, pool='sapling', revision='Sapling', bundle=plan['bundle'])
            compare_native(request, exchange(request), plan, derived)
        return {'cases': list(names), 'scope': 'original proof/key/message verification; not admission'}
    if executable is None:
        tape = iter(lines(transcript))
        def exchange(req):
            row = next(tape)
            same(row['request'], req, 'original native request')
            return row['response']
        result = run(exchange)
        same(next(tape, None), None, 'surplus native primitive verification')
        launch = load(transcript.with_suffix('.launch.json'))
        same((launch['cases'], launch['exit']), (result['cases'], 0), 'native capture exit and roster')
        result['verifier'] = launch['verifier']
        return result
    with transcript.open('x') as out, shielded.Factory(executable, out) as factory:
        result = run(factory.exchange)
    return result


def verify_attempt(attempt, raw, before, expected, generation, session, *, late=False):
    wanted_status = 'operational' if late else 'ok'
    same((attempt['generation'], attempt['status']), (generation, wanted_status), 'attempt owner and disposition')
    same(attempt['stages'], STAGES + (['comparison:late'] if late else []), 'attempt did not reach claimed semantic/late stage')
    same(attempt.get('reason'), 'late comparison unavailable' if late else None, 'late-failure class')
    same(attempt['equihash'], dict(request=dict(job=generation, n=200, k=9, raw=raw[:1487].hex()), valid=True), 'original Equihash call')
    planned = demand.plan(frame(raw), before)
    need(planned['inventoryComplete'], f"no original demand: {planned['sourceProblem']}")
    owner = demand._owner(planned, attempt)
    same(owner['session'], session, 'wrong selection session')
    pairs = []
    jobs = planned['jobs']['shielded']
    for n, (job, pair) in enumerate(zip(jobs, attempt['shielded'], strict=True)):
        request, response = pair['request'], pair['response']
        same(request, response['request'], 'actual native request echo')
        scope = dict(request['scope'])
        original_owner = scope.pop('owner')
        tx = planned['occurrences'][job['occurrence']]
        start, stop = tx['sourceSpan']
        same(original_owner, dict(session=session, generation=generation, block=attempt['scope']['block'],
                                  fingerprint=sha(raw), cut=planned['binding']['cut'], jobIndex=n,
                                  transaction=job['occurrence'], version=job['version'],
                                  original=raw[start:stop].hex(), spent=tx['spent']), 'complete native job owner')
        projection_request = request | {'scope': scope}
        pairs.append(dict(request=projection_request, response=response | {'request': projection_request}))
    paths = demand._paths(planned, attempt | {'shielded': pairs}, owner, raw, completed=True)
    for job in planned['jobs']['shielded']:
        result = paths[job['id']]
        same((result['state'], result['outcome']), ('observed', 'ok'), 'shielded job absent or rejected')
    expected_local = []
    for n, job in enumerate(planned['jobs']['shielded']):
        if job['pool'] != 'sapling':
            continue
        for call in paths[job['id']]['calls']:
            if call['args']['kind'] == 'signature':
                args = call['args']
                expected_local.append(dict(job=n, transaction=job['occurrence'], version=job['version'],
                    variant=0 if job['version'] == 7 else None, role=call['role'], index=call['index'],
                    key=args['key'], message=args['message'], signature=args['signature'], accepted=True, native=True))
    same(attempt.get('redjubjub'), expected_local, 'local RedJubjub occurrence, message or verdict mismatch')
    if expected:
        anchors = dict(before['historical']['maps']['saplingAnchors'])
        current_spent = dict(before['historical']['maps']['saplingNullifiers'])
        prefix = set()
        for job in jobs:
            if job['pool'] != 'sapling':
                continue
            bundle = job['bundle']
            if bundle['spends']:
                anchor = reverse(bundle['anchor'])
                same(anchors.get(anchor), anchor, 'eligible Sapling root absent before candidate')
            for s in bundle['spends']:
                key = reverse(s['nf'])
                need(key not in current_spent and key not in prefix, 'accepted candidate did not have current freshness')
                prefix.add(key)
        mmr = expected['mmr']
        same(attempt['history'], dict(root=mmr['root'], branch=mmr['branchId'], nodes=mmr['nodeCount'],
                                     leaves=mmr['leafCount']), 'same-attempt MMR installation')
        resolution = attempt['resolution']
        same((int(resolution['grossFees']), int(resolution['balances'][2])),
             (expected['fee'], expected['saplingBalance']), 'same-occurrence fee and Sapling proposal')


def anchor_registry(rows):
    roots = frozenset(key for key, _ in rows)
    same(sorted(rows), [[root, root] for root in sorted(roots)],
         'duplicate key or nonidentity value in Sapling anchor registry')
    return roots


def register_sapling_root(roots, pools):
    root = reverse(pools['sapling']['root'])
    return roots if root in roots else roots | {root}


def verify_anchors(observed, roots):
    actual = anchor_registry(observed['historical']['maps']['saplingAnchors'])
    same(actual, roots, 'installed complete Sapling anchor registry')


def same_retained(before, after, scope):
    fields = ('state', 'issued', 'height', 'tip', 'work', 'phase')
    need(before['state'] is not None and before['issued'] is not None, 'missing retained baseline')
    same(tuple(after[k] for k in fields), tuple(before[k] for k in fields), scope + ' changed retained state or issued history')


def verify_installed(observed, raw, expected, history, activation):
    state = meta(observed)
    same((observed['nu8Activation'], state['height'], state['tip']),
         (activation, expected['height'], reverse(header(raw).hex())), 'installed selected occurrence')
    same((state['saplingValueBalance'], state['nsmValueBalance']),
         (expected['saplingBalance'], expected['reserve']), 'installed Sapling and reserve accounting')
    same(projection._pool_trees(state)['sapling'], expected['sapling'], 'installed Sapling frontier/count/root')
    same(state['history'], {k: v for k, v in expected['mmr'].items() if k != 'peaks'}, 'installed history epoch/cache')
    maps = observed['historical']['maps']
    nfs = sorted(reverse(n) for n in history.nullifiers)
    same(sorted(maps['saplingNullifiers']), [[n, n] for n in nfs], 'installed complete-prefix nullifier keys and values')
    prefix_owner = dict(maps['prefix'])[expected['height']]
    same(prefix_owner, dict(height=expected['height'], blockHash=state['tip'], rawSha256=sha(raw)), 'installed original byte owner')


def schedule(inputs, exchange, *, late, primary, anchors, generation_control=False):
    """One causal request grammar for the real worker and detached readback."""
    originals = {p.stem: p.read_bytes() for p in inputs.glob('*.raw')}
    expected = load(inputs / 'expected.json')
    v4 = V4 in expected
    cut_height = expected[V4]['height'] - 1 if v4 else 599
    activation = cut_height + 1
    last = exchange()
    same((last['status'], last['height'], last['issued']), ('checked', cut_height, []),
         'original historical prefix did not replay')
    retained = last
    verify_anchors(last['state'], anchors['root'])
    states = {'root': last['state']}
    histories = {'root': primary}
    ranks = {'root': 0}
    state_file = 'retained-parent.json' if v4 else 'retained-h599.json'
    independent_root = load(inputs / state_file)['state']['snapshot'][0]['state']
    same((last['tip'], int(last['work'])), (independent_root['tip'], int(independent_root['chainWork'])),
         'checked historical state and independent chain work')
    scores = {'root': int(independent_root['chainWork'])}
    published = []
    session = last['owner'][0]

    def send(op, status, *, observe=False, **fields):
        nonlocal last
        before = last
        q = dict(op=op, owner=before['owner'], observe=observe, **fields)
        last = exchange(q)
        same(last['status'], status, f"{op} expected {status}; {[(a.get('status'), a.get('reason')) for a in last['attempts']]}")
        same(last['owner'][0], session, 'foreign selection session')
        if status != 'published':
            same((last['tip'], last['height'], last['work'], last['phase']),
                 (before['tip'], before['height'], before['work'], before['phase']), 'nonpublication changed live state')
        if not observe:
            same((last['state'], last['issued']), (None, None), 'unrequested state or issued history')
        return before, last

    def clone_history(parent):
        from copy import deepcopy
        return deepcopy(histories[parent])

    def admit(name, parent, *, duplicate=False):
        raw = originals[name]
        _, notice = send('receive', 'pending', parent=ranks[parent], notice=frame(raw))
        ranks[name] = notice['rank']
        same(ranks[name], len(ranks) - 1, 'receipt order rank')
        before, reply = send('check', 'rejected' if duplicate else 'checked', rank=ranks[name], block=frame(raw), budget=1)
        attempt, = reply['attempts']
        if duplicate:
            same((attempt.get('status'), attempt.get('generation'), attempt.get('parent'), attempt.get('earlySource')),
                 ('rejected', before['owner'][1], meta(states[parent])['tip'], sha(raw)),
                 'freshness refusal is not attributed to the actual repeated original')
            same(attempt.get('reason'),
                 'Zcash.Experimental.NU8.ShieldedState.Inventory.Error.duplicate (Zcash.Experimental.NU8.ShieldedState.Pool.sapling)',
                 'wrong semantic reject class; not current Sapling freshness')
            need(not attempt.get('shielded') and 'collected' not in attempt.get('stages', []), 'freshness refusal reached native proof verification')
            return
        verify_attempt(attempt, raw, states[parent], expected.get(name), before['owner'][1], session)
        _, result = send('inspect', 'checked', rank=ranks[name])
        states[name] = result['detail']
        verify_anchors(states[name], anchors[name])
        history = clone_history(parent)
        height = meta(states[parent])['height'] + 1
        history.append(raw, height)
        histories[name] = history
        work = (1 << 256) // (decode(int.from_bytes(raw[104:108], 'little')) + 1)
        scores[name] = scores[parent] + work
        same(int(meta(states[name])['chainWork']), scores[name], 'original cumulative chain work')
        if name in expected:
            verify_installed(states[name], raw, expected[name], history, activation)

    def plan_for(target, length, *, observe=False):
        before, plan = send('plan', 'checked', observe=observe)
        ticket = plan['ticket']
        winner = max(scores, key=lambda n: (scores[n], -ranks[n]))
        same(target, winner, 'proposed path is not independently greatest-work')
        same((ticket['rank'], ticket['owner'], plan['owner']),
             (ranks[winner], before['owner'], before['owner']), 'greatest-work publication ticket owner')
        same(plan['detail']['required'], length, 'wrong ticket replacement span')
        return ticket, plan

    def publish(path, *, fail=False):
        nonlocal retained
        target = path[-1][0]
        ticket, _ = plan_for(target, len(path))
        before, result = send('publish', 'blocked' if fail else 'published', observe=True,
                              ticket=ticket['owner'], budget=len(path))
        same(len(result['attempts']), len(path), 'missing replacement attempt')
        same(result['progress'], len(path) - int(fail), 'wrong replacement progress')
        for i, ((name, parent), attempt) in enumerate(zip(path, result['attempts'], strict=True)):
            verify_attempt(attempt, originals[name], states[parent], expected.get(name), before['owner'][1] + i, session,
                           late=fail and i == len(path) - 1)
        if fail:
            same_retained(retained, result, 'late replacement refusal')
            same(result['ticket'], None, 'late replacement did not consume saved ticket')
        else:
            verify_anchors(result['state'], anchors[target])
            parent = path[0][1]
            keep = 0 if parent == 'root' else next(i + 1 for i, row in enumerate(published) if row[0] == ranks[parent])
            published[keep:] = [[ranks[n], session, before['owner'][1] + i, frame(originals[n])['receivedAt']]
                                for i, (n, _) in enumerate(path)]
            same(result['issued'], published, 'original chronological publication spine')
            same(result['state'], states[target], 'published state differs from checked original')
            same((result['tip'], int(result['work'])), (reverse(header(originals[target]).hex()), scores[target]), 'publication tip and work')
            retained = result
        return ticket['owner'], result

    send('policy', 'checked', limits=dict(anchor='research', retainedFrom=cut_height, maxUndo=None))
    if v4:
        admit(V4, 'root')
        publish([(V4, 'root')])
        return
    if generation_control:
        first, second, *_ = BASELINE_CASES
        admit(first, 'root')
        _, active = publish([(first, 'root')])
        admit(second, first)
        ticket, plan = plan_for(second, 1, observe=True)
        same_retained(active, plan, 'live generation control plan')

        # Detach to the already active rank: the spine, checked tips, policy
        # and journal revision stay fixed while retire advances generation.
        _, changed = send('detach', 'checked', observe=True, rank=ranks[first])
        same_retained(plan, changed, 'same-tip detach')
        owner = ticket['owner']
        same(changed['owner'], [owner[0], owner[1] + 1, owner[2]], 'detach did not change generation alone')
        same((changed['ticket'], changed['checked'], changed['notices']), (ticket, plan['checked'], plan['notices']),
             'generation control lost saved ticket, journal or selected candidate')
        same((changed['attempts'], changed['progress']), ([], 0), 'same-tip detach entered validation')

        _, stale = send('publish', 'stale', observe=True, ticket=owner, budget=1)
        same_retained(changed, stale, 'live generation mismatch refusal')
        same((stale['rank'], stale['attempts'], stale['progress'], stale['owner'], stale['ticket'],
              stale['checked'], stale['notices']),
             (ticket['rank'], [], 0, changed['owner'], None, changed['checked'], changed['notices']),
             'live saved ticket did not reach the generation mismatch without validation')
        return
    spine = list(zip((*BASELINE_CASES, HISTORICAL), ('root', *BASELINE_CASES), strict=True))
    for child, parent in spine:
        admit(child, parent)
    publish(spine)
    admit(SUFFIX, 'h602')
    admit(FIRST, SUFFIX)
    replacement = [(SUFFIX, 'h602'), (FIRST, SUFFIX)]
    if late:
        ticket, blocked = publish(replacement, fail=True)
        before, stale = send('publish', 'stale', observe=True, ticket=ticket, budget=1)
        same_retained(blocked, stale, 'consumed-ticket refusal')
        same((stale['attempts'], stale['progress'], stale['owner'], stale['rank'], stale['ticket'],
              stale['checked'], stale['notices']),
             ([], 0, before['owner'], None, None, blocked['checked'], blocked['notices']),
             'consumed-ticket publication reentered validation')
    publish(replacement)
    admit(NEXT, FIRST)
    publish([(NEXT, FIRST)])
    admit(REPEAT, NEXT, duplicate=True)
    admit(HEALTHY, NEXT)
    publish([(HEALTHY, NEXT)])


def input_seals(inputs):
    return {n: sha((inputs / n).read_bytes()) for n in ('profile.json', 'initialize.jsonl', 'advance.jsonl', 'expected.json')}


def capture_selection(inputs, out, launch, timeout, *, generation_control=False):
    from nu8_sapling_lifecycle_read import semantics
    _, primary, _, anchors = semantics(inputs)
    out.mkdir(parents=True, exist_ok=False)
    save(out / 'launch.json', launch)
    os.environ.update(launch['environment'])
    with Session(launch['argv'], cwd=launch['cwd'], timeout=timeout, step_timeout=timeout, stdout_path=out / 'stdout.jsonl',
                 stderr_path=out / 'stderr') as child, (out / 'requests.jsonl').open('xb') as sent:
        def exchange(value=None):
            if value is None:
                return child.receive()
            row = wire(value)
            sent.write(row)
            sent.flush()
            return child.exchange(row)
        schedule(inputs, exchange, late=launch['late'], primary=primary, anchors=anchors, generation_control=generation_control)
        child.finish()
    save(out / 'exit.json', dict(exit=0))


def execute_generation(args):
    launch = load(args.inputs / 'worker-production' / 'launch.json')
    same((launch['late'], launch['prefixHeight']), (False, 599), 'not the original A600 production launch')
    same(launch['inputSeals'], input_seals(args.inputs), 'changed production inputs')
    argv = launch['argv']
    same(program(Path(argv[0])), launch['worker'], 'changed production selector')
    for identity in launch['providers'].values():
        path, = (Path(arg) for arg in argv if Path(arg).name == identity['name'])
        same(program(path), identity, 'changed production authority ' + identity['name'])
    for name in ('profile.json', 'initialize.jsonl', 'advance.jsonl'):
        path, = (Path(arg) for arg in argv if Path(arg).name == name)
        same(sha(path.read_bytes()), launch['inputSeals'][name], 'changed actual production input ' + name)
    for name, pin in launch['runtimeDependencies'].items():
        same(sha((Path(launch['cwd']) / name).read_bytes()), pin, 'changed production runtime dependency ' + name)
    capture_selection(args.inputs, args.out, launch, args.timeout, generation_control=True)


def execute(args):
    paths = {k: getattr(args,k) or args.providers / f'target-{slot}' / 'release' / exe
             for k, (slot, exe) in ROLE_LAYOUT.items()}
    identities = {k: program(p) for k, p in paths.items()}
    expect = load(args.inputs / 'expected.json')
    v4 = V4 in expect
    height = expect[V4]['height'] - 1 if v4 else 599
    options = ['--late-recheck', '604'] if args.late else []
    need(not (args.late and v4), 'late comparison control is scoped to the A600 lane')
    options += ['--parallel', '2', '--local-sinsemilla', '--local-redjubjub', '--local-bonsai']
    if not v4:
        options += ['--legacy-h600']
    deployment = args.deployment
    lock = sha((deployment / LOCK).read_bytes())
    cmd = [str(args.worker), *options, *(str(args.inputs / n) for n in ('profile.json', 'initialize.jsonl', 'advance.jsonl')),
           *(str(paths[k]) for k in ('sha', 'blake', 'native', 'pq')), identities['pq']['sha256'], lock,
           str(paths['shielded']), str(height)]
    launch = dict(argv=cmd, worker=program(args.worker), providers=identities,
        revision=args.revision, late=args.late, prefixHeight=height, cwd=str(deployment),
        runtimeDependencies={n: sha((deployment / n).read_bytes())
                             for n in (LOCK.as_posix(), 'tools/nu8_header_provider.py', 'tools/nu8_transport_exchange.py')},
        environment={'LEAN_NUM_THREADS': '1'}, inputSeals=input_seals(args.inputs))
    capture_selection(args.inputs, args.out, launch, args.timeout)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest='operation', required=True)
    native = sub.add_parser('native')
    for k in ('inputs', 'shielded', 'transcript'):
        native.add_argument('--' + k, type=Path, required=True)
    generation = sub.add_parser('generation', help='exercise a still-saved ticket against a new live generation')
    for k in ('inputs', 'out'):
        generation.add_argument('--' + k, type=lambda s: Path(s).resolve(), required=True)
    generation.add_argument('--timeout', type=int, default=900)
    run = sub.add_parser('run')
    for k in ('inputs', 'out', 'worker', 'providers'):
        run.add_argument('--' + k, type=lambda s: Path(s).resolve(), required=True)
    for k in ROLE_LAYOUT:
        run.add_argument('--' + k, type=lambda s: Path(s).resolve())
    run.add_argument('--revision', required=True)
    run.add_argument('--deployment', type=lambda s: Path(s).resolve(), default=ROOT)
    run.add_argument('--late', action='store_true')
    run.add_argument('--timeout', type=int, default=900)
    args = p.parse_args()
    if args.operation == 'native':
        result = native_checks(args.inputs, args.transcript, args.shielded)
        save(args.transcript.with_suffix('.launch.json'), dict(
            argv=[str(args.shielded)], verifier=program(args.shielded), cases=result['cases'], exit=0))
        print(json.dumps(result, sort_keys=True))
    elif args.operation == 'generation':
        execute_generation(args)
    else:
        execute(args)


if __name__ == '__main__':
    main()
