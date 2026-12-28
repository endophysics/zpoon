#!/usr/bin/env python3
"""Capture/reconsume original NU8 selection commands without witness transport."""
import argparse
import json
import os
from pathlib import Path

from bonsai_session import Session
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
    with path.open('rb') as f:
        yield from map(json.loads, f)


def meta(state):
    return state['historical']['snapshot'][0]['state']


def raw_case(inputs, name):
    return (inputs / f'{name}.raw').read_bytes()


def native_plan(raw, case, profile):
    version = int(case['spans']['format'][1])
    start, stop = case['spans']['txSpan']
    owner = dict(transaction=1, original=raw[start:stop].hex(), version=version, spent=[],
                 cut=dict(height=str(case['height'])))
    b, site_calls = independent(owner, raw)
    derived, calls = sapling_calls(b)
    if site_calls is not None:
        same(calls, site_calls, 'independent V7 verification operands')
    return dict(pool='sapling', revision='Sapling', bundle=b, calls=calls), derived, dict(
        case=case['sourceSha256'], sourceSpan=[str(start), str(stop)], tip=header(raw).hex(),
        previous=raw[4:36].hex(), profile=profile, height=str(case['height']), ordinal='1')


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
    anchors = {pair[0]: pair[1] for pair in maps['saplingAnchors']}
    for s in expected.get('spans', {}).get('spends', []):
        anchor = reverse(s['anchor']['wire'])
        same(anchors.get(anchor), anchor, 'eligible root is absent from installed registry')
    prefix_owner = dict(maps['prefix'])[expected['height']]
    same(prefix_owner, dict(height=expected['height'], blockHash=state['tip'], rawSha256=sha(raw)), 'installed original byte owner')


def schedule(inputs, exchange, *, late, primary):
    """One causal request grammar for the real worker and detached readback."""
    originals = {p.stem: p.read_bytes() for p in inputs.glob('*.raw')}
    expected = load(inputs / 'expected.json')
    v4 = V4 in expected
    cut_height = expected[V4]['height'] - 1 if v4 else 599
    activation = cut_height + 1
    last = exchange()
    same((last['status'], last['height']), ('checked', cut_height), 'original historical prefix did not replay')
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
            same((last['tip'], last['height']), (before['tip'], before['height']), 'nonpublication changed live state')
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
        history = clone_history(parent)
        height = meta(states[parent])['height'] + 1
        history.append(raw, height)
        histories[name] = history
        work = (1 << 256) // (decode(int.from_bytes(raw[104:108], 'little')) + 1)
        scores[name] = scores[parent] + work
        same(int(meta(states[name])['chainWork']), scores[name], 'original cumulative chain work')
        if name in expected:
            verify_installed(states[name], raw, expected[name], history, activation)

    def publish(path, *, fail=False):
        _, plan = send('plan', 'checked')
        ticket = plan['ticket']
        target = path[-1][0]
        winner = max(scores, key=lambda n: (scores[n], -ranks[n]))
        same(target, winner, 'proposed path is not independently greatest-work')
        same(ticket['rank'], ranks[winner], 'greatest-work publication selected wrong original branch')
        before, result = send('publish', 'blocked' if fail else 'published', observe=True,
                              ticket=ticket['owner'], budget=len(path))
        same(len(result['attempts']), len(path), 'missing replacement attempt')
        same(result['progress'], len(path) - int(fail), 'wrong replacement progress')
        for i, ((name, parent), attempt) in enumerate(zip(path, result['attempts'], strict=True)):
            verify_attempt(attempt, originals[name], states[parent], expected.get(name), before['owner'][1] + i, session,
                           late=fail and i == len(path) - 1)
        if not fail:
            parent = path[0][1]
            keep = 0 if parent == 'root' else next(i + 1 for i, row in enumerate(published) if row[0] == ranks[parent])
            published[keep:] = [[ranks[n], session, before['owner'][1] + i, frame(originals[n])['receivedAt']]
                                for i, (n, _) in enumerate(path)]
            same(result['issued'], published, 'original chronological publication spine')
            same(result['state'], states[target], 'published state differs from checked original')
            same((result['tip'], int(result['work'])), (reverse(header(originals[target]).hex()), scores[target]), 'publication tip and work')
        return ticket['owner'], result

    send('policy', 'checked', limits=dict(anchor='research', retainedFrom=cut_height, maxUndo=None))
    if v4:
        admit(V4, 'root')
        publish([(V4, 'root')])
        return
    spine = list(zip((*BASELINE_CASES, HISTORICAL), ('root', *BASELINE_CASES), strict=True))
    for child, parent in spine:
        admit(child, parent)
    _, incumbent = publish(spine)
    admit(SUFFIX, 'h602')
    admit(FIRST, SUFFIX)
    replacement = [(SUFFIX, 'h602'), (FIRST, SUFFIX)]
    if late:
        ticket, blocked = publish(replacement, fail=True)
        same((blocked['state'], blocked['issued']), (incumbent['state'], incumbent['issued']), 'late replacement modified active state')
        before, stale = send('publish', 'stale', observe=True, ticket=ticket, budget=1)
        same((stale['attempts'], stale['progress'], stale['owner']), ([], 0, before['owner']), 'stale publication reentered validation')
    publish(replacement)
    admit(NEXT, FIRST)
    publish([(NEXT, FIRST)])
    admit(REPEAT, NEXT, duplicate=True)
    admit(HEALTHY, NEXT)
    publish([(HEALTHY, NEXT)])


def execute(args):
    args.out.mkdir(parents=True, exist_ok=False)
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
    os.environ['LEAN_NUM_THREADS'] = '1'
    save(args.out / 'launch.json', dict(argv=cmd, worker=program(args.worker), providers=identities,
        revision=args.revision, late=args.late, prefixHeight=height, cwd=str(deployment),
        runtimeDependencies={n: sha((deployment / n).read_bytes())
                             for n in (LOCK.as_posix(), 'tools/nu8_header_provider.py', 'tools/nu8_transport_exchange.py')},
        environment={'LEAN_NUM_THREADS': '1'}, inputSeals={
            n: sha((args.inputs / n).read_bytes()) for n in ('profile.json', 'initialize.jsonl', 'advance.jsonl', 'expected.json')}))
    from nu8_sapling_lifecycle_read import build_history
    primary = build_history(args.inputs)
    with Session(cmd, cwd=deployment, timeout=args.timeout, step_timeout=args.timeout, stdout_path=args.out / 'stdout.jsonl',
                 stderr_path=args.out / 'stderr') as child, (args.out / 'requests.jsonl').open('wb') as sent:
        def exchange(value=None):
            if value is None:
                return child.receive()
            row = wire(value)
            sent.write(row)
            sent.flush()
            return child.exchange(row)
        schedule(args.inputs, exchange, late=args.late, primary=primary)
        child.finish()
    save(args.out / 'exit.json', dict(exit=0))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest='operation', required=True)
    native = sub.add_parser('native')
    for k in ('inputs', 'shielded', 'transcript'):
        native.add_argument('--' + k, type=Path, required=True)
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
    else:
        execute(args)


if __name__ == '__main__':
    main()
