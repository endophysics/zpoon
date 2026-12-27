"""Join scalar counter deltas to original occurrences and reached validation calls.

This reader does not run providers. Primitive replies are observations; their
association, demand and schedule are checked, not their cryptographic meaning.
"""
from collections import Counter
from hashlib import sha256

from bonsai_programs import LOCK
from nu8_acceptance_exact import exact
import nu8_equihash_accounting as equihash
import nu8_acceptance_stages as stages
from nu8_acceptance_stages import need, projection, coins, signing
from nu8_selection_scenarios import header_hash, wire
from nu8_resource_schedule import admission, hash_schedule, raw_rows, same, script_io, vm_schedule
from nu8_resource_frames import attempt_frames, header_frames
from observations import sha256 as file_digest
import v7_reference

ALIASES = {'new-first': 'h600', 'new-second': 'h600', 'new-older': 'h603', 'new-funded': 'live-h600',
           'new-spend': 'h602', 'new-repair': 'h602', 'new-spend-wrong': 'h602-bad-pq-signature',
           'new-repair-wrong': 'h602-bad-pq-signature', 'bytes-shielded': 'h603', 'utxo-growth': 'h603'}
RECOVERY = 'ock out pkd shared kdf note esk gd psi rcm commit epk'.split()
LOCAL = {'ock': 128, 'kdf': 64, 'esk': 65, 'psi': 65, 'rcm': 169}
NEGATIVES = {
    'h600-noncanonical-count': (1, 'wire'), 'h600-sigops-excess': (1, 'sigops'),
    'h601-forward-reference': (1, 'missing'), 'live-h601-wrong-claim': (1, 'legacyClaim'),
    'h600-invalid-equihash': (2, 'equihash'), 'median': (2, 'header context'), 'target': (2, 'header context'),
    'h601-bad-legacy-auth': (3, 'legacyScript'), 'h602-bad-pq-signature': (3, 'pqScript'),
    'h601-old-bad': (3, 'legacy script 4:0'), 'pq20-late-invalid': (3, 'pqScript'),
    'live-h602-invalid-note': (3, 'invalid-note'),
    **{key: (4, 'shielded authorization') for key in stages.FALSE},
    **{key: (2, 'Zcash.Experimental.NU8.ShieldedState.Inventory.Error.duplicate '
                '(Zcash.Experimental.NU8.ShieldedState.Pool.sapling)')
       for key in ('h603-duplicate-nullifiers', 'h604-duplicate-nullifiers')},
}


def check_blocks(c):
    for key, width in [('sha', 64), ('s256', 64), ('b256', 128), ('b512', 128), ('bEquihash', 128)]:
        n, size, blocks = (c[key + s] for s in ('Calls', 'Bytes', 'ExpectedBlocks'))
        # Even an empty message dispatches one block. Padding is per call.
        need((n or not (size or blocks)) and n <= blocks and
             size + (9 * n if key == 'sha' else 0) <= width * blocks and
             blocks <= n + (size + (8 * n if key == 'sha' else 0)) // width, key + ' per-call padding')
    same(c['shaBlocks'], c['shaExpectedBlocks'], 'SHA compressions')
    same(c['sBlocks'], c['s256ExpectedBlocks'], 'BLAKE2s compressions')
    same(c['bBlocks'], c['b256ExpectedBlocks'] + c['b512ExpectedBlocks'] + c['bEquihashExpectedBlocks'],
         'BLAKE2b compressions')


def child_io(c, role, launches, sent, received):
    # These are the supervised child's pipes. Native PQ trace lines are
    # emitted by the parent worker and are not child stderr.
    same(c[role + 'Processes'], launches, role + ' processes')
    same(c[role + 'InputBytes'], sent, role + ' InputBytes')
    same(c[role + 'OutputBytes'], received, role + ' OutputBytes')
    same(c[role + 'ErrorBytes'], 0, role + ' unexpected stderr')


def process(c, role, requests, replies, *, batch=False):
    count = len(requests)
    same(len(replies), count, role + ' replies')
    child_io(c, role, int(bool(count)) if batch else count,
             sum(len(wire(r)) for r in requests), sum(len(wire(r)) for r in replies))


def intervals(raw, jobs):
    end = paid = verifies = 0
    for p in jobs:
        start, stop = p['start'], p['stop']
        need(end <= start <= stop <= len(raw), 'overlapping PQ intervals')
        same(raw[start:stop].hex(), p['script'], 'PQ interval bytes')
        end = stop
        paid += stop - start
        same(p['budget'], min(20, (stop - start) // 7812), 'PQ byte budget')
        trial = sum(e['operation'] == 'verify' for e in p['events'])
        same(p['dynamic'], trial, 'PQ executed verification count')
        need(len(p['events']) <= 10000 and trial <= p['budget'], 'PQ prefix bound')
        verifies += trial
    need(verifies <= min(len(raw) // 7812, 20 * len(jobs)), 'disjoint-source charge')
    return paid, verifies


def signing_sites(raw, a, session, parent):
    r = a['resolution']
    job = a['generation']
    q = {'id': f'{session}:{job}', 'epoch': str(projection.BRANCH), 'job': str(job), 'budget': '2000000'}
    same(r['id'], q['id'], 'resolution owner')
    cut = {'profile': a['profile'], 'parentId': raw[4:36].hex(), 'parent': str(a['height']-1),
           'height': str(a['height']), 'activation': '600', 'maxSubsidy': '1250000000',
           'revision': 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'}
    exact(r['parent']['context'], cut, 'original deployment and parent')
    parsed = raw_rows(raw)
    occ = parsed['occurrences']
    child, resolved, effects, _ = projection._project_transactions(parent, parsed, a['height'])
    frames, shapes = [], []
    for i, (row, tx, projection_row) in enumerate(zip(r['rows'], occ, resolved, strict=True)):
        body = stages.original_tx(tx, i)
        frame = coins._frame(q, body)
        frames.append(frame)
        version, txid, cb, inputs, outputs, _ = frame
        spent = projection_row[1]
        start, stop = map(int, tx['span'])
        exact([row['ordinal'], row['txid'], row['version'], row['coinbase'], row['spent']],
              [str(i), txid, str(version), cb, spent], 'typed original occurrence')
        shape = dict(version=version, span=[start, stop], inputs=len(inputs), outputs=len(outputs),
                     spentScripts=[len(c['script']) // 2 for c in spent if c['kind'] == 'legacy'])
        expected = None
        if version == 7:
            request = coins._digest_request(q, body, 'all', spent)
            request.update(source=raw.hex(), start=start, limit=stop)
            expected = signing.expected(request)
            same(expected['status'], 'ok', 'original signing uses')
            env = v7_reference.observe(dict(body['source'], op='checked', queries=[],
                                            budget=dict.fromkeys(('entries', 'perMap', 'payload', 'totalPayload'), len(raw))))
            maps = env['maps']
            # Five top-level roots (identity, auth, amounts, scripts,
            # PQ-spent); every non-root internal hash is used by one parent.
            # Each selected suffix depends on four already computed digests.
            shape['edges'] = len(expected['trace']) - 5 + 3 * len(expected['sites'])
            shape.update(deltas=len(maps[0]['records']), sites=len(expected['sites']),
                         effects=[int(x['length']) for x in maps[1]['records']],
                         auths=[int(x['length']) for x in maps[2]['records']],
                         messages=[[t['role'], len(t['input']) // 2] for t in expected['trace']])
        exact(row['signing'], expected, 'signing uses and all original cache dependencies')
        shapes.append(shape)
    return q, occ, frames, shapes, cut, effects, child


def local_cost(c, verifies, successes):
    same(c['bonsaiVerifies'], verifies, 'Bonsai verification dispatch')
    for name, size in (('Ctx', 6), ('Message', 32), ('Signature', 7812), ('Key', 40)):
        same(c['bonsai' + name + 'Bytes'], size * verifies, 'Bonsai ' + name)
    # Fixed-width inputs reach initialCost and at least one layer-counter
    # check even when a supplied counter is refused before its chains.
    for key, minimum, maximum in [('s256Calls', 199, 650), ('s256Bytes', 24654, 73020), ('sBlocks', 398, 1300),
                                  ('b512Calls', 3, 6), ('b512Bytes', 714, 4344), ('b512ExpectedBlocks', 6, 36)]:
        lower = successes * maximum + (verifies - successes) * minimum
        need(lower <= c[key] <= verifies * maximum, f'Bonsai {key}: {c[key]} / {maximum}')


def scripts(raw, a, rows, old, counts, backend, binary, diagnostics):
    legacy, pq = (a['transparent'][k] for k in ('legacy', 'pq'))
    c = counts['planned']
    all_legacy = [*legacy, *old]
    ev = Counter(e['kind'] for job in all_legacy for e in job['events'])
    allowance = 40 * sum(10000 + (len(x['unlock']) + len(x['lock'])) // 2 for x in all_legacy)
    need(ev.total() <= allowance, 'legacy event prefix')
    vm_schedule(counts, legacy, old, pq)
    script_io(c, a, legacy, old)
    # ConcreteBlake.exchange is instrumented; ScriptDigest.check instead
    # invokes Spec.hash256. Price both pure replays, but don't assign them
    # to the concrete compression counter.
    old_lengths = [m for r in old for m in r['messages']]
    policy_ok = all(r['outcome'] == 'ok' for r in [*legacy, *pq])
    bodies = [len(r['body']) // 2 for r in pq]
    hash_schedule(c, 'b256', bodies * 2 + old_lengths, 'planned old trial and PQ parse')
    if 'collected' in counts:
        actions = sum(len(job['response'].get('ironwoodRecovery', [])) for job in a.get('recovery', []))
        recovered = actions if a.get('reason') != 'shielded authorization' else 0
        hash_schedule(counts['collected'], 'b256', bodies + [128, 64] * recovered,
                      'authorized old trial, PQ and recovery')
        hash_schedule(counts['collected'], 'b512', [65, 65, 169] * recovered, 'authorized recovery')
    paid, attempts = intervals(raw, pq)
    successes = sum(e['accepted'] for p in pq for e in p['events'] if e['operation'] == 'verify')
    # Keep raw LF frames until the complete binding, response and width have
    # been independently reconstructed (also checks revision and parameter IDs).
    n = sum(1 for p in pq for e in p['events'] if backend == 'native' or e['operation'] != 'verify')
    actual = [next(diagnostics, None) for _ in range(n)]
    need(None not in actual, 'missing native verification')
    frames = attempt_frames(raw, a, old, rows, mode=backend, binary=binary, lock=file_digest(LOCK), pq_actual=actual)
    for name, lane in frames.items():
        if isinstance(lane, dict):
            need(lane.get('fits', lane.get('completed')), name + ' representation limit')
    child_io(c, 'pq', n, frames['pqRequests']['total'], frames['pqResponses']['total'])
    local_cost(c, attempts if backend == 'local' else 0, successes if backend == 'local' else 0)
    if 'charges' in a:
        same(a['charges']['covered'], paid, 'covered bytes')
        same(a['charges']['dynamic'], attempts, 'actual dynamic')
    return dict(interfaces=frames, oldModelPasses=int(policy_ok) + int('collected' in counts),
                legacyEvents=dict(ev), legacyLimit=allowance, legacyWidths=[[(len(p[k]) // 2) for k in
                ('unlock', 'lock')] for p in all_legacy], oldScript=[dict(version=j['version'],
                occurrence=j['transaction'], index=j['input'], messages=j['messages'],
                verify=[e['result'] for e in j['events'] if e['kind'] == 'verify']) for j in old],
                pqVerifies=attempts, pqLimit=min(20*len(pq), len(raw)//7812),
                pqWidths=[p['stop']-p['start'] for p in pq], pqCovered=paid)


def provider_jobs(name, case, a, raw, occ, q, rows, cut, c):
    stages.check_jobs(name, case, a, raw, occ, q, rows, cut)
    stages.check_recovery(name, case, a, raw, occ)
    for role in ('shielded', 'recovery'):
        jobs = a[role]
        process(c, role, [j['request'] for j in jobs], [j['response'] for j in jobs], batch=True)
    same(c['shieldedJobs'], len(a['shielded']), 'mixed jobs')
    roles = Counter()
    for x in a['shielded']:
        pool = x['request']['pool']
        for call in x['response']['calls']:
            roles[pool + ':' + call['role']] += 1
    message_bytes = 0
    for x in a['recovery']:
        for trace in x['response'].get('ironwoodRecovery', []):
            same([v['role'] for v in trace['calls']], RECOVERY, 'recovery order')
            for call in trace['calls']:
                role = call['role']
                roles['recovery:' + role] += 1
                if role in LOCAL:
                    same(len(call['input']) // 2, 16 + LOCAL[role], 'personalization plus message')
                    message_bytes += LOCAL[role]
    return dict(roles=dict(roles), recoveryLocalBytes=message_bytes)


def trees(a, effects, parent, c):
    records, request_bytes, reply_bytes = {}, 0, 0
    phases = Counter()
    for channel, primitive in (('action', 'sinsemilla'), ('sapling', 'sapling')):
        for row in a[channel]:
            req = row['request']
            reply, = row['replies']
            phases[req['pool'] + ':' + req['phase']] += 1
            request_bytes += len(wire([req]))
            reply_bytes += len(wire([reply]))
            key = primitive, req['level'], req['left'], req['right']
            record = dict(primitive=primitive, level=key[1], left=key[2], right=key[3], result=reply['result'])
            exact(records.setdefault(key, record), record, 'conflicting tree reply')
    # The action-specific wrapper counts only Sinsemilla. The persistent
    # transact primitive counts bytes on *both* channels, in singleton arrays.
    same(c['treeExchanges'], len(a['action']), 'Sinsemilla visits')
    same(c['treeInputBytes'], request_bytes, 'both tree send frames')
    same(c['treeOutputBytes'], reply_bytes, 'both tree receive frames')
    # Retain derived frontiers even for private prefixes without a state reply.
    transcript = list(records.values())
    operations = []
    child = dict(tip=a['scope']['block'], height=a['height'], history={'leafCount': a['height'] - 599})
    with projection.trees.Trees(transcript=transcript) as oracle:
        for pool in projection.POOLS:
            before = {'count': parent[pool + 'LeafCount'], 'frontier': parent[pool + 'Frontier'],
                      'root': projection._display(parent[pool + 'Root'])}
            leaves = effects[pool]['leaves']
            after = oracle.append(pool, before, leaves)
            operations.append((pool, before, leaves, after))
            child[pool + 'LeafCount'] = after['count']
            child[pool + 'Frontier'] = after['frontier']
            child[pool + 'Root'] = projection._display(after['root'])
    for family, ops in (('sapling', operations[:1]), ('action', operations[1:])):
        projection.trees.verify_runtime_trace(a[family], ops, job=a['treeJob'], candidate=child['tip'],
                                              parent=parent['tip'], raw_sha256=a['scope']['fingerprint'],
                                              transcript=transcript)
    leaves = {pool: len(e['leaves']) for pool, e in effects.items()}
    bound = sum(32 * (3 + n) for n in leaves.values())
    need(phases.total() <= bound, 'tree cost ceiling')
    return dict(treeSites=dict(phases), treeLimit=bound, leaves=leaves), child


def expected_prefix(name, raw, received_at, local_future):
    """Prescribed terminal milestone, reason and required Equihash result.

    None means no dispatch. Header.prepare checks context before local time;
    beginWithHeader can still reject a duplicate after a true reply, before
    the planned milestone. These lanes contain semantic attempts only.
    """
    stage, reason = NEGATIVES.get(name, (7, None))
    if stage < 2 or reason == 'header context':
        return stage, reason, None
    if int.from_bytes(raw[100:104], 'little') > received_at + local_future:
        return 2, 'local-future', None
    return stage, reason, reason != 'equihash'


HEADER_RECEIPTS = {
    'native': {'equihash'},
    'local': {'localEquihash'},
    'comparison': {'localEquihash', 'equihash', 'equihashComparison'},
}


def header_exchange(raw, a, pow_params, valid, session=None, *, header_mode='native'):
    expected_fields = HEADER_RECEIPTS[header_mode] if valid is not None else set()
    observed = a.keys() & HEADER_RECEIPTS['comparison']
    need(not observed - expected_fields, 'unexpected header exchange')
    need(not expected_fields - observed, 'missing header exchange')
    if valid is None:
        return None
    expected = equihash.request(raw, a['generation'], pow_params['equihashN'], pow_params['equihashK'])
    if header_mode != 'native':
        equihash.local(a, expected, valid, session)
    if header_mode == 'local':
        return None
    if header_mode == 'comparison':
        exact(a['equihashComparison'], dict(implementation='native-equihash',
              result=dict(request=expected, valid=valid)), 'strict header comparison')
    reply = a['equihash']
    need(type(reply) is dict and reply.keys() == {'request', 'valid'}, 'header response schema')
    exact(reply['request'], expected, 'header source')
    exact(reply['valid'], valid, 'header verdict')
    return dict(request=expected, valid=valid)


def header_cost(counts, widths, local):
    request, response = widths['headerRequest'], widths['headerResponse']
    child_io(counts, 'header', request['count'], request['total'], response['total'])
    same(counts['localEquihashChecks'], int(local is not None), 'reached local header checks')
    hashes, blocks = (local['work']['leafHashes'], local['work']['compressions']) if local else (0, 0)
    same(counts['bEquihashCalls'], hashes, 'reached Equihash BLAKE calls')
    same(counts['bEquihashBytes'], 144 * hashes, 'Equihash BLAKE input extent')
    same(counts['bEquihashExpectedBlocks'], blocks, 'Equihash BLAKE padding blocks')
    # The prepared interval admits no other BLAKE2b family. Unlike the
    # expected-block counter, this is incremented inside the compression.
    same(counts['bBlocks'], blocks, 'reached Equihash BLAKE compressions')


def attempt(key, source, a, client, by_stage, parent, backend, binary, diagnostics, baseline, header_mode='native'):
    name = ALIASES.get(key, key)
    case = stages.C if name == 'h602-bad-pq-signature' else stages.ORIGINALS.get(name, name)
    raw = bytes.fromhex(source['sourceHex'])
    digest, header = sha256(raw).hexdigest(), header_hash(raw)
    consensus = parent['consensus']
    stage, reason, valid = expected_prefix(name, raw, source['receivedAt'], consensus['exceptions']['localFutureSeconds'])
    exact(a['stages'], stages.MILESTONES[:stage], 'stage order')
    status = 'ok' if stage == 7 else 'timeDeferred' if reason == 'local-future' else 'rejected'
    same((a['status'], a.get('reason')), (status, reason), 'prescribed failure prefix')
    same('earlySource' in a, stage < 3, 'attempt scope')
    same(a['receivedAt'], source['receivedAt'], 'receipt time')
    same(a['parent'], raw[4:36][::-1].hex(), 'parent header')
    same(a['profile'], parent['profile'], 'profile')
    same(a['height'], parent['snapshot']['height'] + 1, 'checked predecessor')
    exchange = header_exchange(raw, a, consensus['pow'], valid, client, header_mode=header_mode)
    local_header = a.get('localEquihash')
    widths = header_frames(exchange, local_header)
    if 'prepared' in by_stage:
        header_cost(by_stage['prepared'], widths, local_header)
    c = sum(by_stage.values(), Counter())
    b = len(raw)
    result = dict(name=key, source=digest, height=a['height'], status=a['status'], generation=a['generation'],
                  reason=a.get('reason'), parent=a['parent'], rawBytes=b, countBudget=b//10,
                  parentEntries=len(parent['entries']), stage=stage, counts=dict(c))
    if stage < 3:
        same(a['earlySource'], digest, 'early raw')
        need(not any(a[k] for k in ('action', 'sapling')), 'early work')
        need(c['transactionReads'] <= b // 10 and c['parentVisits'] <= len(parent['entries']), 'early prefix')
        admission(raw, a, by_stage, parent, baseline, header_valid=valid)
        result['interfaces'] = widths
        return result, None
    exact(a['scope'], dict(block=header, fingerprint=digest, generation=a['generation'], session=client), 'scope')
    q, occ, frames, shapes, cut, effects, child = signing_sites(raw, a, client, parent['entries'])
    rows = a['resolution']['rows']
    old = stages.check_scripts(name, case, a, occ, frames, rows)
    admission(raw, a, by_stage, parent, baseline, header_valid=valid, occ=occ, frames=frames, shapes=shapes)
    n = len(occ)
    result.update(shapes=shapes, coinOperationLimit=2 * len(parent['entries']) + sum(
        2 * item['inputs'] + item['outputs'] for item in shapes))
    need(n <= b // 10, 'framing')
    result['construction'] = dict(by_stage['admitted'])
    result.update(scripts(raw, a, rows, old, by_stage, backend, binary, diagnostics))
    result['interfaces'].update(widths)
    # The worker emits both exchange lists, even empty ones, only after
    # Transparent.check. A failed Script cannot have started either child.
    transparent = a['transparent']
    if any(job['outcome'] != 'ok' for family in (transparent['legacy'], transparent['pq'], old) for job in family):
        same(stage, 3, 'transparent failure prefix')
        need('shielded' not in a and 'recovery' not in a, 'premature provider evidence')
        same(c['shieldedJobs'], 0, 'premature shielded jobs')
        for role in ('shielded', 'recovery'):
            child_io(c, role, 0, 0, 0)
    else:
        need('shielded' in a and 'recovery' in a, 'missing provider evidence')
        result.update(provider_jobs(name, case, a, raw, occ, q, rows, cut, c))
    if stage < 7:
        need(not (a['action'] or a['sapling'] or c['treeInputBytes']), 'premature tree work')
        return result, None
    observed, snapshot = trees(a, effects, parent['snapshot'], c)
    result.update(observed)
    same(c['peakReads'], parent['snapshot']['history']['leafCount'].bit_count(), 'checked parent peaks')
    height = a['height']
    same(a['history']['leaves'], height - 599, 'activation reset')
    same(c['peakWrites'], (height - 599).bit_count(), 'next peaks')
    if key == 'h600-sigops-limit':
        same(a['charges']['total'], 20000, 'at consensus sigop limit')
    nullifiers = {p: parent['nullifiers'][p].union(projection._display(x) for x in es['nullifiers'])
                  for p, es in effects.items()}
    return result, dict(snapshot=snapshot, entries=child, profile=a['profile'], consensus=consensus, nullifiers=nullifiers)
