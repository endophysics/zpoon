"""Required operation prefixes, selected independently of the observed status.

The reader checks source joins and native observations; it never reinterprets
receipt substitution as a primitive failure or runs a native verifier.
"""
from hashlib import sha256
import json

import fees_reference as fees
from ironwood_recovery_reference import check_action
from nu8_acceptance_bundles import legacy_plan
from nu8_acceptance_exact import exact
from nu8_acceptance_scripts import check_scripts
import nu8_acceptance_trees as runtime

import nu8_acceptance_projection as projection
from nu8_recoverable import recovery_request
import typed_coin_reference as coins
import v7_authorization_reference as authorization
import v7_digest_reference as signing
import zip229_reference as v6

A, B, C, D = projection.PRIMARY
L0, L1, L2, L3 = projection.LIVE
ALT, FUNDED, SPENDS = 'h600-competing', 'funded-h600', 'h603-v7'
X, Y = 'live-competing-h600', 'live-competing-h601'
VERSIONS = {A: [6], ALT: [6], B: [6, 7, 5, 7], C: [7, 7], D: [6, 5], FUNDED: [7],
            SPENDS: [6, 7], L0: [7], L1: [5, 7], L2: [6, 7], L3: [7], X: [5, 7], Y: [7]}
ACT = [('aggregateProof', None), ('actionSignature', 0), ('actionSignature', 1), ('binding', None)]
SAP = [('spendProof', 0), ('spendSignature', 0), ('outputProof', 0), ('outputProof', 1), ('binding', None)]
SPEND_JOBS = [(1, 'sapling', SAP), (1, 'orchard', ACT)]
JOBS = {B: [(3, 'ironwood', ACT)], C: [(0, 'ironwood', ACT)], D: SPEND_JOBS,
        L2: [(0, 'ironwood', ACT)], SPENDS: SPEND_JOBS}
FALSE = {'h603-bad-sapling': ('sapling', 'spendSignature', 0),
         'h603-bad-orchard': ('orchard', 'actionSignature', 0),
         'h603-bad-old-binding': ('orchard', 'binding', None),
         'live-h602-bad-binding': ('ironwood', 'binding', None)}
# A phase describes the last completed work, not the reason supplied by the worker.
EARLY = {'h602-wrong-subsidy', 'h602-wrong-deposit', 'h602-reused-input', 'live-h601-wrong-claim',
         'h600-premature-reset'}
CHEAP = {'h600-over-target', 'h600-stale-time'}
HEADER = {'h601-foreign-anchor', 'h602-reused-nullifier', 'h600-invalid-equihash'}
INVALID_EQ = CHEAP | {'h600-invalid-equihash'}
TRANSPARENT = 'h601-bad-legacy-auth'
RECOVERY = 'live-h602-invalid-note'
ORIGINALS = {TRANSPARENT: B, RECOVERY: L2, 'h603-bad-old-binding': D, 'h603-bad-sapling': SPENDS,
             'h603-bad-orchard': SPENDS, 'live-h602-bad-binding': L2}
MILESTONES = ['admitted', 'prepared', 'planned', 'collected', 'authorized', 'built', 'constructed']
LATE = {'late', 'reset', 'root'}
BASE = {'generation', 'treeJob', 'parent', 'profile', 'receivedAt', 'height', 'status', 'stages', 'action', 'sapling'}
PLANNED = {'resolution', 'scope', 'deferred', 'fdldf', 'revision', 'transparent', 'old'}


def need(ok, explanation):
    if not ok:
        raise ValueError(explanation)


def expected(name, success, fault, generation, root):
    fields = BASE | ({'charges'} if success else {'reason'})
    if name in EARLY or name in ('h601-forward-reference', 'h603-spent-pq', 'h603-spent-pq-distinct'):
        return fields | {'earlySource'}, MILESTONES[:1]
    if name in CHEAP:
        return fields | {'earlySource'}, MILESTONES[:2]
    fields.add('equihash')
    if name in HEADER or name in ('h603-duplicate-nullifiers', 'h604-duplicate-nullifiers'):
        return fields | {'earlySource'}, MILESTONES[:2]
    fields.update(PLANNED)
    if name in (TRANSPARENT, 'h602-bad-pq-signature'):
        return fields, MILESTONES[:3]
    fields.update(('shielded', 'recovery'))
    if name == RECOVERY:
        return fields, MILESTONES[:3]
    if name in FALSE:
        marker = ['separated:old=invalid/ok'] if fault == 'dispatch' else []
        return fields, MILESTONES[:3] + marker + ['collected']
    if not success and fault not in LATE:
        need(fault in ('old', 'parent', 'pq-cost', 'revision', 'messages', 'omitted', 'summary', 'retired'),
             name + ' missing negative stage contract')
        # The failed switch retires its last job; the stale resume then retires another generation.
        event = f'retired:{generation - 2}' if fault == 'retired' else 'injected:' + fault
        return fields, MILESTONES[:3] + [event, 'collected']
    fields.add('history')
    events = MILESTONES.copy()
    if fault == 'consumers':
        events.insert(3, 'separated:pq=1/0,recovered=2/1')
    if not success:
        detail = fault
        if fault != 'late':
            detail += ':' + str(int(projection._history(root, C, challenge=fault)['root'], 16))
        events.append('comparison:' + detail)
    return fields, events


def original_tx(occurrence, ordinal):
    tx = bytes.fromhex(occurrence['rawHex'])
    return {'ordinal': str(ordinal), 'selection': None, 'source': projection._source(tx)}


def modern_scope(raw, occ, q, row, cut, pool):
    """Parse with the block as backing storage so every map and site span is absolute."""
    start, stop = map(str, occ['span'])
    budget = dict.fromkeys(('perMap', 'entries', 'payload', 'totalPayload', 'items'), q['budget'])
    decoded = projection.shielded.observe({'bytes': raw.hex(), 'start': start, 'limit': stop, 'budget': budget})
    part = decoded['pools'][projection.POOLS.index(pool)]
    need(part['status'] == 'projected', 'missing projected pool')
    delta = part['delta']
    proofs = part['spendProofs'] + part['outputProofs'] if pool == 'sapling' else [part['proof']]
    return {'cut': cut, 'job': q['job'], 'ordinal': row['ordinal'], 'epoch': q['epoch'],
            'txid': row['txid'], 'auth': row['signing']['auth'], 'source': [start, stop],
            'key': [part['type'], part['variant']], 'effect': [part['effect'][0], part['effect'][3]],
            'authorization': [part['auth'][0], part['auth'][3]],
            'delta': None if delta is None else [delta[0], delta[1][0], part['balance']],
            'proofs': [p[:2] for p in proofs],
            'records': [[s['info'][:2], s['signature'][:2]] for s in part['signatures'] + [part['binding']]]}


def check_jobs(name, case, a, raw, occurrences, q, rows, cut):
    expected_jobs = JOBS.get(case, [])
    need(type(a['shielded']) is list and len(a['shielded']) == len(expected_jobs), name + ' shielded job count')
    plans = {}
    bad = []
    for observation, (i, pool, roles) in zip(a['shielded'], expected_jobs, strict=True):
        row, occ = rows[i], occurrences[i]
        start, stop = map(int, occ['span'])
        tx = raw[start:stop]
        need(tx.hex() == occ['rawHex'], name + ' shielded occurrence')
        if row['version'] == '7':
            if i not in plans:
                request = {**q, 'transactions': [original_tx(occ, i)],
                           'entries': [{'coin': c} for c in row['spent']], 'context': cut}
                plans[i] = {plan['pool']: plan for plan in authorization.inventory(request, 0)}
            plan = plans[i][pool]
            scope = modern_scope(raw, occ, q, row, cut, pool)
        else:
            plan = legacy_plan(tx, int(row['version']), pool, row['spent'])
            scope = {'cut': cut, 'job': a['generation'], 'ordinal': i, 'start': start, 'stop': stop,
                     'source': tx.hex(), 'header': projection._display(a['scope']['block']),
                     'fingerprint': projection._display(a['scope']['fingerprint']),
                     'previous': [{'value': int(c['value']), 'scriptPubKey': c['script']} for c in row['spent']]}
        calls = plan['calls']
        need([(c['role'], c['index']) for c in calls] == roles, name + ' original proof and signature inventory')
        for call in calls:
            site = pool, call['role'], call['index']
            if site == FALSE.get(name):
                call['accepted'] = False
                bad.append(site)
        req = {'scope': scope, 'pool': plan['pool'], 'revision': plan['revision'], 'bundle': plan['bundle']}
        reply = {'request': req, 'derived': calls[-1]['args']['key'], 'calls': calls}
        need(type(observation) is dict and set(observation) == {'request', 'response'}, name + ' shielded fields')
        exact(observation['request'], req, name + ' ' + pool + ' request')
        exact(observation['response'], reply, name + ' ' + pool + ' response')
    need(bad == ([FALSE[name]] if name in FALSE else []), name + ' native false site')


def check_recovery(name, case, a, raw, occurrences):
    jobs = a['recovery']
    need(type(jobs) is list and len(jobs) == int(case in (C, L2)), name + ' recovery cardinality')
    if not jobs:
        return
    cb = bytes.fromhex(occurrences[0]['rawHex'])
    if case == C:
        req = recovery_request(projection.BRANCH, raw, cb)
    else:
        actions = v6.parse(cb).ironwood.actions
        req = {'recovery': 'ironwood-v3', 'rawSha256': sha256(raw).hexdigest(), 'branchId': projection.BRANCH,
               'actions': [(x.cv + x.nullifier + x.rk + x.cmx + x.ephemeral_key + x.encrypted_ciphertext +
                            x.out_ciphertext).hex() for x in actions]}
    job, = jobs
    need(type(job) is dict and set(job) == {'exit', 'request', 'response'}, name + ' recovery fields')
    exact(job['exit'], 0, name + ' recovery exit')
    exact(job['request'], req, name + ' recovery source')
    reply = job['response']
    if name == RECOVERY:
        exact(reply, {'ok': False, 'code': 'invalid-note', 'actionIndex': 0, 'request': req}, name + ' invalid note')
        return
    need(type(reply) is dict and set(reply) == {'ok', 'recoveredOutputs', 'ironwoodRecovery'}
         and reply['ok'] is True, name + ' recovery response')
    traces, outputs = reply['ironwoodRecovery'], reply['recoveredOutputs']
    need(type(traces) is list and type(outputs) is list and
         len(traces) == len(req['actions']) == len(outputs) == 2, name + ' recovery inventory')
    values = []
    for i, (action, trace, output) in enumerate(zip(req['actions'], traces, outputs, strict=True)):
        checked = check_action(bytes.fromhex(action), trace, req['rawSha256'], req['branchId'], i, output)
        values.append(checked['value'])
    exact(values, [5, 0] if case == C else [0, 5], name + ' recovered notes')


def isolated_parent(root, case):
    """For standalone observation probes, establish the same checked predecessor as the session loop."""
    def read(name):
        return json.loads((root / 'Campaign' / (name + '.json')).read_bytes())['observed']
    origin = 'live-h599' if case.startswith('live-') else 'funded-h599' if case == FUNDED else 'h599'
    previous = read(origin)
    projection.check_initial(root, previous, origin)
    for name in projection.lineage(case)[:-1]:
        child = read(name)
        projection.check(root, previous, child, name)
        previous = child
    return previous


def check_resolution(name, resolution, parent, context, occurrences, frames, raw, q, locks):
    """Bind the complete consumed input and arithmetic trace to checked sources."""
    state = parent['historical']['snapshot'][0]['state']
    exact([state['tip'], state['height']], [raw[4:36][::-1].hex(), int(context['height']) - 1],
          name + ' resolution checked predecessor')
    initial = [state[k + 'ValueBalance'] for k in ('transparent', 'sprout', 'sapling', 'orchard', 'ironwood', 'deferred')]
    initial.append(parent['fdldf'])
    parent_coins = [projection._coin(c) for c in parent['entries']]
    entries = [{'key': {'hash': c['hash'], 'index': c['index']}, 'coin': c} for c in parent_coins]
    exact(resolution['parent'], {'context': context, 'balances': list(map(str, initial)),
                                 'reserve': str(state['nsmValueBalance']), 'entries': entries},
          name + ' resolution parent')
    exact(len(resolution['rows']), len(occurrences), name + ' resolution rows')
    current = {(c['hash'], int(c['index'])): c for c in parent_coins}
    physical = initial[:5]
    for ordinal, (occ, resolved, row) in enumerate(zip(occurrences, frames, resolution['rows'], strict=True)):
        cb, spent, outputs, balances, fee, removal = resolved
        body = original_tx(occ, ordinal)
        version, txid, _, _, _, _ = coins._frame(q, body)
        for coin in spent:
            exact(current.pop((coin['hash'], int(coin['index'])), None), coin, name + ' resolution spend')
        created = []
        for index, output in enumerate(outputs):
            coin = {'hash': txid, 'index': str(index), **output, 'created': context['height'],
                    'coinbase': cb, 'version': str(version), 'creator': str(ordinal)}
            if coins._eligible(coin):
                current[(txid, index)] = coin
                created.append(coin)
        signing_result = deltas = economics = None
        if version == 7:
            request = coins._digest_request(q, body, 'all', spent)
            request.update(source=raw.hex(), start=int(occ['span'][0]), limit=int(occ['span'][1]))
            signing_result = signing.expected(request)
            need(signing_result['status'] == 'ok', name + ' signing source')
            source = {'bytes': raw.hex(), 'start': str(occ['span'][0]), 'limit': str(occ['span'][1])}
            deltas = fees.observe({'mode': 'declared', 'source': source})['deltas']
            if cb:
                value = fees.declared(source)
                fields = fees.coinbase(value['effects'][1])
                span = value['maps'][1]['records'][list(value['effects']).index(1)]['payloadSpan']
                economics = {'height': str(fields['height']), 'subsidy': str(fields['subsidy']),
                             'deposits': [[str(k), str(v)] for k, v in fields['deposits']], 'span': span}
        flows = [[sum(int(c['value']) for c in spent), sum(int(c['value']) for c in outputs)], [0, 0]]
        flows += [[max(b, 0), max(-b, 0)] for b in balances]
        physical = [b - a + z for b, (a, z) in zip(physical, flows, strict=True)]
        expected_row = {'ordinal': str(ordinal), 'version': str(version), 'coinbase': cb, 'txid': txid,
                        'spent': spent, 'created': created, 'signing': signing_result, 'fee': str(fee),
                        'voluntary': str(removal), 'deltas': deltas, 'economics': economics,
                        'flows': [[str(a), str(b)] for a, b in flows],
                        'grossIn': str(sum(a for a, _ in flows)), 'grossOut': str(sum(b for _, b in flows)),
                        'after': list(map(str, physical))}
        exact(row, expected_row, name + ' resolution row ' + str(ordinal))
    inventory = sorted(current.values(), key=lambda c: (int.from_bytes(bytes.fromhex(c['hash']), 'little'), int(c['index'])))
    exact(resolution['inventory'], inventory, name + ' resolution inventory')
    gross = sum(f[4] for f in frames)
    voluntary = sum(f[5] for f in frames)
    reserve = state['nsmValueBalance']
    height = int(context['height'])
    scheduled = (1_250_000_000 // 2 // 3) // (1 << ((1458 + height - 480) // 864))
    additional = (reserve * (6_931_680_000 // 864) + 9_999_999_999) // 10_000_000_000
    mandatory = 6 * gross // 10
    child = reserve - additional + mandatory + voluntary
    final = physical + [initial[5] + locks[0], initial[6] + locks[1]]
    cb = frames[0]
    minted = sum(int(c['value']) for c in cb[2]) - sum(cb[3])
    source = projection._source(bytes.fromhex(occurrences[0]['rawHex']))
    if occurrences[0]['format'] == 'v7':
        declared = fees.declared(source)
        fields = fees.coinbase(declared['effects'][1])
        deposits = [(kind, value) for kind, value in enumerate(locks) if value]
        exact((fields['height'], fields['subsidy'], fields['deposits'], declared['feeDelta']),
              (height, scheduled + additional, deposits, gross), name + ' coinbase economic claim')
        exact(minted + cb[5], scheduled + additional - sum(locks) + gross - mandatory,
              name + ' coinbase payout')
    else:
        projection.legacy_claim(parent['historical']['profile']['consensus'], height, minted, *locks,
                                scheduled + additional, gross - mandatory)
    summary = {'id': q['id'], 'scope': 'conditional-coins', 'grossFees': gross,
               'voluntary': voluntary, 'coinbaseVoluntary': frames[0][5], 'mandatory': mandatory,
               'miner': gross - mandatory, 'scheduled': scheduled, 'additional': additional,
               'subsidy': scheduled + additional, 'deposits': sum(locks),
               'afterPayout': reserve - additional, 'afterFees': reserve - additional + mandatory,
               'childReserve': child, 'physicalDelta': sum(physical) - sum(initial[:5]),
               'issuedDelta': sum(final) - sum(initial), 'reserveDelta': child - reserve}
    for key, value in summary.items():
        exact(resolution[key], value if key in ('id', 'scope') else str(value), name + ' resolution ' + key)
    exact(resolution['balances'], list(map(str, final)), name + ' resolution balances')
    exact(set(resolution), set(summary) | {'parent', 'rows', 'inventory', 'balances'}, name + ' resolution fields')
 
 
def operation_check(name, a, original, session, generation, success, *, root, profile, fault='',
                    parent=None, transcript=None, history=None):
    fields, stages = expected(name, success, fault, generation, root)
    need(set(a) == fields and a['stages'] == stages, name + ' stage prefix')
    raw = bytes.fromhex(original['sourceHex'])
    fingerprint = sha256(raw).hexdigest()
    header = sha256(sha256(raw[:1487]).digest()).digest()[::-1].hex()
    height = int(name.split('-h')[-1][:3] if name.startswith(('live-', 'funded-')) else name[1:4])
    exact([a['generation'], a['parent'], a['height'], a['receivedAt'], a['profile']],
          [generation, raw[4:36][::-1].hex(), height, original['receivedAt'], profile], name + ' source and deployment')
    need(type(a['treeJob']) is int and a['treeJob'] > 0, name + ' tree job')
    if 'equihash' in fields:
        exact(a['equihash'], {'request': {'job': generation, 'n': 200, 'k': 9, 'raw': raw[:1487].hex()},
                              'valid': name not in INVALID_EQ}, name + ' Equihash request and verdict')
    if 'history' not in fields:
        exact([a['sapling'], a['action']], [[], []], name + ' premature tree exchange')
    if 'earlySource' in fields:
        need(a['earlySource'] == fingerprint, name + ' early original')
        return
    case = C if name == 'h602-bad-pq-signature' else ORIGINALS.get(name, name)
    exact(a['scope'], {'block': header, 'fingerprint': fingerprint, 'generation': generation, 'session': session},
          name + ' input scope')
    if parent is None:
        parent = isolated_parent(root, case)
    before = parent['historical']['snapshot'][0]['state']
    exact([before['tip'], before['height']], [a['parent'], height - 1], name + ' checked predecessor')
    need(a['revision'] == 'a2273ec795575a5d2e509fedec37b771c610b598', name + ' revision')
    cut = {'profile': profile, 'parentId': raw[4:36].hex(), 'parent': str(height - 1), 'height': str(height),
           'activation': '600', 'maxSubsidy': '1250000000', 'revision': 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'}
    resolution = a['resolution']
    need(resolution['id'] == f'{session}:{generation}' and resolution['parent']['context'] == cut,
         name + ' resolution owner')
    rows = resolution['rows']
    # Extra histories exercise the same publication checks without changing the
    # required inventory of the earlier sealed acceptance campaign.
    versions = {'h600-coinbase-removal': [7], 'h600-sigops-limit': [6], 'h604-continuation': [6]}.get(case) or VERSIONS[case]
    exact([r['version'] for r in rows], list(map(str, versions)), name + ' complete formats')
    parsed = projection._parsed(raw)
    occurrences = parsed['occurrences']
    _, resolved, effects, _ = projection._project_transactions(parent['entries'], parsed, height)
    q = {'id': resolution['id'], 'epoch': str(projection.BRANCH), 'job': str(generation), 'budget': '2000000'}
    locks = (12500002, 8333334) if name.startswith('live-') or case == FUNDED else (0, 0)
    need((a['deferred'], a['fdldf']) == locks, name + ' lockboxes')
    check_resolution(name, resolution, parent, cut, occurrences, resolved, raw, q, locks)
    frames = [coins._frame(q, original_tx(occ, i)) for i, occ in enumerate(occurrences)]
    check_scripts(name, case, a, occurrences, frames, rows)
    cost = int(case in (C, L2))
    if cost:
        need(rows[1]['spent'][0]['kind'] == 'pq' and (rows[1]['fee'], rows[1]['voluntary']) == ('13', '2'),
             name + ' subsequent PQ spend')
    if case == B:
        need(rows[2]['spent'][0]['creator'] == '1' and rows[2]['spent'][0]['hash'] == rows[1]['txid'] and
             [(r['fee'], r['voluntary']) for r in rows] == [('0', '0'), ('7', '0'), ('4', '0'), ('11', '3')],
             name + ' same-block V7 to V5')
    if 'shielded' in fields:
        check_jobs(name, case, a, raw, occurrences, q, rows, cut)
        check_recovery(name, case, a, raw, occurrences)
    if 'history' in fields:
        if history is None:
            history = projection._history(root, case)
        exact(a['history'], {'leaves': height - 599, 'branch': projection.BRANCH, 'nodes': history['nodeCount'],
                             'root': history['root']}, name + ' history construction')
        if transcript is None:
            transcript = runtime.transcript(root)
        runtime.check(a, before, effects, header, fingerprint, transcript)
    if success:
        need(a['status'] == 'ok', name + ' success status')
        total = 20000 if case == 'h600-sigops-limit' else cost
        exact(a['charges'], {'total': total, 'pq': cost, 'p2sh': 0, 'dynamic': cost, 'covered': cost * 7858},
              name + ' actual PQ charge')
