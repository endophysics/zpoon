"""Required operation prefixes, selected independently of the observed status.

The reader checks source joins and native observations; it never reinterprets
receipt substitution as a primitive failure or runs a native verifier.
"""
from hashlib import sha256

import nu8_acceptance_projection as projection
from nu8_recoverable import recovery_request
import typed_coin_reference as coins
import v7_authorization_reference as authorization
import v7_digest_reference as signing
import zip229_reference as v6
import zip244_reference as v5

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
    if name in EARLY:
        return fields | {'earlySource'}, MILESTONES[:1]
    if name in CHEAP:
        return fields | {'earlySource'}, MILESTONES[:2]
    fields.add('equihash')
    if name in HEADER:
        return fields | {'earlySource'}, MILESTONES[:2]
    fields.update(PLANNED)
    if name == TRANSPARENT:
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


def check_jobs(name, case, a, raw, occurrences, q, rows, cut):
    expected_jobs = JOBS.get(case, [])
    need(len(a['shielded']) == len(expected_jobs), name + ' shielded job count')
    bad = []
    plans = {}
    for observation, (i, pool, roles) in zip(a['shielded'], expected_jobs, strict=True):
        req, reply = observation['request'], observation['response']
        need(reply['request'] == req and req['pool'] == pool and req['revision'] ==
             ('Sapling' if pool == 'sapling' else 'PostNu6_3'), name + ' request echo / protocol')
        calls, scope = reply['calls'], req['scope']
        need([(c['role'], c['index']) for c in calls] == roles, name + ' proof and signature inventory')
        need(all(type(c['accepted']) is bool for c in calls), name + ' primitive outcome')
        bad.extend((pool, c['role'], c['index']) for c in calls if not c['accepted'])
        row, occ = rows[i], occurrences[i]
        start, stop = map(int, occ['span'])
        tx = raw[start:stop]
        need(tx.hex() == occ['rawHex'] and scope['cut'] == cut and int(scope['job']) == a['generation'] and
             int(scope['ordinal']) == i, name + ' shielded source')
        if row['version'] == '7':
            need(scope['source'] == [str(start), str(stop)] and scope['txid'] == row['txid'] and
                 scope['auth'] == row['signing']['auth'], name + ' V7 source span')
            if i not in plans:
                request = {**q, 'transactions': [original_tx(occ, i)],
                           'entries': [{'coin': c} for c in row['spent']], 'context': cut}
                plans[i] = {plan['pool']: plan for plan in authorization.inventory(request, 0)}
            plan = plans[i][pool]
            need(plan['bundle'] == req['bundle'] and all(
                c['args'] == required['args'] for c, required in zip(calls, plan['calls'], strict=True)),
                name + ' V7 original per-site calls')
        else:
            lib = v5 if row['version'] == '5' else v6
            message = lib.signature_tree(lib.parse(tx), {'target': 'shielded', 'inputIndex': None,
                                         'hashType': None, 'previousOutputs': []})['digest']
            need(scope == {'cut': cut, 'job': a['generation'], 'ordinal': i, 'start': start, 'stop': stop,
                           'source': tx.hex(), 'previous': [], 'header': projection._display(a['scope']['block']),
                           'fingerprint': projection._display(a['scope']['fingerprint'])}, name + ' old scope')
            bundle = req['bundle']
            for call in calls:
                args = call['args']
                if 'message' in args:
                    if call['role'] == 'binding':
                        item = bundle['binding']
                    else:
                        item = bundle['spends' if pool == 'sapling' else 'actions'][call['index']]['auth']
                    need(args['message'] == message == item['message'] and args['signature'] == item['signature'] and
                         bytes.fromhex(args['signature']) in tx, name + ' common-message authorization')
                else:
                    need(bytes.fromhex(args['proof']) in tx, name + ' old proof source')
    need(bad == ([FALSE[name]] if name in FALSE else []), name + ' native false site')


def check_recovery(name, case, a, raw, occurrences):
    jobs = a['recovery']
    need(len(jobs) == int(case in (C, L2)), name + ' recovery cardinality')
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
    need(jobs[0]['exit'] == 0 and jobs[0]['request'] == req, name + ' recovery source')
    reply = jobs[0]['response']
    if name == RECOVERY:
        need(reply == {'ok': False, 'code': 'invalid-note', 'actionIndex': 0, 'request': req}, name + ' invalid note')
        return
    values = [5, 0] if case == C else [0, 5]
    need(reply['ok'] is True and [(x['outputIndex'], x['value']) for x in reply['recoveredOutputs']] ==
         list(enumerate(values)), name + ' recovered notes')
    need([(x['actionIndex'], x['action'], x['rawSha256'], x['branchId']) for x in reply['ironwoodRecovery']] ==
         [(i, action, req['rawSha256'], req['branchId']) for i, action in enumerate(req['actions'])],
         name + ' recovery observations')
    roles = ['ock', 'out', 'pkd', 'shared', 'kdf', 'note', 'esk', 'gd', 'psi', 'rcm', 'commit', 'epk']
    need(all([call['role'] for call in row['calls']] == roles for row in reply['ironwoodRecovery']),
         name + ' recovery operations')


def operation_check(name, a, original, session, generation, success, *, root, profile, fault=''):
    fields, stages = expected(name, success, fault, generation, root)
    need(set(a) == fields and a['stages'] == stages, name + ' stage prefix')
    raw = bytes.fromhex(original['sourceHex'])
    fingerprint = sha256(raw).hexdigest()
    header = sha256(sha256(raw[:1487]).digest()).digest()[::-1].hex()
    height = int(name.split('-h')[-1][:3] if name.startswith(('live-', 'funded-')) else name[1:4])
    need(a['generation'] == generation and a['parent'] == raw[4:36][::-1].hex() and a['height'] == height and
         a['receivedAt'] == original['receivedAt'] and a['profile'] == profile and a['treeJob'] > 0,
         name + ' source and deployment')
    if 'equihash' in fields:
        need(a['equihash'] == {'request': {'job': generation, 'n': 200, 'k': 9, 'raw': raw[:1487].hex()},
                                'valid': name not in INVALID_EQ}, name + ' Equihash request and verdict')
    if 'history' not in fields:
        need(not a['sapling'] and not a['action'], name + ' premature tree exchange')
    if 'earlySource' in fields:
        need(a['earlySource'] == fingerprint, name + ' early original')
        return
    case = ORIGINALS.get(name, name)
    need(a['scope'] == {'block': header, 'fingerprint': fingerprint, 'generation': generation, 'session': session},
         name + ' input scope')
    need(a['revision'] == 'a2273ec795575a5d2e509fedec37b771c610b598', name + ' revision')
    cut = {'profile': profile, 'parentId': raw[4:36].hex(), 'parent': str(height - 1), 'height': str(height),
           'activation': '600', 'maxSubsidy': '1250000000', 'revision': 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'}
    resolution = a['resolution']
    need(resolution['id'] == f'{session}:{generation}' and resolution['parent']['context'] == cut,
         name + ' resolution owner')
    rows = resolution['rows']
    need([int(r['version']) for r in rows] == VERSIONS[case], name + ' complete formats')
    occurrences = projection._parsed(raw)['occurrences']
    q = {'id': resolution['id'], 'epoch': str(projection.BRANCH), 'job': str(generation), 'budget': '2000000'}
    for i, (row, occ) in enumerate(zip(rows, occurrences, strict=True)):
        body = original_tx(occ, i)
        version, txid, cb, ins, _, _ = coins._frame(q, body)
        need((int(row['ordinal']), row['txid'], int(row['version']), row['coinbase']) == (i, txid, version, cb) and
             [(x['hash'], int(x['index']), x['kind']) for x in row['spent']] == ins, name + ' resolution occurrence')
        if version == 7:
            signature = signing.expected(coins._digest_request(q, body, 'all', row['spent']))
            seen = row['signing']
            need(seen['job'] == generation and seen['occurrence'] == i and [seen['start'], seen['limit']] ==
                 list(map(int, occ['span'])) and all(seen[k] == signature[k] for k in ('txid', 'auth', 'signatures')),
                 name + ' original signing sites')
    need([(r['transaction'], r['input'], r['events']) for r in a['old']] ==
         ([(2, 0, [])] if case == B else []), name + ' old Script sites')
    legacy = a['transparent']['legacy']
    expected_legacy = ([(1, 'falseTop')] if name == TRANSPARENT else [(1, 'ok'), (3, 'ok')] if case == B
                       else [(1, 'ok')] if case in (L1, X) else [])
    need([(r['occurrence'], r['outcome']) for r in legacy] == expected_legacy, name + ' legacy outcomes')
    for r in legacy:
        row = rows[r['occurrence']]
        need(r['index'] == 0 and r['lock'] == row['spent'][0]['script'] and
             r['message'] == row['signing']['signatures'][0]['digest'] and
             r['unlock'] in occurrences[r['occurrence']]['rawHex'], name + ' Script association')
        if r['occurrence'] == 1:
            events = r['events']
            need([e['kind'] for e in events] == ['hash', 'attempt', 'verify'] and
                 events[-1]['result'] is (name != TRANSPARENT) and events[-1]['digest'] == r['message'] and
                 events[-1]['der'] in r['unlock'], name + ' original ECDSA result')
        else:
            need(not r['events'], name + ' unexpected Script primitives')
    cost = int(case in (C, L2))
    pq = a['transparent']['pq']
    need([(r['occurrence'], r['index'], r['dynamic'], r['sigops'], r['outcome']) for r in pq] ==
         [(1, 0, 1, 1, 'ok')] * cost, name + ' PQ input')
    if cost:
        need(rows[1]['spent'][0]['kind'] == 'pq' and (rows[1]['fee'], rows[1]['voluntary']) == ('13', '2') and
             pq[0]['message'] == rows[1]['signing']['signatures'][0]['digest'] and
             [e['accepted'] for e in pq[0]['events']] == [True], name + ' subsequent PQ spend')
    if case == B:
        need(rows[2]['spent'][0]['creator'] == '1' and rows[2]['spent'][0]['hash'] == rows[1]['txid'] and
             [(r['fee'], r['voluntary']) for r in rows] == [('0', '0'), ('7', '0'), ('4', '0'), ('11', '3')],
             name + ' same-block V7 to V5')
    locks = (12500002, 8333334) if name.startswith('live-') or case == FUNDED else (0, 0)
    need((a['deferred'], a['fdldf']) == locks and int(resolution['deposits']) == sum(locks), name + ' lockboxes')
    if 'shielded' in fields:
        check_jobs(name, case, a, raw, occurrences, q, rows, cut)
        check_recovery(name, case, a, raw, occurrences)
    if 'history' in fields:
        need(a['history']['leaves'] == height - 599 and a['history']['branch'] == projection.BRANCH and
             a['history']['root'] == projection._history(root, case)['root'], name + ' history construction')
        # The two H603 alternatives append the same number of commitments.
        # The live Ironwood append starts from the original H599 frontier.
        cardinality = {B: (64, 131), C: (64, 129), L2: (64, 131), D: (98, 129), SPENDS: (98, 129)}
        need((len(a['sapling']), len(a['action'])) == cardinality.get(case, (64, 96)),
             name + ' tree cardinality')
        for pool in ('sapling', 'action'):
            need(a[pool] and all(x['replies'] and x['request']['job'] == a['treeJob'] and
                 x['request']['rawSha256'] == fingerprint and x['request']['candidate'] == header and
                 x['request']['parent'] == a['parent'] and [r['request'] for r in x['replies']] == [x['request']]
                 for x in a[pool]), name + ' ' + pool + ' exchange')
    if success:
        need(a['status'] == 'ok' and a['charges'] == {'total': cost, 'pq': cost, 'p2sh': 0,
             'dynamic': cost, 'covered': cost * 7858}, name + ' actual PQ charge')
