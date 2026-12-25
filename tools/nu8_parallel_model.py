"""No-native demand projection for the configured NU8 V5/V6/V7 route.

`plan` binds original bytes and the installed predecessor, not provider replies.
It describes source instances *conditional* on the real admission and preparation
checks; it does not replace them. `project` joins already checked serial receipts
from the transition reader. A visible prefix is not an IO trace: dropped logs,
checker replays, speculative calls, and provider-internal arithmetic are not
inferred from it. Neither API can authorize or publish state.
"""
from collections import Counter
from hashlib import sha256
import json

import nu8_acceptance_projection as source
from nu8_acceptance_bundles import legacy_plan
from nu8_acceptance_exact import exact
from nu8_acceptance_stages import modern_scope
from nu8_resource_old import _frontiers
import typed_coin_reference as coins
import v7_authorization_reference as modern
import v7_digest_reference as signing
from v7_reference import SOURCE as _FEE_REVISION
import v7_shielded_reference as shielded
import zip229_reference as v6
import zip244_reference as v5


_FAMILIES = ('legacyV7', 'pqV7', 'oldScript', 'shielded', 'recovery')
_MILESTONES = ('admitted', 'prepared', 'planned', 'collected', 'authorized', 'built', 'constructed')
_RECOVERY_REVISION = 'a2273ec795575a5d2e509fedec37b771c610b598'
_BUDGET = 2_000_000
_POOLS = source.POOLS
_LEGACY_LIB = {5: v5, 6: v6}


def _digest(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def _size(value):
    return len(value) // 2


def _exact(label, actual, expected):
    exact(actual, expected, 'parallel demand: ' + label)


def _cut(before):
    historical = before['historical']
    state = historical['snapshot'][0]['state']
    profile = historical['profile']
    consensus = profile['consensus']
    return state, consensus, {
        'profile': profile['profileSha256'], 'parentId': source._display(state['tip']),
        'parent': str(state['height']), 'height': str(state['height'] + 1),
        'activation': str(consensus['activations']['nu8']),
        'maxSubsidy': str(consensus['subsidy']['maxSubsidy']), 'revision': _FEE_REVISION,
    }


def _previous(tx):
    return [{'value': int(c['value']), 'scriptPubKey': c['script']} for c in tx['spent']]


def _parent_report(before, state, cut, entries):
    names = ('transparent', 'sprout', 'sapling', 'orchard', 'ironwood', 'deferred')
    return {'context': cut, 'balances': [str(state[k + 'ValueBalance']) for k in names] + [str(before['fdldf'])],
            'reserve': str(state['nsmValueBalance']),
            'entries': [{'key': {'hash': c['hash'], 'index': c['index']}, 'coin': c} for c in entries]}


def _pool_shapes(version, detail, decoded):
    if version == 7:
        effects = {k: source._modern_event(p) for k, p in zip(_POOLS, decoded, strict=True)}
        for k, p in zip(_POOLS, decoded, strict=True):
            present = p['status'] == 'projected'
            actions = p.get('actions', [])
            effects[k].update(presence='present' if present else 'absent', balance=int(p.get('balance', 0)),
                              spends=len(p.get('spends', [])), outputs=len(p.get('outputs', [])),
                              actions=len(actions), actionBytes=sum(_size(f[2]) for a in actions for f in a[1]))
        return effects
    effects = source._legacy_events(detail, version)
    for k in _POOLS:
        if version == 5 and k == 'ironwood':
            effects[k].update(presence='not-in-format', balance=0, spends=0, outputs=0, actions=0, actionBytes=0)
        else:
            count = len(effects[k]['leaves']) if k != 'sapling' else 0
            spends = len(detail[k]['spends']) if k == 'sapling' else 0
            outputs = len(detail[k]['outputs']) if k == 'sapling' else 0
            # Action effect wire includes ciphertexts, not its signature or the bundle proof.
            actions = detail[k]['actions'] if count else ()
            size = sum(a['outCiphertext']['location'][1] - a['cv']['location'][0] for a in actions)
            balance = detail[k]['valueBalance']
            effects[k].update(presence='present' if count or spends or outputs else 'empty',
                              balance=0 if balance is None else int(balance['value']),
                              spends=spends, outputs=outputs, actions=count, actionBytes=size)
    return effects


def _shape(call, previous, job, ordinal):
    args = call['args']
    proof = args['kind'] == 'proof'
    row_widths = [len(row) for row in args['instances']] if proof else []
    if proof:
        primitive = 'halo2ActionProof' if call['role'] == 'aggregateProof' else 'saplingGroth16Proof'
    else:
        primitive = 'redJubjub' if job['pool'] == 'sapling' else 'redPallas'
    return {'role': call['role'], 'index': call['index'], 'args': args, 'primitive': primitive,
            'dependsOn': [previous], 'id': f"{job['id']}/call:{ordinal}",
            'proofBytes': _size(args['proof']) if proof else 0,
            'signatureBytes': 0 if proof else _size(args['signature']),
            'messageBytes': 0 if proof else _size(args['message']),
            'keyBytes': 0 if proof else _size(args['key']),
            'instanceRows': len(row_widths), 'instanceFields': sum(row_widths),
            'instanceBytes': sum(_size(field) for row in args.get('instances', []) for field in row)}


def _graph(out):
    """Ordered preparation and the actual family barriers, not flat tx execution."""
    nodes = {}

    def add(key, *parents):
        nodes[key] = list(dict.fromkeys(parents))
        return key

    add('admission')
    previous = add('framing', 'admission')
    for tx in out['occurrences']:
        if 'spent' not in tx:
            break
        creators = (f"resolve:{c['creator']}" for c in tx['spent'] if c['creator'] is not None)
        previous = add(f"resolve:{tx['ordinal']}", previous, *creators)
    add('prepared', previous)
    previous = add('header', 'prepared')
    for tx in out['occurrences']:
        previous = add(f"effects:{tx['ordinal']}", previous)
    previous = add('plan', previous)
    for family in _FAMILIES:
        if family == 'shielded':
            previous = add('transparentCheck', previous)
        jobs = out['jobs'][family]
        if jobs:
            for j in jobs:
                own = [f"resolve:{j['occurrence']}"]
                if family in ('shielded', 'recovery'):
                    own.append(f"effects:{j['occurrence']}")
                add(j['id'], previous, *own)
            previous = add(f'{family}:drained', *(j['id'] for j in jobs))
    add('authorize', previous)
    add('trees', 'authorize')
    add('historyAndComparison', 'trees')
    add('publication', 'historyAndComparison')
    return nodes


def _source_problems(before, out):
    """Anchor membership is against the parent; nullifiers are seen in wire order."""
    for tx in out['occurrences']:
        orchard = tx['pools']['orchard']
        if orchard['balance'] < 0 or (tx['coinbase'] and orchard['presence'] == 'present'):
            return {'stage': 'effects', 'reason': 'orchard restriction', 'occurrence': tx['ordinal']}
    maps = before['historical']['maps']
    for pool in _POOLS:
        anchors = {key for key, _ in maps[pool + 'Anchors']}
        for tx in out['occurrences']:
            event = tx['pools'][pool]
            if event['anchor'] is not None and source._display(event['anchor']) not in anchors:
                return {'stage': 'effects', 'reason': 'unknown-parent-anchor', 'pool': pool,
                        'occurrence': tx['ordinal']}
    for pool in _POOLS:
        seen = {key for key, _ in maps[pool + 'Nullifiers']}
        for tx in out['occurrences']:
            for wire in tx['pools'][pool]['nullifiers']:
                key = source._display(wire)
                if key in seen:
                    return {'stage': 'effects', 'reason': 'duplicate-nullifier', 'pool': pool,
                            'occurrence': tx['ordinal']}
                seen.add(key)
    return None


def _bind_jobs(out, frames, requests, q, raw, cut):
    def add(family, tx, role, **args):
        jobs = out['jobs'][family]
        j = dict(id=f'{family}:{len(jobs)}', slot=len(jobs), family=family, occurrence=tx['ordinal'],
                 version=tx['version'], role=role, sourceSpan=tx['sourceSpan'], **args)
        jobs.append(j)
        return j

    for tx, frame, req in zip(out['occurrences'], frames, requests, strict=True):
        version, _, cb, _, outputs, detail = frame
        spent = tx['spent']
        parsed = tx['pools']
        start, stop = tx['sourceSpan']
        branch = int(q['epoch'])
        if version == 7:
            sig = signing.expected(coins._digest_request(q, req, 'all', spent))
            if sig['status'] != 'ok':
                return {'stage': 'typed-signing', 'reason': sig['error'], 'occurrence': tx['ordinal']}
            messages = {(s['kind'], s['index']): s['digest'] for s in sig['signatures'] if s['type'] == 0}
            tx['signing'] = {'auth': sig['auth'], 'sites': sig['signatures'],
                             'blake2b256Inputs': [[h['role'], _size(h['input'])] for h in sig['trace']]}
            if not cb and detail is not None:
                for family, kind, key in (('legacyV7', 'legacy', 'inputs'), ('pqV7', 'pq', 'pqInputs')):
                    vm_coins = (c for c in spent if c['kind'] == kind)
                    for i, (inp, coin) in enumerate(zip(detail[key], vm_coins, strict=True)):
                        a, b, script = inp['auth']['scriptSig']
                        add(family, tx, kind + 'Input', index=i, coin=coin, script=script,
                            scriptSpan=[int(a), int(b)], lockTime=int(detail['lockTime'][0]) if detail['lockTime'] else 0,
                            sequence=int(inp['sequence'][0]), outputCount=len(outputs), message=messages[kind, i],
                            # This is the charging cap, not a prediction of which signature sites execute.
                            signatureTrialCap=min(_size(script) // 7812, 20) if kind == 'pq' else None)
        else:
            lib = _LEGACY_LIB[version]
            tree = lib.signature_tree(lib.parse(raw, start, stop), {
                'target': 'shielded', 'inputIndex': None, 'hashType': None, 'previousOutputs': _previous(tx)})
            tx['oldShieldedDigest'] = {'message': tree['digest'], 'blake2b256Inputs': [
                [n['stage'], _size(n['input'])] for layer in _frontiers(tree) for n in layer]}
            if not cb:
                for i, (inp, coin) in enumerate(zip(detail['transparent']['inputs'], spent, strict=True)):
                    field = inp['scriptSig']
                    add('oldScript', tx, 'legacyInput', index=i, coin=coin, script=field['wireHex'],
                        scriptSpan=field['location'], lockTime=detail['lockTime']['value'],
                        sequence=inp['sequence']['value'], outputCount=len(outputs),
                        messagePolicy='per-reached-trial-original-V' + str(version))

        pools = [pool for pool in _POOLS if parsed[pool]['presence'] == 'present']
        if not pools:
            continue
        if version == 7:
            plans = modern.inventory({**q, 'transactions': [req], 'context': cut,
                                      'entries': [{'coin': c} for c in spent]}, 0)
        else:
            plans = [legacy_plan(raw[start:stop], version, pool, spent) for pool in pools]
        _exact('decoded pools', [b['pool'] for b in plans], pools)
        for b in plans:
            pool = b['pool']
            scope = None
            if version == 7:
                row = {'ordinal': str(tx['ordinal']), 'txid': tx['txid'], 'signing': tx['signing']}
                scope = modern_scope(raw, {'span': tx['sourceSpan']}, q, row, cut, pool)
                del scope['job']  # Operational ownership is supplied only by the checked attempt.
            shape = parsed[pool]
            j = add('shielded', tx, 'bundle', pool=pool, revision=b['revision'], bundle=b['bundle'],
                    actionCount=shape['actions'], actionBytes=shape['actionBytes'], instanceScope=scope,
                    bindingFold={'commitments': shape['actions'] + shape['spends'] + shape['outputs'],
                                 'valueGeneratorMultiplications': 1})
            calls, previous = [], j['id']
            for ordinal, call in enumerate(b['calls']):
                item = _shape(call, previous, j, ordinal)
                calls.append(item)
                previous = item['id']
            j['calls'] = calls
        if cb and 'ironwood' in pools:
            if version == 7:
                decoded = shielded.observe({**req['source'], 'budget': dict.fromkeys(
                    ('perMap', 'entries', 'payload', 'totalPayload', 'items'), q['budget'])})['pools'][2]
                actions = [''.join(field[2] for field in fields) for _, fields in decoded['actions']]
            else:
                actions = [(x.cv + x.nullifier + x.rk + x.cmx + x.ephemeral_key + x.encrypted_ciphertext +
                            x.out_ciphertext).hex() for x in v6.parse(raw[start:stop]).ironwood.actions]
            request = {'recovery': 'ironwood-v3', 'rawSha256': out['binding']['sourceSha256'],
                       'branchId': branch, 'actions': actions}
            add('recovery', tx, 'coinbaseIronwood', revision=_RECOVERY_REVISION, request=request,
                actionCount=len(actions), actionBytes=sum(map(_size, actions)))
    return None


def plan(frame: dict, before: dict) -> dict:
    """Return JSON-ready source membership, typed context and a phase-barrier DAG.

    `frame` is exactly the original block frame (`sourceHex`, `receivedAt`);
    `before` is the installed `.observed` at this candidate's actual predecessor,
    including a private prefix for a replacement. No attempt or provider is needed.
    `sourceProblem` flags a blocking fact found by this projection, not acceptance
    precedence. `conditional` does not predict contextual or economic success.
    """
    raw = bytes.fromhex(frame['sourceHex'])
    block_hex = raw.hex()
    state, consensus, cut = _cut(before)
    height = int(cut['height'])
    parent = state['tip']
    fingerprint = sha256(raw).hexdigest()
    parsed = source.block.expected({'id': 'parallel-plan', 'job': 0, 'sourceHex': block_hex,
                                    'start': 0, 'limit': len(raw), 'countBudget': _BUDGET,
                                    'budget': _BUDGET, 'framingOnly': True})
    header_span = parsed.get('headerSpan')
    # The supported protocol uses N=200/K=9 (the checked header is 1487 bytes).
    header = sha256(sha256(raw[:header_span[1]]).digest()).digest()[::-1].hex() if header_span else None
    out = {'schema': 'nu8-source-demand-v1', 'status': 'conditional', 'sourceProblem': None,
           'binding': {'sourceHex': block_hex, 'sourceSha256': fingerprint, 'receivedAt': frame['receivedAt'],
                       'headerId': header, 'headerSpan': header_span, 'predecessor': parent,
                       'predecessorSha256': _digest(before), 'decision': before['decision'],
                       'stop': before['stop'], 'cut': cut, 'branch': source.BRANCH},
           'occurrences': [], 'jobs': {family: [] for family in _FAMILIES}, 'inventoryComplete': False,
           'graphMeaning': ('Prerequisites for bounded in-order family waves; transaction resolution and '
                            'effect streams are ordered. Bundle and VM call chains are nested in their '
                            'jobs. Recovery uses fixed coinbase bytes; its shielded drain dependency '
                            'is collector order, not a proof-input dependency. No job publishes.')}

    def finish(problem=None):
        if problem:
            out.update(status='source-problem', sourceProblem=problem)
        if not out['inventoryComplete']:
            for members in out['jobs'].values():
                members.clear()
        out['dependsOn'] = _graph(out)
        return out

    if parsed['status'] != 'ok':
        return finish({'stage': 'framing', **parsed['error']})
    if not parsed['count']:
        return finish({'stage': 'framing', 'reason': 'empty block'})
    if raw[4:36].hex() != cut['parentId']:
        return finish({'stage': 'context', 'reason': 'foreign predecessor'})
    if consensus['activations']['nu8'] is None or height < int(cut['activation']) or (
            before['stop'] is not None and height >= before['stop']):
        return finish({'stage': 'context', 'reason': 'outside configured NU8 window'})

    q = {'id': 'parallel-plan', 'epoch': str(source.BRANCH), 'job': '0', 'budget': str(_BUDGET)}
    frames, requests = [], []
    for occurrence in parsed['occurrences']:
        ordinal, span = occurrence['ordinal'], occurrence['span']
        tx = {'ordinal': ordinal, 'sourceSpan': span, 'format': occurrence['format']}
        out['occurrences'].append(tx)
        if tx['format'] not in ('v5', 'v6', 'v7'):
            return finish({'stage': 'framing', 'reason': 'outside V5/V6/V7', 'occurrence': ordinal})
        req = {'source': {'bytes': block_hex, 'start': str(span[0]), 'limit': str(span[1])},
               'ordinal': str(ordinal), 'selection': None}
        try:
            v, txid, cb, inputs, outputs, detail = coins._frame(q, req)
            pools = None
            if v == 7:
                budget = dict.fromkeys(('perMap', 'entries', 'payload', 'totalPayload', 'items'), q['budget'])
                view = shielded.observe({**req['source'], 'budget': budget})
                if 'error' in view:
                    raise ValueError('shielded wire projection')
                pools = view['pools']
            tx.update(version=v, txid=txid, coinbase=cb, inputs=[list(p) for p in inputs], outputs=outputs,
                      pools=_pool_shapes(v, detail, pools))
        except (ValueError, coins.fees.Invalid) as exc:
            return finish({'stage': 'typed-framing', 'reason': str(exc), 'occurrence': ordinal})
        frames.append((v, txid, cb, inputs, outputs, detail))
        requests.append(req)

    entries = [source._coin(c) for c in before['entries']]
    current = {coins._point(c): c for c in entries}
    if len(current) != len(entries):
        raise ValueError('parallel demand: duplicate installed outpoint')
    out['binding']['resolutionParentSha256'] = _digest(_parent_report(before, state, cut, entries))
    maturity = consensus['subsidy']['coinbaseMaturity']
    initial = {h for h, _ in current}
    seen = set()
    for tx, (version, txid, cb, inputs, outputs, _) in zip(out['occurrences'], frames, strict=True):
        ordinal = tx['ordinal']

        def refused(reason, **detail):
            return finish(dict(stage='resolution', reason=reason, occurrence=ordinal, **detail))

        if cb != (ordinal == 0):
            return refused('coinbase occurrence')
        if txid in seen or txid in initial:
            return refused('duplicate transaction')
        seen.add(txid)
        spent = []
        for i, (h, index, kind) in enumerate(inputs):
            c = current.pop((h, index), None)
            if c is None or c['kind'] != kind:
                return refused('missing or wrong-kind spent coin', input=i)
            if c['coinbase'] and height < int(c['created']) + maturity:
                return refused('immature coinbase', input=i)
            spent.append(c)
        created = []
        for index, output in enumerate(outputs):
            c = dict(hash=txid, index=str(index), **output, created=str(height), coinbase=cb,
                     version=str(version), creator=str(ordinal))
            if coins._eligible(c):
                if (txid, index) in current:
                    return refused('overwritten outpoint', output=index)
                current[txid, index] = c
                created.append(c)
        tx.update(spent=spent, created=created)
    problem = _source_problems(before, out)
    try:
        instance_problem = _bind_jobs(out, frames, requests, q, raw, cut)
    except (ValueError, coins.fees.Invalid) as exc:
        # Instance decoding can refuse: the native acceptance outcome is not inferred.
        instance_problem = {'stage': 'instance-decoding', 'reason': str(exc)}
    out['inventoryComplete'] = instance_problem is None
    return finish(problem or instance_problem)


def _vm_path(job, reply, tx, raw):
    """Retained order only: attempts are local control events, not verifications."""
    family = job['family']
    outcome = reply.get('outcome')
    if family == 'oldScript':
        _exact('old job location', [reply['transaction'], reply['input']], [job['occurrence'], job['index']])
    else:
        _exact('VM job location and message',
               [reply[k] for k in ('occurrence', 'index', 'lockTime', 'sequence', 'message')],
               [job[k] for k in ('occurrence', 'index', 'lockTime', 'sequence', 'message')])
        if family == 'legacyV7':
            _exact('legacy scripts', [reply['unlock'], reply['lock']], [job['script'], job['coin']['script']])
        else:
            _exact('PQ source and charge cap',
                   [reply[k] for k in ('script', 'start', 'stop', 'commitment', 'budget')],
                   [job['script'], *job['scriptSpan'], job['coin']['commitment'], job['signatureTrialCap']])
    calls, previous = [], job['id']
    old_digests = {}
    parsed_old = None
    for i, event in enumerate(reply['events']):
        role = event['operation'] if family == 'pqV7' else event['kind']
        invocation = {'id': f"{job['id']}/event:{i}", 'dependsOn': [previous], 'role': role, 'event': dict(event)}
        if role == 'verify':
            if family == 'oldScript':
                if parsed_old is None:
                    parsed_old = _LEGACY_LIB[job['version']].parse(raw, *tx['sourceSpan'])
                tag = event['tag']
                if tag not in old_digests:
                    tree = _LEGACY_LIB[job['version']].signature_tree(parsed_old, {
                        'target': 'transparent', 'inputIndex': job['index'], 'hashType': tag,
                        'previousOutputs': _previous(tx)})
                    old_digests[tag] = (tree['digest'], [[_size(n['input']) for n in layer]
                                                         for layer in _frontiers(tree)])
                digest, layers = old_digests[tag]
                _exact('old Script original-input sighash', event['digest'], digest)
                invocation['digestFrontierInputBytes'] = layers
            elif family == 'legacyV7':
                _exact('V7 legacy per-site digest', event['digest'], job['message'])
            pq = family == 'pqV7'
            invocation.update(primitive='bonsai' if pq else 'ecdsaSecp256k1',
                              signatureBytes=_size(event['signature' if pq else 'der']),
                              keyBytes=_size(event['key']), messageBytes=32,
                              accepted=event['accepted' if pq else 'result'])
        elif role != 'attempt':
            invocation.update(primitive=role if family == 'pqV7' else event['algorithm'],
                              hashInputBytes=_size(event['input']))
        calls.append(invocation)
        previous = invocation['id']
    if family == 'pqV7':
        _exact('PQ reached verification count', reply['dynamic'], sum(c['role'] == 'verify' for c in calls))
    return {'state': 'observed', 'calls': calls, 'outcome': outcome}


def _bundle_path(job, reply, tx, raw, binding, owner):
    wire = reply['request']
    scope = job['instanceScope']
    if job['version'] == 7:
        scope = {**scope, 'job': str(owner['generation'])}
    else:
        start, stop = job['sourceSpan']
        scope = {'cut': binding['cut'], 'job': owner['generation'], 'ordinal': job['occurrence'],
                 'start': start, 'stop': stop, 'source': raw[start:stop].hex(),
                 'header': source._display(binding['headerId']),
                 'fingerprint': source._display(binding['sourceSha256']),
                 'previous': _previous(tx)}
    _exact('shielded scoped request', wire, {'scope': scope, 'pool': job['pool'],
                                             'revision': job['revision'], 'bundle': job['bundle']})
    observed = reply['response']
    if 'calls' not in observed:
        # A transport/provider/parser outcome is not evidence that no arithmetic ran.
        return {'state': 'reply-without-calls', 'calls': [], 'outcome': None}
    _exact('shielded primitive cardinality', len(observed['calls']), len(job['calls']))
    _exact('shielded binding key', observed['derived'], job['calls'][-1]['args']['key'])
    calls = []
    for expected, call in zip(job['calls'], observed['calls'], strict=True):
        _exact('shielded primitive instance', {k: call[k] for k in ('role', 'index', 'args')},
               {k: expected[k] for k in ('role', 'index', 'args')})
        _exact('shielded primitive outcome type', type(call['accepted']) is bool, True)
        calls.append({**expected, 'accepted': call['accepted']})
    return {'state': 'observed', 'calls': calls, 'outcome': 'ok' if all(c['accepted'] for c in calls) else 'false'}


def _recovery_path(job, reply):
    _exact('recovery scoped request', reply['request'], job['request'])
    response = reply['response']
    if reply['exit'] != 0 or response.get('ok') is not True:
        return {'state': 'reply-without-calls', 'calls': [], 'outcome': None}
    calls, previous = [], job['id']
    traces = response['ironwoodRecovery']
    for i, (trace, action) in enumerate(zip(traces, job['request']['actions'], strict=True)):
        _exact('recovery Action occurrence', [trace[k] for k in ('actionIndex', 'action', 'rawSha256', 'branchId')],
               [i, action, job['request']['rawSha256'], job['request']['branchId']])
        for item in trace['calls']:
            role = item['role']
            call = {'id': f"{job['id']}/event:{len(calls)}", 'dependsOn': [previous],
                    'role': role, 'actionIndex': i, 'event': dict(item)}
            if role in ('ock', 'kdf', 'esk', 'psi', 'rcm'):
                call.update(primitive='blake2b256' if role in ('ock', 'kdf') else 'blake2b512',
                            hashInputBytes=_size(item['input']) - 16)  # Exclude personalization.
            else:
                call['primitive'] = 'recovery:' + role
            calls.append(call)
            previous = call['id']
    return {'state': 'observed', 'calls': calls, 'outcome': 'ok'}


def _owner(out, attempt):
    binding = out['binding']
    cut = binding['cut']
    _exact('candidate parent/profile/height/time',
           [attempt[k] for k in ('parent', 'profile', 'height', 'receivedAt')],
           [binding['predecessor'], cut['profile'], int(cut['height']), binding['receivedAt']])
    if 'scope' not in attempt:
        _exact('early source bytes', attempt['earlySource'], binding['sourceSha256'])
        return {'session': None, 'generation': attempt['generation']}
    owner = {'session': attempt['scope']['session'], 'generation': attempt['generation']}
    _exact('attempt scope', attempt['scope'],
           {**owner, 'block': binding['headerId'], 'fingerprint': binding['sourceSha256']})
    resolution = attempt['resolution']
    _exact('resolution ownership', resolution['id'], f"{owner['session']}:{owner['generation']}")
    _exact('typed parent and context', _digest(resolution['parent']), binding['resolutionParentSha256'])
    rows = resolution['rows']
    _exact('resolution occurrences', len(rows), len(out['occurrences']))
    for tx, row in zip(out['occurrences'], rows, strict=True):
        _exact('resolved original occurrence',
               [row[k] for k in ('ordinal', 'version', 'txid', 'coinbase', 'spent', 'created')],
               [str(tx['ordinal']), str(tx['version']), tx['txid'], tx['coinbase'], tx['spent'], tx['created']])
        if tx['version'] == 7 and 'signing' in tx:
            _exact('resolved V7 signing sites', [row['signing']['auth'], row['signing']['signatures']],
                   [tx['signing']['auth'], tx['signing']['sites']])
    return owner


def _paths(out, attempt, owner, raw, completed):
    scripts = attempt.get('transparent', {})
    receipts = {'legacyV7': scripts.get('legacy', []), 'pqV7': scripts.get('pq', []),
                'oldScript': attempt.get('old', []), 'shielded': attempt.get('shielded', []),
                'recovery': attempt.get('recovery', [])}
    paths = {}
    for family, members in out['jobs'].items():
        prefix = receipts[family]
        if len(prefix) > len(members) or (completed and len(prefix) != len(members)):
            raise ValueError(f'parallel demand: {family} prefix cardinality')
        if family in ('legacyV7', 'pqV7') and 'transparent' in attempt:
            outcomes = [r['outcome'] for r in prefix]
            if any(x != 'ok' for x in outcomes[:-1]) or (
                    len(prefix) < len(members) and (not outcomes or outcomes[-1] == 'ok')):
                raise ValueError(f'parallel demand: {family} stop prefix')
        for job, receipt in zip(members, prefix):
            tx = out['occurrences'][job['occurrence']]
            if family == 'shielded':
                path = _bundle_path(job, receipt, tx, raw, out['binding'], owner)
            elif family == 'recovery':
                path = _recovery_path(job, receipt)
            else:
                path = _vm_path(job, receipt, tx, raw)
            paths[job['id']] = path
        for job in members[len(prefix):]:
            paths[job['id']] = {'state': 'unobserved', 'calls': [], 'outcome': None}
    return paths


def _counts(calls):
    counters = Counter()
    for c in calls:
        counters.update({k: c[k] for k in ('proofBytes', 'signatureBytes', 'messageBytes', 'keyBytes',
                                          'hashInputBytes', 'instanceRows', 'instanceFields',
                                          'instanceBytes') if k in c})
        for layer in c.get('digestFrontierInputBytes', ()):
            counters['oldDigestHashes'] += len(layer)
            counters['oldDigestInputBytes'] += sum(layer)
    return dict(counters)


def _cost(out, paths, stages, header_observed):
    """Compare two disclosed coefficients on *the same* DAG and observations.

    These are abstract units, not times. The faster Action-proof coefficient is
    illustrative and neither a realized verifier nor a new proof/circuit format.
    A bundle stays one sequential job; no outer aggregation or batch is modeled.
    """
    def blocks(size):
        return max(1, (size + 127) // 128)

    preparation_hashes = {
        node: sum(blocks(size) for tx in out['occurrences']
                  for _, size in tx.get(key, {}).get('blake2b256Inputs', ()))
        for node, key in (('prepared', 'signing'), ('plan', 'oldShieldedDigest'))
    }
    done = set(stages)
    reached = {
        'admission': 'admitted' in done,
        'framing': 'prepared' in done,
        'prepared': 'prepared' in done,
        'header': header_observed or 'planned' in done,
        'plan': 'planned' in done,
        'transparentCheck': 'collected' in done,
        'authorize': 'authorized' in done,
        'trees': 'built' in done,
        'historyAndComparison': 'constructed' in done,
    }
    coefficients = {
        'individualIllustration': {'halo2ActionProof': [60, 12], 'saplingGroth16Proof': [60, 0],
                                   'redPallas': [8, 0], 'redJubjub': [8, 0],
                                   'ecdsaSecp256k1': [8, 0], 'bonsai': [24, 0]},
        'futureLowerActionProofCoefficientOnly': {
            'halo2ActionProof': [30, 4], 'saplingGroth16Proof': [60, 0],
            'redPallas': [8, 0], 'redJubjub': [8, 0], 'ecdsaSecp256k1': [8, 0], 'bonsai': [24, 0]},
    }

    def call_cost(c, prices):
        if 'hashInputBytes' in c:
            return blocks(c['hashInputBytes'])
        base, per_row = prices.get(c.get('primitive'), (1, 0))
        return (base + per_row * c.get('instanceRows', 0) +
                sum(blocks(n) for layer in c.get('digestFrontierInputBytes', ()) for n in layer))

    def estimate(prices, *, observed):
        jobs = out['jobs']
        sizes = {}
        for family, members in jobs.items():
            for j in members:
                if observed:
                    p = paths[j['id']]
                    sizes[j['id']] = (1 + sum(call_cost(c, prices) for c in p['calls'])
                                      if p['state'] != 'unobserved' else 0)
                else:
                    # Only fixed shielded calls are known before VM or recovery replies.
                    sizes[j['id']] = 1 + sum(call_cost(c, prices) for c in j.get('calls', ()))
        depth, work = {}, 0
        for node, deps in out['dependsOn'].items():
            if node in sizes:
                n = sizes[node]
            elif node.endswith(':drained') or node == 'publication':
                # Publication is outside the attempt; comparison/issue are not measured here.
                n = 0
            elif not observed:
                n = 1
            else:
                n = int(reached.get(node, ('planned' if node.startswith('effects:') else 'prepared') in done))
            if n:
                n += preparation_hashes.get(node, 0)
            work += n
            depth[node] = n + max((depth[d] for d in deps), default=0)
        fixed = work - sum(sizes.values())
        # Fixed-size, in-order waves, not an optimal scheduling prediction.
        waves = {}
        for width in (1, 2, 4, 8):
            waves[str(width)] = fixed + sum(
                max(sizes[j['id']] for j in members[i:i+width])
                for members in jobs.values() for i in range(0, len(members), width))
        return {'workUnits': work, 'criticalPathUnits': max(depth.values(), default=0), 'waveUnits': waves}

    return {
        'unit': 'abstract additive illustration (not timing, constraints, or measured operations)',
        'scope': ('One unit per visible stage/job/control event or unpriced operation; shielded proofs use '
                  '[base, per instance row] and signatures use [base, 0]. Hash input is priced in nominal '
                  '128-byte chunks (not the algorithms’ compression counts). Excludes unpublished writes, '
                  'provider-internal work, unretained calls, replay costs, setup and IPC.'),
        'sourceFloorExcludes': ['dynamic VM requests', 'dynamic recovery calls'],
        'sourceFloorScope': 'conditional on all barriers; null when source membership could not be completed',
        'density': {'occurrences': len(out['occurrences']),
                    'inputs': sum(len(tx.get('inputs', ())) for tx in out['occurrences']),
                    'actions': sum(tx['pools'][pool]['actions'] for tx in out['occurrences'] if 'pools' in tx
                                   for pool in _POOLS)},
        'models': {model: {'coefficients': prices, 'sourceFloor': (estimate(prices, observed=False)
                                                                 if out['inventoryComplete'] else None),
                           'visiblePrefix': estimate(prices, observed=True)}
                   for model, prices in coefficients.items()},
    }


def project(frame: dict, before: dict, attempt: dict) -> dict:
    """Attach the checked serial candidate's logical prefix to the source plan.

    The caller must first check the evidence using its existing reader. This
    joins source, predecessor, job family/slot and primitive roles; it does not
    qualify cryptographic truth, recover lost logs or measure runtime activity.
    """
    out = plan(frame, before)
    owner = _owner(out, attempt)
    stages = [s for s in attempt['stages'] if s in _MILESTONES]
    _exact('acceptance milestones', stages, list(_MILESTONES[:len(stages)]))
    completed = 'collected' in stages
    raw = bytes.fromhex(out['binding']['sourceHex'])
    paths = _paths(out, attempt, owner, raw, completed)
    calls = [c for path in paths.values() for c in path['calls']]
    fixed = [c for j in out['jobs']['shielded'] for c in j['calls']]
    counts = Counter(j['pool'] + ':' + c['role'] for j in out['jobs']['shielded'] for c in j['calls'])
    phase = 'complete' if completed else 'censored' if 'planned' in stages else 'preflight'
    return {
        'schema': 'nu8-demand-projection-v1', 'plan': out,
        'owner': owner, 'status': attempt['status'], 'reason': attempt.get('reason'), 'stages': stages,
        'instances': {'jobsByFamily': {key: len(js) for key, js in out['jobs'].items()},
                      'fixedShieldedRoles': dict(counts), 'fixedShieldedInputs': _counts(fixed)},
        'observed': {'coverage': phase, 'jobs': paths, 'callsByPrimitive': dict(Counter(
            c['primitive'] for c in calls if 'primitive' in c)),
                     'callsByRole': dict(Counter(c['role'] for c in calls)),
                     'localVmAttempts': sum(c['role'] == 'attempt' for c in calls),
                     'visibleInputs': _counts(calls), 'consensusCharges': attempt.get('charges')},
        'costComparison': _cost(out, paths, stages, 'equihash' in attempt),
    }
