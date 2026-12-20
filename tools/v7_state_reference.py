"""Original-byte contextual shielded-state expectations, independent of the endpoint.

The retained state is a supplied research cut, not an authenticated chain history.
Tree construction is delegated to the separately supplied primitive-backed oracle.
"""
from copy import deepcopy

import v5_cases
import v6_reference
import v7_authorization_qualification as authorization
import v7_authorization_reference as native_inputs
import v7_block_reference as block_reference
import v7_state_tree_reference as tree_reference

POOLS = ('sapling', 'orchard', 'ironwood')


def _wire(field):
    if field is None:
        return None
    if isinstance(field, dict):
        a, b = field['location']
        return [field['wireHex'], a, b]
    return [field[2], int(field[0]), int(field[1])]


def _old_bundle(view, pool):
    part = view[pool]
    if pool == 'sapling':
        spends, outputs = part['spends'], part['outputs']
        if not spends and not outputs:
            return None
        anchor = _wire(part['sharedAnchor'])
        nullifiers = [_wire(item['nullifier']) for item in spends]
        commitments = [_wire(item['cmu']) for item in outputs]
    else:
        actions = part['actions']
        if not actions:
            return None
        anchor = _wire(part['anchor'])
        nullifiers = [_wire(item['nullifier']) for item in actions]
        commitments = [_wire(item['cmx']) for item in actions]
    return {'balance': str(part['valueBalance']['value']), 'anchor': anchor,
            'nullifiers': nullifiers, 'commitments': commitments}


def _v7_bundle(part):
    if part['status'] != 'projected':
        return None
    sapling = part['type'] == '2'
    nullifiers = [_wire(x[1][1]) for x in part['spends' if sapling else 'actions']]
    commitments = [_wire(x[1][1 if sapling else 3]) for x in part['outputs' if sapling else 'actions']]
    return {'balance': str(part['balance']), 'anchor': _wire(part['anchor']),
            'nullifiers': nullifiers, 'commitments': commitments}


def events(q, block):
    """Project fields and physical intervals from each original occurrence."""
    source = bytes.fromhex(q['sourceHex'])
    positions = {p: q['retained']['pools'][p]['count'] for p in POOLS}
    result = []
    for occurrence, economic in zip(block['occurrences'], block['resolver']['rows'], strict=True):
        version = int(occurrence['format'][1:])
        start, stop = occurrence['span']
        if version == 7:
            parts = {POOLS[int(p['type']) - 2]: _v7_bundle(p)
                     for p in occurrence['shielded']['pools']}
        else:
            parse = v5_cases.parse_v5 if version == 5 else v6_reference.parse_v6
            view = parse(source, start, stop)
            parts = {p: _old_bundle(view, p) if p in view else None for p in POOLS}
        for p in POOLS:
            bundle = parts[p]
            if bundle is None:
                continue
            bundle['nullifiers'] = [[i, a, b, value] for i, (value, a, b) in enumerate(bundle['nullifiers'])]
            cs = []
            for i, (value, a, b) in enumerate(bundle['commitments']):
                cs.append([i, a, b, value, positions[p]])
                positions[p] += 1
            bundle['commitments'] = cs
        result.append({'ordinal': occurrence['ordinal'], 'version': version,
                       'coinbase': economic['coinbase'], 'span': [start, stop], **parts})
    return result


def _sorted_map(entries):
    return [[key, value] for key, value in sorted(entries.items(),
            key=lambda row: int.from_bytes(bytes.fromhex(row[0]), 'little'))]


def _parent_matches(q):
    retained, context, resolver = q['retained'], q['context'], q['resolver']
    cut = context['cut']
    balances = resolver['balances']
    return (retained['height'] == int(cut['parent'])
            and retained['tip'] == cut['parentId']
            and retained['history'] == bytes.fromhex(context['history'])[::-1].hex()
            and resolver['context'] == cut
            and all(retained['pools'][p]['active'] for p in POOLS)
            and [retained['transparent'], retained['sprout'],
                 *(retained['pools'][p]['balance'] for p in POOLS), retained['deferred']]
                == balances[:6]
            and retained['reserve'] == resolver['reserve'])


def _native(q, block):
    request = dict(q['resolver'], transactions=block_reference.manifest(q, block['occurrences']))
    plans = []
    for row in block['resolver']['rows']:
        ordinal = int(row['signing']['occurrence'])
        plans.extend(native_inputs.inventory(request, ordinal))
    # The fixture owner records exactly which original signature was altered.
    from v7_state_cases import NATIVE_INVALID_CALLS
    target = NATIVE_INVALID_CALLS.get(q['id'])
    if target is not None:
        matches = [c for p in plans for c in p['calls']
                   if (p['pool'], c['role'], c['index']) == tuple(target)]
        if len(matches) != 1:
            raise ValueError('invalid native fixture metadata')
        matches[0]['accepted'] = False
    classification = 'crypto' if target is not None else 'positive'
    return authorization.expectation({'id': q['id'], 'request': request,
        'expected': block['resolver'], 'native': plans, 'classification': classification})['native']


def expected(q, trees):
    """Return exact observable result, excluding only the two backend traces."""
    retained = deepcopy(q['retained'])
    base = {'id': q['id'], 'retained': retained}
    def failure(reason, native=None):
        return {**base, 'error': reason, 'native': [] if native is None else native}
    request = {k: v for k, v in q.items() if k not in ('retained', 'authorize')}
    block = block_reference.expected(request)
    if block['status'] != 'ok':
        return failure('block')
    if not _parent_matches(q):
        return failure('parent')
    if block['contextCheck'] != 'ok':
        return failure('header')
    if any(o['format'] not in ('v5', 'v6', 'v7') for o in block['occurrences']):
        return failure('unsupported')
    proposal = block['resolver']
    if 'error' in proposal:
        return failure('economic:' + proposal['error'])
    rows = events(q, block)
    if any(r['orchard'] is not None and (r['coinbase'] or int(r['orchard']['balance']) < 0)
           for r in rows):
        return failure('orchard')
    # Admission is against the owning parent, never against a candidate root.
    for pool in POOLS:
        anchors = dict(retained['pools'][pool]['anchors'])
        if any(b is not None and b['anchor'] is not None and b['anchor'][0] not in anchors
               for b in (r[pool] for r in rows)):
            return failure('anchor:' + pool)
    inventories = {}
    for pool in POOLS:
        inventory = dict(retained['pools'][pool]['nullifiers'])
        for row in rows:
            bundle = row[pool]
            if bundle is not None:
                for _, _, _, value in bundle['nullifiers']:
                    if value in inventory:
                        return failure('duplicate:' + pool)
                    inventory[value] = value
        inventories[pool] = inventory
    candidates = {}
    operations = []
    for pool in POOLS:
        before = retained['pools'][pool]
        leaves = [c[3] for r in rows if r[pool] is not None for c in r[pool]['commitments']]
        tree = {k: before[k] for k in ('count', 'root', 'frontier')}
        operations.append((pool, tree, leaves))
    for pool, tree, leaves in operations:
        try:
            trees.preflight(pool, tree, leaves)
        except ValueError as exc:
            return failure(str(exc))
    for pool, tree, leaves in operations:
        before = retained['pools'][pool]
        try:
            after = trees.append(pool, tree, leaves)
        except ValueError as exc:
            return failure(str(exc))
        anchors = dict(before['anchors'])
        anchors[after['root']] = after['root']
        candidates[pool] = {**before, **after,
            'balance': str(int(before['balance']) - sum(int(r[pool]['balance'])
                           for r in rows if r[pool] is not None)),
            'anchors': _sorted_map(anchors), 'nullifiers': _sorted_map(inventories[pool])}
    old = [[r['ordinal'], r['version']] for r in rows if r['version'] != 7]
    native = []
    if q['authorize']:
        if old:
            return failure('oldAuthorization')
        native = _native(q, block)
        if any(not c['accepted'] for p in native for c in p['calls']):
            return failure('invalid', native)
    return {**base, 'scope': 'v7-shielded' if q['authorize'] else 'contextual',
            'obligations': old, 'events': rows, 'pools': candidates, 'native': native}


def verify_observation(q, observed, trees, *, job, transcript):
    """Check all JSON fields and both complete causal primitive traces.

    ``job`` is the attempt identity assigned by the batch, including failed
    attempts. ``transcript`` is the separately input-bound primitive inventory;
    it is never populated from the observation's claimed outputs.
    """
    if not isinstance(observed, dict) or not {'saplingTrace', 'actionTrace'} <= observed.keys():
        raise ValueError('missing tree traces')
    expected_result = expected(q, trees)
    projection = {k: v for k, v in observed.items() if k not in ('saplingTrace', 'actionTrace')}
    if not block_reference.compare(expected_result, projection):
        raise ValueError('different state observation')
    failure = expected_result.get('error')
    root_failure = failure if isinstance(failure, str) and failure.startswith('parentRoot:') else None
    late = failure is None or failure in ('oldAuthorization', 'invalid') or root_failure is not None
    if not late:
        if observed['saplingTrace'] != [] or observed['actionTrace'] != []:
            raise ValueError('unexpected preflight trace')
        return True
    request = {k: v for k, v in q.items() if k not in ('retained', 'authorize')}
    block = block_reference.expected(request)
    rows = events(q, block)
    operations = []
    for pool in POOLS:
        before = q['retained']['pools'][pool]
        tree = {k: before[k] for k in ('count', 'root', 'frontier')}
        leaves = [c[3] for r in rows if r[pool] is not None for c in r[pool]['commitments']]
        if root_failure == 'parentRoot:' + pool:
            operations.append((pool, tree, leaves, None))
            break
        operations.append((pool, tree, leaves, trees.append(pool, tree, leaves)))
    context = dict(job=job, candidate=block['header']['hash'],
                   parent=bytes.fromhex(q['retained']['tip'])[::-1].hex(),
                   raw_sha256=block['header']['rawSha256'], transcript=transcript)
    sapling = operations[:1]
    sap_failure = root_failure if root_failure == 'parentRoot:sapling' else None
    tree_reference.verify_runtime_trace(observed['saplingTrace'], sapling,
                                        **context, failure=sap_failure)
    modern = operations[1:]
    if modern:
        tree_reference.verify_runtime_trace(observed['actionTrace'], modern,
                                            **context, failure=root_failure)
    elif observed['actionTrace'] != []:
        raise ValueError('unexpected action trace')
    return True
