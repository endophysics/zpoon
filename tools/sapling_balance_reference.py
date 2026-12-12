"""Independent balance equations; point operations and decoding reuse sapling_reference.

These are mathematical test resources, not extraction from commitments or proofs.
"""
from sapling_reference import Q, R, IDENTITY, VALUE_BASE, add, scale, encode, point, match_receipts
from historical_v5_bytes import _strict_equal
from observations import canonical_hash
from qualification import require

# Selected sapling-crypto 0.9.0 value-commitment randomness generator.
H = (0x6800f4fa0f001cfc7ff6826ad58004b4d1d8da41af03744e3bce3b7793664337,
     0x6d81d3a9cb45dedbe6fb2a6e1e22ab50ad46f1b0473b803b3caefab9380b6a8b)
M = (1 << 64) - 1


def commitment(value, randomness):
    require(type(value) is int and 0 <= value <= M and type(randomness) is int
            and 0 <= randomness < 1 << 252, 'invalid fixture opening domain')
    return add(scale(VALUE_BASE, value), scale(H, randomness))


def residual(spends, outputs, balance):
    return (sum(v for v, _ in spends) - sum(v for v, _ in outputs) - balance,
            sum(r for _, r in spends) - sum(r for _, r in outputs))


def folded_key(spends, outputs, balance):
    result = scale(VALUE_BASE, -balance)
    for value, randomness in spends:
        result = add(result, commitment(value, randomness))
    for value, randomness in outputs:
        c = commitment(value, randomness)
        result = add(result, (-c[0] % Q, c[1]))
    return result


def check_observation(observation):
    """Recompute the original observation's key, without claiming any openings."""
    result = scale(VALUE_BASE, -observation['balance'])
    for row in observation['spends']:
        result = add(result, point(bytes.fromhex(row['cv'])))
    for row in observation['outputs']:
        c = point(bytes.fromhex(row['cv']))
        result = add(result, (-c[0] % Q, c[1]))
    require(encode(result) == observation['bindingKey'], 'Sapling balance observation key differs')


def check_known_openings(observation, spends, outputs):
    """Check retained fixture openings against each original occurrence in order."""
    for rows, openings in ((observation['spends'], spends), (observation['outputs'], outputs)):
        require(len(rows) == len(openings), 'Sapling fixture opening inventory differs')
        for row, (value, randomness) in zip(rows, openings, strict=True):
            require(encode(commitment(value, randomness)) == row['cv'], 'Sapling fixture opening differs')
    check_observation(observation)


# Spend values and (before shuffling) Output values of each pinned builder.
FIXTURES = {
    'h108': ([], [166_666_667]), 'h412': ([], [104_166_667]),
    'h425': ([], [0, 50_000]), 'h426': ([], [0, 50_000]),
    'v5': ([50_000], [0, 0]), 'v6': ([50_000], [0, 0]),
}


def check_factories(captures):
    require(set(captures) == set(FIXTURES), 'Sapling fixture identities differ')
    for fixture, values in FIXTURES.items():
        for role, expected in zip(('spends', 'outputs'), values, strict=True):
            _strict_equal(sorted(v for v, _, _ in captures[fixture][role]), expected, fixture + ' ' + role)


def check_fixture(observation, captured):
    """Derive the signed witness net only after checking each original commitment."""
    require(set(captured) == {'spends', 'outputs'}, 'Sapling opening roles differ')
    opened = {}
    for role, rows in captured.items():
        openings = []
        require(len(rows) == len(observation[role]), 'Sapling fixture opening inventory differs')
        for (value, scalar, cv), original in zip(rows, observation[role], strict=True):
            require(type(scalar) is str and len(scalar) == 64, 'Sapling fixture randomness width')
            r = int.from_bytes(bytes.fromhex(scalar), 'little')
            require(r < R and scalar == r.to_bytes(32, 'little').hex(), 'Sapling fixture scalar encoding')
            require(cv == original['cv'], 'Sapling SDK fixture commitment differs')
            openings.append((value, r))
        opened[role] = openings
    check_known_openings(observation, opened['spends'], opened['outputs'])
    spends, outputs = opened['spends'], opened['outputs']
    net = sum(v for v, _ in spends) - sum(v for v, _ in outputs)
    _strict_equal(observation['balance'], net, 'Sapling opened net vs serialized balance')
    r = sum(x for _, x in spends) - sum(x for _, x in outputs)
    require(encode(scale(H, r)) == observation['bindingKey'], 'Sapling fixture binding opening differs')
    return net


def inventory(block, height, bundles, receipts, fixtures):
    """Cover every original ordinal. An opening is mandatory for each present bundle."""
    scope = block.record(height)
    match_receipts(bundles, receipts)
    selected = [receipt for receipt in receipts if receipt['job']['kind'] == 6]
    _strict_equal([b.job['txIndex'] for b in bundles], [index for index, _, _ in fixtures],
                  'Sapling opening occurrence inventory')
    entries = [{'txIndex': i, 'transaction': list(tx.interval), 'transactionId': tx.txid,
                'format': tx.version, 'coinbase': tx.coinbase, 'bundle': None}
               for i, tx in enumerate(block.transactions)]
    previous = -1
    for bundle, receipt, (index, fixture, capture) in zip(bundles, selected, fixtures, strict=True):
        require(type(index) is int and previous < index < len(entries), 'Sapling opening order differs')
        previous = index
        site = entries[index]
        require(site['format'] in (5, 6), 'Sapling opened inventory requires modern bundles')
        _strict_equal(bundle.source_spans['transaction'], site['transaction'], 'Sapling opening interval')
        _strict_equal(bundle.observation['format'], site['format'], 'Sapling opening format')
        _strict_equal({key: bundle.job[key] for key in scope}, scope, 'Sapling opening block')
        if site['coinbase']:
            _strict_equal(bundle.job['previousOutputs'], [], 'Sapling coinbase context')
        net = check_fixture(bundle.observation, capture)
        site['bundle'] = {'fixture': fixture, 'net': net, 'serializedBalance': bundle.observation['balance'],
                          'balanceSpan': bundle.source_spans['balance'], 'bindingKey': bundle.observation['bindingKey'],
                          'jobSha256': canonical_hash(receipt['job']), 'receiptSha256': canonical_hash(receipt),
                          'openingsSha256': canonical_hash(capture)}
    return {'scope': scope, 'transactions': entries,
            'blockNet': sum(site['bundle']['net'] for site in entries if site['bundle'] is not None)}


def amount(state, label):
    value = state.get('saplingValueBalance')
    require(type(value) is int, label + ': missing or untyped saplingValueBalance')
    return value


def installation(inventory, parent, installed, label):
    """Use actual published states, never the prepared delta or another actor's verdict."""
    scope = inventory['scope']
    _strict_equal([parent.get('height'), parent.get('tip'), installed.get('height'), installed.get('tip')],
                  [scope['height'] - 1, scope['parentHash'], scope['height'], scope['blockHash']],
                  label + ': Sapling publication identity')
    before, after = amount(parent, label), amount(installed, label)
    _strict_equal(after, before - inventory['blockNet'], label + ': Sapling installed delta')
    return {'before': before, 'after': after}
