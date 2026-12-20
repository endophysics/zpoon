"""Independent integer accounting for the pinned configured research history.

This is a source-constrained model, not an authentication of public ancestry.
The source bytes and receipt contexts are checked against the pinned capture.
"""
from historical_nu7_evidence import _scheduled, _fees
from historical_nu6_evidence import claim_value
from mixed_block_reference import _transaction
from utxo_provenance_reference import read_original


def require(condition, message):
    if not condition:
        raise ValueError(message)


def step_loss(total_subsidy, miner_fees, claim, deferred):
    return total_subsidy + miner_fees - claim - deferred


def genesis_sums(consensus, height):
    """The literal inclusive sum need not be the ledger's issuance schedule."""
    amounts = [_scheduled(consensus, h) for h in range(height + 1)]
    return dict(height=height, atZero=amounts[0], literal=sum(amounts),
                normalized=sum(value if h else 0 for h, value in enumerate(amounts)),
                positive=sum(amounts[1:]))


def inventory(init, frames, *, exact_h279=False):
    consensus = init['consensus']
    activations = consensus['activations']
    require(activations['nu6'] == 280 and activations['nu7'] == 480, 'unexpected configured schedule')
    parent = init['block']['hash']
    entries, losses = [], []
    unspent = {}
    reserve = 0
    for h, frame in enumerate(frames, 1):
        raw = bytes.fromhex(frame['request']['sourceHex'])
        block = read_original(raw)
        require(block.parent_hash == parent, f'H{h}: changed original parent')
        transactions = [_transaction(raw, tx.interval[0], len(raw))[2] for tx in block.transactions]
        for ordinal, tx in enumerate(block.transactions):
            if ordinal:
                previous = [unspent.pop(point) for point in tx.inputs]
                if previous:
                    jobs = [r['job'] for r in frame['finalize']['receipts']
                            if r['job']['kind'] == 1 and r['job']['txIndex'] == ordinal]
                    require(len(jobs) == 1 and
                            [(p['value'], p['scriptPubKey']) for p in jobs[0]['previousOutputs']] == previous,
                            f'H{h}: fee inputs do not match original prior outputs')
            for index, (value, script) in enumerate(tx.outputs):
                unspent[(tx.txid, index)] = (value, script.hex())
        fee = sum(_fees(transactions, frame['finalize']['receipts']))
        claim = claim_value(transactions[0]) - (transactions[0].get('ironwood') or {}).get('valueBalance', 0)
        subsidy = _scheduled(consensus, h)
        if h == activations['nu7']:
            reserve = consensus['nu7']['initialNsmValueBalance']
        if h >= consensus['nu7']['nsmReissuanceHeight']:
            interval = 3 * consensus['subsidy']['postBlossomHalvingInterval']
            additional = (reserve * (6931680000 // interval) + 10_000_000_000 - 1) // 10_000_000_000
            reserve -= additional
            subsidy += additional
        miner = fee if h < 480 else fee - 6 * fee // 10
        if h >= activations['nu7']:
            reserve += 6 * fee // 10
        deferred = sum(subsidy * stream['numerator'] // stream['denominator']
                       for stream in consensus['subsidy']['fundingStreams']
                       if stream['id'] == 3 and stream['startHeight'] <= h < stream['endHeight'])
        if h == activations['nu6_1']:
            deferred -= sum(row['value'] for row in consensus['subsidy']['lockboxDisbursements'])
        loss = step_loss(subsidy, miner, claim, deferred)
        if h in (101, 110):
            require(fee == miner == 10000 and claim == subsidy and deferred == 0,
                    f'H{h}: underclaim is not the full ordinary transaction fee')
        expected_loss = {101: 10000, 110: 10000, 279: 0 if exact_h279 else 1}.get(h, 0)
        require(loss == expected_loss, f'H{h}: independently computed loss differs from frozen expectation')
        entries.append(dict(height=h, issued=h, parent=parent, tip=block.block_hash,
                            receivedAt=frame['receivedAt'], sourceHex=frame['request']['sourceHex'],
                            totalSubsidy=subsidy, fees=fee, minerFees=miner, claim=claim,
                            deferred=deferred, loss=loss))
        losses.append(loss)
        parent = block.block_hash
    require(sum(losses[:279]) == (20000 if exact_h279 else 20001) and sum(losses[279:]) == 0,
            'loss landmarks changed')
    return entries


def expected(init, entries, height, checkpoint, generation=None):
    prefix = entries[:height]
    parameters = init['consensus'].get('nu7')
    activation = init['consensus']['activations'].get('nu7') if parameters is not None else None
    seed = parameters['initialNsmValueBalance'] if parameters is not None else 0
    loss = sum(row['loss'] for row in prefix)
    checkpoint_loss = sum(row['loss'] for row in prefix[:checkpoint])
    consensus = init['consensus']
    if activation is None:
        # The existing independent schedule helper expects a NU7 height; an
        # absent upgrade uses the pre-NU7 branch for every observed height.
        consensus = consensus | {'activations': consensus['activations'] | {'nu7': height + 1}}
    scheduled = sum(_scheduled(consensus, h) for h in range(1, height + 1))
    stored = (seed + sum(6 * row['fees'] // 10 -
                         (row['totalSubsidy'] - _scheduled(consensus, row['height']))
                         for row in prefix[activation - 1:])
              if activation is not None and height >= activation else 0)
    logical = seed if activation is not None and height == activation - 1 else stored
    credit = seed if activation is not None and height >= activation else 0
    issued = scheduled + credit - loss - stored
    backed = 0 <= checkpoint <= height and (activation is None or checkpoint < activation) and seed <= checkpoint_loss
    return dict(generation=height if generation is None else generation, height=height,
                tip=prefix[-1]['tip'] if prefix else init['block']['hash'],
                profileId=init['profileId'], profileSha256=init['profileSha256'],
                activation=activation, seed=seed, checkpoint=checkpoint,
                checkpointTip=prefix[checkpoint - 1]['tip'] if checkpoint else init['block']['hash'],
                checkpointLoss=checkpoint_loss, lossTotal=loss, scheduled=scheduled, issued=issued,
                stored=stored, logical=logical, credit=credit, backed=backed,
                exact=backed and seed == checkpoint_loss, storedBound=credit <= loss,
                logicalBound=credit + logical - stored <= loss, entries=prefix)


def boundary_ledger(state, audit, *, excess=0):
    """Check all six issued balances and both reserve views, not just report flags.

    H479 is the pinned configured cut. H480 has only the coinbase; H481
    moves 4,340,278 out of Orchard. The mined alternatives change only the
    transparent payout. An installation mutant adds reserve, never issuance.
    """
    height = audit['height']
    begin = state['snapshot'][0]
    meta = begin['state']
    require((meta['height'], meta['tip'], meta['profileSha256']) ==
            (height, audit['tip'], audit['profileSha256']), 'boundary snapshot association')
    moved = 4_340_278 if height == 481 else 0
    transparent = 185_616_078_325 + moved + sum(
        e['claim'] - e['fees'] for e in audit['entries'][479:])
    fields = ('transparent', 'sprout', 'sapling', 'orchard', 'ironwood', 'deferred')
    balances = tuple(meta[k + 'ValueBalance'] for k in fields)
    require(balances == (transparent, 0, 50_437_550_006, 177_951_390 - moved, 43_400_278, 4_350_000_000)
            and sum(balances) == audit['issued'], 'boundary issued coordinates')
    require(state['nsmRaw'] == begin['storedNsmValueBalance'] == audit['stored'] and
            meta['nsmValueBalance'] == audit['logical'], 'boundary stored or logical reserve')
    require(sum(balances) + state['nsmRaw'] -
            (audit['scheduled'] + audit['credit'] - audit['lossTotal']) == excess,
            'unexpected conservation residual')


def compare(actual, expected):
    def equal(left, right):
        if type(left) is not type(right):
            return False
        if isinstance(right, dict):
            return left.keys() == right.keys() and all(equal(left[k], v) for k, v in right.items())
        if isinstance(right, list):
            return len(left) == len(right) and all(equal(a, b) for a, b in zip(left, right))
        return left == right

    require(type(actual) is dict and actual.keys() == expected.keys(), 'audit object shape')
    for key, value in expected.items():
        require(equal(actual[key], value), 'audit mismatch: ' + key)
