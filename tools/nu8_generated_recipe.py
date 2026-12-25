"""Frozen executable scenario obligations. No responses or expected snapshots as input."""
from hashlib import sha256

from nu8_acceptance_exact import exact
import nu8_generated_blocks as blocks
import nu8_generated_selection as selection
import nu8_transition as t
from observations import canonical_hash
from review_transport import archive_files, digest, load, require
import v7_pq_bonsai as bonsai

WRONG = 'h602-bad-pq-signature'
FORWARD = 'h601-forward-reference'
AUTH = 'h601-bad-legacy-auth'
RULES = {
    'first': ['permanent median refusal', 'identical bytes at +7201/+7200', 'old-only split payout'],
    'second': ['distinct equal-work sibling', 'complete independent acceptance'],
    'mixed': ['V6,V7,V5,V7', 'same-block versus forward', 'legacy then PQ', 'wrong-message rejection',
              'atomic continuation', 'detach and reapply'],
    'cold': ['cold continuation from genesis without the refused originals'],
    'older': ['current nullifier freshness with older valid anchors', 'V6,V5', 'split payout'],
    'funded': ['funded from genesis', 'both lockboxes and coinbase recovery'],
    'live': ['active funding', 'Ironwood, Sapling and Orchard', 'failure then continuation'],
    'operational': ['late failure', 'expired generation', 'healthy retry; no reference fault hook'],
    'selection': ['both first-reception orders', 'reversed completion', 'foreign reply', 'repeated-tip stale ticket'],
}
OPERATIONS = ('invalidate', 'reconsider', 'stale')
FEATURES = ('first', 'second', 'spend', 'spend-wrong', 'older', 'funded', 'repair', 'repair-wrong')


def consume(inputs, products):
    exact(archive_files(products), {'miner.lock'} | {n + '.json' for n in (*FEATURES, 'generation', 'timing')},
          'incomplete originals; a seed is not evidence')
    data = load(products / 'generation.json')
    exact(data['revision'], blocks.REVISION, 'generation grammar')
    exact(data['provenance']['sources'], {p: digest(t.ROOT / p) for p in blocks.ISSUER}, 'generation source identity')
    exact(data['provenance']['minerLock'], digest(products / 'miner.lock'), 'solver lock')
    exact(data['choices'], blocks.choices(data['seed']), 'substream choices')
    require(type(data['workers']) is int and 1 <= data['workers'] <= 6 and
            type(data['parallel']) is int and 1 <= data['parallel'] <= 2, 'generation concurrency')
    signer = blocks.Signing(rows=data['signing'])
    templates = blocks.templates(inputs, data['seed'], signer)
    exact(signer.rows, data['signing'], 'signing requests and results')
    # Independently validate the negative as a genuine signature on the other
    # message. A malformed signature is not this experiment.
    for i, row in enumerate(signer.rows):
        key, signature = bytes.fromhex(row['key']), bytes.fromhex(row['signature'])
        message = bytes.fromhex(row['request']['message'])
        require(bonsai.verify(key, message, blocks.pq.CONTEXT, signature), 'invalid factory result')
        if i % 3 == 2:
            right = bytes.fromhex(signer.rows[i-1]['request']['message'])
            require(not bonsai.verify(key, right, blocks.pq.CONTEXT, signature), 'not a separating message')
    result = {}
    for name in FEATURES:
        row = load(products / (name + '.json'))
        exact(row['exit'], 0, 'miner exit')
        result[name] = blocks.original(templates[name], row, data['programs']['miner']['path'], data['workers'])
    pins = {sha256(raw).hexdigest() for raw in result.values()}
    require(len(pins) == len(FEATURES) and pins.isdisjoint(blocks.ORIGINALS.values()), 'not distinct new originals')
    return data, result


def stamp(raw, offset=0):
    return {'sourceHex': raw.hex(), 'receivedAt': t.stamp(raw) - offset}


def lane(inputs, originals, name, sequence, *, funded=False, late=False):
    """An edge is a required installed predecessor, not the preceding command."""
    prefix = 'LivePrefix' if funded else 'Prefix-complete'
    profile = t.HISTORY if funded else t.CONFIGURED
    boot = load(inputs / prefix / 'h599.json')['state']['snapshot'][0]['state']
    chain = [boot['tip']]
    steps = []
    detached = None
    for index, item in enumerate(sequence, 1):
        case, product = item if isinstance(item, tuple) else (item, None)
        step = {'case': case, 'frame': None, 'role': 'control', 'parent': chain[-1]}
        if case in OPERATIONS:
            if case == t.DETACH:
                detached = chain.pop()
            if case == t.RESTORE:
                require(detached is not None, 'missing reapply prerequisite')
                chain.append(detached)
        else:
            raw = originals[product] if product else (inputs / 'MixedFixtures' / (t.original(case) + '.raw')).read_bytes()
            exact(raw[4:36][::-1].hex(), chain[-1], name + ' unsupported or uninstalled parent')
            offset = 7201 if case == t.CLOCK else 7200 if case == t.A and any(s['case'] == t.CLOCK for s in steps) else 0
            step.update(frame=stamp(raw, offset), role='generated' if product else 'curated', product=product,
                        rawSha256=sha256(raw).hexdigest(), height=599 + len(chain))
            if case not in t.REFUSALS and not (late and index == 3):
                chain.append(sha256(sha256(raw[:1487]).digest()).digest()[::-1].hex())
        steps.append(step)
    return {'id': name, 'funded': funded, 'prefix': prefix, 'profile': t.SOURCES[profile],
            'origin': 'operational_control' if late else 'configured_checkpoint_origin',
            'control': 'late' if late else None, 'steps': steps}


def mixed(inputs, originals, *, distractors=True, repair=False):
    product = 'repair' if repair else 'spend'
    head = [t.A, FORWARD, AUTH] if distractors else [t.A]
    tail = [t.DETACH, t.RESTORE] if distractors else []
    return lane(inputs, originals, 'mixed', [*head, t.B, (WRONG, product + '-wrong'), (t.C, product), *tail])


def plan(inputs, products):
    import nu8_generated_matrix as matrix
    if load(products / 'generation.json')['revision'] == matrix.REVISION:
        import nu8_generated_branches as branches
        result = branches.plan(inputs, products)
        # construct() has rederived each H426:1:0 from that network's originals.
        # The same recipient on the two prefixes has different TxIDs and amounts.
        origins = load(products / 'deployments' / branches.deployments.RECORD)['lanes']
        for route in result['lanes']:
            if route['prefix'].startswith('Deployment/'):
                route['donor'] = origins[route['prefix'].split('/')[1]]['historicalCut']['donor']
        receipts = load(products / 'mixed/mixed.json')['products']
        result['signed'] = {name: row['signing']['fresh'] for name, row in receipts.items()}
        return result
    data, originals = consume(inputs, products)

    def scenario(name, sequence, **kwargs):
        return lane(inputs, originals, name, sequence, **kwargs)

    lanes = [scenario('first', [t.extras.MEDIAN, (t.CLOCK, 'first'), (t.A, 'first')]),
             scenario('second', [(t.A, 'second')]), mixed(inputs, originals),
             scenario('cold', [t.A, t.B, (t.C, 'spend')]),
             scenario('older', [t.A, t.B, t.C, 'h603-bad-old-binding', (t.D, 'older')]),
             scenario('funded', [(t.L0, 'funded')], funded=True),
             scenario('live', [t.L0, 'live-h601-wrong-claim', t.L1, 'live-h602-bad-binding', t.L2, t.L3], funded=True),
             scenario('operational', [t.A, t.B, (t.C, 'spend'), 'stale', (t.C, 'spend')], late=True)]
    forks = {}
    for reverse in (False, True):
        recipe = {'first': stamp(originals['first']), 'second': stamp(originals['second']),
                  'reverse': reverse, 'delay': data['choices']['delay']}
        forks['reverse' if reverse else 'forward'] = {'recipe': recipe, 'commands': selection.plan(recipe)}
    exact([s['id'] for s in lanes], list(RULES)[:-1], 'mandatory lane inventory')
    return {'grammar': blocks.REVISION, 'seed': data['seed'], 'random': 'SHA256(revision || 00 || seed:be64 || ASCII label) mod bound',
            'choices': data['choices'], 'obligations': RULES, 'lanes': lanes, 'forks': forks,
            'products': {name: digest(products / name) for name in sorted(archive_files(products))},
            'signingSha256': canonical_hash(data['signing']), 'reduction': [mixed(inputs, originals, distractors=False, repair=r)
                                                                          for r in (False, True)]}
