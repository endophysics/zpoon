"""Compare ZPOON publication with the pinned modern installed-state observer.

The returned coverage is part of the result: reconstructed provenance and probes
are not claims of complete enumeration of Zebra's private state.
"""
from copy import deepcopy
from hashlib import sha256

import historical_note_tree_reference as orchard_frontier
import sapling_tree_reference as rpc_frontier
from nu8_acceptance_exact import exact


def _eq(label, actual, expected):
    if isinstance(expected, (dict,list)):
        exact(actual, expected, label)
    elif type(actual) is not type(expected) or actual != expected:
        raise ValueError(f'{label}: candidate {str(actual)[:140]} != reference {str(expected)[:140]}')


def _table(entries):
    result = {}
    for entry in entries:
        key = (entry['hash'], entry['index'])
        if key in result:
            raise ValueError(f'duplicate UTXO {key!r}')
        result[key] = entry
    return result


def _set_map(rows, label):
    result = {}
    for key, value in rows:
        if key in result:
            raise ValueError(f'duplicate {label} key {key!r}')
        result[key] = value
    return result


def _pages(snapshot, component):
    result = []
    ordinal = 0
    for page in snapshot[1:-1]:
        if page['component'] == component:
            _eq(component + ' page ordinal', page['ordinal'], ordinal)
            result.extend(page['entries'])
            ordinal += 1
    return result


def _rpc_intervals(encoded):
    # The RPC tree is a legacy CommitmentTree encoding. Its nodes are Pallas
    # field elements, a strict subset of the Sapling decoder's node range.
    raw = bytes.fromhex(encoded)
    if raw == b'\x00\x00\x00':
        return 0, {}
    return rpc_frontier.decode_frontier(raw, canonical=False)


def _leaf_count(nodes):
    # A binary MMR with n leaves contains 2*n-popcount(n) nodes.
    lo, hi = 0, nodes + 1
    while lo < hi:
        mid = (lo + hi) // 2
        if 2 * mid - mid.bit_count() < nodes:
            lo = mid + 1
        else:
            hi = mid
    if 2 * lo - lo.bit_count() != nodes:
        raise ValueError('invalid installed history MMR size')
    return lo


def sprout_frontier(tree):
    """Translate Zebra's legacy left/right leaf + occupied ommers to wire order."""
    f = tree['frontier']
    if f is None:
        _eq('empty Sprout count', tree['count'], 0)
        return '000000'
    pos = f['position']
    _eq('Sprout last position', pos + 1, tree['count'])
    def node(value):
        data = bytes(value)
        _eq('Sprout node width', len(data), 32)
        return bytes([1]) + data
    leaf = f['leaf']
    pair = b''.join(map(node, leaf['Right'])) if pos & 1 else node(leaf['Left']) + bytes(1)
    parents = pos >> 1
    _eq('Sprout occupied levels', len(f['ommers']), parents.bit_count())
    values = iter(f['ommers'])
    return (pair + bytes([parents.bit_length()]) + b''.join(
        node(next(values)) if parents >> i & 1 else bytes(1) for i in range(parents.bit_length()))).hex()


def validate_probes(reference, original_hex):
    """Bind the footprint to distinct, structurally decoded original suffix blocks.

    `original_hex` must contain exactly the originals successfully decoded by
    the oracle, not fabricated or subsequently mutated requests.
    """
    import nu8_acceptance_projection as projection
    import typed_coin_reference as coins

    raw_blocks = {bytes.fromhex(value) for value in original_hex}
    footprint = reference['footprint']
    _eq('probe original digests', footprint['probeSha256'],
        sorted(sha256(raw).hexdigest() for raw in raw_blocks))
    _eq('unresolved candidate anchor roots', footprint['unresolvedAnchorProbes'], [])
    outpoints = {(r['hash'], r['index']): r for r in footprint['utxos']}
    genesis = [r for r in outpoints.values() if r['exclusion']=='genesis']
    if not genesis or any(r['value'] is not None or r['expected'] is not None for r in genesis):
        raise ValueError('missing or installed genesis exclusion')
    created,spent = set(),set()
    q = {'id': 'footprint', 'epoch': str(projection.BRANCH), 'job': '1', 'budget': '2000000'}
    for raw in raw_blocks:
        parsed = projection._parsed(raw)
        for ordinal, occ in enumerate(parsed['occurrences']):
            txraw = bytes.fromhex(occ['rawHex'])
            tx = {'source': projection._source(txraw), 'ordinal': str(ordinal), 'selection': None}
            version, txid, _, inputs, outputs, detail = coins._frame(q, tx)
            for digest, index, _ in inputs:
                row = outpoints.get((projection._display(digest), index))
                spent.add((projection._display(digest),index))
                if row is None or row['probeSpent'] is not True:
                    raise ValueError('missing probe spent outpoint')
            for index, output in enumerate(outputs):
                key = (projection._display(txid), index)
                created.add(key)
                if key not in outpoints or outpoints[key]['probeCreated'] is not True:
                    raise ValueError('missing probe created outpoint')
                expected = outpoints[key]['expected']
                if expected is not None:
                    payload = {'kind': output['kind'], 'value': int(output['value'])}
                    if output['kind'] == 'legacy':
                        payload['scriptPubKey'] = output['script']
                    else:
                        payload.update(format=int(output['format']), scheme=int(output['scheme']),
                                       commitment=projection._display(output['commitment']))
                    _eq('probe output source payload', expected['payload'], payload)
                    _eq('probe output source version', expected['version'], version)
            if version == 7:
                budget = {k: '2000000' for k in ('perMap', 'entries', 'payload', 'totalPayload', 'items')}
                pools = projection.shielded.observe({**tx['source'], 'budget': budget})['pools']
                events = [projection._modern_event(p) for p in pools]
            else:
                effects = projection._legacy_events(detail, version)
                events = [effects[p] for p in projection.POOLS]
            for i, event in enumerate(events, 1):
                for wire in event['nullifiers']:
                    if projection._display(wire) not in footprint['nullifiers'][i]:
                        raise ValueError('missing probe nullifier')
                if event['anchor'] is not None and projection._display(event['anchor']) not in footprint['anchors'][i]:
                    raise ValueError('missing probe spend anchor')
    _eq('candidate creation footprint',{k for k,r in outpoints.items() if r['probeCreated']},created)
    _eq('candidate input footprint',{k for k,r in outpoints.items() if r['probeSpent']},spent)


def domain(reference):
    # All suffix origins, outputs and spend/commitment keys are probed even at
    # boot. A publication may change the answers, never silently drop a query.
    fp = reference['footprint']
    return (tuple(fp['probeSha256']), tuple(fp['unresolvedAnchorProbes']),
            tuple((r['hash'],r['index'],r['probeCreated'],r['probeSpent']) for r in fp['utxos']),
            tuple(tuple(sorted(row)) for field in ('nullifiers','anchors') for row in fp[field]))


def validate_installed(observed, reference):
    """Validate actual read returns, not only a projection of surviving keys."""
    fp = reference['footprint']
    candidate = _table(observed['entries'])
    rows = {}
    for row in fp['utxos']:
        key = (row['hash'], row['index'])
        if key in rows:
            raise ValueError('duplicate footprint outpoint')
        rows[key] = row
        if row['exclusion'] not in (None, 'genesis', 'unspendable-script'):
            raise ValueError('unknown UTXO exclusion')
        if row['expected'] is not None:
            coin = row['expected']
            _eq('footprint expected outpoint', (coin['hash'], coin['index']), key)
            payload = coin['payload']
            excluded = ('genesis' if coin['created'] == 0 else
                        'unspendable-script' if payload['kind'] == 'legacy' and
                        (payload['scriptPubKey'].startswith('6a') or len(payload['scriptPubKey']) > 20000)
                        else None)
            _eq('source-derived UTXO exclusion', row['exclusion'], excluded)
        if any(type(row[field]) is not bool for field in ('spent', 'probeSpent', 'probeCreated')):
            raise ValueError('invalid footprint provenance')
        _eq('installed footprint UTXO', row['value'], row['expected'])
        if row['exclusion'] is None:
            _eq('footprint versus candidate UTXO', candidate.get(key), row['expected'])
        elif key in candidate:
            raise ValueError('excluded UTXO in candidate inventory')
        if row['exclusion'] == 'genesis' and row['value'] is not None:
            raise ValueError('genesis UTXO installed')
    if not set(candidate) <= set(rows):
        raise ValueError('survivor missing from footprint')
    maps = observed['historical']['maps']
    for i, pool in enumerate(('sprout', 'sapling', 'orchard', 'ironwood')):
        for kind, field in (('nullifier', 'nullifiers'), ('anchor', 'anchors')):
            installed = fp[field][i]
            expected = _set_map(maps[pool + kind.title() + 's'], pool + ' ' + kind)
            if not set(expected) <= set(installed):
                raise ValueError('missing installed ' + pool + ' ' + kind + ' probe')
            for key, value in installed.items():
                if type(value) is not bool or value != (key in expected):
                    raise ValueError('incorrect installed ' + pool + ' ' + kind + ' membership')
    installed = reference['installedWork']
    final = installed['finalizedHeight']
    first = installed['firstNonFinalized']
    if type(final) is not int or not 0 <= final <= reference['height']:
        raise ValueError('invalid installed finalized height')
    if first is None:
        _eq('fully finalized boundary', final, reference['height'])
        expected_work = 0
    else:
        _eq('non-finalized boundary', first, final + 1)
        if first > reference['height']:
            raise ValueError('non-finalized boundary beyond tip')
        expected_work = sum(reference['headerWork'][first:])
    _eq('installed partial work', installed['partial'], str(expected_work))


def adversarial_controls(observed, reference):
    """Mutate actual state-return values in genuine observations and require rejection.

    Returns the exercised mutation names. Call across rejection, detach and
    reapply observations; missing opportunities must remain explicit.
    """
    controls = []
    fp = reference['footprint']
    positive = next((r['value'] for r in fp['utxos'] if r['value'] is not None), None)
    if positive is not None:
        for name, predicate in (
            ('retained-spent', lambda r: r['spent']),
            ('candidate-only-installed', lambda r: r['probeCreated']),
        ):
            index = next((i for i, r in enumerate(fp['utxos'])
                          if r['value'] is None and predicate(r)), None)
            if index is not None:
                mutant = deepcopy(reference)
                row = mutant['footprint']['utxos'][index]
                row['value'] = dict(positive, hash=row['hash'], index=row['index'])
                try:
                    validate_installed(observed, mutant)
                except ValueError:
                    controls.append(name)
                else:
                    raise ValueError('installed-return mutation accepted: ' + name)
        index = next((i for i, r in enumerate(fp['utxos'])
                      if r['value'] is not None and r['exclusion'] is None
                      and not r['probeCreated'] and not r['probeSpent'] and not r['spent']), None)
        if index is not None:
            mutant = deepcopy(reference)
            mutant['footprint']['utxos'][index]['value'] = None
            try:
                validate_installed(observed, mutant)
            except ValueError:
                controls.append('lost-unrelated-survivor')
            else:
                raise ValueError('installed-return mutation accepted: lost-unrelated-survivor')
    for field in ('nullifiers', 'anchors'):
        for pool, values in enumerate(fp[field]):
            key = next((k for k, v in values.items() if not v), None)
            if key is not None:
                mutant = deepcopy(reference)
                mutant['footprint'][field][pool][key] = True
                try:
                    validate_installed(observed, mutant)
                except ValueError:
                    controls.append('foreign-' + field)
                else:
                    raise ValueError('installed-return mutation accepted: ' + field)
                break
    mutant = deepcopy(reference)
    mutant['installedWork']['partial'] = str(int(mutant['installedWork']['partial']) + 1)
    try:
        validate_installed(observed, mutant)
    except ValueError:
        controls.append('wrong-installed-work')
    else:
        raise ValueError('installed work mutation accepted')
    return controls


def compare(observed, reference):
    """Raise on any compared disagreement; return the explicit coverage ledger."""
    historical = observed['historical']
    state = historical['snapshot'][0]['state']
    _eq('active shielded pools', [historical['saplingActive'],historical['modern']['pools']['orchard']['active'],
        historical['modern']['pools']['ironwood']['active'],state['inactiveComponents']], [True,True,True,[]])
    _eq('height', state['height'], reference['height'])
    _eq('tip', state['tip'], reference['tip'])
    _eq('typed UTXOs', _table(observed['entries']), _table(reference['entries']))
    validate_installed(observed, reference)
    _eq('prefix', [value for _, value in historical['maps']['prefix']], reference['prefix'])
    headers = _pages(historical['snapshot'], 'headers')
    _eq('retained header context', headers, reference['headers'][-len(headers):] if headers else [])
    work = historical['headerWork']
    _eq('retained header work', work, reference['headerWork'][-len(work):])
    _eq('accumulated chain work', state['chainWork'], reference['chainWork'])
    for pool in ('transparent', 'sprout', 'sapling', 'orchard', 'ironwood', 'deferred', 'nsm'):
        _eq(pool + ' value balance', state[pool + 'ValueBalance'], reference['pools'][pool])
    _eq('stored reserve', historical['nsmRaw'], reference['pools']['nsm'])
    _eq('FDLDF lockbox', observed['fdldf'], reference['pools']['fdldf'])
    for pool in ('sapling', 'orchard', 'ironwood'):
        tree = reference[pool]
        _eq(pool + ' root', state[pool + 'Root'], tree['root'])
        _eq(pool + ' count', state[pool + 'LeafCount'], tree['count'])
        if pool == 'sapling':
            _eq(pool + ' frontier', state[pool + 'Frontier'], tree['frontier'])
        else:
            expected = orchard_frontier.decode_frontier(bytes.fromhex(state[pool + 'Frontier']))
            _eq(pool + ' frontier intervals', expected, _rpc_intervals(tree['rpcFrontier']))
    for i, pool in enumerate(('sprout', 'sapling', 'orchard', 'ironwood')):
        mapping = _set_map(historical['maps'][pool + 'Nullifiers'], pool + ' nullifier')
        _eq(pool + ' nullifier values', mapping, {k: k for k in mapping})
        seen = reference['nullifiers'][i]
        if len(set(seen)) != len(seen):
            raise ValueError(pool + ' duplicate reference nullifier')
        _eq(pool + ' nullifier keys', set(mapping), set(seen))
        anchors = _set_map(historical['maps'][pool + 'Anchors'], pool + ' anchor')
        _eq(pool + ' anchor keys', sorted(anchors), reference['anchors'][i])
        for key, value in anchors.items():
            _eq(pool + ' anchor association', key, value['root'] if pool == 'sprout' else value)
    _eq('current anchors', reference['currentAnchorMembership'], [True] * 4)
    sprout = reference['sprout']
    _eq('Sprout root', state['sproutRoot'], sprout['root'])
    _eq('Sprout count', state['sproutLeafCount'], sprout['count'])
    _eq('Sprout frontier', state['sproutFrontier'], sprout_frontier(sprout))
    h = state['history']
    r = reference['history']
    _eq('history epoch', h['branchId'], r['branchId'])
    _eq('history root', h['root'], r['root'])
    _eq('history node count', h['nodeCount'], r['nodeCount'])
    _eq('history leaf count', h['leafCount'], _leaf_count(r['nodeCount']))
    _eq('history peaks', _pages(historical['snapshot'], 'historyPeaks'), r['peaks'])
    return {
        'compared': ['best tip', 'typed surviving UTXOs', 'touched UTXO presence and absence',
                     'touched nullifier and anchor membership', 'installed non-finalized work',
                     'best-chain prefix', 'header work and context',
                     'pool balances and reserve', 'Sprout/Sapling/Orchard/Ironwood roots, counts and frontiers',
                     'chain-derived nullifier and anchor keys with installed membership',
                     'installed history epoch, root, size and peaks'],
        'limitations': ['UTXO creator version derived from creating transaction; creator ordinal not stored',
                        'installed UTXO, nullifier and anchor maps are footprint-scoped, not enumerated',
                        'candidate roots require an available parent frontier; unresolved probes are reported',
                        'unspendable scripts may be physically indexed and are logically excluded',
                        'issued total derived from observed non-NSM pools'],
        'provenance': reference['provenance'],
    }
