"""Controls for generated state requests, callable with the real fixture factory.

These inspect the input corpus, not the state implementation's observations.
"""
from copy import deepcopy

import v7_block_reference as block
import v7_state_cases as cases
import v7_state_reference as state


def _block(q):
    return block.expected({k: v for k, v in q.items() if k not in ('retained', 'authorize')})


def _parent(q):
    resolver = deepcopy(q['resolver'])
    resolver.pop('id')
    return q['retained'], resolver, q['context']


def check_cases(rows, trees=None):
    """Reject dropped/substituted vectors and verify continuation associations."""
    ids = [ident for ident, _, _ in rows]
    if len(set(ids)) != len(ids):
        raise ValueError('duplicate case identity')
    by_id = {ident: (family, q) for ident, family, q in rows}
    required = {'native-sapling', 'native-output', 'native-orchard', 'native-ironwood',
                'native-three-pool', 'native-coinbase-ironwood', 'context-three-pool',
                'mixed-5', 'mixed-6', 'mixed-5-6', 'mixed-5-6-7', 'mixed-5-7-6',
                'mixed-5-7-6-7', 'old-only-5', 'old-only-6', 'old-only-5-6', 'old-equal-leaves',
                'old-duplicate-action', 'duplicate-across-formats',
                'equal-nullifiers-across-pools', 'native-valid-ineligible-orchard',
                'coinbase-ironwood-effects', 'offsetting-forbidden-deposit',
                'balance-ironwood-positive-balance', 'balance-ironwood-negative-balance',
                'candidate-anchor-sapling', 'old-anchor-current-spent',
                'duplicate-coinbase-ordinary', 'mixed-authorized-old',
                'unrelated-map-preserved', 'prior-anchors-three-pool', 'noncanonical-commitment-ironwood',
                'unsupported-v4', *cases.NATIVE_INVALID_CALLS}
    for pool in cases.POOLS:
        required.update({f'anchor-missing-{pool}', f'anchor-wrong-owner-{pool}',
                         f'parent-duplicate-{pool}', f'parent-encoding-{pool}',
                         f'parent-count-{pool}', f'parent-root-{pool}',
                         f'capacity-{pool}', f'capacity-exact-{pool}',
                         f'capacity-continuation-{pool}', f'one-past-capacity-{pool}'})
    if not required <= by_id.keys():
        raise ValueError('missing state case identities: ' + ', '.join(sorted(required - by_id.keys())))
    for ident, family, q in rows:
        if q['id'] != ident or q['resolver']['id'] != ident:
            raise ValueError(ident + ': foreign identity')
        if 'transactions' in q['resolver'] or 'shaRows' in q:
            raise ValueError(ident + ': supplied projected inventory')
        if family != 'parent' and q['retained']['history'] != bytes.fromhex(q['context']['history'])[::-1].hex():
            raise ValueError(ident + ': history order')
        if family.startswith('native-') and not q['authorize']:
            raise ValueError(ident + ': native case is not authorized')
        observed = _block(q)
        if observed.get('status') != 'ok' or observed.get('contextCheck') != 'ok':
            raise ValueError(ident + ': original block or header is not reachable')
        for p in q['retained']['pools'].values():
            for key in ('anchors', 'nullifiers'):
                words = [x[0] for x in p[key]]
                if words != sorted(set(words), key=lambda h: int.from_bytes(bytes.fromhex(h), 'little')):
                    raise ValueError(ident + ': noncanonical map')
    for failure, healthy in cases.CONTINUATIONS:
        if failure not in by_id or healthy not in by_id:
            raise ValueError('missing continuation')
        if _parent(by_id[failure][1]) != _parent(by_id[healthy][1]):
            raise ValueError(failure + ': continuation changed parent')
    good = by_id['native-orchard'][1]
    bad = by_id['native-invalid-orchard-binding'][1]
    a, b = bytes.fromhex(good['sourceHex']), bytes.fromhex(bad['sourceHex'])
    # Header roots necessarily change after modifying an authorization byte.
    if len(a) != len(b) or sum(x != y for x, y in zip(a[145:], b[145:])) != 1:
        raise ValueError('invalid authorization is not a one-byte source mutation')
    eligible = by_id['native-orchard'][1]
    excluded = by_id['native-valid-ineligible-orchard'][1]
    if eligible['sourceHex'] != excluded['sourceHex']:
        raise ValueError('ineligible-anchor proof bytes changed')
    for ident in ('mixed-5', 'mixed-6', 'mixed-5-6', 'mixed-5-6-7', 'mixed-5-7-6', 'mixed-5-7-6-7'):
        actual = [int(o['format'][1:]) for o in _block(by_id[ident][1])['occurrences']]
        expected = [7] + list(map(int, ident.removeprefix('mixed-').split('-')))
        if actual != expected:
            raise ValueError(ident + ': source format sequence differs')
    coinbase = by_id['coinbase-ironwood-effects'][1]
    events = state.events(coinbase, _block(coinbase))
    bundle = events[0]['ironwood']
    if not events[0]['coinbase'] or not bundle or not bundle['nullifiers'] or not bundle['commitments']:
        raise ValueError('coinbase Ironwood source events omitted')
    offset = _block(by_id['offsetting-forbidden-deposit'][1])
    deltas = [int(p['balance']) for o in offset['occurrences'] if o['format'] == 'v7'
              for p in o['shielded']['pools'] if p['type'] == '2' and p['status'] == 'projected']
    if deltas != [-1, 1]:
        raise ValueError('offsetting Sapling transactions differ')
    def projected(ident):
        q = by_id[ident][1]
        return state.events(q, _block(q))
    prior = projected('prior-anchors-three-pool')[1]
    for pool in cases.POOLS:
        retained = by_id['prior-anchors-three-pool'][1]['retained']['pools'][pool]
        anchor = prior[pool]['anchor'][0]
        if anchor == retained['root'] or anchor not in dict(retained['anchors']):
            raise ValueError('not an older owning anchor: ' + pool)
        for label, total in (('capacity-exact-', 2**32), ('one-past-capacity-', 2**32 + 1)):
            ident = label + pool
            count = by_id[ident][1]['retained']['pools'][pool]['count']
            if count + sum(len(r[pool]['commitments']) for r in projected(ident) if r[pool]) != total:
                raise ValueError('wrong capacity witness: ' + ident)
    old = projected('old-equal-leaves')[1]['orchard']
    if (len(old['commitments']) != 2 or
        old['commitments'][0][3] != old['commitments'][1][3] or
        old['commitments'][0][4] + 1 != old['commitments'][1][4] or
        old['nullifiers'][0][3] == old['nullifiers'][1][3]):
        raise ValueError('equal leaves lost positions or distinct nullifiers')
    duplicate = projected('old-duplicate-action')[1]['orchard']['nullifiers']
    if len(duplicate) != 2 or duplicate[0][3] != duplicate[1][3]:
        raise ValueError('within-action duplicate was substituted')
    cross = projected('duplicate-across-formats')
    if cross[1]['sapling']['nullifiers'][0][3] != cross[2]['sapling']['nullifiers'][0][3]:
        raise ValueError('cross-format duplicate was substituted')
    independent = projected('equal-nullifiers-across-pools')[1]
    if len({independent[p]['nullifiers'][0][3] for p in cases.POOLS}) != 1:
        raise ValueError('cross-pool equality was substituted')
    coinbase_pair = projected('duplicate-coinbase-ordinary')
    if (not coinbase_pair[0]['coinbase'] or coinbase_pair[1]['coinbase'] or
        coinbase_pair[0]['ironwood']['nullifiers'][0][3] !=
            coinbase_pair[1]['ironwood']['nullifiers'][0][3]):
        raise ValueError('coinbase/ordinary duplicate was substituted')
    if by_id['mixed-authorized-old'][1]['sourceHex'] != by_id['mixed-5-6-7'][1]['sourceHex']:
        raise ValueError('old authorization continuation changed original bytes')
    if trees is not None:
        q = by_id['candidate-anchor-sapling'][1]
        source = projected('candidate-anchor-sapling')
        leaves = [c[3] for row in source if row['sapling'] for c in row['sapling']['commitments']]
        parent = q['retained']['pools']['sapling']
        tree = {k: parent[k] for k in ('count', 'frontier', 'root')}
        root = trees.append('sapling', tree, leaves)['root']
        anchors = [row['sapling']['anchor'][0] for row in source
                   if row['sapling'] and row['sapling']['anchor']]
        if anchors != [root] or root in dict(parent['anchors']):
            raise ValueError('candidate root is not the ineligible source anchor')
    for ident in ('old-only-5', 'old-only-6', 'old-only-5-6'):
        versions = list(map(int, ident.removeprefix('old-only-').split('-')))
        actual = [int(o['format'][1:]) for o in _block(by_id[ident][1])['occurrences']]
        if actual != [versions[0], *versions]:
            raise ValueError(ident + ': old-only format sequence differs')
    return True


def check_results(rows, expected):
    """Check observable event and map footprints against the raw source."""
    by_id = {ident: q for ident, _, q in rows}
    q = by_id['coinbase-ironwood-effects']
    source_events = state.events(q, _block(q))
    result = expected['coinbase-ironwood-effects']
    if result.get('events') != source_events:
        raise ValueError('coinbase effects omitted or changed in result')
    result = expected['unrelated-map-preserved']
    if 'pools' not in result:
        raise ValueError('unrelated-map positive did not succeed')
    for pool in cases.POOLS:
        for field, key, value in (('anchors', 'fd'*32, 'fc'*32),
                                  ('nullifiers', 'fb'*32, 'fa'*32)):
            if dict(result['pools'][pool][field]).get(key) != value:
                raise ValueError('unrelated ' + pool + ' ' + field + ' row changed')
    return True
