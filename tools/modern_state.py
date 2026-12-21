"""Bounded supplied-state transparent component cases, not node acceptance.

Zebra parses original bytes and exposes typed effects, txid and NSM delta; the
adapter's ordered inventory fold is first party. The expected txid uses the
independent ZIP 248 reference, which shares no candidate state fold. No script,
authorization, subsidy, history, tree or shielded-state validation is claimed.
Shielded-only effects update trees from complete supplied Ironwood
leaves and empty Sapling/Orchard trees, not a chain. Other composition, coinbase,
full-state and history transitions remain unsupported. Synthetic values and
authorizations are nonproduction. Balances use Zebra's eight-pool serialization
order, including distinct Deferred, NSM and FDLDF coordinates.
"""
from copy import deepcopy
import gzip
import json
import v7_digest_reference as digest
import v7_reference as wire
import v7_shielded_reference as shielded
import v7_transparent_cases as tr
import v6_reference as v6
import zip244_reference as zip244
import zip229_reference as zip229


def _native_root(display):
    # note_tree_schedule.display_root emits the reversed display hash; the
    # Zebra tree accessors used here expose internal bytes, not RPC text.
    return bytes.fromhex(display)[::-1].hex()


def cases(root):
    epoch = 0x42e13092
    def coin(seed, index, kind, value, lock, height, version):
        return {'hash': tr.data(seed, 32).hex(), 'index': index, 'kind': kind,
                'value': value, 'lock': lock, 'height': height,
                'coinbase': False, 'creator_version': version}
    a = coin(1, 1, 'legacy', 20, '51', 470, 5)
    b = coin(2, 2, 'pq', 10, '0001' + tr.data(30, 32).hex(), 550, 7)
    c = coin(3, 3, 'legacy', 11, '52', 480, 6)
    nullifiers = {'sapling': ['11'*32], 'orchard': ['22'*32], 'ironwood': ['33'*32]}
    anchors = {'sapling': ['44'*32], 'orchard': ['55'*32], 'ironwood': ['66'*32]}
    payload = tr.payload(ins=[tr.inp(1)], outs=[tr.legacy(15, b'\x51')],
                         pins=[tr.inp(2)], pouts=[tr.pq(8)], lock=0)
    raw = tr.envelope(payload, tr.record() + tr.record(), delta=-7,
                      extra_deltas=[('6', '0', '-2')])
    raw = raw[:8] + epoch.to_bytes(4, 'little') + raw[12:]
    query = {'id': 'independent', 'op': 'roots', 'route': 'pure', 'fault': None,
             'source': raw.hex(), 'start': 0, 'limit': len(raw), 'job': 0,
             'occurrence': 0, 'budget': 200000, 'branch': epoch}
    txid = digest.expected(query)['txid']
    def run(balances):
        req = {'transaction': raw.hex(), 'height': 600, 'balances': balances,
               'coins': [a, b, c], 'history': 'ad' * 32, 'ironwood_leaves': [],
               'nullifiers': deepcopy(nullifiers), 'anchors': deepcopy(anchors)}
        made = [dict(hash=txid, index=0, kind='legacy', value=15, lock='51', height=600,
                     coinbase=False, creator_version=7),
                dict(hash=txid, index=1, kind='pq', value=8,
                     lock='0001' + tr.data(30, 32).hex(), height=600,
                     coinbase=False, creator_version=7)]
        after = list(balances); after[0] -= 7; after[6] += 2
        result = {'status': 'ok', 'scope': 'standalone-transparent-effects', 'txid': txid,
                  'version': 7, 'spent': [a, b],
                  'coins': sorted([c, *made], key=lambda x: (x['hash'], x['index'])),
                  'balances': after, 'history': req['history'], 'ironwood_leaves': [],
                  'folded_nullifiers': deepcopy(nullifiers), 'carried_anchors': deepcopy(anchors), 'native_tx_nsm_delta': -2,
                  'folded_chain_transparent_delta': -7}
        return req, result
    first, expect = run([41, 101, 102, 103, 104, 105, 106, 107])
    yield 'mixed-typed-spends-and-creations', first, expect
    old_input = tr.inp(1)
    old_raw = v6.v6_bytes(branch=0x37a5165b, lock_time=0, expiry_height=600,
                          inputs=[old_input[:36] + b'\0' + old_input[36:]],
                          outputs=[tr.legacy(16, b'\x51')])
    v6_raw = old_raw
    v6_hash = zip229.txid_tree(zip229.parse(v6_raw))['digest']
    v6_req = deepcopy(first); v6_req['transaction'] = v6_raw.hex()
    v6_coin = dict(hash=v6_hash, index=0, kind='legacy', value=16, lock='51',
                   height=600, coinbase=False, creator_version=6)
    v6_balances = list(first['balances']); v6_balances[0] -= 4
    yield 'v6-spend-creation', v6_req, {
        'status': 'ok', 'scope': 'standalone-transparent-effects', 'txid': v6_hash,
        'version': 6, 'spent': [a],
        'coins': sorted([b, c, v6_coin], key=lambda x: (x['hash'], x['index'])),
        'balances': v6_balances, 'history': first['history'], 'ironwood_leaves': [],
        'folded_nullifiers': deepcopy(nullifiers), 'carried_anchors': deepcopy(anchors), 'native_tx_nsm_delta': 0,
        'folded_chain_transparent_delta': -4}
    old_raw = bytes.fromhex('050000800a27a726') + old_raw[8:-1]
    old_hash = zip244.txid_tree(zip244.parse(old_raw))['digest']
    old_req = deepcopy(first); old_req['transaction'] = old_raw.hex()
    old_coin = dict(hash=old_hash, index=0, kind='legacy', value=16, lock='51',
                    height=600, coinbase=False, creator_version=5)
    old_balances = list(first['balances']); old_balances[0] -= 4
    yield 'v5-spend-creation', old_req, {
        'status': 'ok', 'scope': 'standalone-transparent-effects', 'txid': old_hash,
        'version': 5, 'spent': [a],
        'coins': sorted([b, c, old_coin], key=lambda x: (x['hash'], x['index'])),
        'balances': old_balances, 'history': first['history'], 'ironwood_leaves': [],
        'folded_nullifiers': deepcopy(nullifiers), 'carried_anchors': deepcopy(anchors), 'native_tx_nsm_delta': 0,
        'folded_chain_transparent_delta': -4}
    prev = bytes.fromhex(old_hash) + (0).to_bytes(4, 'little')
    chained_v6 = v6.v6_bytes(branch=0x37a5165b, lock_time=0, expiry_height=600,
                              inputs=[prev + b'\0' + b'\xff'*4],
                              outputs=[tr.legacy(13, b'\x52')])
    chained_hash = zip229.txid_tree(zip229.parse(chained_v6))['digest']
    chained_coin = dict(hash=chained_hash, index=0, kind='legacy', value=13,
                        lock='52', height=600, coinbase=False, creator_version=6)
    chained_request = {'transaction': chained_v6.hex(), 'height': 600,
                       'balances': old_balances, 'coins': [b, c, old_coin],
                       'history': first['history'], 'ironwood_leaves': [],
                       'nullifiers': deepcopy(nullifiers), 'anchors': deepcopy(anchors)}
    chained_balances = list(old_balances); chained_balances[0] -= 3
    yield 'v5-to-v6-residual', chained_request, {
        'status': 'ok', 'scope': 'standalone-transparent-effects', 'txid': chained_hash,
        'version': 6, 'spent': [old_coin],
        'coins': sorted([b, c, chained_coin], key=lambda x: (x['hash'], x['index'])),
        'balances': chained_balances, 'history': first['history'], 'ironwood_leaves': [],
        'folded_nullifiers': deepcopy(nullifiers), 'carried_anchors': deepcopy(anchors),
        'native_tx_nsm_delta': 0, 'folded_chain_transparent_delta': -3}
    v7_input = bytes.fromhex(chained_hash) + b'\0'*4 + b'\xff'*4
    chained_v7 = tr.envelope(tr.payload(ins=[v7_input], outs=[tr.legacy(11, b'\x53')]),
                             tr.record(), delta=-2)
    chained_v7 = chained_v7[:8] + epoch.to_bytes(4, 'little') + chained_v7[12:]
    digest_query = dict(query, source=chained_v7.hex(), limit=len(chained_v7))
    last_hash = digest.expected(digest_query)['txid']
    last_coin = dict(hash=last_hash, index=0, kind='legacy', value=11, lock='53',
                     height=600, coinbase=False, creator_version=7)
    last_req = {'transaction': chained_v7.hex(), 'height': 600,
                'balances': chained_balances, 'coins': [b, c, chained_coin],
                'history': first['history'], 'ironwood_leaves': [],
                'nullifiers': deepcopy(nullifiers), 'anchors': deepcopy(anchors)}
    last_balances = list(chained_balances); last_balances[0] -= 2
    yield 'v6-to-v7-residual', last_req, {
        'status': 'ok', 'scope': 'standalone-transparent-effects', 'txid': last_hash,
        'version': 7, 'spent': [chained_coin],
        'coins': sorted([b, c, last_coin], key=lambda x: (x['hash'], x['index'])),
        'balances': last_balances, 'history': first['history'], 'ironwood_leaves': [],
        'folded_nullifiers': deepcopy(nullifiers), 'carried_anchors': deepcopy(anchors),
        'native_tx_nsm_delta': 0, 'folded_chain_transparent_delta': -2}
    missing = deepcopy(first); missing['coins'].pop(0)
    yield 'missing-supplied-coin', missing, {'status': 'precondition', 'stage': 'missing-coin'}
    wrong_kind = deepcopy(first)
    wrong_kind['coins'][0].update(kind='pq', lock='0001' + tr.data(9, 32).hex())
    yield 'wrong-coin-kind', wrong_kind, {'status': 'precondition', 'stage': 'coin-kind'}
    underfunded = deepcopy(first); underfunded['balances'][0] = 0
    yield 'chain-balance-refusal', underfunded, {'status': 'refused', 'stage': 'chain-value-balance'}
    malformed = deepcopy(first); malformed['transaction'] = '00'
    yield 'codec-refusal', malformed, {'status': 'refused', 'stage': 'codec'}
    # Existing historical trace fixes the expected root for the exact leaves
    # [2, 0]. The commitments are substituted into an archived Ironwood bundle;
    # its authorizations are no longer asserted to be valid.
    with gzip.open(root / 'fixtures/historical/note-tree-traces.json.gz', 'rt') as f:
        trace = json.load(f)
    leaves = trace['wire_request']['leaves']
    rows = (json.loads(line) for line in
            (root / 'fixtures/v7-shielded-state/factory.jsonl').read_text().splitlines())
    fixture = next(r['result'] for r in rows if r['request'] == {'fixture': 'ironwood', 'messages': []})
    effect = bytearray.fromhex(fixture['effect'])
    assert effect[0] == 2 and len(leaves) == 2
    for i, leaf in enumerate(leaves):
        effect[1 + 820*i + 96:1 + 820*i + 128] = bytes.fromhex(leaf)
    shielded_raw = tr.envelope(extra_effects=[('4', '0', effect.hex())],
                               extra_auths=[('4', '0', fixture['auth'])])
    shielded_raw = shielded_raw[:8] + epoch.to_bytes(4, 'little') + shielded_raw[12:]
    projected = shielded.observe(tr.request(shielded_raw))['pools'][2]
    nf = [row[1][1][2] for row in projected['actions']]
    cm = [row[1][3][2] for row in projected['actions']]
    events = {'sapling': {'nullifiers': [], 'commitments': [], 'anchors': []},
              'orchard': {'nullifiers': [], 'commitments': [], 'anchor': None},
              'ironwood': {'nullifiers': nf, 'commitments': cm, 'anchor': projected['anchor'][2]}}
    shielded_request = deepcopy(first); shielded_request['transaction'] = shielded_raw.hex()
    shielded_expected = {
        'status': 'ok', 'scope': 'standalone-shielded-tree-effects', 'native_events': events,
        'native_trees': {
            'sapling': {'count': 0, 'root': _native_root('3e49b5f954aa9d3545bc6c37744661eea48d7c34e3000d82b7f0010c30f4c2fb')},
            'orchard': {'count': 0, 'root': _native_root(trace['wire_request']['parentRoot'])},
            'ironwood': {'count': 2, 'root': _native_root(trace['wire']['eof']['healthy']['result']['root'])}},
        'coins': sorted([a, b, c], key=lambda x: (x['hash'], x['index'])),
        'balances': first['balances'], 'history': first['history'], 'ironwood_leaves': leaves,
        'folded_nullifiers': {**nullifiers, 'ironwood': sorted(set(nullifiers['ironwood'] + nf))},
        'carried_anchors': deepcopy(anchors)}
    yield 'ironwood-events-empty-tree', shielded_request, shielded_expected
    balance_raw = tr.envelope(extra_effects=[('4', '0', effect.hex())],
                              extra_auths=[('4', '0', fixture['auth'])],
                              extra_deltas=[('4', '0', '3'), ('6', '0', '-2')])
    balance_raw = balance_raw[:8] + epoch.to_bytes(4, 'little') + balance_raw[12:]
    balance_request = deepcopy(shielded_request); balance_request['transaction'] = balance_raw.hex()
    balance_expected = deepcopy(shielded_expected)
    balance_expected['balances'][5] -= 3
    balance_expected['balances'][6] += 2
    yield 'ironwood-nsm-coordinate-deltas', balance_request, balance_expected
    # The archived two-leaf vector also fixes a nonempty-parent transition.
    vector = trace['cases']['4']
    prior, added = vector['request']['leaves']
    one_effect = bytearray(effect[1:821])
    one_effect[96:128] = bytes.fromhex(added)
    one_effect = b'\x01' + one_effect + effect[-1:]
    proof = bytes.fromhex(projected['proof'][2])
    one_auth = (bytes.fromhex(projected['anchor'][2]) + wire.compact(len(proof)) + proof
                + digest.record(projected['signatures'][0]) + digest.record(projected['binding']))
    one_raw = tr.envelope(extra_effects=[('4', '0', one_effect.hex())],
                          extra_auths=[('4', '0', one_auth.hex())])
    one_raw = one_raw[:8] + epoch.to_bytes(4, 'little') + one_raw[12:]
    # The unchanged two-action proof does not fit the one-action encoding.
    # Preserve the codec refusal separately; the tree-only case needs exactly
    # 2720 + 2272*n proof bytes (ZIP 257:188), not a valid new proof.
    yield 'one-action-wrong-proof-length', dict(first, transaction=one_raw.hex()), {'status': 'refused', 'stage': 'codec'}
    proof = proof[:2720 + 2272]
    one_auth = (bytes.fromhex(projected['anchor'][2]) + wire.compact(len(proof)) + proof
                + digest.record(projected['signatures'][0]) + digest.record(projected['binding']))
    one_raw = tr.envelope(extra_effects=[('4', '0', one_effect.hex())],
                          extra_auths=[('4', '0', one_auth.hex())])
    one_raw = one_raw[:8] + epoch.to_bytes(4, 'little') + one_raw[12:]
    one_request = deepcopy(first); one_request['transaction'] = one_raw.hex()
    one_request['ironwood_leaves'] = [prior]
    one_events = deepcopy(events)
    one_events['ironwood']['nullifiers'] = nf[:1]
    one_events['ironwood']['commitments'] = [added]
    yield 'ironwood-nonempty-parent', one_request, {
        'status': 'ok', 'scope': 'standalone-shielded-tree-effects', 'native_events': one_events,
        'native_trees': {
            'sapling': shielded_expected['native_trees']['sapling'],
            'orchard': shielded_expected['native_trees']['orchard'],
            'ironwood': {'count': 2, 'root': _native_root(vector['observation']['result']['root'])}},
        'coins': sorted([a, b, c], key=lambda x: (x['hash'], x['index'])),
        'balances': first['balances'], 'history': first['history'], 'ironwood_leaves': [prior, added],
        'folded_nullifiers': {**nullifiers, 'ironwood': sorted(set(nullifiers['ironwood'] + nf[:1]))},
        'carried_anchors': deepcopy(anchors)}
    healthy, after = run([41, 201, 202, 203, 204, 205, 206, 207])
    healthy['history'] = after['history'] = 'ce' * 32
    healthy['ironwood_leaves'] = after['ironwood_leaves'] = [prior, added]
    yield 'healthy-after-refusal-coordinate-control', healthy, after
