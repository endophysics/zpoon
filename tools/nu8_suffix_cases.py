"""Deterministic original-transaction recipes for a configured H600 suffix.

This produces unsigned-header transaction lists, not mined or accepted blocks.
A real H599 inventory and a native Bonsai fixture factory must be supplied.
The selected parent coin must be an unencumbered non-coinbase OP_TRUE output.
"""
from copy import deepcopy

import nu8_suffix as suffix
import typed_coin_cases as coin_cases
import typed_coin_reference as coins
import v7_legacy_cases as legacy
import v7_pq_reference as pq
import v7_transparent_cases as transparent


def _frame(raw, branch, ordinal):
    q = {'id': 'suffix-recipes', 'epoch': str(branch), 'job': '1', 'budget': '2000000'}
    tx = {'source': coin_cases._source(raw), 'ordinal': str(ordinal), 'selection': None}
    return coins._frame(q, tx)


def _old_input(coin):
    return suffix.old_input(bytes.fromhex(coin['hash']), int(coin['index']))


def _v7_input(coin):
    return (bytes.fromhex(coin['hash']) + int(coin['index']).to_bytes(4, 'little')
            + (0xffffffff).to_bytes(4, 'little'))


def _entry(coin):
    return {'key': {'hash': coin['hash'], 'index': coin['index']}, 'coin': deepcopy(coin)}


def _created(raw, branch, height, ordinal, index):
    version, txid, cb, _, outputs, _ = _frame(raw, branch, ordinal)
    return {'hash': txid, 'index': str(index), **outputs[index], 'created': str(height),
            'coinbase': cb, 'version': str(version), 'creator': str(ordinal)}


def _reset_origins(projection):
    # Cross-block parents must not retain in-block creator ordinals.
    return [_entry(dict(c, creator=None)) for c in projection['inventory']]


def healthy(parent_entries, spend_point, branch, max_subsidy, parent_reserve, factory):
    """Produce three candidate transaction lists and transparent/economic expectations.

    ``spend_point`` is (wire-order hex txid, integer index). H600 contains V6
    and V5 with a same-block dependency; H601 mixes V7 coinbase, V5 and V7,
    creating a Bonsai coin; H602 uses V6 coinbase and a genuine native-signed
    V7 PQ spend. Mining, actual execution, and complete shielded/history state
    remain the caller's responsibilities.
    """
    matches = [e['coin'] for e in parent_entries
               if (e['key']['hash'], int(e['key']['index'])) == tuple(spend_point)]
    if len(matches) != 1:
        raise ValueError('parent outpoint must occur exactly once')
    parent = deepcopy(matches[0])
    if (parent['kind'] != 'legacy' or parent['coinbase'] or parent['script'] != '51'
            or int(parent['created']) >= 600 or int(parent['value']) <= 100):
        raise ValueError('parent must be a funded prior non-coinbase OP_TRUE output')
    value = int(parent['value'])
    econ0 = suffix.configured_economics(600, max_subsidy, parent_reserve, [7, 4], [])
    cb0 = suffix.old_coinbase(6, branch, 600, [transparent.legacy(econ0['subsidy'] + econ0['minerFees'], b'\x51')])
    tx0 = suffix.old_transaction(6, branch, 600, [_old_input(parent)],
                                 [transparent.legacy(value - 7, b'\x51')])
    c0 = _created(tx0, branch, 600, 1, 0)
    tx1 = suffix.old_transaction(5, branch, 600, [_old_input(c0)],
                                 [transparent.legacy(value - 11, b'\x51')])
    h600 = [cb0, tx0, tx1]
    proj0 = suffix.transparent_projection(parent_entries, h600, branch, 600)
    c1 = _created(tx1, branch, 600, 2, 0)

    key, _ = factory.sign(b'')
    body = legacy.push(key) + b'\xba'
    commitment = pq.commitment(body)
    econ1 = suffix.configured_economics(601, max_subsidy, econ0['reserve'], [7, 11], [3])
    cb1 = suffix.v7_coinbase(branch, 601, econ1['subsidy'], [],
                              [transparent.legacy(econ1['subsidy'] + econ1['minerFees'], b'\x51')],
                              claimed_fees=econ1['grossFees'], mandatory_fees=econ1['mandatoryFees'])
    tx2 = suffix.old_transaction(5, branch, 601, [_old_input(c1)],
                                 [transparent.legacy(value - 18, b'\x51')])
    c2 = _created(tx2, branch, 601, 1, 0)
    pq_value = value - 32
    pq_output = pq_value.to_bytes(8, 'little', signed=True) + b'\x00\x01' + commitment
    tx3 = suffix.v7_transaction(branch, legacy_inputs=[(_v7_input(c2), value - 18)],
                                 pq_outputs=[pq_output], unlocks=[b''], fee=11, removal=3)
    h601 = [cb1, tx2, tx3]
    proj1 = suffix.transparent_projection(_reset_origins(proj0), h601, branch, 601)
    c3 = _created(tx3, branch, 601, 2, 0)

    econ2 = suffix.configured_economics(602, max_subsidy, econ1['reserve'], [13], [2])
    cb2 = suffix.old_coinbase(6, branch, 602, [transparent.legacy(econ2['subsidy'] + econ2['minerFees'], b'\x51')])
    def build(script):
        return suffix.v7_transaction(branch, pq_inputs=[(_v7_input(c3), pq_value)],
                                     legacy_outputs=[transparent.legacy(pq_value - 15, b'\x51')],
                                     unlocks=[script], fee=13, removal=2)
    signed = suffix.sign_pq(factory, build, [c3], branch, 1)
    if signed['commitment'] != commitment:
        raise ValueError('PQ body differs from previously committed body')
    h602 = [cb2, signed['transaction']]
    proj2 = suffix.transparent_projection(_reset_origins(proj1), h602, branch, 602)
    return {'blocks': [h600, h601, h602],
            'economics': [econ0, econ1, econ2],
            'transparent': [proj0, proj1, proj2],
            'pq': {key: value.hex() for key, value in signed.items() if key != 'transaction'},
            'scope': 'unmined-transaction-recipes-not-acceptance'}
