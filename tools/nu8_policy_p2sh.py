"""Original-input P2SH resource inventory and heterogeneous witnesses.

This is static accounting, not an assertion that old scripts authenticate.
"""
import nu8_policy_resource_cases as resource
import script_sigops_reference as sigops
import typed_coin_cases as coin
import typed_coin_reference as coins
import v6_reference as v6
import v7_block_reference as block
import v7_legacy_cases as legacy
import v7_transparent_cases as tr


def inventory(q, occurrences, request):
    """Bind every non-coinbase input to its original frame and resolved coin."""
    def require(condition, detail):
        if not condition:
            raise ValueError('P2SH inventory: ' + detail)

    require({k: v for k, v in request.items() if k != 'transactions'} == q['resolver'],
            'foreign resolver request')
    require(request['transactions'] == block.manifest(q, occurrences), 'foreign manifest')
    proposal = coins.expected(request)
    require('error' not in proposal, 'unresolved input')
    require(len(occurrences) == len(request['transactions']) == len(proposal.get('rows', [])) and
            bool(occurrences) and occurrences[-1]['span'][1] == q['limit'] and
            all(a['span'][1] == b['span'][0] for a, b in zip(occurrences, occurrences[1:])),
            'occurrence cardinality or order')
    source = bytes.fromhex(q['sourceHex'])
    records = []
    for ordinal, (occ, tx, row) in enumerate(zip(occurrences, request['transactions'], proposal['rows'], strict=True)):
        start, stop = occ['span']
        require(occ['ordinal'] == ordinal and q['start'] <= start <= stop <= q['limit'] and
                source[start:stop].hex() == occ['rawHex'], 'source occurrence')
        version, txid, cb, inputs, _, parsed = coins._frame(request, tx)
        require(version in (5, 6, 7) and occ['rawVersionWord'] == 0x80000000 + version and
                occ['format'] == 'v' + str(version) and bytes.fromhex(occ['txid'])[::-1].hex() == txid and
                row['ordinal'] == str(ordinal) and row['version'] == str(version) and
                row['txid'] == txid and row['coinbase'] == cb, 'frame identity')
        if cb:
            require(not inputs and not row['spent'], 'coinbase inputs')
            continue
        if version == 7:
            legacy_inputs = [] if parsed is None else parsed['inputs']
            pq_inputs = [] if parsed is None else parsed['pqInputs']
            originals = [(x['auth']['scriptSig'][2], 'legacy') for x in legacy_inputs]
            originals += [(x['auth']['scriptSig'][2], 'pq') for x in pq_inputs]
        else:
            originals = [(x['scriptSig']['wireHex'], 'legacy') for x in parsed['transparent']['inputs']]
        require(len(originals) == len(inputs) == len(row['spent']), 'input cardinality')
        for position, ((unlock, kind), (prev_hash, prev_index, input_kind), spent) in enumerate(
                zip(originals, inputs, row['spent'], strict=True)):
            index = position if kind == 'legacy' else position - len(legacy_inputs)
            require(kind == input_kind == spent['kind'] and prev_hash == spent['hash'] and
                    prev_index == int(spent['index']), 'input coin association')
            lock = spent['script'] if kind == 'legacy' else None
            redeem = sigops.redeem(bytes.fromhex(unlock), bytes.fromhex(lock)) if kind == 'legacy' else None
            records.append(dict(occurrence=ordinal, version=version, index=index, kind=kind,
                                prevHash=prev_hash, prevIndex=prev_index, unlock=unlock, lock=lock,
                                commitment=spent.get('commitment'),
                                count=0 if redeem is None else redeem['count']))
    return proposal, records


def _old_spend(version, c, unlock):
    inp = coin._input(c)[:36] + bytes([len(unlock)]) + unlock + b'\xff' * 4
    raw = v6.v6_bytes(branch=resource.BRANCH, lock_time=0, expiry_height=0,
                      inputs=[inp], outputs=[tr.legacy(20, b'\x51')])
    if version == 5:
        raw = bytes.fromhex('050000800a27a726') + raw[8:-1]
    return coin._source(raw)


def _old_coinbase(script):
    cb_input = bytes(32) + b'\xff' * 4 + b'\x03\x02\xf4\x01' + b'\xff' * 4
    raw = v6.v6_bytes(branch=resource.BRANCH, lock_time=0, expiry_height=resource.HEIGHT,
                      inputs=[cb_input], outputs=[tr.legacy(10, script)])
    return coin._source(bytes.fromhex('050000800a27a726') + raw[8:-1])


def cases():
    rows = []
    skipped = b'\x00\x63\xac\x68\x51'
    # The pushed CHECKSIG bytes do not count; skipped CHECKMULTISIG uses
    # accurate P2SH mode (2), rather than the legacy static mode (20).
    multisig = b'\x00\x63\x02\xac\xae\x52\xae\x68\x51'
    default_multisig = b'\x00\x63\x01\x02\xae\x68\x51'

    def add(name, versions, redeems, expected_counts, *, old_coinbase=False, legacy_count=0):
        base = legacy._base()
        if old_coinbase:
            base['funding']['deposits'] = []
            source = _old_coinbase(b'\xac' * legacy_count if legacy_count else b'\x51')
            base['transactions'][0]['source'] = source
            base['transactions'][0]['policyCoinbase'] = source['bytes']
        p2sh = 0
        for i, (version, redeem, expected_count) in enumerate(zip(versions, redeems, expected_counts, strict=True)):
            c = coin._coin(31 + i, 20)
            c['script'] = (legacy.p2sh(redeem) if redeem is not None else b'\x51').hex()
            base['entries'].append(coin._entry(c))
            unlock = legacy.push(redeem) if redeem is not None else b''
            if version == 7:
                spend = legacy._tx([legacy._input(c)], [tr.legacy(20, b'\x51')], unlocks=[unlock])
            else:
                spend = _old_spend(version, c, unlock)
            coin._add(base, spend)
            extracted = sigops.redeem(unlock, bytes.fromhex(c['script']))
            assert (0 if extracted is None else extracted['count']) == expected_count
            p2sh += expected_count
        ident = 'r-' + name
        q = resource._request(ident, 1000 + len(rows), base,
                              cb_script=b'\xac' * legacy_count if legacy_count else b'\x51')
        total = legacy_count + p2sh
        expected = dict(stage='resource' if total > 20000 else 'complete',
                        code='sigops' if total > 20000 else 'ok',
                        versions=[5 if old_coinbase else 7] + versions,
                        counts=[0, 0, 0, 0, 0], legacy=legacy_count,
                        p2sh=p2sh, pq=0, dynamic=0, covered=0)
        rows.append((ident, 'p2sh', q, expected))

    add('v5-p2sh', [5], [skipped], [1])
    add('v6-p2sh', [6], [skipped], [1])
    add('old-p2sh-only', [5, 6], [skipped, multisig], [1, 2], old_coinbase=True)
    add('mixed-v5-v6-v7-p2sh', [5, 6, 7, 7], [skipped, multisig, skipped, None], [1, 2, 1, 0])
    add('old-p2sh-multisig-default', [6], [default_multisig], [20])
    add('old-p2sh-20000', [5], [skipped], [1], old_coinbase=True, legacy_count=19999)
    add('old-p2sh-20001', [6], [skipped], [1], old_coinbase=True, legacy_count=20000)
    return rows
