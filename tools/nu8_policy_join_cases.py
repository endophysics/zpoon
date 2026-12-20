"""Joined source fixtures; shielded bytes are contextual, not authorization proofs."""
from copy import deepcopy
import json
from pathlib import Path

import nu8_policy_resource_cases as resource
import typed_coin_cases as coin
import v5_cases
import v6_reference as v6
import v7_block_reference as block
import v7_legacy_cases as legacy
import v7_reference as wire
import v7_transparent_cases as transparent

FIXTURE = Path(__file__).resolve().parents[1] / 'fixtures/nu8-policy/joined.json'


def cases():
    captured = {q['id']: q for q in json.loads(FIXTURE.read_text())}
    mixed = captured['mixed-5-6-7']
    coinbase = captured['native-coinbase-ironwood']
    def original(q):
        return {k: v for k, v in q.items() if k not in ('retained', 'authorize', 'shaRows')}
    old = block.expected(original(mixed))
    modern = block.expected(original(coinbase))
    assert old['status'] == modern['status'] == 'ok'
    old_txs = []
    for occurrence in old['occurrences'][1:3]:
        raw = bytes.fromhex(occurrence['rawHex'])
        parsed = (v5_cases.parse_v5 if occurrence['format'] == 'v5' else v6.parse_v6)(raw, 0, len(raw))
        edits = []
        for pool in ('orchard', 'ironwood'):
            part = parsed.get(pool)
            if part and part['actions']:
                a, z = part['flags']['location']
                edits.append((a, z, b'\x02'))  # outputs enabled, spends disabled
                a = part['proofLength']['location'][0]
                z = part['proof']['location'][1]
                edits.append((a, z, wire.compact(4992) + bytes(4992)))
        for a, z, replacement in sorted(edits, reverse=True):
            raw = raw[:a] + replacement + raw[z:]
        old_txs.append(raw)
    cb = bytearray.fromhex(modern['occurrences'][0]['rawHex'])
    cb[12:16] = resource.HEIGHT.to_bytes(4, 'little')
    base = deepcopy(mixed['resolver'])
    # The captured V7 ordinary transaction is not included; its parent coins
    # are likewise not part of this supplied activation-boundary cut.
    base['entries'] = base['entries'][2:]
    base['context']['activation'] = '500'
    base['funding']['cut']['activation'] = '500'
    base['transactions'] = [{'source': coin._source(bytes(cb)), 'policyCoinbase': bytes(cb).hex()}]
    base['transactions'] += [{'source': coin._source(tx)} for tx in old_txs]
    # The additional old-format input contributes one P2SH sigop while the
    # unexecuted redeem opcode is static. Old authentication remains outstanding.
    c = coin._coin(119, 20)
    redeem = b'\x00\x63\xac\x68\x51'
    c['script'] = legacy.p2sh(redeem).hex()
    unlock = legacy.push(redeem)
    inp = coin._input(c)[:36] + bytes([len(unlock)]) + unlock + b'\xff'*4
    spend = v6.v6_bytes(branch=resource.BRANCH, lock_time=0, expiry_height=500,
                        inputs=[inp], outputs=[transparent.legacy(20, b'\x51')])
    spend = bytes.fromhex('050000800a27a726') + spend[8:-1]
    base['entries'].append(coin._entry(c))
    base['transactions'].append({'source': coin._source(spend)})
    rows = []
    for ident, cb_script, charge in [('j-mixed-events', b'\x51', 0),
                                     ('j-late-20001', b'\xac'*20000, 20000)]:
        b = deepcopy(base)
        # Preserve the captured Ironwood effect/auth but replace the transparent
        # output script and re-encode the envelope for the boundary case.
        if charge:
            raw = bytes.fromhex(b['transactions'][0]['policyCoinbase'])
            limits = {k: '200000' for k in ('perMap', 'entries', 'payload', 'totalPayload', 'items')}
            view = wire.observe({'bytes':raw.hex(), 'start':'0', 'limit':str(len(raw)),
                                 'budget':limits, 'op':'exact', 'queries':[]})['value']
            effect = transparent.payload(outs=[transparent.legacy(3, cb_script)])
            next(x for x in view['effects'] if x[0] == '0')[2] = effect.hex()
            raw = wire.encode(view)
            b['transactions'][0].update(source=coin._source(raw), policyCoinbase=raw.hex())
        q = resource._request(ident, len(rows)+1, b)
        expected = {'stage':'resource' if charge else 'complete', 'code':'sigops' if charge else 'ok',
                    'versions':[7,5,6,5], 'counts':[2,3,2,2,0], 'legacy':charge,
                    'p2sh':1, 'pq':0, 'dynamic':0, 'covered':0}
        rows.append((ident, 'joined-events', q, expected))
    return rows
