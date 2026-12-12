"""Frozen, independently authored ZIP 219 component requests."""
import hashlib
import json
from pathlib import Path

import v5_cases
import v6_reference as legacy
import v7_shielded_cases as modern

FIXTURE = Path(__file__).resolve().parents[1] / 'fixtures/zip219-requests.json'
ROOT = Path(__file__).resolve().parents[1]


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True).encode()).hexdigest()


def cases():
    rows = []
    def cursor(raw):
        return {'bytes': raw.hex(), 'start': '0', 'limit': str(len(raw))}
    def add(ident, family, txs, *, activation='500', parent='499', candidate='500', balance='100'):
        rows.append({'id': ident, 'family': family, 'request': {'activation': activation, 'parent': parent,
                     'candidate': candidate, 'balance': balance, 'transactions': [cursor(t) for t in txs]}})
    ordinary = legacy._input(3)
    coinbase = b'\0' * 32 + b'\xff' * 4 + b'\x01\x01' + b'\xff' * 4
    def old(version=6, b=0, spends=0, outputs=0, cb=False, inputs=None, branch=0x37a5165b):
        kw = dict(branch=branch, inputs=([coinbase] if cb else [ordinary]) if inputs is None else inputs,
                  spends=[legacy._spend(i+1) for i in range(spends)],
                  sapling_outputs=[legacy._sapling_output(i+1) for i in range(outputs)], sapling_balance=b,
                  sapling_anchor=b'\x11'*32 if spends else None,
                  spend_proofs=[b'\x22'*192 for _ in range(spends)],
                  spend_signatures=[b'\x33'*64 for _ in range(spends)],
                  output_proofs=[b'\x44'*192 for _ in range(outputs)],
                  sapling_binding=b'\x55'*64 if spends or outputs else None)
        wire = legacy.v6_bytes(**kw)
        return (b'\x05\x00\x00\x80\x0a\x27\xa7\x26' + wire[8:-1]) if version == 5 else wire
    def v7(ns=0, no=0, delta=None, effects=(), deltas=(), variant=0, branch=None):
        pairs = [(2, variant, *modern.sapling(ns, no))] if ns or no else []
        ds = list(deltas) + ([(2, variant, delta)] if delta is not None else [])
        raw = modern.envelope(pairs=pairs, deltas=ds, extra_effects=effects)
        return raw if branch is None else raw[:8] + branch.to_bytes(4, 'little') + raw[12:]
    neg, zero, pos = (old(b=b, spends=1, outputs=1) for b in (-1, 0, 1))
    empty = old(inputs=[])
    for ident, parent, candidate in [('activation-before','498','499'), ('activation-at','499','500'), ('activation-after','500','501')]:
        add(ident, 'activation', [neg], parent=parent, candidate=candidate)
    add('activation-unscheduled','activation',[neg],activation=None)
    for ident, activation in [('activation-order','480'),('activation-domain','4294967296')]:
        add(ident,'context',[pos],activation=activation)
    add('candidate-mismatch','context',[pos],candidate='501')
    add('candidate-overflow','context',[pos],parent='4294967295',candidate='4294967296')
    for ident, wire in [('sign-negative',neg),('sign-zero',zero),('sign-positive',pos),('absent-sapling',empty)]:
        add(ident,'sign',[wire])
    add('sign-int64-min','bounds',[old(b=-(1<<63),spends=1)],activation=None)
    add('sign-int64-max','bounds',[old(b=(1<<63)-1,spends=1)])
    add('mixed-input','ordinary',[old(version=5,b=1,spends=1,outputs=1)])
    add('v6-mixed-input','ordinary',[pos])
    add('ordinary-zero-transfer','ordinary',[zero])
    add('coinbase-zero-output','coinbase',[old(cb=True,outputs=1)])
    add('coinbase-negative-output','coinbase',[old(cb=True,outputs=1,b=-1)])
    add('coinbase-no-output','coinbase',[old(cb=True)])
    add('coinbase-preactivation','coinbase',[old(cb=True,outputs=1)],candidate='499',parent='498')
    add('batch-offsetting','batch',[neg,pos])
    add('batch-duplicate','batch',[zero,zero])
    add('batch-ordered-unequal','batch',[old(b=1,spends=1), old(b=2,spends=1)],balance='3')
    add('batch-equal-distinct','batch',[zero,zero[:12] + b'\x01\x00\x00\x00' + zero[16:]])
    add('amount-overdraw','bounds',[pos],balance='0')
    add('amount-prefix-zero','bounds',[pos,zero],balance='1')
    add('amount-parent-range','bounds',[zero],balance='-1')
    add('amount-operand-range','bounds',[old(b=2100000000000001,spends=1)])
    add('amount-inactive-negative','bounds',[neg],activation=None,balance='0')
    add('branch-mutated','activation',[old(b=-1,spends=1,branch=0x42e13092)],parent='498',candidate='499')
    add('active-old-branch','activation',[old(b=-1,spends=1,branch=0x37a5165b)])
    cb_height1 = coinbase[:37] + b'\x01' + coinbase[38:]
    cb_height2 = coinbase[:37] + b'\x99' + coinbase[38:]
    add('claimed-height-mutated','activation',[old(b=0,outputs=1,inputs=[cb_height1]),old(b=0,outputs=1,inputs=[cb_height2])])
    add('v7-output-no-delta','v7',[v7(no=1)])
    add('v7-no-sapling','v7',[v7()])
    add('v7-other-delta-no-sapling-delta','v7',[v7(no=1,deltas=[(3,0,-9)])])
    add('v7-sapling-positive-other-negative','v7',[v7(no=1,delta=1,deltas=[(3,0,-9)])])
    add('v7-coinbase-effecting','v7',[v7(no=1,effects=[('1','0','')])])
    add('v7-coinbase-unknown-variant','v7',[v7(no=1,effects=[('1','9','abcd')])])
    add('v7-coinbase-nonzero-delta','v7',[v7(no=1,effects=[('1','9','')],deltas=[(1,9,-1)])])
    add('v7-large-type','v7',[v7(no=1,effects=[('4294967297','0','')])])
    add('v7-coinbase-delta-only','v7',[v7(no=1,deltas=[(1,0,1)])])
    add('v7-delta-only-variant','v7',[modern.envelope(deltas=[(2,9,-1)])])
    add('v7-mismatched-variant','malformed',[bytes.fromhex('0700008020a387875b16a5370000000001020001000000000000000102010000')])
    add('v7-unknown-sapling','v7',[v7(no=1,variant=9)])
    add('v7-delta-only-known','v7',[modern.envelope(deltas=[(2,0,1)])])
    add('v7-other-opaque','v7',[v7(no=1,effects=[('3','0','ff')])])
    add('v7-sapling-negative','v7',[v7(ns=1,delta=-1)])
    add('v7-malformed-payload','malformed',[modern.envelope(pairs=[(2,0,b'\x00\x01',b'')])])
    add('malformed-group','malformed',[pos[:4]+b'\0'*4+pos[8:]])
    add('malformed-truncated','malformed',[pos[:-1]])
    add('unsupported-version','malformed',[b'\x04\x00\x00\x80'+pos[4:]])
    add('source-errors-all-rows','batch',[pos[:-1],pos,neg])
    original = v5_cases._original(ROOT, v5_cases.VECTOR_MAIN_687113)
    start, stop = original['transactionLocations'][v5_cases._ORIGINAL_ANCHORS[v5_cases.VECTOR_MAIN_687113]['focus']['index']]
    add('pre-nu8-genuine','genuine',[original['raw'][start:stop]],activation=None,balance=str(2100000000000000))
    # Keep the whole original block as the cursor buffer, not a reconstruction.
    add('pre-nu8-original-interval','genuine',[original['raw']],activation=None,balance=str(2100000000000000))
    rows[-1]['request']['transactions'][0].update(start=str(start), limit=str(stop))
    pair = [pos, v7(no=1, delta=1)]
    add('bounded-pair','batch',[],balance='2')
    for raw in pair:
        rows[-1]['request']['transactions'].append(
            dict(cursor(bytes([17, 34]) + raw + bytes([51])), start='2', limit=str(2+len(raw))))
    add('trailing-v6','malformed',[pos+bytes(1)])
    add('trailing-v7','malformed',[pair[1]+bytes(1)])
    # Change just the physical delta word; the envelope, not ZIP 219, rejects zero.
    add('v7-explicit-zero','malformed',[pair[1][:19]+bytes(8)+pair[1][27:]])
    add('amount-parent-high','bounds',[zero],balance='2100000000000001')
    add('amount-upper-overflow','bounds',[neg],activation=None,balance='2100000000000000')
    add('amount-failed-prefix','bounds',[pos, pos],balance='1')
    add('empty-batch','batch',[])
    add('repeat-after-failures','batch',[pos])
    # Reuse the exact single-occurrence sources, including the reversed
    # cancellation pair. Only their surrounding batch and ordinal change.
    v5 = old(version=5, b=1, spends=1, outputs=1)
    add('batch-late-negative', 'late-rejection', [pos, neg])
    add('batch-late-coinbase', 'late-rejection', [v5, old(cb=True, outputs=1)])
    add('batch-late-v7-coinbase', 'late-rejection', [pos, v7(no=1, effects=[('1','9','abcd')])])
    add('batch-middle-unsupported', 'late-rejection', [pos, v7(no=1, variant=9), v5])
    add('batch-middle-malformed', 'late-rejection', [v7(), pos[:-1], pos])
    add('batch-late-inactive', 'late-rejection', [pos, neg], parent='498', candidate='499')
    return rows


def validate_inventory(rows):
    fixture = json.loads(FIXTURE.read_text())
    actual = [{'id': row['id'], 'family': row['family'], 'hash': digest(row['request'])} for row in rows]
    frozen = [{k: row[k] for k in ('id', 'family', 'hash')} for row in fixture['requests']]
    if actual != frozen or len({row['id'] for row in rows}) != len(rows):
        raise ValueError('ZIP 219 frozen request inventory differs')
    return {row['id']: row['hash'] for row in actual}
