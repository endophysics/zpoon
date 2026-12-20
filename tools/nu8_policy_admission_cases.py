"""Original-byte NU8 policy witnesses; expectations are source-derived, not probe output.

These are component preflight witnesses, not authorized or accepted blocks. Dummy
shielded proofs and signatures intentionally make no cryptographic validity claim.
"""
import fees_cases
import mixed_block_cases as old
import v6_reference as v6
import v7_reference as wire
import v7_shielded_cases as shield
import v7_transparent_cases as tr

BRANCH = 0x42e13092
HEIGHT = 500
ACTIVATION = 481
CLOCK = 1700000000
TIP = bytes(range(32)).hex()


def _v7(*, effects=(), auths=(), deltas=(), expiry=HEIGHT):
    def entries(xs):
        return [[str(t), str(v), str(body) if isinstance(body, int) else body.hex()]
                for t, v, body in sorted(xs)]
    return wire.encode({'header': [str(0x80000007), str(0x8787a320), str(BRANCH), str(expiry)],
                        'deltas': entries(deltas), 'effects': entries(effects), 'auths': entries(auths)})


def _block(txs):
    raw = bytearray(old._block(list(txs)))
    raw[100:104] = CLOCK.to_bytes(4, 'little')
    return bytes(raw)


def _coinbase(height=HEIGHT, expiry=None, *, extra_effects=(), extra_auths=()):
    effect = tr.payload(outs=[tr.legacy(8, b'\x51')])
    cb = fees_cases.cb(height, 10, ((0, 2),))
    return _v7(effects=[(0, 0, effect), (1, 0, cb), *extra_effects],
               auths=extra_auths, deltas=[(0, 0, -8), (1, 0, 8)],
               expiry=height if expiry is None else expiry)


def _old(version, coinbase=False, *, height=HEIGHT, expiry=HEIGHT):
    # The BIP34 script number for this fixture height is minimal and positive.
    script = b'\x02' + height.to_bytes(2, 'little') if coinbase else b''
    prev = bytes(32) + b'\xff'*4 if coinbase else b'\x31'*32 + bytes(4)
    inp = prev + wire.compact(len(script)) + script + b'\xff'*4
    group = 0x26a7270a if version == 5 else 0xd884b698
    header = ((0x80000000 | version).to_bytes(4, 'little') + group.to_bytes(4, 'little') +
              BRANCH.to_bytes(4, 'little') + bytes(4) + expiry.to_bytes(4, 'little'))
    return header + b'\x01' + inp + b'\x01' + tr.legacy(8, b'\x51') + bytes(3 if version == 5 else 4)


def _spend(*, lock=0, seq=0xfffffffe, pqseq=None, expiry=0, script=b'\x51', info=b'\x00'):
    li = b'\x11'*32 + bytes(4) + seq.to_bytes(4, 'little')
    pins = [] if pqseq is None else [b'\x22'*32 + bytes(4) + pqseq.to_bytes(4, 'little')]
    effect = tr.payload([li], [tr.legacy(1, script)], pins, lock=lock)
    auth = tr.record(info) + (tr.record() if pins else b'')
    return _v7(effects=[(0, 0, effect)], auths=[(0, 0, auth)], expiry=expiry)


def _pool(t, n, *, flags=None, info=b'\x00', delta=0):
    if t == 2:
        effect, auth = shield.sapling(n, n, info=info)
    else:
        effect, auth = shield.orchard(n, flags=(3 if t == 3 else 7) if flags is None else flags, info=info)
    return _v7(effects=[(t, 0, effect)], auths=[(t, 0, auth)],
               deltas=[] if not delta else [(t, 0, delta)], expiry=0)


def cases():
    rows = []
    cb = _coinbase()
    def add(name, family, txs, code='ok', *, stage='preflight', counts=(0, 0, 0, 0, 0),
            versions=None, parent=None, mode='preflight', prefix=b'', suffix=b''):
        ident = 'a-' + name
        raw = _block(txs)
        p = {'height': HEIGHT-1, 'tip': TIP, 'history': '13'*32, 'activation': ACTIVATION,
             'maxSubsidy': '10', 'stop': None}
        p.update(parent or {})
        req = {'id': ident, 'job': len(rows)+1, 'sourceHex': (prefix+raw+suffix).hex(),
               'start': len(prefix), 'limit': len(prefix)+len(raw), 'countBudget': 100000,
               'budget': 3000000, 'parent': p, 'resolver': None, 'mode': mode}
        expect = {'stage': stage, 'code': code}
        if code == 'ok' and stage == 'preflight':
            expect.update(versions=versions or [7]*len(txs), counts=list(counts), legacy=0)
        rows.append((ident, family, req, expect))
        return req

    add('v7-coinbase', 'positive', [cb], prefix=b'prefix', suffix=b'outside')
    add('old-only-v5-v6', 'positive', [_old(5, True), _old(6)], versions=[5, 6])
    add('mixed-original', 'positive', [_old(5, True), _old(6), _spend(), _spend(lock=1)], versions=[5, 6, 7, 7])
    add('activation-at', 'selection', [cb], parent={'activation': HEIGHT})
    add('activation-before', 'selection', [cb], 'before', stage='selection', parent={'activation': HEIGHT+1})
    add('activation-after', 'selection', [cb], parent={'activation': HEIGHT-1})
    add('unscheduled', 'selection', [cb], 'unscheduled', stage='selection', parent={'activation': None})
    add('invalid-schedule', 'selection', [cb], 'profile', stage='selection', parent={'activation': 0})
    add('nonmonotone-stop', 'selection', [cb], 'profile', stage='selection', parent={'stop': ACTIVATION})
    add('invalid-stop', 'selection', [cb], 'profile', stage='selection', parent={'stop': 2**32})
    add('pq-input-before', 'selection', [cb, _spend(pqseq=0xffffffff)], 'before',
        stage='selection', parent={'activation': HEIGHT+1})
    add('activation-u32-overflow', 'selection', [cb], 'profile', stage='selection', parent={'activation': 2**32})
    add('last-supported', 'selection', [cb], parent={'stop': HEIGHT+1})
    add('old-before', 'selection', [_old(5, True)], 'before', stage='selection', parent={'activation': HEIGHT+1})
    add('missing-history', 'selection', [cb], 'history', stage='selection', parent={'history': None})
    add('unsupported-successor', 'selection', [cb], 'unsupported', stage='selection', parent={'stop': HEIGHT})
    add('wrong-parent', 'selection', [cb], 'parent', stage='selection', parent={'tip': '00'*32})
    add('overflow', 'selection', [cb], 'overflow', stage='selection', parent={'height': 0xffffffff})
    add('mainnet-unpublished', 'metadata', [cb], 'unpublished', stage='metadata', mode='mainnet')
    add('testnet-proposed', 'metadata', [cb], 'proposed', stage='metadata', mode='testnet')
    for index, tx in enumerate((_old(5, True), _old(6), _spend())):
        wrong = bytearray(tx); wrong[8:12] = (0xc2d6d0b4).to_bytes(4, 'little')
        base = [_old(5, True), _old(6), _spend()]; base[index] = bytes(wrong)
        add('branch-v'+str((5, 6, 7)[index]), 'branch', base, 'branch')
    add('old-unsupported-format', 'format', [cb, old._v1(0)], 'format')
    add('unflagged-7', 'format', [cb, old._effective_v2(7, 0)], 'format')
    add('old-bip34', 'coinbase', [_old(6, True, height=HEIGHT-1)], 'bip34')
    add('old-expiry', 'expiry', [_old(6, True, expiry=0)], 'coinbaseExpiry')
    add('all-old-wrong-branch', 'branch', [_old(5, True),
        _old(6)[:8] + bytes.fromhex('b4d0d6c2') + _old(6)[12:]], 'branch')

    # Provisional pairs are parsed but not activated. The auth example has its
    # mandatory matching effect so envelope canonicality does not mask policy.
    for role in ('delta', 'effect', 'auth'):
        kw = {'deltas': [(2, 1, 1)]} if role == 'delta' else {'effects': [(2, 1, b'')]}
        if role == 'auth': kw['auths'] = [(2, 1, b'')]
        add('inactive-'+role, 'registry', [cb, _v7(**kw, expiry=0)], 'activation')
    add('undefined-delta', 'registry', [cb, _v7(deltas=[(9, 0, 1)], expiry=0)], 'registry')
    add('forbidden-fee-effect', 'maps', [cb, _v7(effects=[(5, 0, b'')], expiry=0)], 'map')
    effect, auth = shield.sapling(1, 1)
    add('missing-shielded-auth', 'maps', [cb, _v7(effects=[(2, 0, effect)], expiry=0)], 'companion')
    add('unknown-signature-info', 'metadata', [cb, _spend(info=b'\x01')], 'metadata')
    # Variant zero has a codec-level empty associated-data requirement.
    add('associated-data', 'metadata', [cb, _spend(info=b'\0\0')], 'payload')
    add('opaque-wide', 'registry', [cb, _v7(deltas=[(256, 0, 5)])], 'registry')
    add('unknown-variant', 'registry', [cb, _v7(deltas=[(0, 256, 5)])], 'registry')
    add('missing-effect', 'maps', [cb, _v7(deltas=[(2, 0, 1)])], 'companion')
    add('forbidden-auth', 'maps', [_coinbase(extra_auths=[(1, 0, b'')])], 'map')
    li = b'\x11'*32 + bytes(4) + b'\xff'*4
    for typ, variant, label in ((9, 0, 'delta'), (5, 256, 'variant')):
        effect = tr.payload(ins=[li], outs=[tr.legacy(1, b'\x51')])
        tx = _v7(effects=[(0, 0, effect)], auths=[(0, 0, tr.record())], deltas=[(typ, variant, -1)])
        add('unknown-' + label + '-alone', 'registry', [cb, tx], 'registry')
    for fmt, scheme in ((0, 1), (0, 2), (1, 1)):
        effect = tr.payload(ins=[li], pouts=[tr.pq(5, fmt=fmt, scheme=scheme)])
        tx = _v7(effects=[(0, 0, effect)], auths=[(0, 0, tr.record())])
        add(f'pq-output-{fmt}-{scheme}', 'pq-output', [cb, tx], 'ok' if (fmt, scheme) == (0, 1) else 'pqOutput')
        if (fmt, scheme) == (0, 1):
            add('pq-output-before', 'selection', [cb, tx], 'before',
                stage='selection', parent={'activation': HEIGHT+1})
    for typ, name in ((5, 'fee'), (6, 'removal')):
        tx = _v7(effects=[(0, 0, tr.payload(ins=[li]))], auths=[(0, 0, tr.record())],
                 deltas=[(0, 0, 5), (typ, 0, -5)])
        add('output-side-' + name, 'shape', [cb, tx], 'shape' if typ == 5 else 'ok')
    add('unknown-binding-info', 'metadata', [cb, _pool(2, 1, info=b'\x01')], 'metadata')
    add('missing-coinbase', 'coinbase', [_spend()], 'coinbase')
    add('second-coinbase', 'coinbase', [cb, cb], 'coinbase')
    add('wrong-height', 'coinbase', [_coinbase(height=501, expiry=HEIGHT)], 'height')
    add('coinbase-expiry-wrong', 'expiry', [_coinbase(expiry=HEIGHT+1)], 'coinbaseExpiry')
    high = 500000000
    add('coinbase-expiry-high-domain', 'expiry', [_coinbase(height=high)],
        parent={'height': high-1})
    add('coinbase-expiry-high-mismatch', 'expiry', [_coinbase(height=high, expiry=high-1)],
        'coinbaseExpiry', parent={'height': high-1})

    for label, lock, seq, pqseq, result in [
        ('zero', 0, 0xfffffffe, None, 'ok'),
        ('height-less', HEIGHT-1, 0xfffffffe, None, 'ok'),
        ('height-equal', HEIGHT, 0xfffffffe, None, 'nonfinal'),
        ('height-greater', HEIGHT+1, 0xfffffffe, None, 'nonfinal'),
        ('threshold-minus-one', 499999999, 0xfffffffe, None, 'nonfinal'),
        ('threshold', 500000000, 0xfffffffe, None, 'ok'),  # first time lock; strictly before CLOCK
        ('time-less', CLOCK-1, 0xfffffffe, None, 'ok'),
        ('time-equal', CLOCK, 0xfffffffe, None, 'nonfinal'),
        ('time-greater', CLOCK+1, 0xfffffffe, None, 'nonfinal'),
        ('mixed-final', HEIGHT, 0xffffffff, 0xffffffff, 'ok'),
        ('pq-nonfinal', HEIGHT, 0xffffffff, 0xfffffffe, 'nonfinal')]:
        add('lock-'+label, 'timing', [cb, _spend(lock=lock, seq=seq, pqseq=pqseq)], result)
    for label, exp, result in [('zero', 0, 'ok'), ('equal', HEIGHT, 'ok'),
                               ('expired', HEIGHT-1, 'expiry'), ('upper', 499999999, 'ok'),
                               ('above-upper', 500000000, 'expiry')]:
        add('expiry-'+label, 'expiry', [cb, _spend(expiry=exp)], result)

    # No transparent inputs: shielded transaction must use vacuous all-final.
    add('shielded-no-transparent', 'shielded', [cb, _pool(2, 1)], counts=(0, 0, 1, 1, 0))
    # The existing typed codec rejects Orchard cross-address flags before
    # admission; a direct policy test is needed to exercise that guard.
    add('orchard-cross-address', 'shielded', [cb, _pool(3, 1, flags=7)], 'payload')
    add('reserved-action-flags', 'shielded', [cb, _pool(4, 1, flags=11)], 'payload')
    add('ironwood-cross-address', 'shielded', [cb, _pool(4, 1, flags=7)], counts=(0, 1, 0, 0, 0))
    # Spend-disabled Actions still count; the transparent input supplies the
    # input side while Orchard's output direction supplies the output side.
    oe, oa = shield.orchard(1, flags=2)
    li = b'\x11'*32 + bytes(4) + b'\xff'*4
    te = tr.payload(ins=[li], lock=0)
    padded = _v7(effects=[(0, 0, te), (3, 0, oe)],
                 auths=[(0, 0, tr.record()), (3, 0, oa)], expiry=0)
    add('orchard-disabled-counted', 'shielded', [cb, padded], counts=(1, 0, 0, 0, 0))
    for t, name in ((3, 'orchard'), (4, 'ironwood')):
        e, a = shield.orchard(1, flags=2)
        add('coinbase-'+name, 'shielded', [_coinbase(extra_effects=[(t, 0, e)], extra_auths=[(t, 0, a)])],
            'orchard' if t == 3 else 'ok', counts=(0, 1, 0, 0, 0))
    e, a = shield.sapling(0, 1)
    add('coinbase-sapling-output', 'shielded', [_coinbase(extra_effects=[(2, 0, e)], extra_auths=[(2, 0, a)])], 'sapling')
    add('sapling-withdrawal', 'shielded', [cb, _pool(2, 1, delta=1)], counts=(0, 0, 1, 1, 0))
    add('sapling-deposit', 'shielded', [cb, _pool(2, 1, delta=-1)], 'sapling')
    se, sa = shield.sapling(1, 1)
    ie, ia = shield.orchard(1, flags=7)
    offset = _v7(effects=[(2, 0, se), (4, 0, ie)], auths=[(2, 0, sa), (4, 0, ia)],
                 deltas=[(2, 0, -1), (4, 0, 1)], expiry=0)
    add('sapling-deposit-offset-ironwood', 'shielded', [cb, offset], 'sapling')
    oe, oa = shield.orchard(1, proof_delta=-1)
    add('orchard-short-proof', 'shielded',
        [cb, _v7(effects=[(3, 0, oe)], auths=[(3, 0, oa)], expiry=0)],
        'payload')
    add('sapling-transfer-300', 'limits', [cb, _pool(2, 150)], counts=(0, 0, 150, 150, 0))
    e, a = shield.sapling(150, 151)
    add('sapling-301', 'limits', [cb, _v7(effects=[(2, 0, e)], auths=[(2, 0, a)], expiry=0)], 'saplingLimit')
    old_sapling = v6.v6_bytes(branch=BRANCH, lock_time=0, expiry_height=0,
        spends=[bytes(96)], sapling_outputs=[bytes(756)], sapling_anchor=bytes(32),
        spend_proofs=[bytes(192)], spend_signatures=[bytes(64)],
        output_proofs=[bytes(192)], sapling_binding=bytes(64))
    add('mixed-sapling-300', 'limits', [_old(5, True), old_sapling, _pool(2, 149)],
        versions=[5, 6, 7], counts=(0, 0, 150, 150, 0))
    e, a = shield.sapling(150, 149)
    add('mixed-sapling-301', 'limits',
        [_old(5, True), old_sapling, _v7(effects=[(2, 0, e)], auths=[(2, 0, a)], expiry=0)],
        'saplingLimit')
    add('shared-330', 'limits', [cb, _pool(3, 165), _pool(4, 165)], counts=(165, 165, 0, 0, 0))
    add('shared-331', 'limits', [cb, _pool(3, 165), _pool(4, 166)], 'sharedLimit')
    for n in (163, 164):
        add('shared-mixed-' + str(167+n), 'limits',
            [_old(5, True), old_sapling, _pool(3, 165), _pool(4, n)],
            'ok' if n == 163 else 'sharedLimit', versions=[5, 6, 7, 7], counts=(165, n, 1, 1, 0))

    # Block size includes header, CompactSize prefixes and complete original rows.
    # Padding is pushed script data, not sigops. The 320k relay recommendation
    # is intentionally not an admission rule.
    def sized(target):
        def candidate(n):
            return [cb, _spend(script=b'\x00'*n)]
        overhead = len(_block(candidate(320001))) - 320001
        n = target-overhead
        result = candidate(n)
        assert len(_block(result)) == target
        return result
    large = sized(322000)
    assert len(large[1]) > 320000
    add('relay-over-320k', 'size', large)
    add('block-size-exact', 'size', sized(2000000))
    add('block-size-over', 'size', sized(2000001), 'blockSize')

    # Structural admission precedes script execution. A legacy CHECKSIG byte
    # in the PQ-only unlocking payload must not contribute a legacy charge.
    pq_input = b'\x22'*32 + bytes(4) + b'\xff'*4
    effects = tr.payload([], [tr.legacy(1, b'\x51')], [pq_input])
    tx = _v7(effects=[(0, 0, effects)], auths=[(0, 0, tr.record(script=b'\xac'))])
    add('pq-not-legacy', 'legacy-static', [cb, tx])

    ids = set()
    for ident, family, req, expected in rows:
        assert ident not in ids and ident == req['id'] and ident.startswith('a-')
        ids.add(ident)
        assert family and 0 <= req['start'] <= req['limit'] <= len(bytes.fromhex(req['sourceHex']))
        assert req['job'] > 0 and expected['stage'] in {'preflight', 'selection', 'metadata'}
        assert req['sourceHex'][2*req['start']+8:2*req['start']+72] == TIP
        assert int.from_bytes(bytes.fromhex(req['sourceHex'])[req['start']+100:req['start']+104], 'little') == CLOCK
        if expected['code'] == 'ok' and expected['stage'] == 'preflight':
            assert len(expected['versions']) >= 1 and len(expected['counts']) == 5
    return rows
