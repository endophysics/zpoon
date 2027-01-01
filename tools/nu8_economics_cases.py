"""Independent original-block economic witnesses, not full block acceptance.

The configured profiles have NU7 at 480, NU8 at 600, and 288-block
post-Blossom halvings.  The funded profile independently extends the H3
streams to 636; the expired profile does not.  Proofs and signatures are
outside this economic boundary.  The two recovery actions are genuine.
"""
from copy import deepcopy

import fees_cases
import nu8_policy_admission_cases as admission
import typed_coin_cases as coin
import v6_reference as v6
import v7_block_cases as blocks
import v7_block_reference as block_ref
import v7_reference as wire
import v7_transparent_cases as tr

BRANCH = 0x42e13092
TIP = bytes(range(32)).hex()
PROFILES = {
    'expired': 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e',
    'funded': 'e2f9817806dd36f96be3f99a92aa5f1f93095b1febe6c8124a92af78d3453421',
    'direct': 'e9ebc9cb848c63e3bb6034bb482f5f0109a414ff0fd64007f05d5c168d385d81',
    'expiry-activation': 'f8776b16c65fa375360f9b10f1e080839b17ac839149baec6325f02415fdb242',
    'small-subsidy': 'a2d46b3c4a4edfe38eb757d3a3d1d6b23e199dca3e043f9ae9441476e36a16ab',
    'history': 'f141fbf0cd34475fb7a7a960f18d3964a564ea55f36f885d06a8d8f800e93bc7',
}
MAX = 2_100_000_000_000_000


def _schedule(height, reserve, profile):
    # ZIP-207 adjusted halvings and ZIP-237 ceiling of the parent reserve.
    if profile == 'small-subsidy':
        halving = (3 * (2 * 6 + 480 - 6) + height - 480) // (3 * 48)
        scheduled = (1_250_000_000 // 2 // 3) // 2**halving if halving < 64 else 0
        numerator = 6_931_680_000 // (3 * 48)
    else:
        halving = (3 * (2 * 6 + 480 - 6) + height - 480) // (3 * 288)
        scheduled = (1_250_000_000 // 2 // 3) // 2**halving if halving < 64 else 0
        numerator = 6_931_680_000 // (3 * 288)
    reissuance = 486 if profile == 'history' else 600
    additional = (reserve * numerator + 10_000_000_000 - 1) // 10_000_000_000 if height >= reissuance else 0
    total = scheduled + additional
    end = 8050 if profile == 'small-subsidy' else 636
    active = profile in ('funded', 'direct', 'small-subsidy', 'history') and 296 <= height < end
    redirected = active and height >= (8000 if profile == 'small-subsidy' else 600)
    return (scheduled, additional, total * 12 // 100 if active else 0,
            total * 8 // 100 if redirected and profile in ('funded', 'small-subsidy', 'history') else 0)


def _height_script(height):
    b = height.to_bytes((height.bit_length() + 7) // 8 or 1, 'little')
    if b[-1] & 128:
        b += b'\x00'
    return bytes([len(b)]) + b


def _old(version, height, outputs, *, spent=None, fixture=None):
    if spent is None:
        script = _height_script(height)
        inp = bytes(32) + b'\xff'*4 + wire.compact(len(script)) + script + b'\xff'*4
    else:
        inp = coin._input(spent)[:36] + b'\x00' + b'\xff'*4
    raw = v6.v6_bytes(branch=BRANCH, lock_time=0, expiry_height=height,
                       inputs=[inp], outputs=outputs)
    if version == 5:
        return bytes.fromhex('050000800a27a726') + raw[8:-1]
    if fixture is not None:
        effect, auth = bytes.fromhex(fixture['effect']), bytes.fromhex(fixture['auth'])
        assert len(effect) == 1642 and effect[0] == 2
        # V7 attaches a CompactSize sighash-info vector to each signature;
        # V6 has the same Action and proof bytes but bare 64-byte signatures.
        tail = auth[-198:]
        assert all(tail[i:i+2] == b'\x01\x00' for i in (0, 66, 132))
        bare = b''.join(tail[i+2:i+66] for i in (0, 66, 132))
        raw = raw[:-1] + effect + int(fixture['balance']).to_bytes(8, 'little', signed=True) + auth[:-198] + bare
    return raw


def _modern_cb(height, subsidy, deposits, fees, mandatory, removal, *, recovered=0,
               fixture=None, subsidy_claim=None, delta_adjust=0, outputs_adjust=0,
               collection_adjust=0, payouts=()):
    delta = subsidy - sum(v for _, v in deposits) - mandatory + delta_adjust
    collected = fees + collection_adjust
    output = delta + collected - removal - recovered + outputs_adjust
    assert output >= 0
    effects = [(0, 0, tr.payload(outs=[tr.legacy(output - sum(v for v, _ in payouts), b'\x51')] +
                               [tr.legacy(v, script) for v, script in payouts])),
               (1, 0, fees_cases.cb(height, subsidy if subsidy_claim is None else subsidy_claim, deposits))]
    auths = []
    deltas = [(0, 0, -output), (1, 0, delta)]
    if collected: deltas.append((5, 0, collected))
    if removal: deltas.append((6, 0, -removal))
    if fixture is not None:
        effects.append((4, 0, bytes.fromhex(fixture['effect'])))
        auths.append((4, 0, bytes.fromhex(fixture['auth'])))
        deltas.append((4, 0, int(fixture['balance'])))
    return admission._v7(effects=effects, auths=auths, deltas=deltas, expiry=height)


def _ordinary(version, c, fee, removal=0, height=600):
    out = int(c['value']) - fee - removal
    if version in (5, 6):
        assert removal == 0
        return _old(version, height, [tr.legacy(out, b'\x51')], spent=c)
    effect = tr.payload(ins=[coin._input(c)], outs=[tr.legacy(out, b'\x51')])
    ds = [(0, 0, fee + removal)]
    if fee: ds.append((5, 0, -fee))
    if removal: ds.append((6, 0, -removal))
    return admission._v7(effects=[(0, 0, effect)], auths=[(0, 0, tr.record())],
                         deltas=ds, expiry=height)


def original(ident, job, height, profile, reserve, balances, entries, raw, tip, root, *, construct=False):
    """The inherited framing cut is not the selected funding revision."""
    q = {'id': ident, 'job': job, 'sourceHex': raw.hex(), 'start': 0, 'limit': len(raw),
         'budget': 3_000_000, 'countBudget': 100_000}
    cut = {'profile':PROFILES[profile], 'revision':wire.SOURCE,
           'activation':str({'expiry-activation':636, 'small-subsidy':8000}.get(profile, 600)),
           'maxSubsidy':'1250000000', 'parentId':tip, 'parent':str(height-1), 'height':str(height)}
    q['context'] = {'history':root, 'epoch':BRANCH, 'mode':'historyAuthorization', 'cut':cut}
    if construct:
        blocks._set_roots(q)
    sha = block_ref.sha_rows(q)
    del q['context']
    q.update(shaRows=sha, height=height, profile=profile, reserve=reserve,
             parentTip=tip, parentRoot=bytes.fromhex(root)[::-1].hex(),
             balances=balances, entries=entries)
    return q


def _request(ident, job, height, profile, reserve, balances, entries, txs):
    raw = bytearray(admission._block(txs))
    raw[4:36] = bytes.fromhex(TIP)
    return original(ident, job, height, profile, reserve, balances, entries,
                    raw, TIP, '13'*32, construct=True)


def _signed_prefix(rows, *, negative, over):
    """Economic-only V7 occurrences. No assertion about shielded note backing.

    Move X Ironwood to a real earlier-in-block transparent outpoint, optionally
    remove Y from Ironwood, then return that outpoint to Ironwood. The final
    balances fit even when exactly one intermediate coordinate exceeds M.
    """
    name = 'negative' if negative else 'positive'
    ident = f'economic-signed-{name}-' + ('one-over' if over else 'endpoint')
    s, e, _, _ = _schedule(600, 20001, 'expired')
    subsidy = s + e
    x = MAX - subsidy + int(over and not negative)
    y = subsidy + int(over) if negative else 0
    cb = _modern_cb(600, subsidy, [], 0, 0, 0)
    effect, auth = admission.shield.orchard(1, flags=1)
    first = admission._v7(
        effects=[(0, 0, tr.payload(outs=[tr.legacy(x, b'\x51')])), (4, 0, effect)],
        auths=[(4, 0, auth)], deltas=[(0, 0, -x), (4, 0, x)], expiry=600)
    txs = [cb, first]
    if y:
        effect, auth = admission.shield.orchard(1, seed=110, flags=1)
        txs.append(admission._v7(effects=[(4, 0, effect)], auths=[(4, 0, auth)],
                                 deltas=[(4, 0, y), (6, 0, -y)], expiry=600))
    context = dict(id=ident, job=len(rows)+1, epoch=BRANCH, budget=3_000_000)
    outpoint = dict(hash=coin._txid(context, coin._source(first), 1), index=0)
    effect, auth = admission.shield.orchard(1, seed=120, flags=2)
    txs.append(admission._v7(
        effects=[(0, 0, tr.payload(ins=[coin._input(outpoint)])), (4, 0, effect)],
        auths=[(0, 0, tr.record()), (4, 0, auth)],
        deltas=[(0, 0, x), (4, 0, -x)], expiry=600))
    before = [0, 0, 0, 0, MAX-subsidy, 0, 0]
    after = [subsidy, 0, 0, 0, before[4]-y, 0, 0]
    assert max(subsidy+x, x+y) == MAX+int(over) and min(after) >= 0 and sum(after) <= MAX
    request = _request(ident, len(rows)+1, 600, 'expired', 20001, before, [], txs)
    result = dict(status='ok', scheduled=s, additional=e, deferred=0, fdldf=0,
                  fees=0, mandatory=0, voluntary=y, reserve=20001-e+y, balances=after, recovered=[])
    rows.append((ident, 'arithmetic', request,
                 dict(status='rejected', reason='pools') if over else result))


def turnover_issued_overflow(job):
    """Two bounded inputs cancel two outputs on a supplied, already full cut."""
    ident = 'economic-turnover-issued-overflow'
    s, e, _, _ = _schedule(600, 20001, 'expired')
    cb = _modern_cb(600, s+e, [], 0, 0, 0)
    cs = [coin._coin(seed=70+i, value=MAX, created=300) for i in range(2)]
    effect = tr.payload(ins=[coin._input(c) for c in cs],
                        outs=[tr.legacy(MAX,b'\x51'),tr.legacy(MAX,b'\x51')])
    ordinary = admission._v7(effects=[(0,0,effect)],
                             auths=[(0,0,tr.record()+tr.record())], expiry=600)
    request = _request(ident, job, 600, 'expired', 20001,
                       [MAX,0,0,0,0,0,0], [coin._entry(c) for c in cs], [cb,ordinary])
    return ident, 'arithmetic', request, {'status':'rejected','reason':'pools'}


def cases(fixture: dict) -> list[tuple[str, str, dict, dict]]:
    rows = []
    assert fixture['balance'] == -5
    def add(name, family, *, height=600, profile='funded', reserve=20001,
            balances=None, version=7, ordinary=(), cb_remove=0, genuine=False,
            deposit_edit=None, subsidy_adjust=0, delta_adjust=0, out_adjust=0,
            collection_adjust=0, payout_edit=None, source_fixture=None, expected_error=None):
        ident = 'economic-' + name
        before = list(balances if balances is not None else [1_000_000_000, 0, 0, 0, 100, 100, 0])
        scheduled, additional, deferred, fdldf = _schedule(height, reserve, profile)
        subsidy = scheduled + additional
        fees = sum(f for _, f, _ in ordinary)
        voluntary = cb_remove + sum(u for _, _, u in ordinary)
        mandatory = fees * 6 // 10
        deposits = ([(0, deferred)] if deferred else []) + ([(1, fdldf)] if fdldf else [])
        encoded = deposits if deposit_edit is None else deposit_edit(deposits)
        recovered = 5 if genuine else 0
        # The direct fixture's H2 address rotates at each ZIP-207 period.
        index = (height + 978) // 18 - 47
        addresses = ('a9140c0bcca02f3cba01a5d7423ac3903d40586399eb87',
                     'a91402db6bf7d524268b04edbb986ca4b3ba3528045f87')
        required = ([(subsidy * 8 // 100, bytes.fromhex(addresses[index % 2]))]
                    if profile == 'direct' and 600 <= height < 636 else [])
        payouts = required if payout_edit is None else payout_edit(required)
        value = subsidy - deferred - fdldf - mandatory + fees - cb_remove - recovered
        assert value >= 0
        if version == 7:
            first = _modern_cb(height, subsidy, encoded, fees, mandatory, cb_remove,
                               recovered=recovered, fixture=(source_fixture or fixture) if genuine else None,
                               subsidy_claim=subsidy + subsidy_adjust, delta_adjust=delta_adjust,
                               outputs_adjust=out_adjust, collection_adjust=collection_adjust,
                               payouts=payouts)
        else:
            outputs = [tr.legacy(value + out_adjust - sum(v for v, _ in payouts), b'\x51')]
            outputs += [tr.legacy(v, script) for v, script in payouts]
            first = _old(version, height, outputs, fixture=(source_fixture or fixture) if genuine else None)
        cs = [coin._coin(seed=20+i, value=max(100, f+u+10), created=300)
              for i, (_, f, u) in enumerate(ordinary)]
        txs = [first] + [_ordinary(v, c, f, u, height) for (v, f, u), c in zip(ordinary, cs)]
        request = _request(ident, len(rows)+1, height, profile, reserve, before,
                           [coin._entry(c) for c in cs], txs)
        after = before.copy()
        after[0] += value - fees - sum(u for _, _, u in ordinary)
        after[4] += recovered
        after[5] += deferred
        after[6] += fdldf
        result = {'status':'ok', 'scheduled':scheduled, 'additional':additional,
                  'deferred':deferred, 'fdldf':fdldf, 'fees':fees, 'mandatory':mandatory,
                  'voluntary':voluntary, 'reserve':reserve-additional+mandatory+voluntary,
                  'balances':after, 'recovered':[5,0] if genuine else []}
        rows.append((ident, family, request, result if expected_error is None else expected_error))

    for version in (5, 6, 7):
        add(f'funded-v{version}', 'formats', version=version)
        add(f'expired-v{version}', 'formats', profile='expired', version=version)
    add('v6-genuine-ironwood', 'recovery', version=6, genuine=True)
    add('v7-genuine-ironwood', 'recovery', genuine=True)
    # Substitute one real second-Action field into the first Action, preserving
    # framing and every other source byte. Proof/signature checking is separate.
    for field, offset in (('commitment',96), ('ephemeral-key',128), ('ciphertext',160)):
        altered = deepcopy(fixture)
        effect = bytearray.fromhex(altered['effect'])
        width = 32 if field != 'ciphertext' else 64
        effect[1+offset:1+offset+width] = effect[1+820+offset:1+820+offset+width]
        altered['effect'] = effect.hex()
        add('recovery-'+field, 'recovery', genuine=True, source_fixture=altered,
            expected_error={'status':'rejected','reason':'invalid-note'})
    add('activation-before', 'schedule', height=599, profile='expired', expected_error={'status':'unsupported','reason':'deployment'})
    add('activation-at-zero-reserve', 'schedule', reserve=0)
    add('activation-after', 'schedule', height=601)
    for h in (605, 606, 623, 624, 635, 636, 637):
        add(f'period-and-end-{h}', 'schedule', height=h)
    add('expired-late-activation', 'schedule', profile='expired', height=636)
    # Activation coincides with the exclusive H3 end, rather than merely
    # querying the end of a profile activated earlier.
    for version in (5, 6, 7):
        add(f'expiry-activation-v{version}', 'schedule', profile='expiry-activation',
            height=636, version=version)
    add('fdldf-preserved-at-expiry', 'schedule', height=636,
        balances=[1_000_000_000,0,0,0,100,100,7])
    add('fdldf-preserved-after-expiry', 'schedule', height=637,
        balances=[1_000_000_000,0,0,0,100,100,7])
    # At height 8000 the scheduled subsidy has halved to zero; reissuance
    # supplies 8 or 12. Active positive-rate streams round to (0,0) or (1,0).
    for version in (5, 6, 7):
        add(f'small-both-zero-v{version}', 'rounding', profile='small-subsidy',
            height=8000, reserve=1500, version=version)
        add(f'small-deferred-only-v{version}', 'rounding', profile='small-subsidy',
            height=8000, reserve=2300, version=version)
    add('small-wire-zero-fdldf', 'rounding', profile='small-subsidy', height=8000, reserve=2300,
        deposit_edit=lambda ds: ds + [(1, 0)],
        expected_error={'status':'rejected','reason':'coinbase'})
    add('opening-nonzero', 'activation', balances=[1_000_000_000,0,0,0,100,100,1],
        expected_error={'status':'rejected','reason':'fdldfOpening'})
    add('later-fdldf-preserved', 'activation', height=601, balances=[1_000_000_000,0,0,0,100,100,7])
    for version in (5, 6, 7):
        add(f'direct-v{version}', 'payouts', profile='direct', version=version)
    add('direct-period-before', 'payouts', profile='direct', height=605)
    add('direct-period-after', 'payouts', profile='direct', height=606)
    add('direct-stream-ended', 'payouts', profile='direct', height=636)
    add('direct-missing', 'payouts', profile='direct', payout_edit=lambda p:[],
        expected_error={'status':'rejected','reason':'payout'})
    add('direct-wrong-recipient', 'payouts', profile='direct',
        payout_edit=lambda p:[(p[0][0], b'\x51')],
        expected_error={'status':'rejected','reason':'payout'})
    add('direct-wrong-value', 'payouts', profile='direct',
        payout_edit=lambda p:[(p[0][0]-1,p[0][1])],
        expected_error={'status':'rejected','reason':'payout'})
    add('direct-prior-period-recipient', 'payouts', profile='direct', height=606,
        payout_edit=lambda p:[(p[0][0],bytes.fromhex('a9140c0bcca02f3cba01a5d7423ac3903d40586399eb87'))],
        expected_error={'status':'rejected','reason':'payout'})
    add('direct-surplus-occurrence', 'payouts', profile='direct',
        payout_edit=lambda p:p+p)
    add('mixed-aggregate-rounding', 'fees', ordinary=((5,1,0),(6,1,0),(7,1,0)))
    add('wrong-gross-balanced', 'fees', ordinary=((5,1,0),(6,1,0),(7,1,0)),
        collection_adjust=1, expected_error={'status':'rejected','reason':'collection'})
    add('negative-coinbase-delta', 'arithmetic', ordinary=((7,150_000_000,0),))
    add('wrong-coinbase-delta-balanced', 'arithmetic', delta_adjust=1,
        expected_error={'status':'rejected','reason':'coinbaseDelta'})
    add('old-coinbase-overclaim', 'arithmetic', version=5, out_adjust=1,
        expected_error={'status':'rejected','reason':'legacyClaim'})
    add('old-coinbase-underclaim', 'arithmetic', version=6, out_adjust=-1,
        expected_error={'status':'rejected','reason':'legacyClaim'})
    # The debit leaves room for precisely E units of voluntary credit.
    debit = _schedule(600, MAX, 'expired')[1]
    add('reserve-child-max', 'arithmetic', profile='expired', reserve=MAX, cb_remove=debit)
    add('reserve-child-one-over', 'arithmetic', profile='expired', reserve=MAX, cb_remove=debit+1,
        expected_error={'status':'rejected','reason':'reserve'})
    add('invalid-reserve-negative', 'arithmetic', reserve=-1,
        expected_error={'status':'unsupported','reason':'subsidyDomain'})
    add('invalid-reserve-over-max', 'arithmetic', reserve=MAX+1,
        expected_error={'status':'unsupported','reason':'subsidyDomain'})
    add('pool-overshoot', 'arithmetic', balances=[MAX,0,0,0,0,0,0],
        expected_error={'status':'rejected','reason':'pools'})
    add('pool-exact-maximum', 'arithmetic', profile='expired',
        balances=[MAX - 104_166_683,0,0,0,0,0,0])
    add('pool-one-over-maximum', 'arithmetic', profile='expired',
        balances=[MAX - 104_166_682,0,0,0,0,0,0],
        expected_error={'status':'rejected','reason':'pools'})
    # Signed changes +104166685, -3 fit. M+2 is not an installed balance.
    # Preserve the reviewed block; back the supplied parent exactly, including
    # the untouched remainder. Neither outpoint represents proved ancestry.
    add('pool-overshoot-then-cancellation', 'arithmetic', profile='expired',
        balances=[MAX - 104_166_683,0,0,0,0,0,0], ordinary=((7,3,0),))
    _, _, boundary, expected = rows[-1]
    spent, = boundary['entries']
    remainder = boundary['balances'][0] - int(spent['coin']['value'])
    boundary['entries'].append(coin._entry(coin._coin(seed=66, value=remainder, created=300)))
    assert expected['balances'][0] == MAX-1 and expected['reserve'] == 19985
    for negative in (False, True):
        for over in (False, True):
            _signed_prefix(rows, negative=negative, over=over)
    add('v5-only-fees', 'fees', version=5, ordinary=((5,3,0),(5,2,0)))
    add('v6-only-fees', 'fees', version=6, ordinary=((6,3,0),(6,2,0)))
    add('ordinary-removal', 'removals', ordinary=((7,3,7),))
    add('coinbase-removal', 'removals', cb_remove=9)
    add('combined-removal', 'removals', cb_remove=9, ordinary=((5,1,0),(6,1,0),(7,1,7)))
    add('no-current-reissue', 'removals', reserve=0, cb_remove=9, ordinary=((7,3,7),))
    add('subsidy-wrong', 'schedule', subsidy_adjust=1, expected_error={'status':'rejected','reason':'funding'})
    add('deposit-omit-deferred', 'lockboxes', deposit_edit=lambda ds:ds[1:], expected_error={'status':'rejected','reason':'funding'})
    add('deposit-omit-fdldf', 'lockboxes', deposit_edit=lambda ds:ds[:1], expected_error={'status':'rejected','reason':'funding'})
    add('deposit-swap', 'lockboxes', deposit_edit=lambda ds:[(0,ds[1][1]),(1,ds[0][1])], expected_error={'status':'rejected','reason':'funding'})
    add('deposit-copy', 'lockboxes', deposit_edit=lambda ds:[ds[0],(1,ds[0][1])], expected_error={'status':'rejected','reason':'funding'})
    for old in (5, 6):
        add(f'v{old}-fdldf-underclaim', 'lockboxes', version=old, out_adjust=-1,
            expected_error={'status':'rejected','reason':'legacyClaim'})
        add(f'v{old}-fdldf-overclaim', 'lockboxes', version=old, out_adjust=1,
            expected_error={'status':'rejected','reason':'legacyClaim'})
    add('deposit-equal-total-wrong-coordinates', 'lockboxes', deposit_edit=lambda ds:[(0,ds[0][1]+1),(1,ds[1][1]-1)], expected_error={'status':'rejected','reason':'funding'})
    add('deposit-extra-expired', 'lockboxes', profile='expired', deposit_edit=lambda ds:[(1,1)], expected_error={'status':'rejected','reason':'funding'})
    add('deposit-zero-entry', 'lockboxes', deposit_edit=lambda ds:[(0,0),ds[1]],
        expected_error={'status':'rejected','reason':'coinbase'})
    add('deposit-duplicate-id', 'lockboxes', deposit_edit=lambda ds:[ds[0],ds[0]],
        expected_error={'status':'rejected','reason':'coinbase'})
    add('deposit-unregistered-id', 'lockboxes', profile='expired', deposit_edit=lambda ds:[(2,1)],
        expected_error={'status':'rejected','reason':'coinbase'})
    add('deposit-descending-id', 'lockboxes', deposit_edit=lambda ds:list(reversed(ds)),
        expected_error={'status':'rejected','reason':'coinbase'})
    # Imported later snapshots retain independent lockbox balances, but the
    # already-issued total still has to fit after both scheduled deposits.
    add('fdldf-balance-overflow', 'lockboxes', height=601,
        balances=[0,0,0,0,0,0,MAX], expected_error={'status':'rejected','reason':'pools'})
    add('deferred-balance-overflow', 'lockboxes', height=601,
        balances=[0,0,0,0,0,MAX,0], expected_error={'status':'rejected','reason':'pools'})
    # The supplied cut is not history-backed. Turnover alone does not fail;
    # positive issuance must still fail at pool settlement.
    rows.append(turnover_issued_overflow(len(rows) + 1))
    # A byte-identical required payment in an ordinary transaction is not a
    # coinbase occurrence and therefore cannot consume the obligation.
    ident = 'economic-direct-ordinary-index-substitution'
    s, e, deferred, future = _schedule(600, 20001, 'direct')
    subsidy = s + e
    required = subsidy * 8 // 100
    script = bytes.fromhex('a9140c0bcca02f3cba01a5d7423ac3903d40586399eb87')
    c = coin._coin(seed=79, value=required+1, created=300)
    body = tr.payload(ins=[coin._input(c)], outs=[tr.legacy(required,script)])
    spend = admission._v7(effects=[(0,0,body)], auths=[(0,0,tr.record())],
                          deltas=[(0,0,1),(5,0,-1)], expiry=600)
    cb = _modern_cb(600, subsidy, [(0,deferred)], 1, 0, 0)
    request = _request(ident, len(rows)+1, 600, 'direct', 20001,
                       [1_000_000_000,0,0,0,100,100,0], [coin._entry(c)], [cb,spend])
    rows.append((ident, 'payouts', request, {'status':'rejected','reason':'payout'}))
    # Physical value is not a sum over spendable entries. PQ follows both
    # legacy outputs, including the OP_RETURN slot which never enters the table.
    for missing in (False, True):
        s, e, _, _ = _schedule(600, 20001, 'expired')
        total = s + e
        ident = 'economic-physical-' + ('missing-burn' if missing else 'pq-and-burn')
        outputs = tr.payload(outs=[tr.legacy(9, b'\x6a'), tr.legacy(total-14, b'\x51')],
                             pouts=[tr.pq(5)])
        declared = total - 9 if missing else total
        cb = admission._v7(effects=[(0,0,outputs), (1,0,fees_cases.cb(600,total,()))],
                           deltas=[(0,0,-declared),(1,0,declared)],expiry=600)
        request = _request(ident, len(rows)+1, 600, 'expired', 20001,
                           [100,7,9,10,12,30,0], [], [cb])
        expected = dict(status='rejected',reason='delta') if missing else dict(
            status='ok',scheduled=s,additional=e,deferred=0,fdldf=0,fees=0,mandatory=0,
            voluntary=0,reserve=20001-e,balances=[100+total,7,9,10,12,30,0],recovered=[])
        rows.append((ident, 'formats', request, expected))
    return rows
