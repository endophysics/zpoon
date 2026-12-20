"""Original-block resource witnesses with independently specified charges.

The native signatures are the frozen public v7-pq qualification vectors; only
coinbase bytes and the enclosing block are changed, never the signed spend.
"""
from copy import deepcopy
import json

import mixed_block_cases as block
import script_sigops_reference as sigops
import typed_coin_cases as coin
import typed_coin_reference as coin_ref
import v7_block_cases as blocks
import v7_block_reference as reference
import v7_legacy_cases as legacy
import v7_pq_cases as pq
import v7_transparent_cases as tr
import v6_reference as v6

HEIGHT = 500
BRANCH = 0x42e13092
HISTORY = '13' * 32


def _coinbase(script=b'\x51'):
    source = coin._tx(outs=[tr.legacy(8, script)], delta=-8, coinbase=True)
    raw = bytearray.fromhex(legacy._branch(source)['bytes'])
    raw[12:16] = HEIGHT.to_bytes(4, 'little')
    return bytes(raw)


def _request(ident, job, base, *, cb_script=b'\x51', mode='complete'):
    base = deepcopy(base)
    first = base['transactions'][0].get('policyCoinbase')
    txs = [bytes.fromhex(first) if first else _coinbase(cb_script)] + [bytes.fromhex(t['source']['bytes']) for t in base['transactions'][1:]]
    cut = base['context']
    raw = bytearray(block._block(txs))
    raw[4:36] = bytes.fromhex(cut['parentId'])
    ctx = {'history': HISTORY, 'epoch': BRANCH, 'mode': 'historyAuthorization', 'cut': deepcopy(cut)}
    q = {'id': ident, 'job': job, 'sourceHex': raw.hex(), 'start': 0, 'limit': len(raw),
         'countBudget': 1000, 'budget': 200000, 'context': ctx}
    blocks._set_roots(q)
    # The independent oracle must find the real roots and original framing.
    oracle = reference.expected(q)
    assert oracle['status'] == 'ok' and oracle['contextCheck'] == 'ok'
    assert [o['rawHex'] for o in oracle['occurrences']] == [t.hex() for t in txs]
    resolver = deepcopy(base)
    resolver.pop('transactions')
    resolver.update(id=ident, job=str(job), budget=str(q['budget']))
    parent = {'height': int(cut['parent']), 'tip': cut['parentId'], 'history': HISTORY,
              'activation': int(cut['activation']), 'maxSubsidy': cut['maxSubsidy'], 'stop': None}
    q.pop('context')
    q.update(parent=parent, resolver=resolver, mode=mode)
    return q


def cases():
    rows = []
    def add(name, family, base, *, legacy_count=0, p2sh=0, pq_count=0,
            dynamic=0, covered=0, stage='complete', code='ok', mode='complete',
            cb_script=b'\x51', events=None, reason=None):
        ident = 'r-' + name
        q = _request(ident, len(rows) + 1, base, cb_script=cb_script, mode=mode)
        versions = [int.from_bytes(bytes.fromhex(t['source']['bytes'])[:4], 'little') & 0x7fffffff
                    for t in base['transactions']]
        exp = {'stage': stage, 'code': code}
        if stage not in ('selection', 'preflight'):
            exp.update(versions=versions, counts=[0, 0, 0, 0, 0], legacy=legacy_count)
        if stage in ('complete', 'resource'):
            exp.update(p2sh=p2sh, pq=pq_count, dynamic=dynamic, covered=covered)
        if reason is not None:
            exp['reason'] = reason
        if events is not None:
            exp['events'] = events
        rows.append((ident, family, q, exp))
        return q

    base = legacy._base()
    add('coinbase', 'healthy', base)
    offset = add('coinbase-offset-control', 'healthy', base)
    prefix = b'outside-block:'
    offset['sourceHex'] = (prefix + bytes.fromhex(offset['sourceHex']) + b'trailer').hex()
    offset['start'] = len(prefix)
    offset['limit'] += len(prefix)
    # Static scanner includes unexecuted opcodes but not pushed bytes.
    for n in (20000, 20001):
        script = b'\xac' * n
        assert sigops.count(script, False) == n
        add('legacy-' + str(n), 'legacy-boundary', base, legacy_count=n,
            cb_script=script, stage='preflight' if n > 20000 else 'complete',
            code='sigops' if n > 20000 else 'ok', mode='preflight' if n > 20000 else 'complete')
    script = pq.push(b'\xac' * 100) + b'\x00\x63\xac\x68\x51'
    assert sigops.count(script, False) == 1
    add('legacy-pushed-skipped', 'legacy-static', base, cb_script=script, legacy_count=1)

    redeem = b'\x00\x63\xac\x68\x51'
    source = legacy._make([legacy.p2sh(redeem)], unlocks=[legacy.push(redeem)])
    assert sigops.redeem(legacy.push(redeem), legacy.p2sh(redeem))['count'] == 1
    add('p2sh-skipped', 'p2sh', source, p2sh=1)
    # Frozen public legacy-checksig operands from the original qualification.
    # Do not sign new messages; spend under a different output for the negative.
    lock = bytes.fromhex('210354849239d445eaf57fadd3be363441c6ec835e6f3cb2effbca92b1472cde3581ac')
    unlock = bytes.fromhex('47304402200179b95a6e2ca1a4284fa6d83b0735df10c970ddda956bf51d18d390bd727746'
                           '02204b858dc7bf691a14f950eb52ef8825b16823eedfaa93002dae1594dabf5c5f5f01')
    signed = legacy._make([lock], unlocks=[unlock])
    add('legacy-signed', 'native-legacy', signed)
    add('legacy-signed-wrong-generation', 'fault', signed, mode='legacy-foreign',
        stage='authorization', code='association')

    def refusal(name, source, kind, reason):
        add(name, 'script-refusal', source, stage='authorization', code=kind+'Script', reason=reason)

    other = deepcopy(signed)
    other['transactions'][1]['source'] = legacy._tx(
        [legacy._input(other['entries'][0]['coin'])], [tr.legacy(20, b'\x52')], unlocks=[unlock])
    refusal('legacy-negative', other, 'legacy', 'falseTop')
    refusal('legacy-false-top', legacy._make([b'\x00']), 'legacy', 'falseTop')
    refusal('legacy-prefix', legacy._make([b'\x51', b'\x00', b'\x51']), 'legacy', 'falseTop')
    cltv = b'\x51\xb1\x75\x51'
    add('legacy-cltv-ok', 'script-positive', legacy._make([cltv], locktime=1))
    refusal('legacy-cltv', legacy._make([cltv], locktime=0), 'legacy', 'lockTime')
    refusal('legacy-cltv-final', legacy._make([cltv], locktime=1, sequences=[0xffffffff]),
            'legacy', 'lockTime')
    add('pq-cltv-ok', 'script-positive', pq.make(cltv, lock=1), covered=len(pq.push(cltv)))
    refusal('pq-cltv', pq.make(cltv, lock=0), 'pq', 'lockTime')
    refusal('pq-cltv-final', pq.make(cltv, lock=1, sequence=0xffffffff), 'pq', 'lockTime')
    refusal('pq-false-top', pq.make(b'\x00'), 'pq', 'falseTop')
    refusal('pq-commitment', pq.make(b'\x51', mismatch=True), 'pq', 'commitment')
    add('pq-commitment-ok', 'script-positive', pq.make(b'\x51'), covered=len(pq.push(b'\x51')))
    # Both collectors run. Only the first failing finalizer determines the refusal.
    both = pq.make(b'\x00', mixed=True)
    both['entries'][0]['coin']['script'] = '00'
    refusal('both-false-top', both, 'legacy', 'falseTop')

    add('pq-size-174080', 'pq-size', pq.script_boundary(174080), covered=174080)
    large = pq.script_boundary(174081)
    add('pq-size-174081', 'pq-size', large, stage='preflight', code='pqScriptSize')
    earlier = deepcopy(signed)
    earlier['entries'].extend(large['entries'])
    coin._add(earlier, large['transactions'][1]['source'])
    add('pq-size-earlier-provider', 'pq-size', earlier, stage='preflight', code='pqScriptSize')

    # Legacy coinbase uses the minimally encoded BIP34 height, not the V7
    # coinbase effect. Both old and mixed blocks remain selected under NU8.
    cb_input = bytes(32) + b'\xff' * 4 + b'\x03\x02\xf4\x01' + b'\xff' * 4
    old_cb = v6.v6_bytes(branch=BRANCH, lock_time=0, expiry_height=HEIGHT,
                         inputs=[cb_input], outputs=[tr.legacy(10, b'\x51')])
    old_cb = bytes.fromhex('050000800a27a726') + old_cb[8:-1]
    old = deepcopy(base)
    old['funding']['deposits'] = []
    old['transactions'][0]['source'] = coin._source(old_cb)
    old['transactions'][0]['policyCoinbase'] = old_cb.hex()
    add('old-only', 'formats', old)
    mixed = deepcopy(old)
    c = coin._coin()
    mixed['entries'] = [coin._entry(c)]
    coin._add(mixed, legacy._tx([legacy._input(c)], [tr.legacy(20, b'\x51')], unlocks=[b'']))
    add('mixed-old-v7', 'formats', mixed)
    c2 = coin._coin(19, 20)
    mixed['entries'].append(coin._entry(c2))
    old_spend = bytearray.fromhex(coin._old(6, c2)['bytes'])
    old_spend[8:12] = BRANCH.to_bytes(4, 'little')
    old_spend[12:20] = bytes(8)
    coin._add(mixed, coin._source(old_spend))
    add('mixed-v5-v7-v6', 'formats', mixed)
    add('proposal-omit-old', 'fault', mixed, mode='proposal-omit-old',
        stage='resource', code='association')

    vectors = json.loads(pq.FIXTURES.read_text())['cases']
    for kind in ('single', 'repeated', 'two-pq', 'cap-20'):
        v = vectors[kind]
        signatures = [bytes.fromhex(s) for s in v['signatures']]
        if kind == 'repeated': signatures *= 2
        if kind == 'cap-20': signatures *= 20
        source = pq.signed_request(kind, bytes.fromhex(v['key']), signatures)
        checked = deepcopy(source)
        checked['transactions'][0]['source'] = coin._source(_coinbase())
        proposal = coin_ref.expected(checked)
        assert 'error' not in proposal
        messages = [s['digest'] for s in proposal['rows'][1]['signing']['signatures'] if s['kind'] == 'pq']
        assert messages == v['messages']
        scripts = []
        # The public case constructor defines the precise original payloads.
        if kind == 'two-pq':
            bodies = [pq.push(bytes.fromhex(v['key'])) + b'\xba', pq.push(bytes.fromhex(v['key'])) + b'\xba\x61']
            scripts = [pq.push(s) + pq.push(b) for s, b in zip(signatures, bodies)]
        else:
            key = bytes.fromhex(v['key'])
            body = (pq.push(key) + b'\xbb') * (len(signatures)-1) + pq.push(key) + b'\xba'
            scripts = [b''.join(pq.push(s) for s in reversed(signatures)) + pq.push(body)]
        count = len(signatures)
        covered = sum(map(len, scripts))
        assert all(len(s) // 7812 >= 1 for s in scripts)
        add('signed-' + kind, 'native-pq', source, pq_count=count, dynamic=count,
            covered=covered, events=count)
        if kind == 'single':
            p2sh_source = legacy._make([legacy.p2sh(redeem)], unlocks=[legacy.push(redeem)])
            combined = deepcopy(source)
            combined['entries'].extend(p2sh_source['entries'])
            coin._add(combined, p2sh_source['transactions'][1]['source'])
            for n in (19998, 19999):
                add('combined-p2sh-' + str(n + 2), 'combined', combined,
                    cb_script=b'\xac' * n, legacy_count=n, p2sh=1,
                    pq_count=1, dynamic=1, covered=covered, events=1,
                    stage='resource' if n == 19999 else 'complete',
                    code='sigops' if n == 19999 else 'ok')
            duplicate = deepcopy(source)
            coin._add(duplicate, duplicate['transactions'][1]['source'])
            add('duplicate-txid', 'identity', duplicate, stage='header', code='duplicate')
            for n in (19999, 20000):
                script = b'\xac' * n
                assert sigops.count(script, False) == n
                add('combined-' + str(n+1), 'combined', source, cb_script=script,
                    legacy_count=n, pq_count=1, dynamic=1, covered=covered, events=1,
                    stage='resource' if n == 20000 else 'complete',
                    code='sigops' if n == 20000 else 'ok')
            for fault, code in [('interval-foreign','association'), ('proposal-omit','association'),
                                ('records-duplicate','association'), ('selection-filter','association'),
                                ('context-foreign','association')]:
                stage = 'authorization' if fault in ('records-duplicate', 'selection-filter', 'context-foreign') else 'resource'
                add(fault, 'fault', source, mode=fault, stage=stage, code=code,
                    pq_count=1, dynamic=1, covered=covered, events=1)
            add('provider-fail', 'fault', source, mode='provider-fail', stage='authorization',
                code='provider', pq_count=1, dynamic=1, covered=covered)
            add('healthy-after-fault', 'healthy', source, pq_count=1, dynamic=1,
                covered=covered, events=1)
            q = add('wrong-parent', 'context', source, stage='selection', code='parent')
            q['parent']['tip'] = '00' * 32
            q = add('wrong-cut', 'context', source, stage='resolver', code='context')
            q['resolver']['context']['height'] = '501'
            q = add('wrong-profile', 'context', source, stage='resolver', code='context')
            q['resolver']['context']['profile'] = '00' * 32
            for fault in ('receipt-omit', 'receipt-ordinal', 'receipt-foreign', 'receipt-duplicate', 'body-changed'):
                add(fault, 'fault', source, stage='authorization', code='association',
                    mode=fault, pq_count=1, dynamic=1, covered=covered, events=1)
            q = add('wrong-epoch', 'context', source, stage='resolver', code='context')
            q['resolver']['epoch'] = str(BRANCH - 1)
            q = add('wrong-history', 'context', source, stage='header', code='commitments')
            q['parent']['history'] = '12' * 32
        if kind == 'two-pq':
            # First input succeeds, then the supported worker rejects a real
            # signature for a different message. No key or signature changes.
            refusal('pq-negative-second', pq.signed_request(kind, bytes.fromhex(v['key']),
                    [signatures[0], signatures[0]]), 'pq', 'verify')
            for fault, code in (('interval-overlap', 'association'), ('interval-duplicate', 'association')):
                add(fault, 'fault', source, mode=fault, stage='resource', code=code,
                    pq_count=count, dynamic=count, covered=covered, events=count)

    skipped_body = b'\x75\x00\x63\xba\xbb\xbc\x68\x51'
    skipped_script = pq.push(b'x' * 7812) + pq.push(skipped_body)
    add('pq-skipped', 'pq-static', pq.make(skipped_body, script=skipped_script),
        pq_count=1, covered=len(skipped_script))

    # An opcode byte inside a pushed body literal is not a static check.
    pushed_body = pq.push(b'\xba\xbb\xbc') + b'\x75\x51'
    pushed_script = pq.push(pushed_body)
    add('pq-pushed', 'pq-static', pq.make(pushed_body, script=pushed_script),
        pq_count=0, covered=len(pushed_script))

    # An empty signature is not a native verification call. The payload is
    # deliberately long enough to buy one static opcode.
    key = b'K' * 40
    body = pq.push(key) + b'\xba\x91'
    for length in (7811, 7812, 7813):
        # The empty signature remains below the padding, which OP_DROP consumes.
        body2 = b'\x75' + body
        script = b'\x00' + pq.push(b'x' * (length - len(pq.push(body2)) - 1 - 3)) + pq.push(body2)
        assert len(script) == length
        source = pq.make(body2, script=script)
        add('threshold-' + str(length), 'pq-boundary', source,
            pq_count=int(length >= 7812), covered=length)
    for length in (20 * 7812 - 1, 20 * 7812, 20 * 7812 + 1, 21 * 7812):
        # Skipped checks count statically through and beyond the cap. A run
        # of individually dropped literals keeps all push lengths canonical.
        n = (length + 7599) // 7600
        body = b'\x75' * n + b'\x00\x63' + b'\xba' * 21 + b'\x68\x51'
        width, extra = divmod(length - len(pq.push(body)) - 3*n, n)
        assert 256 <= width and width+1 <= 7812
        script = b''.join(pq.push(b'x' * (width + (i < extra))) for i in range(n)) + pq.push(body)
        assert len(script) == length
        add('cap-' + str(length), 'pq-boundary', pq.make(body, script=script),
            pq_count=min(20, length // 7812), covered=length)
    return rows
