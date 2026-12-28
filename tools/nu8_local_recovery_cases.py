"""Original NU8 recovery fixtures, independent framing, and test-only controls."""
from copy import deepcopy
from hashlib import blake2b, file_digest, sha256
import json

import ironwood_recovery_reference as recovery
import v7_reference as v7
import v7_shielded_reference as v7_shielded

BASE = 'ecf486ce7251004049e8ddadb0a618e72b093bd0'
REVIEW_BASE = '46b13c7a'
PROTOCOL = 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'
BRANCH = 0x42e13092
FUND = 'f141fbf0cd34475fb7a7a960f18d3964a564ea55f36f885d06a8d8f800e93bc7'
OVERLAY = 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e'
PRIOR = '115466f783b74e4f1ffb98bc96ba1aedaa20b58625acf4c7d9bf83c824755fc8'
SDK_CASES = 'ed531ed50bbaaf74f11659038b180ef0eae3c15ff57ea54803505e8375c9ac8b'
ACCOUNTING_SHA256 = '07acc38502e0039a81c0ed3b8150d56a91b73b22327dba0d7333b94b0b7c2b36'
COMMON_FLAGS = ('--local-sinsemilla', '--local-redpallas', '--local-redjubjub', '--local-pedersen', '--local-equihash')
FUNDED = {
    'live-h600': 'ebbffd0b2b58c276e4bd03f29abda06e1928629ec856b72eb696a996db739107',
    'live-h601': '5f8ff662677d5bf4665d667040ad04020c148d4002db1321f412bca8e83ce4fb',
    'live-h602': 'e22957a3c8463e225b53e423e89fa1f4e669963def102f3e51632e63047a343c',
    'live-h602-invalid-note': 'e1575051dc4adbfaad4a3f4de571ca057ebe11ef8141dc0f4908bc2d2de62be5',
    'live-h603': '7879534bb1ba79f5ade4dacf655d0c636514ce6d773e39a58e2845f808aa83c4',
}
OLD_SEALS = {
    'overlay/producer.json': PRIOR,
    'overlay/prior-serial.jsonl': '066a9ba5dd80b59408e0dbdccac06d5d0c14bfbb968b2456315e57c502f8ded8',
    'overlay/prior-selection.jsonl': '15feadac24f6c4a93239f3dc215b2211b085b2c8112549ec46a1b2fb9e7485b7',
    'overlay/profile.json': OVERLAY,
    'funded/profile.json': FUND,
    'funded/initialize.jsonl': '593bee63dce9fc7066da480cdbaa105663ea7026dbed6e28a5ae3d3a8dd95bf1',
    'funded/advance.jsonl': '917a9a21c32d1d467e18bbc1a88c13375a48d5a86aa6ea418b5446f80a6eeb57',
    'funded/h599-state.json': '8656ae4bd4ccdc904f276bf95fd7ad8a785c1f659f758f9c0838bf9fb2bc2186',
    'funded/prefix-report.json': '7aa95f1ae1d45269c8dd2e3c4fa53f076980fb1dfaa7936e1f991b8b54efd496',
    'funded/suffix.json': '108a6f77881d5f43f62af74dbb44d1d4945645979b2f25155337947e05776369',
    'funded/v6-receipts.json': SDK_CASES,
    'funded/v6-valid.raw': '5458442a26e7c2931af561136dfb737c7adb0f3d5f90b429d4ee3a2ae2620b11',
    'funded/v6-invalid-note.raw': 'c855ecf621f223696259961069c477afa7b3a91d8fad02d22279609687036f53',
    'authorities/nu8-selection.json': '9f21da918382ca76f70ab49ec095c7bd82794ba05bddae9dd3da5035a74b4101',
    'authorities/prior-semantic-readback.json': 'f89b7a3730c2f3384ddc4f02386726ba02069a5b9e5c803cda8f7fbec143e072',
    'authorities/modern-conformance.json': '43811e7e1f1f7e15e06109b7dae1daf7ae3f24e5ee573a75b26ef5c8873310c7',
    'authorities/ironwood-coinbase-accounting.json': ACCOUNTING_SHA256,
    **{f'funded/{n}.raw': pin for n, pin in FUNDED.items()},
}
HELPERS = {
    'ironwood_recovery_reference.py': '4887c4da168c5caf89aed2ed478f4c29ac3b842deaeb0e7fcebda8b991eff066',
    'v7_reference.py': '05512e1f5c2e603021ce41dcc0201a24c0e53f08a62608bf31eb262ff1ff1ff7',
    'v7_shielded_reference.py': '32580781107a478f01188c0e9ebb486ed27d738190781d97d76fc937fc7c76a7',
}
# Keep old expected rows separate from status met by the current producer.
RETAINED = (
    ('activate', ('live-h600',), 0, 'ok', ''),
    ('v5-absent', ('live-h601',), 0, 'ok', ''),
    ('private-prefix-invalid', ('live-h601', 'live-h602-invalid-note'), 1, 'rejected', 'invalid-note'),
    ('healthy-v6', ('live-h602',), 0, 'ok', ''),
    ('healthy-next', ('live-h603',), 0, 'ok', ''),
)
OVERLAY_NOTICES = (
    ('h599', None, 'checked'), ('h600', 'h599', 'checked'), ('h601', 'h600', 'checked'),
    ('h602', 'h601', 'checked'), ('h603-v7', 'h602', 'checked'), ('h603', 'h602', 'checked'),
    ('h603-v6', 'h602', 'checked'), ('h604-swapped', 'h603-v6', 'rejected'), ('h604-zero', 'h603-v6', 'checked'),
)
COMPARISON_FAULTS = (
    'swap-source', 'duplicate-correct-index', 'changed-rho', 'omitted-last', 'changed-memo',
    'wrong-recipient', 'wrong-value', 'foreign', 'wrong-generation', 'missing-call', 'excess-call',
    'contradictory-negative', 'unavailable',
)


def need(ok, what):
    if not ok:
        raise ValueError(what)


def wire(obj):
    return (json.dumps(obj, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()


def same(got, expected, what):
    need(v7.compare(got, expected), what)


def unique(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, 'duplicate JSON attribute: ' + key)
        out[key] = value
    return out


def nonfinite(value):
    raise ValueError('nonfinite JSON value: ' + value)


def decode(data):
    return json.loads(data, object_pairs_hook=unique, parse_constant=nonfinite)


def load(p):
    return decode(p.read_bytes())


def rows(p):
    with p.open('rb') as stream:
        for line in stream:
            need(line.endswith(b'\n'), 'unterminated observation: ' + p.name)
            yield decode(line)


def identity(p):
    with p.open('rb') as f:
        return {'sha256': file_digest(f, 'sha256').hexdigest(), 'bytes': p.stat().st_size}


def digest(data):
    return sha256(data).hexdigest()


def emit(path, value):
    path.write_bytes(wire(value))


def hexd(value, width=None):
    return recovery._hex(value, width)


def frame(raw):
    return {'sourceHex': raw.hex(), 'receivedAt': int.from_bytes(raw[100:104], 'little')}


def header(raw):
    r = recovery._Reader(raw, 140)
    r.take(r.compact())
    return r.at


def tip(raw):
    return recovery._block_hash(raw, header(raw))


def source(raw, height):
    """Independently bound first transaction and physical Ironwood Action slices."""
    r = recovery._Reader(raw, header(raw))
    need(r.compact() > 0, 'missing coinbase source')
    start = r.at
    version = int.from_bytes(r.take(4), 'little')
    need(version in (0x80000005, 0x80000006, 0x80000007), 'coinbase version')
    version &= 0xff
    if version == 6:
        _, (a, stop, branch), spans, flags = recovery._source(raw, height)
        same(a, start, 'V6 occurrence start')
        need(flags is None or not flags & 1, 'V6 coinbase spends enabled')
    elif version == 7:
        budget = dict.fromkeys(('perMap', 'entries', 'payload', 'totalPayload', 'items'), '200000')
        q = dict(bytes=raw.hex(), start=str(start), limit=str(len(raw)), budget=budget, op='prefix', queries=[])
        outer = v7.observe(q)
        need('error' not in outer, 'V7 envelope source')
        stop = int(outer['stop'])
        _, _, epoch, expiry = map(int, outer['value']['header'])
        same(expiry, height, 'V7 coinbase height')
        need(any(row[:2] == ['1', '0'] for row in outer['value']['effects']), 'V7 missing CoinBase effect')
        branch = epoch
        shielded = v7_shielded.observe({**q, 'limit': str(stop)})
        need('error' not in shielded, 'V7 joined shielded source')
        pool, = (p for p in shielded['pools'] if p['type'] == '4')
        need(pool['status'] in ('absent', 'projected'), 'V7 Ironwood variant')
        spans = [tuple(map(int, a[0])) for a in pool.get('actions', [])]
        if spans:
            same(pool['enableSpends'], False, 'V7 coinbase spends enabled')
    else:
        # Same legacy transaction prefix as V6, with no trailing Ironwood component by format.
        same(r.take(4).hex(), '0a27a726', 'V5 version group')
        branch = int.from_bytes(r.take(4), 'little')
        r.take(8)
        same(r.compact(), 1, 'V5 coinbase input count')
        same(r.take(36).hex(), '00' * 32 + 'ff' * 4, 'V5 coinbase outpoint')
        script = r.take(r.compact())
        number = height.to_bytes((height.bit_length() + 7) // 8, 'little')
        if number[-1] & 128:
            number += b'\0'
        need(script.startswith(bytes([len(number)]) + number), 'V5 original coinbase height')
        r.take(4)
        outputs = r.compact()
        need(outputs <= (len(raw) - r.at) // 9, 'V5 output count')
        for _ in range(outputs):
            r.take(8)
            r.take(r.compact())
        spends, outs = r.vector(96), r.vector(756)
        if spends or outs:
            r.take(8 + (32 if spends else 0) + 256 * spends + 192 * outs + 64)
        recovery._component(r)
        stop, spans = r.at, []
    same(branch, BRANCH, 'original NU8 epoch')
    need(start < stop <= len(raw) and all(start < a < b <= stop and b - a == 820 for a, b in spans),
         'coinbase action bounds')
    request = dict(recovery='ironwood-v3', rawSha256=digest(raw), branchId=branch,
                   actions=[raw[a:b].hex() for a, b in spans])
    return version, (start, stop), spans, request


def v6_donor(fixtures):
    valid = load(fixtures / 'funded/v6-receipts.json')['cases']['valid']['calls'][-1]
    trace = valid['response']['ironwoodRecovery'][0]
    action = hexd(valid['request']['actions'][0], 820)
    recovery.check_action(action, trace, valid['request']['rawSha256'], BRANCH, 0,
                          valid['response']['recoveredOutputs'][0])
    return action, trace


def _seal(key, clear):
    """Encrypt public test-note plaintext with independently specified AEAD."""
    nonce = bytes(12)
    pad = b''.join(recovery._block(key, i + 1, nonce) for i in range((len(clear) + 63) // 64))
    body = bytes(a ^ b for a, b in zip(clear, pad))
    polykey = recovery._block(key, 0, nonce)[:32]
    r = int.from_bytes(polykey[:16], 'little') & 0x0ffffffc0ffffffc0ffffffc0fffffff
    s = int.from_bytes(polykey[16:], 'little')
    padded = body + bytes((-len(body)) % 16) + bytes(8) + len(body).to_bytes(8, 'little')
    acc = 0
    for i in range(0, len(padded), 16):
        acc = ((acc + int.from_bytes(padded[i:i + 16] + b'\1', 'little')) * r) % ((1 << 130) - 5)
    return body + ((acc + s) % (1 << 128)).to_bytes(16, 'little')


def _flip(data, byte, mask=1):
    return data[:byte] + bytes([data[byte] ^ mask]) + data[byte + 1:]


def ock(action, ovk=bytes(32)):
    return blake2b(ovk + action[:32] + action[96:160], digest_size=32, person=b'Zcash_Orchardock').digest()


def kdf(action, shared):
    return blake2b(shared + action[128:160], digest_size=32, person=b'Zcash_OrchardKDF').digest()


def vectors(fixtures):
    """Two authenticated ciphertexts precede every late-failure check."""
    a, trace = v6_donor(fixtures)
    calls = {c['role']: hexd(c['output']) for c in trace['calls']}
    out, shared, note = calls['out'], calls['shared'], calls['note']
    changed_commit = _flip(a, 96)
    changed_epk = _flip(a, 159, 128)
    def replace_out(action, plain, ovk=bytes(32)):
        return action[:740] + _seal(ock(action, ovk), plain)
    def replace_note(action, plain):
        return action[:160] + _seal(kdf(action, shared), plain) + action[740:]
    return [
        ('clean', a, None, None, 12),
        ('outgoing-tag', _flip(a, 819), 'authenticationFailure', 'out', 1),
        ('note-tag', _flip(a, 739), 'authenticationFailure', 'note', 5),
        ('zero-ovk-context', replace_out(a, out, bytes([1]) + bytes(31)), 'authenticationFailure', 'out', 1),
        ('scalar-zero', replace_out(a, out[:32] + bytes(32)), 'outgoingScalar', None, 2),
        ('scalar-noncanonical', replace_out(a, out[:32] + recovery.R.to_bytes(32, 'little')), 'outgoingScalar', None, 2),
        ('recipient-identity', replace_out(a, bytes(32) + out[32:]), 'outgoingPoint', 'pkd', 2),
        ('recipient-noncanonical', replace_out(a, recovery.Q.to_bytes(32, 'little') + out[32:]), 'outgoingPoint', 'pkd', 2),
        ('version', replace_note(a, bytes([2]) + note[1:]), 'plaintextVersion', None, 6),
        ('rho', _flip(a, 32), 'eskMismatch', None, 7),
        ('commitment', replace_out(changed_commit, out), 'commitmentMismatch', None, 11),
        ('ephemeral-key', replace_out(replace_note(changed_epk, note), out), 'ephemeralKeyMismatch', None, 12),
    ]


def distort(mode, req, response, donor):
    """Reproducible provider controls; never labeled as genuine native responses."""
    if mode == 'lie-positive':
        need(response['ok'] is False and donor['ok'] is True, 'negative/positive donors')
        response = deepcopy(donor)
        for index, trace in enumerate(response['ironwoodRecovery']):
            trace.update(rawSha256=req['rawSha256'], branchId=req['branchId'], action=req['actions'][index])
        return response
    need(response['ok'] is True, 'positive native prerequisite for ' + mode)
    response = deepcopy(response)
    traces, outputs = response['ironwoodRecovery'], response['recoveredOutputs']
    need(len(traces) == len(outputs) == 2 and traces[0]['action'] != traces[1]['action'], 'distinct native occurrences')
    t, o = traces[0], outputs[0]
    if mode == 'swap-source':
        traces[0], traces[1] = traces[1], traces[0]
        for i, trace in enumerate(traces):
            trace['actionIndex'] = i
    elif mode == 'duplicate-correct-index':
        traces[1] = deepcopy(t) | {'actionIndex': 1}
        outputs[1] = deepcopy(o) | {'outputIndex': 1}
    elif mode == 'changed-rho':
        a = _flip(hexd(t['action'], 820), 32)
        t['action'] = a.hex()
        for i in (6, 8, 9, 10):
            data = hexd(t['calls'][i]['input'])
            at = data.index(hexd(req['actions'][0], 820)[32:64])
            t['calls'][i]['input'] = _flip(data, at).hex()
    elif mode == 'omitted-last':
        traces.pop()
        outputs.pop()
    elif mode == 'changed-memo':
        t['sdkPlaintext'] = _flip(hexd(t['sdkPlaintext'], 564), 52).hex()
        t['calls'][5]['output'] = t['sdkPlaintext']
    elif mode == 'wrong-recipient':
        o['recipient'] = _flip(hexd(o['recipient'], 43), 0).hex()
    elif mode == 'wrong-value':
        o['value'] += 1
    elif mode == 'foreign':
        return deepcopy(donor)
    elif mode == 'wrong-generation':
        return response | {'generation': 0}  # extraneous on native SDK wire; not an authenticated echo
    elif mode == 'missing-call':
        t['calls'].pop()
    elif mode == 'excess-call':
        t['calls'].append(deepcopy(t['calls'][-1]))
    elif mode == 'contradictory-negative':
        return dict(ok=False, code='invalid-note', actionIndex=0, request=req)
    else:
        raise ValueError('unknown control ' + mode)
    return response


def launch_options(mode, parallel, legacy, *, local_signatures=True, recovery_worker=None):
    flags = COMMON_FLAGS if local_signatures else tuple(
        f for f in COMMON_FLAGS if f not in ('--local-sinsemilla', '--local-redpallas', '--local-redjubjub'))
    opts = [*(['--parallel', '2'] if parallel else []), *flags]
    if mode != 'native':
        opts.append('--local-recovery' if mode == 'local' else '--compare-recovery')
    if recovery_worker is None:
        recovery_worker = '@missing' if mode == 'local' else '@recovery'
    if recovery_worker:
        opts.extend(['--recovery-worker', recovery_worker])
    opts.append('--local-bonsai')
    if legacy:
        opts.append('--legacy-h600')
    return opts
