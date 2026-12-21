"""Cold V6 coinbase recovery trace checker.

BLAKE2, ChaCha20-Poly1305 and Pallas arithmetic are independently checked.
Only DiversifyHash and Sinsemilla NoteCommit are shared primitive assumptions:
their trace outputs are bound to exact inputs and the latter to the original cmx,
but their cryptographic computation is not independently established here.
The profile identity cannot be established from raw bytes and height alone.
"""
from hashlib import blake2b, sha256

Q = 0x40000000000000000000000000000000224698FC094CF91B992D30ED00000001
R = 0x40000000000000000000000000000000224698FC0994A8DD8C46EB2100000001
ROLES = ('ock', 'out', 'pkd', 'shared', 'kdf', 'note', 'esk', 'gd', 'psi', 'rcm', 'commit', 'epk')


def _require(condition, message):
    if not condition:
        raise ValueError(message)


class _Reader:
    def __init__(self, data, at=0):
        self.data, self.at = data, at

    def take(self, n):
        _require(n >= 0 and self.at + n <= len(self.data), 'truncated source')
        out = self.data[self.at:self.at+n]
        self.at += n
        return out

    def compact(self):
        n = self.take(1)[0]
        if n < 253:
            return n
        size = {253: 2, 254: 4, 255: 8}[n]
        n = int.from_bytes(self.take(size), 'little')
        _require(n >= {2: 253, 4: 65536, 8: 4294967296}[size], 'noncanonical CompactSize')
        return n

    def vector(self, width):
        n = self.compact()
        _require(n <= (len(self.data) - self.at) // width, 'source count exceeds buffer')
        self.take(n * width)
        return n


def _component(r):
    n = r.compact()
    _require(n <= (len(r.data) - r.at) // 820, 'action count exceeds buffer')
    spans = [(r.at + 820*i, r.at + 820*(i+1)) for i in range(n)]
    r.take(820*n)
    if n:
        flags = r.take(1)[0]
        r.take(40)
        r.take(r.compact())
        r.take(64*(n+1))
    else:
        flags = None
    return spans, flags


def _source(raw, height):
    r = _Reader(raw)
    r.take(140)
    r.take(r.compact())
    header_end = r.at
    _require(r.compact() > 0, 'empty block')
    start = r.at
    version = r.take(4)
    if version != bytes.fromhex('06000080'):
        return header_end, None, [], None
    _require(r.take(4) == bytes.fromhex('98b684d8'), 'V6 group')
    branch = int.from_bytes(r.take(4), 'little')
    r.take(8)
    n = r.compact()
    _require(n == 1, 'coinbase input count')
    _require(r.take(36) == bytes(32) + b'\xff'*4, 'coinbase outpoint')
    script = r.take(r.compact())
    r.take(4)
    # Coinbase height is a minimally encoded nonnegative CScriptNum push.
    number = height.to_bytes((height.bit_length()+7)//8, 'little') if height else b''
    if number and number[-1] & 128:
        number += b'\0'
    _require(script.startswith(bytes([len(number)]) + number), 'coinbase height')
    outputs = r.compact()
    _require(outputs <= (len(raw)-r.at)//9, 'output count')
    for _ in range(outputs):
        r.take(8)
        r.take(r.compact())
    spends = r.vector(96)
    outs = r.vector(756)
    if spends or outs:
        r.take(8 + (32 if spends else 0) + 256*spends + 192*outs + 64)
    _component(r)
    spans, flags = _component(r)
    return header_end, (start, r.at, branch), spans, flags


def _sqrt(v):
    if not v:
        return 0
    if pow(v, (Q-1)//2, Q) != 1:
        return None
    odd = (Q-1) >> 32
    x, t, c, m = pow(v, (odd+1)//2, Q), pow(v, odd, Q), pow(5, odd, Q), 32
    while t != 1:
        i, z = 0, t
        while z != 1:
            z = z*z % Q
            i += 1
        b = pow(c, 1 << (m-i-1), Q)
        x, t, c, m = x*b % Q, t*b*b % Q, b*b % Q, i
    return x


def _point(raw):
    _require(len(raw) == 32, 'point width')
    v = int.from_bytes(raw, 'little')
    x, sign = v & ((1 << 255)-1), v >> 255
    _require(v != 0 and x < Q, 'invalid or identity point')
    y = _sqrt((x*x*x+5) % Q)
    _require(y is not None, 'point off curve')
    if y % 2 != sign:
        y = (-y) % Q
    _require(y % 2 == sign, 'noncanonical point sign')
    return x, y


def _encode(p):
    if p is None:
        return bytes(32)
    return (p[0] | ((p[1] & 1) << 255)).to_bytes(32, 'little')


def _add(a, b):
    if a is None: return b
    if b is None: return a
    x, y = a
    u, v = b
    if x == u and (y + v) % Q == 0: return None
    slope = ((3*x*x if a == b else v-y) * pow((2*y if a == b else u-x) % Q, -1, Q)) % Q
    z = (slope*slope-x-u) % Q
    return z, (slope*(x-z)-y) % Q


def _mul(n, p):
    result = None
    while n:
        if n & 1: result = _add(result, p)
        p = _add(p, p)
        n >>= 1
    return result


def _rot(x, n):
    return ((x << n) | (x >> (32-n))) & 0xffffffff


def _block(key, counter, nonce):
    initial = [int.from_bytes(x, 'little') for x in (b'expa', b'nd 3', b'2-by', b'te k')]
    initial += [int.from_bytes(key[i:i+4], 'little') for i in range(0, 32, 4)]
    initial += [counter] + [int.from_bytes(nonce[i:i+4], 'little') for i in range(0, 12, 4)]
    s = initial[:]
    def qr(a, b, c, d):
        s[a] = (s[a]+s[b]) & 0xffffffff; s[d] = _rot(s[d]^s[a], 16)
        s[c] = (s[c]+s[d]) & 0xffffffff; s[b] = _rot(s[b]^s[c], 12)
        s[a] = (s[a]+s[b]) & 0xffffffff; s[d] = _rot(s[d]^s[a], 8)
        s[c] = (s[c]+s[d]) & 0xffffffff; s[b] = _rot(s[b]^s[c], 7)
    for _ in range(10):
        for indices in ((0,4,8,12),(1,5,9,13),(2,6,10,14),(3,7,11,15),
                        (0,5,10,15),(1,6,11,12),(2,7,8,13),(3,4,9,14)):
            qr(*indices)
    return b''.join(((a+b) & 0xffffffff).to_bytes(4, 'little') for a,b in zip(s, initial))


def _decrypt(key, ciphertext):
    nonce = bytes(12)
    body, tag = ciphertext[:-16], ciphertext[-16:]
    polykey = _block(key, 0, nonce)[:32]
    r = int.from_bytes(polykey[:16], 'little') & 0x0ffffffc0ffffffc0ffffffc0fffffff
    s = int.from_bytes(polykey[16:], 'little')
    message = body + bytes((-len(body)) % 16) + bytes(8) + len(body).to_bytes(8, 'little')
    acc = 0
    for i in range(0, len(message), 16):
        acc = (acc + int.from_bytes(message[i:i+16] + b'\x01', 'little')) * r % ((1 << 130)-5)
    _require(((acc+s) % (1 << 128)).to_bytes(16, 'little') == tag, 'AEAD authentication')
    stream = b''.join(_block(key, i+1, nonce) for i in range((len(body)+63)//64))
    return bytes(a ^ b for a,b in zip(body, stream))


def _hex(value, width=None):
    _require(isinstance(value, str) and value == value.lower(), 'hex representation')
    try:
        out = bytes.fromhex(value)
    except ValueError as exc:
        raise ValueError('invalid hex') from exc
    _require(out.hex() == value and (width is None or len(out) == width), 'hex width or spelling')
    return out


def check_action(action, trace, digest, branch, index, output):
    """Check one original 820-byte action, its ordered derivation and full output.

    The caller selects the source occurrence, branch, block digest and ordinal.
    DiversifyHash and Sinsemilla NoteCommit retain the module's shared premises.
    """
    _require(isinstance(trace, dict), 'trace type')
    _require(set(trace) == {'rawSha256','branchId','actionIndex','action','calls','sdkPlaintext'}, 'trace fields')
    _require(type(trace['branchId']) is int and type(trace['actionIndex']) is int and
             trace['rawSha256'] == digest and trace['branchId'] == branch and trace['actionIndex'] == index and
             _hex(trace['action'], 820) == action, 'trace source binding')
    calls = trace['calls']
    _require(isinstance(calls, list) and len(calls) == len(ROLES), 'call inventory')
    for call, role in zip(calls, ROLES):
        _require(isinstance(call, dict) and set(call) == {'role','input','output'} and call['role'] == role, 'call role/order')
    def call(i, input_, width):
        _require(_hex(calls[i]['input']) == input_, ROLES[i] + ' input')
        return _hex(calls[i]['output'], width)
    cv, nf, cmx, epk = action[:32], action[32:64], action[96:128], action[128:160]
    _require(int.from_bytes(nf, 'little') < Q and int.from_bytes(cmx, 'little') < Q, 'noncanonical action field')
    ock = call(0, b'Zcash_Orchardock' + bytes(32) + cv + cmx + epk, 32)
    _require(ock == blake2b(bytes(32)+cv+cmx+epk, digest_size=32, person=b'Zcash_Orchardock').digest(), 'ock result')
    outgoing = call(1, ock + bytes(12) + action[740:820], 64)
    _require(outgoing == _decrypt(ock, action[740:820]), 'out plaintext')
    pkd, esk = outgoing[:32], outgoing[32:]
    scalar = int.from_bytes(esk, 'little')
    _require(0 < scalar < R, 'esk domain')
    point = _point(pkd)
    _require(_encode(point) == pkd, 'pkd encoding')
    _require(call(2, pkd, 64) == point[0].to_bytes(32,'little') + point[1].to_bytes(32,'little'), 'pkd coordinates')
    shared = call(3, esk + pkd, 32)
    _require(shared == _encode(_mul(scalar, point)), 'shared point')
    kdf = call(4, b'Zcash_OrchardKDF'+shared+epk, 32)
    _require(kdf == blake2b(shared+epk, digest_size=32, person=b'Zcash_OrchardKDF').digest(), 'kdf result')
    note = call(5, kdf + bytes(12) + action[160:740], 564)
    _require(note == _decrypt(kdf, action[160:740]) and note == _hex(trace['sdkPlaintext'], 564), 'note plaintext')
    _require(note[0] == 3, 'plaintext version')
    d, value, seed = note[1:12], note[12:20], note[20:52]
    def expand(i, suffix):
        out = call(i, b'Zcash_ExpandSeed'+seed+suffix, 64)
        _require(out == blake2b(seed+suffix, digest_size=64, person=b'Zcash_ExpandSeed').digest(), ROLES[i] + ' result')
        return int.from_bytes(out, 'little')
    _require(expand(6, b'\x04'+nf) % R == scalar, 'seed-derived esk')
    gd = call(7, b'z.cash:Orchard-gd'+d, 32)
    gd_point = _point(gd)
    psi = (expand(8, b'\x09'+nf) % Q).to_bytes(32, 'little')
    rcm = (expand(9, b'\x0b'+gd+pkd+value+nf+psi) % R).to_bytes(32, 'little')
    commit = call(10, b'z.cash:Orchard-NoteCommit'+rcm+gd+pkd+value+nf+psi, 32)
    _require(commit == cmx, 'commitment mismatch')
    _require(call(11, esk+gd, 32) == _encode(_mul(scalar, gd_point)) == epk, 'ephemeral key mismatch')
    row = {'actionIndex': index, 'notePlaintext': note.hex(), 'memo': note[52:].hex(),
           'recipient': (d+pkd).hex(), 'value': int.from_bytes(value, 'little'), 'version': note[0]}
    _require(isinstance(output, dict) and all(type(output.get(k)) is int for k in
             ('outputIndex', 'value', 'plaintextVersion')) and output == {
                 'outputIndex': index, 'recipient': row['recipient'], 'value': row['value'],
                 'plaintextVersion': row['version']}, 'recovered output mismatch')
    return row


def _block_hash(raw, header_end):
    """Display-order SHA256d of the wire header, including the encoded solution."""
    return sha256(sha256(raw[:header_end]).digest()).digest()[::-1].hex()


def check_receipts(raw: bytes, height: int, receipts: list) -> list[dict]:
    """Check original tx 0 and the complete ordered kind-17 receipt inventory.

    Returned spans are half-open offsets into raw. Raises ValueError on refusal.
    Profile authenticity and the two shared primitives are not established here.
    """
    _require(isinstance(raw, bytes) and type(height) is int and 0 <= height <= 0xffffffff and isinstance(receipts, list), 'arguments')
    header_end, tx, spans, flags = _source(raw, height)
    selected = []
    for receipt in receipts:
        _require(isinstance(receipt, dict) and isinstance(receipt.get('job'), dict), 'receipt/job')
        _require(type(receipt['job'].get('kind')) is int, 'job kind')
        if receipt['job'].get('kind') == 17:
            selected.append(receipt)
        else:
            _require('ironwoodRecovery' not in receipt, 'foreign recovery trace')
    if not spans:
        _require(not selected, 'unexpected recovery job')
        return []
    _require(len(selected) == 1 and flags is not None and not (flags & 1), 'recovery job or coinbase flags')
    receipt = selected[0]
    job = receipt['job']
    digest = sha256(raw).hexdigest()
    block_hash = _block_hash(raw, header_end)
    _require(all(type(job.get(k)) is int for k in ('txIndex', 'height', 'joinSplitIndex')) and
             job['txIndex'] == 0 and job['height'] == height and job.get('rawSha256') == digest and
             job.get('blockHash') == block_hash and job.get('parentHash') == raw[4:36][::-1].hex() and
             job['joinSplitIndex'] == 0 and job.get('previousOutputs') == [], 'job binding')
    _hex(job.get('profileSha256'), 32)
    _require(receipt.get('ok') is True and receipt.get('code') == 'ok', 'recovery failed')
    traces, outputs = receipt.get('ironwoodRecovery'), receipt.get('recoveredOutputs')
    _require(isinstance(traces, list) and isinstance(outputs, list) and len(traces) == len(spans) == len(outputs), 'recovery inventory')
    evidence = []
    for i, ((start, stop), trace, output) in enumerate(zip(spans, traces, outputs)):
        row = check_action(raw[start:stop], trace, digest, tx[2], i, output)
        row.update({'txSpan': [tx[0], tx[1]], 'actionSpan': [start, stop], 'txIndex': 0,
                    'branchId': tx[2], 'rawSha256': digest,
                    'sharedAssumptions': ['DiversifyHash', 'Sinsemilla NoteCommit']})
        evidence.append(row)
    return evidence
