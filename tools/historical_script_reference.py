"""Historical transparent test oracle; not an admission or shielded-proof oracle.

Legacy serialization is independently implemented from the pinned interpreter's
field rules. ZIP 143/243 reuse their existing independently maintained Python
references. VM execution reuses script_vm_reference; ECDSA below is test-only.
"""
from __future__ import annotations

import hashlib
from functools import lru_cache
from pathlib import Path
import script_vm_reference as vm
import sprout_cases
import v3_signature_digest_cases as zip143
import v4_signature_digest_cases as zip243

ROOT = Path(__file__).resolve().parents[1]
FORMATS = ('v1', 'v2', 'alias-5', 'alias-2147483647', 'v3', 'v4')
MODES = (1, 2, 3, 129, 130, 131, 0, 33, 67, 255)
WORDS = {'v1': 1, 'v2': 2, 'alias-5': 5, 'alias-2147483647': 2147483647,
         'v3': 0x80000003, 'v4': 0x80000004}
BRANCHES = {'v3': 0x5ba81b19, 'v4': 0x76b809bb}


def compact(n):
    if n < 253: return bytes([n])
    if n <= 0xffff: return b'\xfd' + n.to_bytes(2, 'little')
    if n <= 0xffffffff: return b'\xfe' + n.to_bytes(4, 'little')
    return b'\xff' + n.to_bytes(8, 'little')


def sized(b): return compact(len(b)) + b

def le(n, size=4): return n.to_bytes(size, 'little')

def sha256d(b): return hashlib.sha256(hashlib.sha256(b).digest()).digest()

def push(b):
    if len(b) <= 75: return bytes([len(b)]) + b
    if len(b) <= 255: return b'\x4c' + bytes([len(b)]) + b
    return b'\x4d' + le(len(b), 2) + b


@lru_cache(maxsize=1)
def original_bctv14_joinsplit():
    """Original mainnet block 347501, tx 2; retain its serialized proof points."""
    path = ROOT / 'vendor/zebra/zebra-test/src/vectors/block-main-0-347-501.txt'
    block = sprout_cases.parse_block(bytes.fromhex(path.read_text()), overwinter=True)
    joins = block['transactions'][2]['rawSprout']['joinSplits']
    if len(joins) != 1:
        raise ValueError('original JoinSplit fixture shape changed')
    description = bytes.fromhex(joins[0]['wireHex'])
    if len(description) != 1802:
        raise ValueError('original JoinSplit fixture width changed')
    return description


def transaction(fmt, scripts=(b'', b''), *, output_count=2, join=False,
                outpoints=None, sequences=None, lock=1, join_variant=0):
    outpoints = outpoints or [bytes([i + 1]) * 32 + le(i) for i in range(len(scripts))]
    sequences = sequences or [0xfffffffe - i for i in range(len(scripts))]
    inputs = b''.join(p + sized(s) + le(q) for p, s, q in zip(outpoints, scripts, sequences))
    outputs = b''.join(le(1000 + i, 8) + sized(bytes([0x51 + i])) for i in range(output_count))
    raw = le(WORDS[fmt])
    if fmt in ('v3', 'v4'): raw += le(0x03c48270 if fmt == 'v3' else 0x892f2085)
    raw += compact(len(scripts)) + inputs + compact(output_count) + outputs + le(lock)
    if fmt in ('v3', 'v4'): raw += le(20)
    if fmt == 'v4': raw += bytes(8) + b'\x00\x00'
    if fmt != 'v1':
        raw += bytes([bool(join)])
        if join:
            if fmt == 'v4':
                desc = bytearray((i * 13 + 19) & 255 for i in range(1698))
            else:
                desc = bytearray(original_bctv14_joinsplit())
            key = bytearray(b'\x45' * 32); signature = bytearray(b'\x67' * 64)
            if join_variant == 1: desc[0] ^= 1
            if join_variant == 2: key[0] ^= 1
            if join_variant == 3: signature[0] ^= 1
            raw += bytes(desc) + bytes(key) + bytes(signature)
    return raw


def legacy_parse(raw):
    pos = 0
    def take(n):
        nonlocal pos
        b = raw[pos:pos+n]
        if len(b) != n: raise ValueError('truncated transaction')
        pos += n
        return b
    def count():
        x = take(1)[0]
        return x if x < 253 else int.from_bytes(take({253: 2, 254: 4, 255: 8}[x]), 'little')
    def var(): return take(count())
    word = take(4)
    inputs = [(take(36), var(), take(4)) for _ in range(count())]
    outputs = [(take(8), var()) for _ in range(count())]
    lock = take(4)
    joins, key, signature = [], b'', b''
    if int.from_bytes(word, 'little') >= 2:
        joins = [take(1802) for _ in range(count())]
        if joins: key, signature = take(32), take(64)
    if pos != len(raw): raise ValueError('trailing transaction bytes')
    return word, inputs, outputs, lock, joins, key, signature


def raw_digest(fmt, raw, target, script, amount, hash_type, branch):
    """Return (preimage,digest,error); None target denotes NOT_AN_INPUT."""
    if fmt in ('v3', 'v4'):
        module = zip143 if fmt == 'v3' else zip243
        tx = module.parse_transaction(raw)
        if target is not None and (target < 0 or target >= len(tx.inputs)):
            return None, None, 'invalid-index'
        context = (module.no_input(branch, hash_type) if target is None else
                   module.transparent(branch, hash_type, target, script, amount))
        result = module.reference(raw, context)
        return result['final']['input'], result['digest'], None
    word, inputs, outputs, lock, joins, key, _ = legacy_parse(raw)
    if target is not None and (target < 0 or target >= len(inputs)):
        return None, None, 'invalid-index'
    acp, base = bool(hash_type & 128), hash_type & 31
    if target is None and acp: return None, None, 'sentinel-acp-domain'
    # The source compares NOT_AN_INPUT as UINT32_MAX before SINGLE serialization.
    if base == 3 and (target is None or target >= len(outputs)):
        return None, None, 'missing-single'
    indices = [target] if acp else range(len(inputs))
    result = word + compact(len(indices))
    for i in indices:
        outpoint, _, seq = inputs[i]
        selected = i == target
        result += outpoint + sized(script if selected else b'')
        result += bytes(4) if not selected and base in (2, 3) else seq
    if base == 2: result += b'\x00'
    elif base == 3:
        result += compact(target + 1) + (b'\xff' * 8 + b'\x00') * target
        value, locking = outputs[target]
        result += value + sized(locking)
    else:
        result += compact(len(outputs)) + b''.join(value + sized(locking) for value, locking in outputs)
    result += lock
    if int.from_bytes(word, 'little') >= 2:
        result += compact(len(joins)) + b''.join(joins)
        if joins: result += key + bytes(64)
    result += le(hash_type)
    return result.hex(), sha256d(result).hex(), None


# Small, deterministic secp256k1 test implementation. This is not a wallet API.
P = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f
N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
G = (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
     0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)

def add(a, b):
    if a is None: return b
    if b is None: return a
    x, y = a; u, v = b
    if x == u and (y + v) % P == 0: return None
    slope = ((3*x*x) * pow(2*y, -1, P) if a == b else (v-y) * pow(u-x, -1, P)) % P
    z = (slope*slope-x-u) % P
    return z, (slope*(x-z)-y) % P

@lru_cache(maxsize=1024)
def mul(n, point=G):
    result = None
    while n:
        if n & 1: result = add(result, point)
        point = add(point, point); n >>= 1
    return result

def pub(secret):
    x, y = mul(secret)
    return bytes([2 + (y & 1)]) + x.to_bytes(32, 'big')

def derint(n):
    b = n.to_bytes((n.bit_length() + 7)//8 or 1, 'big')
    if b[0] & 128: b = b'\x00' + b
    return b'\x02' + bytes([len(b)]) + b

@lru_cache(maxsize=1024)
def sign(message, secret, tag):
    z = int.from_bytes(message, 'big')
    k = int.from_bytes(hashlib.sha256(b'historical-script-reference' + le(secret, 32) + message).digest(), 'big') % (N-1) + 1
    r = mul(k)[0] % N
    s = (pow(k, -1, N) * (z + r * secret)) % N
    body = derint(r) + derint(s)
    return b'\x30' + bytes([len(body)]) + body + bytes([tag])

@lru_cache(maxsize=2048)
def verify(message, signature, key):
    try:
        if len(key) == 33 and key[0] in (2, 3):
            x = int.from_bytes(key[1:], 'big')
            if x >= P: return False
            y = pow((x*x*x + 7) % P, (P+1)//4, P)
            if y*y % P != (x*x*x+7) % P: return False
            if y & 1 != key[0] & 1: y = P-y
        elif len(key) == 65 and key[0] in (4, 6, 7):
            x, y = int.from_bytes(key[1:33], 'big'), int.from_bytes(key[33:], 'big')
            if x >= P or y >= P or y*y % P != (x*x*x+7) % P: return False
            if key[0] in (6, 7) and y & 1 != key[0] & 1: return False
        else: return False
        rlen = signature[3]; r = int.from_bytes(signature[4:4+rlen], 'big')
        at = 4+rlen; s = int.from_bytes(signature[at+2:at+2+signature[at+1]], 'big')
        if not (0 < r < N and 0 < s < N): return False
        inv = pow(s, -1, N); z = int.from_bytes(message, 'big')
        point = add(mul(z*inv % N), mul(r*inv % N, (x, y)))
        return point is not None and point[0] % N == r
    except (ValueError, IndexError):
        return False


def raw_row(fmt, case, raw, target=1, script=b'\x51\xab\x52', amount=3210, tag=1, branch=None, suffix=''):
    branch = BRANCHES.get(fmt, 0) if branch is None else branch
    preimage, digest, error = raw_digest(fmt, raw, target, script, amount, tag, branch)
    return dict(id=f'raw-{fmt}-{case}{suffix}', family='raw', case=case, format=fmt,
                raw=raw.hex(), branch=branch, previousOutputs=[], target=target,
                scriptCode=script.hex(), amount=amount, hashType=tag,
                preimage=preimage, digest=digest, error=error)


def raw_cases():
    rows = []
    for fmt in FORMATS:
        raw = transaction(fmt, scripts=(b'\x51', b'\x52'), join=fmt != 'v1')
        for tag in MODES:
            rows.append(raw_row(fmt, str(tag), raw, tag=tag))
        for name, changes in [
            ('wide-type', dict(tag=0x12340021)), ('invalid-index', dict(target=9)),
            ('sentinel', dict(target=None)), ('sentinel-acp-domain', dict(target=None, tag=129)),
            ('other-script', dict(raw=transaction(fmt, scripts=(b'\x53', b'\x52'), join=fmt != 'v1'))),
            ('other-sequence', dict(raw=transaction(fmt, scripts=(b'\x51', b'\x52'), join=fmt != 'v1', sequences=[123, 0xfffffffd]))),
            ('single-padding', dict(tag=3)), ('selected-outpoint', dict(raw=transaction(fmt, scripts=(b'\x51', b'\x52'), join=fmt != 'v1', outpoints=[b'\x01'*32+le(0), b'\x09'*32+le(1)]))),
            ('selected-amount', dict(amount=9999)), ('zip-branch', dict(branch=0x2bb40e60)),
            ('alias-word', {}),
        ]:
            rows.append(raw_row(fmt, name, **(dict(raw=raw) | changes)))
            if name in ('other-script', 'other-sequence', 'selected-outpoint',
                        'selected-amount', 'zip-branch'):
                rows.append(raw_row(fmt, name, raw, suffix='-baseline'))
        missing = transaction(fmt, output_count=1)
        name = 'missing-single-zip' if fmt in ('v3', 'v4') else 'missing-single-sprout'
        rows.append(raw_row(fmt, name, missing, tag=3))
        if fmt != 'v1':
            for i, name in enumerate(('join-description', 'join-key', 'join-signature'), 1):
                rows.append(raw_row(fmt, name, transaction(fmt, scripts=(b'\x51', b'\x52'), join=True, join_variant=i)))
                rows.append(raw_row(fmt, name, raw, suffix='-baseline'))
    for fmt, module, name in [('v3', zip143, 'zip143-literal'), ('v4', zip243, 'zip243-literal')]:
        for number, vector in enumerate(module.zebra_vectors(ROOT)):
            # Zebra vectors contain their original context and published digest.
            ctx = vector['context']
            target = ctx['target']
            row = raw_row(fmt, name, vector['tx'],
                          None if target['kind'] == 'none' else target['index'],
                          b'' if target['kind'] == 'none' else bytes.fromhex(target['scriptCode']),
                          0 if target['kind'] == 'none' else target['amount'], ctx['rawHashType'],
                          ctx['branchId'], suffix='' if number == 0 else f'-{number:02d}')
            if row['digest'] != vector['literalDigest']: raise AssertionError('ZIP literal disagreement')
            rows.append(row)
    return rows


def execution_case(fmt, name, tag=1, family='execution', branch=None):
    branch = BRANCHES.get(fmt, 0) if branch is None else branch
    key, wrong_key = pub(1), pub(2)
    p2pkh = b'\x76\xa9\x14' + vm.digest('hash160', key) + b'\x88\xac'
    check = push(key) + b'\xac'
    redeem = check
    outer = b'\xa9\x14' + vm.digest('hash160', redeem) + b'\x87'
    multi = b'\x51' + push(key) + push(wrong_key) + b'\x52\xae'
    lock = p2pkh
    output_count = 2
    scripts = [b'', b'']
    locks = [lock, b'\x51']
    sequences = [0xfffffffe, 0xfffffffd]
    sign_code = p2pkh
    if name in ('redeem', 'wrong-outer'):
        locks[0] = outer; sign_code = outer if name == 'wrong-outer' else redeem
    elif name in ('multisig-retry', 'nonzero-dummy'):
        locks[0] = multi; sign_code = multi
    elif name == 'multisig-short':
        locks[0] = b'\x51' + push(wrong_key) + b'\x51\xae'; sign_code = locks[0]
    elif name in ('empty', 'bad-der-before-key', 'invalid-key', 'stack-produced',
                  'two-checks', 'missing-single-false-not', 'missing-single-zip-verify',
                  'wrong-signed-message'):
        locks[0] = check
        if name == 'invalid-key': locks[0] = push(b'\x02') + b'\xac\x91'
        if name == 'bad-der-before-key': locks[0] = push(b'\x02') + b'\xac'
        if name == 'two-checks': locks[0] = push(key) + b'\xad' + check
        if name == 'missing-single-false-not': locks[0] = check + b'\x91'; tag = 3; output_count = 0
        if name == 'missing-single-zip-verify': tag = 3; output_count = 0
        sign_code = locks[0]
    elif name == 'skipped': locks[0] = b'\x00\x63\xac\x68\x51'
    elif name == 'disabled-inactive': locks[0] = b'\x00\x63\xab\x68\x51'
    elif name == 'pushed-separator': locks[0] = b'\x01\xab\x75\x51'
    elif name == 'malformed-push': locks[0] = b'\x4c'
    elif name == 'numeric-limit': locks[0] = b'\x05\x01\x00\x00\x00\x00\x8b'
    elif name == 'stack-limit': locks[0] = b'\x51' * 1001
    elif name == 'cltv-active': locks[0] = b'\x51\xb1'
    elif name == 'cltv-final': locks[0] = b'\x51\xb1'; sequences[0] = 0xffffffff
    elif name == 'no-calls': locks[0] = b'\x51'
    elif name in ('later-input-failure', 'repeated-occurrences'):
        locks = [check, check]; sign_code = check

    unsigned = transaction(fmt, scripts, output_count=output_count, sequences=sequences)
    def signed(index, code, secret=1, signing_tag=tag, signing_branch=branch):
        _, digest, error = raw_digest(fmt, unsigned, index, code, 5000 + index,
                                      signing_tag, signing_branch)
        if error:
            # Missing-SINGLE Sprout cases still need a DER-valid attempted operand.
            return sign(bytes(32), secret, signing_tag)
        return sign(bytes.fromhex(digest), secret, signing_tag)
    signature = signed(0, sign_code, secret=2 if name == 'wrong-signed-message' else 1)
    if name == 'wrong-signed-message':
        # Valid signature by the right key, but over a different transaction message.
        signature = signed(0, sign_code + b'\x51')
    if name in ('p2pkh',) or family == 'mode':
        scripts[0] = push(signature) + push(key)
    elif name in ('redeem', 'wrong-outer'):
        scripts[0] = push(signature) + push(redeem)
    elif name in ('multisig-retry', 'multisig-short', 'nonzero-dummy'):
        scripts[0] = (b'\x51' if name == 'nonzero-dummy' else b'\x00') + push(signature)
    elif name == 'empty': scripts[0] = b'\x00'
    elif name == 'bad-der-before-key': scripts[0] = push(b'\x01')
    elif name == 'invalid-key': scripts[0] = push(signature)
    elif name == 'stack-produced': scripts[0] = push(signature) + b'\x76\x75'
    elif name == 'two-checks': scripts[0] = push(signature) + push(signature)
    elif name in ('missing-single-false-not', 'missing-single-zip-verify', 'wrong-signed-message'):
        scripts[0] = push(signature)
    elif name in ('later-input-failure', 'repeated-occurrences'):
        scripts[0] = push(signature)
        scripts[1] = push(signed(1, check if name == 'repeated-occurrences' else check + b'\x51'))

    raw = transaction(fmt, scripts, output_count=output_count, sequences=sequences)
    previous = [dict(value=5000+i, scriptPubKey=lock.hex()) for i, lock in enumerate(locks)]
    reached = []
    for index, (unlock, locking) in enumerate(zip(scripts, locks)):
        def trial(site, sig, trial_key):
            _, digest, error = raw_digest(fmt, raw, index, bytes.fromhex(site['program']),
                                          previous[index]['value'], sig[-1], branch)
            if error: return None
            return dict(digest=digest, result=verify(bytes.fromhex(digest), sig, trial_key))
        result = vm.expected(dict(id=name, unlock=unlock.hex(), lock=locking.hex(), results=[],
                                  inputIndex=index, outputCount=output_count, lockTime=1,
                                  sequence=sequences[index]), historical_trial=trial)
        reached.append(dict(inputIndex=index, status=result['status'], events=result['events']))
        if result['status'] != 'ok': break
    return dict(id=f'{family}-{fmt}-{tag if family == "mode" else name}',
                family=family, case=str(tag) if family == 'mode' else name,
                format=fmt, raw=raw.hex(), branch=branch, previousOutputs=previous,
                inputs=reached, valid=len(reached) == len(scripts) and reached[-1]['status'] == 'ok')


EXECUTION = ('p2pkh', 'redeem', 'wrong-outer', 'multisig-retry', 'multisig-short',
             'nonzero-dummy', 'empty', 'bad-der-before-key', 'invalid-key', 'stack-produced',
             'skipped', 'disabled-inactive', 'pushed-separator', 'malformed-push',
             'numeric-limit', 'stack-limit', 'cltv-active', 'cltv-final', 'no-calls',
             'two-checks', 'missing-single-false-not', 'missing-single-zip-verify',
             'later-input-failure', 'repeated-occurrences', 'wrong-signed-message')


def cases():
    rows = raw_cases()
    for fmt in FORMATS:
        rows.extend(execution_case(fmt, 'p2pkh', tag, 'mode') for tag in MODES)
        for name in EXECUTION:
            if name == 'missing-single-false-not' and fmt in ('v3', 'v4'): continue
            if name == 'missing-single-zip-verify' and fmt not in ('v3', 'v4'): continue
            rows.append(execution_case(fmt, name))
    later = execution_case('v4', 'p2pkh', branch=0xe9ff75a6)
    later['id'] += '-later-branch'
    rows.append(later)
    return rows
