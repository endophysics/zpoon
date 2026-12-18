"""Independent V7 legacy execution oracle over typed resolved-coin requests."""
from __future__ import annotations

import hashlib
import hmac
from copy import deepcopy

import typed_coin_reference as coins

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
EPOCH = 0x42e13092


def point(a, b):
    if a is None: return b
    if b is None: return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0: return None
    slope = (3*x*x*pow(2*y, -1, P) if a == b else
             (v-y)*pow((u-x) % P, -1, P)) % P
    z = (slope*slope-x-u) % P
    return z, (slope*(x-z)-y) % P


def multiply(k, base=G):
    result = None
    while k:
        if k & 1: result = point(result, base)
        base = point(base, base)
        k >>= 1
    return result


def test_scalar(label):
    """Public deterministic fixture material; never suitable for real funds."""
    return int.from_bytes(hashlib.sha256(b'zpoon-v7-legacy-test:' + label.encode()).digest(), 'big') % (N-1) + 1


def public_key(label):
    x, y = multiply(test_scalar(label))
    return bytes([2 + (y & 1)]) + x.to_bytes(32, 'big')


def _integer(x):
    b = x.to_bytes((x.bit_length()+7)//8 or 1, 'big')
    if b[0] & 128: b = b'\0' + b
    return b'\x02' + bytes([len(b)]) + b


def sign(message, label='a', high=False):
    secret = test_scalar(label)
    key = secret.to_bytes(32, 'big')
    h = (int.from_bytes(message, 'big') % N).to_bytes(32, 'big')
    k, v = bytes(32), b'\1'*32
    k = hmac.new(k, v+b'\0'+key+h, hashlib.sha256).digest()
    v = hmac.new(k, v, hashlib.sha256).digest()
    k = hmac.new(k, v+b'\1'+key+h, hashlib.sha256).digest()
    v = hmac.new(k, v, hashlib.sha256).digest()
    while True:
        v = hmac.new(k, v, hashlib.sha256).digest()
        nonce = int.from_bytes(v, 'big')
        if 1 <= nonce < N:
            r = multiply(nonce)[0] % N
            s = (pow(nonce, -1, N)*(int.from_bytes(message, 'big')+r*secret)) % N
            if r and s:
                s = max(s, N-s) if high else min(s, N-s)
                body = _integer(r)+_integer(s)
                return b'\x30'+bytes([len(body)])+body+b'\x01'
        k = hmac.new(k, v+b'\0', hashlib.sha256).digest()
        v = hmac.new(k, v, hashlib.sha256).digest()


def verify(key, sig, message):
    try:
        if len(key) == 33 and key[0] in (2, 3):
            x = int.from_bytes(key[1:], 'big')
            if x >= P: return False
            y = pow((x*x*x+7) % P, (P+1)//4, P)
            if y*y % P != (x*x*x+7) % P: return False
            if y % 2 != key[0] % 2: y = P-y
        elif len(key) == 65 and key[0] in (4, 6, 7):
            x, y = int.from_bytes(key[1:33], 'big'), int.from_bytes(key[33:], 'big')
            if x >= P or y >= P or y*y % P != (x*x*x+7) % P: return False
            if key[0] in (6, 7) and y % 2 != key[0] % 2: return False
        else: return False
        rlen = sig[3]
        r = int.from_bytes(sig[4:4+rlen], 'big')
        s = int.from_bytes(sig[6+rlen:], 'big')
        if not (0 < r < N and 0 < s < N): return False
        w = pow(s, -1, N)
        z = int.from_bytes(message, 'big')
        result = point(multiply((z*w) % N), multiply((r*w) % N, (x, y)))
        return result is not None and result[0] % N == r
    except (ValueError, IndexError):
        return False


class Failure(Exception):
    pass


def fail(reason):
    raise Failure(reason)


def number(v, limit=4):
    if len(v) > limit:
        fail('numeric')
    if not v:
        return 0
    n = int.from_bytes(v, 'little')
    sign = 0x80 << (8 * (len(v) - 1))
    return -(n & ~sign) if n & sign else n


def encode(n):
    n = int(n)
    if n == 0:
        return b''
    negative = n < 0
    n = abs(n)
    b = bytearray(n.to_bytes((n.bit_length() + 7) // 8, 'little'))
    if b[-1] & 128:
        b.append(0x80 if negative else 0)
    elif negative:
        b[-1] |= 128
    return bytes(b)


def truth(v):
    return any(x != 0 and not (i == len(v) - 1 and x == 128)
               for i, x in enumerate(v))


def digest(algorithm, data):
    if algorithm == 'hash160':
        return hashlib.new('ripemd160', hashlib.sha256(data).digest()).digest()
    if algorithm == 'hash256':
        return hashlib.sha256(hashlib.sha256(data).digest()).digest()
    return hashlib.new(algorithm, data).digest()


def valid_der(s):
    # Includes the sighash suffix, as in BIP 66's IsValidSignatureEncoding.
    if not 9 <= len(s) <= 73 or s[0] != 0x30 or s[1] != len(s) - 3:
        return False
    if s[2] != 2 or not s[3]:
        return False
    rlen = s[3]
    if 5 + rlen >= len(s) or s[4] & 128:
        return False
    if rlen > 1 and s[4] == 0 and not s[5] & 128:
        return False
    pos = 4 + rlen
    if s[pos] != 2 or not s[pos + 1]:
        return False
    slen = s[pos + 1]
    if rlen + slen + 7 != len(s) or s[pos + 2] & 128:
        return False
    return not (slen > 1 and s[pos + 2] == 0 and not s[pos + 3] & 128)


def instructions(program):
    pc = ordinal = 0
    while pc < len(program):
        start = pc
        op = program[pc]
        pc += 1
        data = None
        if op <= 0x4e:
            if op < 0x4c:
                count = op
            else:
                width = (1, 2, 4)[op - 0x4c]
                if pc + width > len(program):
                    fail('malformed')
                count = int.from_bytes(program[pc:pc + width], 'little')
                pc += width
            if pc + count > len(program):
                fail('malformed')
            data = program[pc:pc + count]
            pc += count
        yield start, ordinal, op, data
        ordinal += 1


def push_only(program):
    try:
        return all(op <= 0x60 for _, _, op, _ in instructions(program))
    except Failure:
        return False


def execute(case):
    events = []
    stack = []
    context = case
    disabled = set(range(0x7e, 0x82)) | set(range(0x83, 0x87)) | {0x8d, 0x8e, 0xab} | set(range(0x95, 0x9a))

    def need(n, s=stack):
        if len(s) < n:
            fail('underflow')

    def trial(site, sig, key, si, ki):
        candidate = dict(site, signatureIndex=si, keyIndex=ki, operand=sig.hex(), key=key.hex())
        events.append(dict(kind='attempt', **candidate))
        if sig and not valid_der(sig):
            fail('der')
        if not sig or not ((len(key) == 33 and key[0] in (2, 3)) or
                           (len(key) == 65 and key[0] in (4, 6, 7))):
            return False
        tag = sig[-1]
        answer = verify(key, sig[:-1], bytes.fromhex(context['message']))
        events.append(dict(kind='verify', **candidate, der=sig[:-1].hex(), tag=tag,
                           digest=context['message'], result=answer))
        return answer

    def run(program, phase):
        if len(program) > 10000:
            fail('scriptSize')
        alt, conditions = [], []
        count = 0
        for pc, ordinal, op, data in instructions(program):
            site = dict(phase=phase, program=program.hex(), pc=pc, opcode=op, ordinal=ordinal)
            if data is not None and len(data) > 520:
                fail('elementSize')
            if op > 0x60:
                count += 1
                if count > 201:
                    fail('opCount')
            if op in disabled:
                fail('disabled')
            active = all(conditions)
            if data is not None and active:
                stack.append(data)
            elif op in (0x63, 0x64):
                if active:
                    if not stack:
                        fail('conditional')
                    value = truth(stack.pop())
                    conditions.append(not value if op == 0x64 else value)
                else:
                    conditions.append(False)
            elif op in (0x65, 0x66):
                fail('invalid')
            elif op == 0x67:
                if not conditions:
                    fail('conditional')
                conditions[-1] = not conditions[-1]
            elif op == 0x68:
                if not conditions:
                    fail('conditional')
                conditions.pop()
            elif not active:
                pass
            elif op == 0x4f or 0x51 <= op <= 0x60:
                stack.append(encode(-1 if op == 0x4f else op - 0x50))
            elif op in (0x61, 0xb0) or 0xb2 <= op <= 0xb9:
                pass
            elif op == 0xb1:
                need(1)
                n = number(stack[-1], 5)
                lock = context['lockTime']
                if n < 0 or (n < 500000000) != (lock < 500000000) or n > lock or context['sequence'] == 0xffffffff:
                    fail('lockTime')
            elif op == 0x69:
                need(1)
                if not truth(stack.pop()):
                    fail('verify')
            elif op == 0x6a:
                fail('returned')
            elif op == 0x6b:
                need(1); alt.append(stack.pop())
            elif op == 0x6c:
                need(1, alt); stack.append(alt.pop())
            elif op == 0x6d:
                need(2); del stack[-2:]
            elif op in (0x6e, 0x6f):
                n = 2 if op == 0x6e else 3
                need(n); stack.extend(stack[-n:])
            elif op == 0x70:
                need(4); stack.extend(stack[-4:-2])
            elif op == 0x71:
                need(6); stack[-6:] = stack[-4:] + stack[-6:-4]
            elif op == 0x72:
                need(4); stack[-4:] = stack[-2:] + stack[-4:-2]
            elif op == 0x73:
                need(1)
                if truth(stack[-1]): stack.append(stack[-1])
            elif op == 0x74:
                stack.append(encode(len(stack)))
            elif op == 0x75:
                need(1); stack.pop()
            elif op == 0x76:
                need(1); stack.append(stack[-1])
            elif op == 0x77:
                need(2); del stack[-2]
            elif op == 0x78:
                need(2); stack.append(stack[-2])
            elif op in (0x79, 0x7a):
                need(2); n = number(stack.pop())
                if n < 0 or n >= len(stack): fail('underflow')
                v = stack[-n - 1]
                if op == 0x7a: del stack[-n - 1]
                stack.append(v)
            elif op == 0x7b:
                need(3); stack.append(stack.pop(-3))
            elif op == 0x7c:
                need(2); stack[-2], stack[-1] = stack[-1], stack[-2]
            elif op == 0x7d:
                need(2); stack.insert(len(stack) - 2, stack[-1])
            elif op == 0x82:
                need(1); stack.append(encode(len(stack[-1])))
            elif op in (0x87, 0x88):
                need(2); b, a = stack.pop(), stack.pop(); equal = a == b
                if op == 0x88:
                    if not equal: fail('verify')
                else: stack.append(encode(equal))
            elif op in (0x8b, 0x8c, 0x8f, 0x90, 0x91, 0x92):
                need(1); a = number(stack.pop())
                value = {0x8b: lambda: a + 1, 0x8c: lambda: a - 1, 0x8f: lambda: -a,
                         0x90: lambda: abs(a), 0x91: lambda: a == 0, 0x92: lambda: a != 0}[op]()
                stack.append(encode(value))
            elif op in (0x93, 0x94, *range(0x9a, 0xa5)):
                need(2); b, a = number(stack.pop()), number(stack.pop())
                value = {0x93: lambda: a+b, 0x94: lambda: a-b, 0x9a: lambda: bool(a) and bool(b),
                         0x9b: lambda: bool(a) or bool(b), 0x9c: lambda: a == b, 0x9d: lambda: a == b,
                         0x9e: lambda: a != b, 0x9f: lambda: a < b, 0xa0: lambda: a > b,
                         0xa1: lambda: a <= b, 0xa2: lambda: a >= b, 0xa3: lambda: min(a,b),
                         0xa4: lambda: max(a,b)}[op]()
                if op == 0x9d:
                    if not value: fail('verify')
                else: stack.append(encode(value))
            elif op == 0xa5:
                need(3); hi, lo, x = number(stack.pop()), number(stack.pop()), number(stack.pop())
                stack.append(encode(lo <= x < hi))
            elif 0xa6 <= op <= 0xaa:
                need(1); value = stack.pop()
                alg = ('ripemd160', 'sha1', 'sha256', 'hash160', 'hash256')[op - 0xa6]
                result = digest(alg, value)
                events.append(dict(kind='hash', **site, algorithm=alg, input=value.hex(), output=result.hex()))
                stack.append(result)
            elif op in (0xac, 0xad):
                need(2); key, sig = stack.pop(), stack.pop()
                if sig and sig[-1] != 1: fail('hashType')
                ok = trial(site, sig, key, 0, 0)
                if op == 0xad:
                    if not ok: fail('verify')
                else: stack.append(encode(ok))
            elif op in (0xae, 0xaf):
                need(1); keys = number(stack[-1])
                if not 0 <= keys <= 20: fail('keyCount')
                count += keys
                if count > 201: fail('opCount')
                need(keys + 2)
                sigs = number(stack[-keys - 2])
                if not 0 <= sigs <= keys: fail('signatureCount')
                # C++'s final ++i reserves the historical extra item before search.
                need(keys + sigs + 3)
                key_values = list(reversed(stack[-keys-1:-1])) if keys else []
                sig_values = list(reversed(stack[-keys-sigs-2:-keys-2])) if sigs else []
                if any(sig and sig[-1] != 1 for sig in sig_values): fail('hashType')
                si = ki = 0
                while si < sigs and sigs - si <= keys - ki:
                    if trial(site, sig_values[si], key_values[ki], si, ki): si += 1
                    ki += 1
                ok = si == sigs
                del stack[-(keys + sigs + 3):]
                if op == 0xaf:
                    if not ok: fail('verify')
                else: stack.append(encode(ok))
            else:
                fail('invalid')
            if len(stack) + len(alt) > 1000:
                fail('stackSize')
        if conditions:
            fail('conditional')

    try:
        unlock, lock = bytes.fromhex(case['unlock']), bytes.fromhex(case['lock'])
        run(unlock, 'unlock')
        saved = stack.copy()
        run(lock, 'lock')
        if not stack or not truth(stack[-1]): fail('falseTop')
        if len(lock) == 23 and lock[:2] == b'\xa9\x14' and lock[-1] == 0x87:
            if not push_only(unlock): fail('pushOnly')
            stack[:] = saved
            if not stack: fail('underflow')
            redeem = stack.pop()
            run(redeem, 'redeem')
            if not stack or not truth(stack[-1]): fail('falseTop')
        status = 'ok'
    except Failure as error:
        status = str(error)
    return dict(status=status, events=events)


def expected(request):
    q = deepcopy(request)
    try:
        coins._transport(q)
    except (coins.fees.Invalid, KeyError, TypeError, ValueError):
        return {'error': 'transport'}
    for tx in q['transactions']:
        tx['selection'] = None
    parent = {'context':deepcopy(q['context']), 'balances':deepcopy(q['balances']),
              'reserve':q['reserve'], 'entries':deepcopy(q['entries'])}
    if int(q['epoch']) != EPOCH:
        return {'id':q['id'], 'parent':parent, 'error':'epoch'}
    proposal = coins.expected(q)
    if 'error' in proposal:
        return proposal
    coverage = []
    for tx, row in zip(q['transactions'], proposal['rows']):
        if row['version'] != '7':
            continue
        _, _, _, _, _, tr = coins._frame(q, tx)
        if tr is None: continue
        signatures = {s['index']:s['digest'] for s in row['signing']['signatures']
                      if s['kind'] == 'legacy'}
        legacy = [c for c in row['spent'] if c['kind'] == 'legacy']
        for index, (source, coin) in enumerate(zip(tr['inputs'], legacy)):
            locktime = 0 if tr['lockTime'] is None else int(tr['lockTime'][0])
            case = {'unlock':source['auth']['scriptSig'][2], 'lock':coin['script'],
                    'lockTime':locktime, 'sequence':int(source['sequence'][0]),
                    'inputIndex':index, 'outputCount':len(tr['outputs']),
                    'message':signatures[index]}
            result = execute(case)
            record = {'occurrence':int(tx['ordinal']), 'index':index,
                      'unlock':case['unlock'], 'lock':case['lock'],
                      'lockTime':locktime, 'sequence':case['sequence'],
                      'message':case['message'], 'events':result['events'],
                      'outcome':result['status']}
            coverage.append(record)
            if result['status'] != 'ok':
                return {'id':q['id'], 'parent':parent, 'error':'script', 'attempts':coverage}
    return {'id':q['id'], 'parent':parent, 'scope':'conditional-legacy',
            'proposal':proposal, 'coverage':coverage}


