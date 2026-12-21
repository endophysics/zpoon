"""Independent legacy Script oracle and deterministic distinguishing corpus.

Stacks here are bottom-first. Hashes are computed locally; only ECDSA outcomes
and their 32-byte message are supplied by the test schedule.
"""
from __future__ import annotations

import hashlib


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


def expected(case, historical_trial=None):
    """Run a case; historical_trial supplies the pre-V5 digest and ECDSA result."""
    events = []
    schedule = iter(case['results'])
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
        if historical_trial is not None:
            answer = historical_trial(site, sig, key)
            if answer is None:
                return False
            events.append(dict(kind='verify', **candidate, der=sig[:-1].hex(), tag=tag,
                               digest=answer['digest'], result=answer['result']))
            return answer['result']
        if tag not in (1, 2, 3, 0x81, 0x82, 0x83):
            fail('hashType')
        if tag & 0x1f == 3 and context['inputIndex'] >= context['outputCount']:
            fail('single')
        try:
            answer = next(schedule)
        except StopIteration as exc:
            raise ValueError('missing ECDSA schedule entry') from exc
        if len(bytes.fromhex(answer['digest'])) != 32:
            raise ValueError('ECDSA digest must have 32 bytes')
        events.append(dict(kind='verify', **candidate, der=sig[:-1].hex(), tag=tag,
                           digest=answer['digest'], result=answer['result']))
        return answer['result']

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
    return dict(id=case['id'], status=status, events=events)


def cases():
    rows = []
    def add(id, lock='', unlock='', results=(), **context):
        rows.append(dict(id=id, unlock=unlock, lock=lock, inputIndex=0, outputCount=1,
                         lockTime=0, sequence=0xfffffffe, results=list(results), **{}) | context)

    def push(b):
        n = len(b)
        if n <= 75: return bytes([n]) + b
        if n <= 255: return b'\x4c' + bytes([n]) + b
        return b'\x4d' + n.to_bytes(2, 'little') + b

    def h(b): return b.hex()
    def p2sh(b): return h(b'\xa9\x14' + digest('hash160', b) + b'\x87')
    sig = bytes.fromhex('3006020101020101')
    key = bytes.fromhex('02' + '11' * 32)
    key2 = bytes.fromhex('03' + '22' * 32)
    def answer(n, result): return dict(digest=('%02x' % n) * 32, result=result)

    add('empty-programs')
    add('simple-true', '51')
    add('simple-false', '00')
    add('push-opcode-byte-data', '01ab7551')
    add('nonminimal-push', '4c01015187')
    for opcode, prefix in [('direct', b'\x01'), ('p1', b'\x4c\x01'),
                           ('p2', b'\x4d\x01\x00'), ('p4', b'\x4e\x01\x00\x00\x00')]:
        add('push-' + opcode, h(prefix + b'\x01\x51\x87'))
        add('truncated-' + opcode, h(prefix))
    for op, width in ((0x4c, 1), (0x4d, 2), (0x4e, 4)):
        for size in range(width):
            add(f'truncated-length-{op:02x}-{size}', h(bytes([op]) + bytes(size)))
    add('push-520', h(push(bytes(520)) + b'\x75\x51'))
    add('push-521', h(push(bytes(521)) + b'\x75\x51'))
    add('push-521-skipped', h(b'\x00\x63' + push(bytes(521)) + b'\x68\x51'))
    for size in (0, 1, 75, 76, 255, 256, 520):
        add(f'push-size-{size}', h(push(bytes(size)) + b'\x82' + push(encode(size)) + b'\x87'))
    add('script-10000', h(b'\x61' * 10000))
    add('script-10001', h(b'\x61' * 10001))
    add('opcount-201', h(b'\x61' * 201 + b'\x51'))
    add('opcount-202', h(b'\x61' * 202 + b'\x51'))
    add('stack-1000', h(b'\x51' * 1000))
    add('stack-1001', h(b'\x51' * 1001))
    add('negative-zero', '018091')
    add('numeric-overflow-produced', '04ffffff7f8b51')
    add('numeric-overflow-consumed', '04ffffff7f8b8b')
    add('numeric-nonminimal', '020100519c')
    add('numeric-five-byte', '0501000000008b')
    # EvalScript (libzcash_script 0.2.0, interpreter.cpp:598–611)
    # requires two items *before* constructing the four-byte CScriptNum.
    for name, op, depth in [('pick', '79', '51'), ('roll', '7a', '00')]:
        for label, stack in [('empty', ''), ('singleton', '00'), ('wide-singleton', '050100000000'),
                             ('wide', '51050100000000'), ('negative', '514f'), ('out-of-range', '5151')]:
            add(f'numeric-{name}-{label}', stack + op)
        # [1,2,1] -> [1,2,1] or [2,1]. Check the selected item, its
        # neighbour and whether the original item remains.
        add(f'numeric-{name}-select', '515251' + op + '5188528874' + depth + '87')
    add('alt-resets', '6c', '516b')
    add('alt-roundtrip', '516b6c')
    add('underflow', '75')
    add('unbalanced-if', '5163')
    add('unbalanced-else', '67')
    add('skipped-invalid', '0063ff6851')
    add('skipped-reserved', '0063506851')
    add('skipped-verif', '0063656851')
    add('skipped-disabled', '0063ab6851')
    add('skipped-malformed', '00634c')
    add('skipped-checksig', '0063ac6851')
    add('early-failure-no-hash', '0069a8')
    add('hash-before-malformed', '00a84c')
    for op in range(0xa6, 0xab):
        add(f'hash-{op:02x}', f'00{op:02x}82' + ('0114' if op in (0xa6, 0xa7, 0xa9) else '0120') + '87')
    for op in list(range(0x6b, 0x7e)) + [0x82, 0x87, 0x88, 0x8b, 0x8c, 0x8f, 0x90, 0x91, 0x92, 0x93, 0x94] + list(range(0x9a, 0xa6)):
        add(f'operation-{op:02x}', '515253' + f'{op:02x}' + '7551')
    for op in list(range(0x7e, 0x82)) + list(range(0x83, 0x87)) + [0x8d, 0x8e, 0xab] + list(range(0x95, 0x9a)):
        add(f'disabled-{op:02x}', f'0063{op:02x}6851')
    for op in (0x50, 0x62, 0x89, 0x8a, 0xba, 0xff):
        add(f'reserved-active-{op:02x}', f'{op:02x}')
        add(f'reserved-skipped-{op:02x}', f'0063{op:02x}6851')
    redeem = b'\x51'
    add('p2sh-redeem-true', p2sh(redeem), h(push(redeem)))
    add('p2sh-redeem-false', p2sh(b'\x00'), h(push(b'\x00')))
    add('p2sh-small-integer-is-code', p2sh(b'\x01'), '51')
    add('p2sh-saved-stack', p2sh(b'\x87'), h(push(b'\x02') + push(b'\x02') + push(b'\x87')))
    add('p2sh-outer-false', p2sh(redeem), h(push(b'\x00')))
    add('p2sh-not-push-only', p2sh(redeem), '5151' + h(push(redeem)) + '7c7c')
    add('p2sh-near-template', p2sh(redeem) + '51', h(push(redeem)))
    add('non-p2sh-non-push-only', '51', '5161')
    for id, script, ctx in [
        ('cltv-equal', '51b1', dict(lockTime=1)),
        ('cltv-exceeds', '52b1', dict(lockTime=1)),
        ('cltv-final', '51b1', dict(lockTime=1, sequence=0xffffffff)),
        ('cltv-negative', '4fb1', dict(lockTime=1)),
        ('cltv-type', '51b1', dict(lockTime=500000000)),
        ('cltv-time-equal', h(push(encode(500000000)) + b'\xb1'), dict(lockTime=500000000)),
        ('cltv-five-byte', h(push(encode(0xffffffff)) + b'\xb1'), dict(lockTime=0xffffffff)),
        ('cltv-six-byte', h(push(bytes(6)) + b'\xb1'), dict(lockTime=0xffffffff)),
        ('nop3-not-csv', 'b251', {}),
    ]: add(id, script, **ctx)
    for tag in (1, 2, 3, 0x81, 0x82, 0x83, 4):
        add(f'sighash-{tag:02x}', h(push(sig + bytes([tag])) + push(key) + b'\xac'),
            results=[answer(tag, True)] if tag != 4 else [])
    add('sighash-single-missing', h(push(sig + b'\x03') + push(key) + b'\xac\x91'), outputCount=0)
    add('sighash-bad-key-before-tag', h(push(sig + b'\x04') + push(b'\x02') + b'\xac\x91'))
    add('sighash-last-unlock-byte-different', h(push(key) + b'\xac'),
        h(push(sig + b'\x01') + b'\x61'), results=[answer(1, True)])
    add('checksig-empty', h(b'\x00' + push(key) + b'\xac\x91'))
    add('checksig-bad-der-fatal-not', h(push(b'\x01') + push(key) + b'\xac\x91'))
    add('checksig-false-not', h(push(sig + b'\x01') + push(key) + b'\xac\x91'), results=[answer(1, False)])
    add('checksigverify-true', h(push(sig + b'\x01') + push(key) + b'\xad\x51'), results=[answer(1, True)])
    add('checksigverify-false', h(push(sig + b'\x01') + push(key) + b'\xad\x51'), results=[answer(1, False)])
    for name, bad in [('negative-r', '300602018002010101'), ('zero-r-length', '3005020002010101'),
                      ('excess-r-padding', '30070202000102010101'), ('negative-s', '300602010102018001'),
                      ('length', '300702010102010101')]:
        add('der-' + name, h(push(bytes.fromhex(bad)) + push(key) + b'\xac\x91'))
    for prefix, length in ((2, 33), (3, 33), (4, 65), (6, 65), (7, 65), (5, 65), (2, 32)):
        k = bytes([prefix]) + bytes(length - 1)
        valid = (prefix in (2, 3) and length == 33) or (prefix in (4, 6, 7) and length == 65)
        add(f'key-{prefix:02x}-{length}', h(push(sig + b'\x01') + push(k) + b'\xac\x91'),
            results=[answer(2, False)] if valid else [])
    s = push(sig + b'\x01')
    add('multisig-zero', '510000ae')
    add('multisig-missing-dummy', '0000ae')
    add('multisig-missing-dummy-before-trial', h(s + b'\x51' + push(key) + b'\x51\xae'))
    add('multisig-nonzero-dummy', '510000ae')
    add('multisig-extra-key-cost', h(b'\x61' * 200 + b'\x00' + push(key) + b'\x51\xae'))
    add('multisig-ordered-false-true', h(b'\x00' + s + b'\x51' + push(key) + push(key2) + b'\x52\xae'),
        results=[answer(1, False), answer(2, True)])
    add('multisig-short-circuit', h(b'\x00' + s + s + b'\x52' + push(key) + push(key2) + b'\x52\xae\x91'),
        results=[answer(1, False)])
    add('multisig-repeated-signatures', h(b'\x00' + s + s + b'\x52' + push(key) + push(key2) + b'\x52\xae'),
        results=[answer(1, True), answer(2, True)])
    add('multisig-verify', h(b'\x00' + s + b'\x51' + push(key) + b'\x51\xaf\x51'), results=[answer(1, True)])
    add('multisig-key-count', '4fae')
    add('multisig-signature-count', '5100ae')
    add('two-signature-operations', h(s + push(key) + b'\xad' + s + push(key2) + b'\xac'),
        results=[answer(1, True), answer(2, True)])
    return rows


def families():
    ids = [row['id'] for row in cases()]
    def select(*prefixes): return [id for id in ids if id.startswith(prefixes)]
    return {
        'framing_push_limits': select('empty-', 'simple-', 'push-', 'truncated-', 'nonminimal-push', 'script-', 'opcount-', 'stack-'),
        'numeric_stack': select('numeric-', 'negative-zero', 'alt-', 'underflow', 'operation-'),
        'control_disabled': select('unbalanced-', 'skipped-', 'disabled-', 'reserved-', 'early-failure'),
        'hash_verify': select('hash-', 'checksigverify-', 'early-failure'),
        'phases_p2sh': select('p2sh-', 'non-p2sh-', 'alt-resets'),
        'cltv': select('cltv-', 'nop3-'),
        'signature_der_keys': select('checksig-', 'checksigverify-', 'der-', 'key-'),
        'multisignature': select('multisig-', 'two-signature-'),
        'digest_modes': select('sighash-'),
        'coupled_mutations': ['p2sh-saved-stack', 'p2sh-redeem-false', 'p2sh-small-integer-is-code',
                              'checksig-false-not', 'cltv-exceeds', 'sighash-last-unlock-byte-different',
                              'multisig-ordered-false-true', 'skipped-disabled'],
    }
