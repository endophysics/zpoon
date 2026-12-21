#!/usr/bin/env python3
"""Original-header Equihash verifier. JSONL requests are echoed in replies.

Input: {"job": integer, "raw": hex header, "n": 48|200, "k": 5|9}.
Output: {"request": input, "valid": bool} or {"request": input, "error": text}.
This service verifies only Equihash; header hashing, target and context belong
in the Lean caller. Errors are capability/transport errors, not invalid proofs.
"""
import hashlib
import json
import sys


def solution_from_header(raw):
    if len(raw) < 141:
        return None
    tag = raw[140]
    if tag < 253:
        size, start = tag, 141
    else:
        width = {253: 2, 254: 4, 255: 8}[tag]
        start = 141 + width
        if len(raw) < start:
            return None
        size = int.from_bytes(raw[141:start], 'little')
        if size < {253: 253, 254: 65536, 255: 4294967296}[tag]:
            return None
    if len(raw) != start + size:
        return None
    return raw[start:]


def verify(raw, n, k):
    solution = solution_from_header(raw)
    width = n // (k + 1)
    index_width = width + 1
    count = 1 << k
    if solution is None or len(solution) * 8 != count * index_width:
        return False
    packed = int.from_bytes(solution, 'big')
    mask = (1 << index_width) - 1
    indices = [(packed >> (index_width * (count - i - 1))) & mask for i in range(count)]
    if len(set(indices)) != count:
        return False
    per_hash = 512 // n
    personalization = b'ZcashPoW' + n.to_bytes(4, 'little') + k.to_bytes(4, 'little')
    base = hashlib.blake2b(digest_size=per_hash * n // 8, person=personalization)
    base.update(raw[:108])
    base.update(raw[108:140])
    cache = {}
    rows = []
    for index in indices:
        group, offset = divmod(index, per_hash)
        if group not in cache:
            h = base.copy()
            h.update(group.to_bytes(4, 'little'))
            cache[group] = h.digest()
        chunk = cache[group][offset * (n // 8):(offset + 1) * (n // 8)]
        rows.append((int.from_bytes(chunk, 'big'), (index,)))
    remaining = n
    while len(rows) > 1:
        combined = []
        for left, right in zip(rows[::2], rows[1::2]):
            a, ai = left
            b, bi = right
            if ai[0] >= bi[0] or a >> (remaining - width) != b >> (remaining - width):
                return False
            combined.append(((a ^ b) & ((1 << (remaining - width)) - 1), ai + bi))
        rows = combined
        remaining -= width
    return rows[0][0] == 0


def handle(request):
    try:
        if not isinstance(request, dict) or set(request) != {'job', 'raw', 'n', 'k'}:
            raise ValueError('expected exactly job, raw, n, k')
        if type(request['job']) is not int or request['job'] < 0:
            raise ValueError('invalid job')
        if (request['n'], request['k']) not in ((48, 5), (200, 9)):
            raise ValueError('unsupported Equihash parameters')
        if not isinstance(request['raw'], str):
            raise ValueError('raw must be hex')
        raw = bytes.fromhex(request['raw'])
        return {'request': request, 'valid': verify(raw, request['n'], request['k'])}
    except (ValueError, TypeError, OverflowError) as exc:
        return {'request': request, 'error': str(exc)}


def main():
    for line in sys.stdin:
        try:
            request = json.loads(line)
            result = handle(request)
        except json.JSONDecodeError as exc:
            result = {'error': str(exc)}
        print(json.dumps(result, separators=(',', ':')), flush=True)


if __name__ == '__main__':
    main()
