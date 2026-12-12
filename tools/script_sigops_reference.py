"""Finite Script component oracle; no candidate parsing or counting code is imported.

The scanner models zcashd CScript::GetOp2 and GetSigOpCount, not interpreter
acceptance.  Native observations are supplied separately by the caller.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess

P2SH = bytes.fromhex('a914' + '00' * 20 + '87')


def scan(script: bytes):
    instructions = []
    cursor = 0
    while cursor < len(script):
        start = cursor
        op = script[cursor]
        cursor += 1
        width = {0x4c: 1, 0x4d: 2, 0x4e: 4}.get(op, 0)
        if cursor + width > len(script):
            return instructions, start, False
        size = op if op <= 75 else int.from_bytes(script[cursor:cursor + width], 'little')
        cursor += width
        payload = cursor
        if size > len(script) - cursor:
            return instructions, start, False
        cursor += size
        instructions.append(dict(opcode=op, start=start, stop=cursor,
                                 payloadStart=payload, payloadStop=cursor))
    return instructions, cursor, True


def count(script: bytes, accurate: bool):
    instructions, _, _ = scan(script)
    total, previous = 0, None
    for ins in instructions:
        op = ins['opcode']
        if op in (0xac, 0xad):
            total += 1
        elif op in (0xae, 0xaf):
            total += previous - 0x50 if accurate and previous is not None and 0x51 <= previous <= 0x60 else 20
        previous = op
    return total


def redeem(unlock: bytes, lock: bytes):
    if len(lock) != 23 or lock[:2] != b'\xa9\x14' or lock[-1] != 0x87:
        return None
    instructions, _, complete = scan(unlock)
    if not complete or not instructions or any(i['opcode'] > 0x60 for i in instructions):
        return None
    last = instructions[-1]
    start, stop = last['payloadStart'], last['payloadStop']
    return dict(start=start, stop=stop, count=count(unlock[start:stop], True))


def expected(case):
    script, lock = bytes.fromhex(case['script']), bytes.fromhex(case['lock'])
    instructions, cursor, complete = scan(script)
    return dict(id=case['id'], instructions=instructions, cursor=cursor, complete=complete,
                legacy=count(script, False), accurate=count(script, True), redeem=redeem(script, lock))


def cases():
    rows = []
    def add(id, script, lock=P2SH):
        rows.append(dict(id=id, script=script.hex(), lock=lock.hex()))
    add('empty', b'')
    add('all-sigops', bytes.fromhex('acadaeaf'))
    add('pushed-sigops', bytes.fromhex('04acadaeaf'))
    add('unexecuted-branch', bytes.fromhex('0063ac67ae68'))
    add('accurate-small', bytes.fromhex('53ae'))
    add('accurate-max', bytes.fromhex('60af'))
    add('nonminimal-numeric', bytes.fromhex('0103ae'))
    add('malformed-prefix', bytes.fromhex('ac4d0100'))
    add('malformed-pushdata1-length', bytes.fromhex('ac4c'))
    add('malformed-pushdata2-length0', bytes.fromhex('ac4d'))
    add('malformed-pushdata2-length1', bytes.fromhex('ac4d01'))
    for n in range(4):
        add(f'malformed-pushdata4-length{n}', bytes.fromhex('ac4e') + b'\x00' * n)
    add('huge-declared', bytes.fromhex('ac4effffffff'))
    add('direct-overrun', bytes.fromhex('ac02ac'))
    add('zero', b'\x00')
    add('direct', bytes.fromhex('01ac'))
    add('direct-max', b'\x4b' + b'\xac' * 75)
    add('pushdata1-zero', bytes.fromhex('4c00'))
    add('pushdata1-boundary', b'\x4c\x4c' + b'\xac' * 76)
    add('pushdata1-max', b'\x4c\xff' + b'\xac' * 255)
    add('pushdata2-boundary', b'\x4d\x00\x01' + b'\xac' * 256)
    add('pushdata4', bytes.fromhex('4e01000000ac'))
    add('nested-redeem', bytes.fromhex('0301acac'))
    add('small-negative', b'\x4f')
    add('reserved-final', b'\x50')
    add('small-final', b'\x51')
    add('reserved-before-redeem', bytes.fromhex('5001ac'))
    add('over-520-redeem', bytes.fromhex('4d0902') + b'\xac' * 521)
    add('nonpush', bytes.fromhex('01ac61'))
    add('not-p2sh', bytes.fromhex('01ac'), P2SH[:-1])
    add('near-p2sh-pushdata', bytes.fromhex('01ac'), b'\xa9\x4c\x14' + bytes(20) + b'\x87')
    add('near-p2sh-tail', bytes.fromhex('01ac'), P2SH[:-1] + b'\x88')
    add('near-p2sh-extra', bytes.fromhex('01ac'), P2SH + b'\x00')
    add('redeem-multisig', bytes.fromhex('0253ae'))
    return rows


# Frozen IDs prevent accidental omission or replacement by a duplicate.
REQUIRED_IDS = frozenset('empty all-sigops pushed-sigops unexecuted-branch accurate-small accurate-max nonminimal-numeric malformed-prefix malformed-pushdata1-length malformed-pushdata2-length0 malformed-pushdata2-length1 malformed-pushdata4-length0 malformed-pushdata4-length1 malformed-pushdata4-length2 malformed-pushdata4-length3 huge-declared direct-overrun zero direct direct-max pushdata1-zero pushdata1-boundary pushdata1-max pushdata2-boundary pushdata4 nested-redeem small-negative reserved-final small-final reserved-before-redeem over-520-redeem nonpush not-p2sh near-p2sh-pushdata near-p2sh-tail near-p2sh-extra redeem-multisig'.split())
INPUT_SHA256 = '18901b0c1b5006da3322fe5f41d81cb9e41a94472e8c9b7d226160cfaaa02dea'


def check_inventory(rows):
    ids = [r['id'] for r in rows]
    if len(ids) != len(set(ids)) or set(ids) != REQUIRED_IDS:
        raise AssertionError('component case inventory missing, duplicate, or substituted IDs')
    encoded = json.dumps(rows, sort_keys=True, separators=(',', ':')).encode()
    if hashlib.sha256(encoded).hexdigest() != INPUT_SHA256:
        raise AssertionError('component input identity changed')


def check_candidate(rows, observations):
    check_inventory(rows)
    ids = [r.get('id') for r in observations]
    if len(ids) != len(set(ids)) or set(ids) != REQUIRED_IDS:
        raise AssertionError('candidate observations missing, duplicate, or substituted IDs')
    actual = {r['id']: r for r in observations}
    for case in rows:
        want = expected(case)
        if actual[case['id']] != want:
            raise AssertionError(f"{case['id']}: expected {want!r}, observed {actual[case['id']]!r}")


def check_native(rows, observations):
    check_inventory(rows)
    ids = [r.get('id') for r in observations]
    if len(ids) != len(set(ids)) or set(ids) != REQUIRED_IDS:
        raise AssertionError('native observations missing, duplicate, or substituted IDs')
    actual = {r['id']: r for r in observations}
    # Zebra's typed extractor rejects reserved and >520-byte pushes on invalid
    # supplied spends, whereas zcashd GetOp2 accepts them. Not interpreter claims.
    differences = {'reserved-before-redeem', 'over-520-redeem'}
    for case in rows:
        row, want = actual[case['id']], expected(case)
        if row['legacy_error'] is not None or row['legacy'] != want['legacy']:
            raise AssertionError(f"native legacy mismatch: {case['id']}: {row!r}")
        p2sh_count = (want['redeem'] or {}).get('count', 0)
        if case['id'] in differences:
            if row['p2sh'] != 0 or p2sh_count == 0:
                raise AssertionError(f"native discrepancy changed: {case['id']}: {row!r}")
        elif row['p2sh'] != p2sh_count:
            raise AssertionError(f"native P2SH mismatch: {case['id']}: {row!r} expected {p2sh_count}")


def run(command, rows):
    process = subprocess.run(command, input=json.dumps(rows), text=True, capture_output=True, check=True, timeout=30)
    return json.loads(process.stdout)


def verify(probe, native):
    """Run both binaries and return self-contained, validated component evidence."""
    rows = cases()
    evidence = {
        'input_sha256': INPUT_SHA256,
        'cases': rows,
        'expected': [expected(row) for row in rows],
        'candidate': run([str(probe)], rows),
        'native': run([str(native)], rows),
    }
    check_evidence(evidence)
    return evidence


def check_evidence(evidence):
    """Reject missing, substituted, duplicated, or altered component evidence."""
    if set(evidence) != {'input_sha256', 'cases', 'expected', 'candidate', 'native'}:
        raise AssertionError('component evidence fields changed')
    if evidence['input_sha256'] != INPUT_SHA256:
        raise AssertionError('component input digest changed')
    rows = evidence['cases']
    check_inventory(rows)
    if evidence['expected'] != [expected(row) for row in rows]:
        raise AssertionError('independent expected results changed')
    check_candidate(rows, evidence['candidate'])
    check_native(rows, evidence['native'])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--probe', required=True, help='Lean component executable')
    parser.add_argument('--native', required=True, help='production helper observation executable')
    args = parser.parse_args()
    evidence = verify(args.probe, args.native)
    print(json.dumps(evidence, sort_keys=True))


if __name__ == '__main__':
    main()
