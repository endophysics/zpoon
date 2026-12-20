"""Deterministic mathematical controls; these are not authorization witnesses."""
import json
from hashlib import blake2b
from pathlib import Path
import sys
from unittest.mock import patch

import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import sapling_recovery_reference as ref
from ironwood_recovery_reference import _block
from sapling_reference import IDENTITY, R, add, encode, scale

GOLDEN = Path(__file__).resolve().parents[1] / 'fixtures/golden/sapling-recovery-model.json'
GENUINE = GOLDEN.with_name('sapling-recovery-nu7-h412.json')
SCOPE = dict(raw_sha256='42' * 32, branch_id=0xc2d6d0b4, format=5, output_index=0, start=200)


def encrypt(key, plaintext):
    """Independent AEAD encryption, with empty AAD and zero IETF nonce."""
    nonce = bytes(12)
    stream = b''.join(_block(key, i + 1, nonce) for i in range((len(plaintext) + 63) // 64))
    body = bytes(a ^ b for a, b in zip(plaintext, stream))
    polykey = _block(key, 0, nonce)[:32]
    r = int.from_bytes(polykey[:16], 'little') & 0x0ffffffc0ffffffc0ffffffc0fffffff
    s = int.from_bytes(polykey[16:], 'little')
    msg = body + bytes(-len(body) % 16) + bytes(8) + len(body).to_bytes(8, 'little')
    acc = 0
    for at in range(0, len(msg), 16):
        acc = (acc + int.from_bytes(msg[at:at+16] + b'\x01', 'little')) * r % (2**130 - 5)
    return body + ((acc + s) % 2**128).to_bytes(16, 'little')


def h(person, data, size):
    return blake2b(data, person=person, digest_size=size).digest()


def make_output(*, value=0, version=2, seed=bytes(range(32)), diversifier=None,
                outgoing_esk=None, pkd_override=None, wrong_commit=False,
                wrong_epk=False, epk_alias=False, agreement_cofactor=8, public_cofactor=1,
                esk_tag=5, rcm_tag=4, ovk=bytes(32), truncated_ock=False, truncated_kdf=False):
    if diversifier is None:
        diversifier = next(i.to_bytes(11, 'little') for i in range(100) if ref.diversify(i.to_bytes(11, 'little')) is not None)
    g = ref.diversify(diversifier)
    # Invalid-diversifier controls need a valid point to build earlier stages.
    base = g or ref.diversify(bytes(11)) or next(ref.diversify(i.to_bytes(11, 'little')) for i in range(1, 100) if ref.diversify(i.to_bytes(11, 'little')))
    pk = scale(base, 19)
    pkd = bytes.fromhex(encode(pk)) if pkd_override is None else pkd_override
    esk = int.from_bytes(h(b'Zcash_ExpandSeed', seed + bytes([esk_tag]), 64), 'little') % R
    rcm = int.from_bytes(h(b'Zcash_ExpandSeed', seed + bytes([rcm_tag]), 64), 'little') % R
    epk = bytes.fromhex(encode(scale(base, esk * public_cofactor)))
    if wrong_epk:
        epk = bytes.fromhex(encode(scale(base, esk + 1)))
    if epk_alias:
        from sapling_reference import Q
        n = int.from_bytes(epk, 'little')
        y = (n & ((1 << 255) - 1)) + Q
        assert y < 1 << 255
        epk = (y | (n & (1 << 255))).to_bytes(32, 'little')
    cmu = ref.commitment(rcm, bytes.fromhex(encode(base)), pkd, value)
    if wrong_commit:
        cmu = bytes([cmu[0] ^ 1]) + cmu[1:]
    cv = bytes(range(32))
    # Only valid pkd controls need a decryptable note; invalid point rejects first.
    shared = bytes.fromhex(encode(scale(pk, agreement_cofactor * esk)))
    key = h(b'Zcash_SaplingKDF', shared + epk, 64 if truncated_kdf else 32)[:32]
    plain = bytes([version]) + diversifier + value.to_bytes(8, 'little') + seed + bytes(range(256))*2
    enc = encrypt(key, plain)
    ock = h(b'Zcash_Derive_ock', ovk + cv + cmu + epk, 64 if truncated_ock else 32)[:32]
    out = encrypt(ock, pkd + (esk if outgoing_esk is None else outgoing_esk).to_bytes(32, 'little'))
    return cv + cmu + epk + enc + out


def recover(output, **scope):
    return ref.recover_output(output, **(SCOPE | scope))


CASES = [
    ('out-of-range', {'outgoing_esk': R}, 'esk range'),
    ('identity', {'pkd_override': bytes([1]) + bytes(31)}, 'subgroup'),
    ('noncanonical', {'pkd_override': b'\xff' * 32}, 'noncanonical'),
    ('noncanonical-sign', {'pkd_override': bytes([1]) + bytes(30) + b'\x80'}, 'noncanonical'),
    ('wrong-ovk', {'ovk': bytes([1]) + bytes(31)}, 'AEAD authentication'),
    ('truncated-ock', {'truncated_ock': True}, 'AEAD authentication'),
    ('truncated-kdf', {'truncated_kdf': True}, 'AEAD authentication'),
    ('version', {'version': 1}, 'coinbase plaintext version'),
    ('commitment', {'wrong_commit': True}, 'commitment mismatch'),
    ('ephemeral', {'wrong_epk': True}, 'ephemeral key mismatch'),
    ('ephemeral-alias', {'epk_alias': True, 'seed': bytes([9]) * 32}, 'ephemeral key mismatch'),
    ('agreement-cofactor', {'agreement_cofactor': 1}, 'AEAD authentication'),
    ('public-cofactor', {'public_cofactor': 8}, 'ephemeral key mismatch'),
    ('esk-tag', {'esk_tag': 4}, 'seed/esk mismatch'),
    ('rcm-tag', {'rcm_tag': 5}, 'commitment mismatch'),
]


class RecoveryControls(unittest.TestCase):
    def test_genuine_source_vector(self):
        vector = json.loads(GENUINE.read_text())
        row = vector['source']
        trace, record = recover(bytes.fromhex(row['output']), raw_sha256=row['rawSha256'],
                                branch_id=row['branchId'], format=row['format'],
                                output_index=row['outputIndex'], start=row['start'])
        self.assertEqual((trace, record), (vector['trace'], vector['record']))
        self.assertEqual(record['value'], 104166667)

    def test_source_selection(self):
        from v6_reference import v6_bytes
        first = make_output()
        second = make_output(value=42)
        coinbase = bytes(32) + b'\xff' * 4 + b'\x01\x00' + bytes(4)
        ordinary = b'\x01' + bytes(31) + bytes(4) + b'\x00' + bytes(4)
        header = bytes(140) + b'\x00'
        for version in (5, 6):
            def transaction(inputs, outputs):
                tx = v6_bytes(inputs=inputs, sapling_outputs=outputs,
                              output_proofs=[bytes(192)] * len(outputs),
                              sapling_binding=bytes(64) if outputs else None)
                if version == 5:
                    tx = bytes.fromhex('050000800a27a726') + tx[8:-1]
                return tx
            for outputs in ([], [first, second]):
                block = header + b'\x02' + transaction([coinbase], outputs) + transaction([ordinary], [second])
                rows = ref.source_outputs(block)
                self.assertEqual([x['output'] for x in rows], [x.hex() for x in outputs])
                self.assertEqual([x['outputIndex'] for x in rows], list(range(len(outputs))))
                for row in rows:
                    self.assertEqual(block[row['start']:row['start']+756].hex(), row['output'])
                    self.assertEqual(row['format'], version)
            block = header + b'\x01' + transaction([ordinary], [first])
            with self.assertRaisesRegex(ValueError, 'not coinbase'):
                ref.source_outputs(block)

    def test_frozen_model_vector(self):
        vector = json.loads(GOLDEN.read_text())
        self.assertEqual(vector['origin'], 'source-derived deterministic model; not a full-authorization witness')
        trace, record = recover(bytes.fromhex(vector['output']))
        self.assertEqual(trace, vector['trace'])
        self.assertEqual(record, vector['record'])
        self.assertEqual([c['role'] for c in trace['calls']], list(ref.ROLES))
        self.assertEqual(len(bytes.fromhex(trace['sdkPlaintext'])), 564)
        self.assertEqual(record['value'], 0)

    def test_reencrypted_semantic_controls(self):
        for name, kwargs, reason in CASES:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, reason):
                recover(make_output(**kwargs))

    def test_aead_exact_plaintext_sizes(self):
        key = bytes(32)
        for size in (0, 63, 64, 65, 563, 564, 565):
            plaintext = bytes([size % 256]) * size
            self.assertEqual(ref._decrypt(key, encrypt(key, plaintext)), plaintext)

    def test_model_only_wrong_plaintext_widths(self):
        # Controlled primitive answers isolate impossible-width branches; these
        # are not claimed to be authenticated 80/580-byte ciphertext witnesses.
        output = make_output()
        real = ref._decrypt
        for call_number, size, reason in ((1, 63, 'outgoing plaintext width'),
                                          (1, 65, 'outgoing plaintext width'),
                                          (2, 563, 'note plaintext width'),
                                          (2, 565, 'note plaintext width')):
            count = 0
            def modified(key, ciphertext):
                nonlocal count
                count += 1
                plain = real(key, ciphertext)
                if count == call_number:
                    return (plain + bytes(1))[:size]
                return plain
            with self.subTest(call=call_number, size=size), patch.object(ref, '_decrypt', modified):
                with self.assertRaisesRegex(ValueError, reason):
                    recover(output)

    def test_invalid_diversifier_after_decryption(self):
        invalid = next(i.to_bytes(11, 'little') for i in range(100) if ref.diversify(i.to_bytes(11, 'little')) is None)
        with self.assertRaisesRegex(ValueError, 'invalid diversifier'):
            recover(make_output(diversifier=invalid))

    def test_unsigned_and_wire_authentication(self):
        output = make_output(value=2**64 - 1)
        _, record = recover(output)
        self.assertEqual(record['value'], 2**64 - 1)
        for offset in (0, 32, 64, 96, 675, 676, 755):
            changed = bytearray(output)
            changed[offset] ^= 1
            with self.subTest(offset=offset), self.assertRaisesRegex(ValueError, 'AEAD authentication'):
                recover(bytes(changed))
        for short in (output[:-1], output + b'\0'):
            with self.assertRaisesRegex(ValueError, 'output width'):
                recover(short)

    def test_non_prime_subgroup_point(self):
        output = make_output()
        trace, _ = recover(output)
        pkd = bytes.fromhex(trace['calls'][2]['input'])
        # Add the order-two point to a prime-order point.
        from sapling_reference import Q
        mixed = add(ref.point(pkd), (0, Q - 1))
        with self.assertRaisesRegex(ValueError, 'subgroup'):
            recover(make_output(pkd_override=bytes.fromhex(encode(mixed))))


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--freeze-source':
        raw = Path(sys.argv[2]).read_bytes()
        rows = ref.source_outputs(raw)
        assert len(rows) == 1
        row = rows[0]
        trace, record = recover(bytes.fromhex(row['output']), raw_sha256=row['rawSha256'],
                                branch_id=row['branchId'], format=row['format'],
                                output_index=row['outputIndex'], start=row['start'])
        GENUINE.write_text(json.dumps(dict(origin='configured regtest nu7 height 412 original block',
                                           source=row, trace=trace, record=record), indent=2) + '\n')
    elif sys.argv[1:] == ['--freeze']:
        output = make_output()
        trace, record = recover(output)
        GOLDEN.write_text(json.dumps(dict(origin='source-derived deterministic model; not a full-authorization witness',
                                          output=output.hex(), trace=trace, record=record), indent=2) + '\n')
    else:
        unittest.main()
