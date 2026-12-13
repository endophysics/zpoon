"""Deterministic, model-only recovery controls; not production observations."""
import copy
import hashlib
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / 'tools'))
import ironwood_recovery_reference as ref
import script_sigops_jobs as script


def _encrypt(key, plain):
    nonce = bytes(12)
    stream = b''.join(ref._block(key, i+1, nonce) for i in range((len(plain)+63)//64))
    body = bytes(a ^ b for a,b in zip(plain, stream))
    p = ref._block(key, 0, nonce)[:32]
    r = int.from_bytes(p[:16], 'little') & 0x0ffffffc0ffffffc0ffffffc0fffffff
    a = 0
    mac = body + bytes(-len(body) % 16) + bytes(8) + len(body).to_bytes(8, 'little')
    for i in range(0, len(mac), 16):
        a = (a + int.from_bytes(mac[i:i+16] + b'\1', 'little')) * r % ((1 << 130)-5)
    return body + ((a + int.from_bytes(p[16:], 'little')) % (1 << 128)).to_bytes(16, 'little')


def model_case(*, wrong_seed=False, wrong_gd=False):
    """One synthetically encrypted action; group hash and commitment are modeled."""
    h = lambda data, person, size: hashlib.blake2b(data, person=person, digest_size=size).digest()
    nf = (4).to_bytes(32, 'little')
    seed = bytes(range(32))
    d = bytes(range(11))
    value = (123).to_bytes(8, 'little')
    point = next((x, ref._sqrt((x**3+5) % ref.Q)) for x in range(1, 100)
                 if ref._sqrt((x**3+5) % ref.Q) is not None)
    pkd = ref._encode(point)
    gd = ref._encode(ref._add(point, point)) if wrong_gd else pkd
    eskraw = h(seed+b'\x04'+nf, b'Zcash_ExpandSeed', 64)
    esk = (int.from_bytes(eskraw, 'little') % ref.R).to_bytes(32, 'little')
    epk = ref._encode(ref._mul(int.from_bytes(esk, 'little'), point))
    shared = ref._encode(ref._mul(int.from_bytes(esk, 'little'), point))
    if wrong_seed:
        seed = bytes(reversed(seed))
        eskraw = h(seed+b'\x04'+nf, b'Zcash_ExpandSeed', 64)
    cv, cmx = bytes([9])*32, (7).to_bytes(32, 'little')
    ock = h(bytes(32)+cv+cmx+epk, b'Zcash_Orchardock', 32)
    outgoing = _encrypt(ock, pkd+esk)
    kdf = h(shared+epk, b'Zcash_OrchardKDF', 32)
    note = b'\3'+d+value+seed+bytes(range(256))*2
    encrypted = _encrypt(kdf, note)
    psi_raw = h(seed+b'\x09'+nf, b'Zcash_ExpandSeed', 64)
    psi = (int.from_bytes(psi_raw, 'little') % ref.Q).to_bytes(32, 'little')
    rcm_raw = h(seed+b'\x0b'+gd+pkd+value+nf+psi, b'Zcash_ExpandSeed', 64)
    rcm = (int.from_bytes(rcm_raw, 'little') % ref.R).to_bytes(32, 'little')
    action = cv+nf+bytes(32)+cmx+epk+encrypted+outgoing
    rows = [
        (b'Zcash_Orchardock'+bytes(32)+cv+cmx+epk, ock),
        (ock+bytes(12)+outgoing, pkd+esk),
        (pkd, point[0].to_bytes(32,'little')+point[1].to_bytes(32,'little')),
        (esk+pkd, shared), (b'Zcash_OrchardKDF'+shared+epk, kdf),
        (kdf+bytes(12)+encrypted, note), (b'Zcash_ExpandSeed'+seed+b'\x04'+nf, eskraw),
        (b'z.cash:Orchard-gd'+d, gd), (b'Zcash_ExpandSeed'+seed+b'\x09'+nf, psi_raw),
        (b'Zcash_ExpandSeed'+seed+b'\x0b'+gd+pkd+value+nf+psi, rcm_raw),
        (b'z.cash:Orchard-NoteCommit'+rcm+gd+pkd+value+nf+psi, cmx), (esk+gd, epk)]
    branch = 0x37a5165b
    tx = (bytes.fromhex('0600008098b684d8')+branch.to_bytes(4,'little')+bytes(8)+
          b'\1'+bytes(32)+b'\xff'*4+b'\2\x01\x64'+bytes(4)+b'\0\0\0\0'+
          b'\1'+action+b'\0'+bytes(40)+b'\0'+bytes(128))
    header = bytes(140)+b'\0'
    raw = header+b'\1'+tx
    digest = hashlib.sha256(raw).hexdigest()
    trace = {'rawSha256':digest, 'branchId':branch, 'actionIndex':0, 'action':action.hex(),
             'calls':[{'role':role,'input':i.hex(),'output':o.hex()} for role,(i,o) in zip(ref.ROLES,rows)],
             'sdkPlaintext':note.hex()}
    job = {'kind':17,'txIndex':0,'height':100,'rawSha256':digest,
           'blockHash':hashlib.sha256(hashlib.sha256(header).digest()).digest()[::-1].hex(),
           'parentHash':bytes(32).hex(),'joinSplitIndex':0,'previousOutputs':[], 'profileSha256':bytes(32).hex()}
    receipt = {'job':job,'ok':True,'code':'ok','ironwoodRecovery':[trace],
               'recoveredOutputs':[{'outputIndex':0,'recipient':(d+pkd).hex(),'value':123,'plaintextVersion':3}]}
    return raw, 100, [receipt]


class RecoveryReferenceTests(unittest.TestCase):
    def test_chacha20_poly1305_rfc8439(self):
        key = bytes(range(32))
        # RFC 8439 section 2.3.2 ChaCha20 block, independently published vector.
        self.assertEqual(ref._block(key, 1, bytes.fromhex('000000090000004a00000000')).hex(),
            '10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e'
            'd2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e')

    def test_model_recovery_and_memo(self):
        raw, height, receipts = model_case()
        rows = ref.check_receipts(raw, height, receipts)
        self.assertEqual((rows[0]['value'], rows[0]['recipient'], rows[0]['memo']),
                         (123, receipts[0]['recoveredOutputs'][0]['recipient'], (bytes(range(256))*2).hex()))
        self.assertEqual(raw[slice(*rows[0]['actionSpan'])].hex(), receipts[0]['ironwoodRecovery'][0]['action'])

    def test_script_prefix_requires_bound_recovery(self):
        raw, _, (receipt,) = model_case()
        block = {'transactions': [{'ironwood': {'actions': [{}]}}]}
        reply = {**script.EMPTY, **receipt, 'sigops': 0}
        script.check_receipt(reply, receipt['job'], block, False, raw)
        reply['ironwoodRecovery'][0]['actionIndex'] = 1
        with self.assertRaisesRegex(ValueError, 'trace source binding'):
            script.check_receipt(reply, receipt['job'], block, False, raw)
        del reply['ironwoodRecovery']
        with self.assertRaisesRegex(ValueError, 'recovery inventory'):
            script.check_receipt(reply, receipt['job'], block, False, raw)

    def test_reordered_calls_rejected(self):
        raw, height, receipts = model_case()
        calls = receipts[0]['ironwoodRecovery'][0]['calls']
        calls[0], calls[1] = calls[1], calls[0]
        with self.assertRaises(ValueError): ref.check_receipts(raw, height, receipts)

    def test_wrong_seed_derived_esk_rejected(self):
        raw, height, receipts = model_case(wrong_seed=True)
        with self.assertRaisesRegex(ValueError, 'seed-derived esk'):
            ref.check_receipts(raw, height, receipts)

    def test_wrong_commitment_rejected(self):
        raw, height, receipts = model_case()
        receipts[0]['ironwoodRecovery'][0]['calls'][10]['output'] = '00'*32
        with self.assertRaises(ValueError): ref.check_receipts(raw, height, receipts)

    def test_wrong_ephemeral_key_rejected(self):
        raw, height, receipts = model_case(wrong_gd=True)
        with self.assertRaisesRegex(ValueError, 'ephemeral key mismatch'):
            ref.check_receipts(raw, height, receipts)

    def test_foreign_and_duplicate_jobs_rejected(self):
        raw, height, receipts = model_case()
        with self.assertRaises(ValueError): ref.check_receipts(raw, height, receipts + copy.deepcopy(receipts))
        receipts[0]['job']['rawSha256'] = '00'*32
        with self.assertRaises(ValueError): ref.check_receipts(raw, height, receipts)

    def test_absence_has_no_fabricated_job(self):
        raw, height, receipts = model_case()
        start = raw.index(bytes.fromhex('0600008098b684d8'))
        # Replace the one-action component with an absent component.
        action_start = start + 20 + 1 + 36 + 3 + 4 + 4 + 1
        absent = raw[:action_start-1] + b'\0'
        self.assertEqual(ref.check_receipts(absent, height, []), [])
        with self.assertRaises(ValueError): ref.check_receipts(absent, height, receipts)

    def test_false_cannot_identify_the_first_action(self):
        raw, height, receipts = model_case()
        for field, key in [('ironwoodRecovery', 'actionIndex'), ('recoveredOutputs', 'outputIndex')]:
            changed = copy.deepcopy(receipts)
            changed[0][field][0][key] = False
            with self.assertRaises(ValueError):
                ref.check_receipts(raw, height, changed)

    def test_summary_disagreement_rejected(self):
        raw, height, receipts = model_case()
        receipts[0]['recoveredOutputs'][0]['value'] += 1
        with self.assertRaises(ValueError): ref.check_receipts(raw, height, receipts)

    def test_ciphertext_authentication(self):
        # Empty-message RFC 8439 AEAD configuration, zero key and nonce.
        self.assertEqual(ref._decrypt(bytes(32), bytes.fromhex(
            '4eb972c9a8fb3a1b382bb4d36f5ffad1')), b'')
        key, plain = bytes(range(32)), bytes(range(200))
        encrypted = _encrypt(key, plain)
        self.assertEqual(ref._decrypt(key, encrypted), plain)
        with self.assertRaises(ValueError): ref._decrypt(key, encrypted[:-1]+bytes([encrypted[-1]^1]))


if __name__ == '__main__':
    unittest.main()
