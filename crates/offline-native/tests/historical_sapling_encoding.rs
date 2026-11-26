//! ZIP216 at the actual RedJubjub batch verifier and Sapling recovery decoder.

use sapling_crypto::note_encryption::{CompactNotePlaintextBytes, SaplingDomain, Zip212Enforcement};
use zcash_note_encryption::{note_bytes::NoteBytes, Domain, OutPlaintextBytes};
use zebra_chain::{
    primitives::redjubjub::{batch, Binding, Signature, SpendAuth, VerificationKeyBytes},
    sapling::{keys::{EphemeralPublicKey, ValidatingKey}, ValueCommitment},
    serialization::ZcashDeserialize,
};

const MESSAGE: &[u8] = b"Zpoon ZIP 216";
const SPEND_KEY: &str = "30b5f2aaad325630bcdddbce4d67656d05fd1cc2d037bb5375b6e96d9e01a1d7";
const BINDING_KEY: &str = "8b6a0b38b9faae3c3b803b47b0f146ad50ab221e6e2afbe6dbde45cba9d381ed";

fn bytes(s: &str) -> [u8; 32] {
    hex::decode(s).unwrap().try_into().unwrap()
}

fn batch_verifies(item: batch::Item) -> bool {
    let mut verifier = batch::Verifier::new();
    verifier.queue(item);
    verifier.verify(rand::rng()).is_ok()
}

#[test]
fn zip216_rejects_noncanonical_signature_points_and_recovered_recipients() {
    // For key A=B (secret one) and a small-order R, S=H*(R_bytes || A || M)
    // satisfies the cofactored signature equation if R is decoded permissively.
    // The exact two forbidden encodings are from ZIP216, not generic corruptions.
    let cases = [
        ("0100000000000000000000000000000000000000000000000000000000000000",
         "4a477f9a2e9d94e226439be3dc66dbe3d46169631a5385e630fe952642e61f05",
         "0cbf82a0223abee2877fec101c33fb1535dda2e1271066d34216525ce966e405", true),
        ("0100000000000000000000000000000000000000000000000000000000000080",
         "2599506626fe65fa6b68e74a36557ebc8511dbfb72f0be64d6813bce895ea10b",
         "ed5f112c1db61dbb7ebda2f1109f559973a67082d0da5b4cb9473261575d510e", false),
        ("00000000fffffffffe5bfeff02a4bd5305d8a10908d83933487d9d2953a7edf3",
         "06330b8bbffc87b442a5b0199e1066284eb011a599b184171a099cb53139f501",
         "90818a6fd7c3e7dd691c4245c80e33d732e103d5accd0a94b83e8a281c6b1f01", false),
    ];
    let valid_point = bytes(SPEND_KEY);
    let mut out = [0; 64];
    out[..32].copy_from_slice(&valid_point);
    let domain = SaplingDomain::new(Zip212Enforcement::On);
    let mut encoded_note = [0; 52];
    encoded_note[0] = 2;
    let pk_d = SaplingDomain::extract_pk_d(&OutPlaintextBytes(out)).unwrap();
    let plaintext = (0..=255)
        .find_map(|i| {
            encoded_note[1] = i;
            let plaintext = CompactNotePlaintextBytes::from_slice(&encoded_note).unwrap();
            domain
                .parse_note_plaintext_without_memo_ovk(&pk_d, &plaintext)
                .map(|_| plaintext)
        })
        .expect("valid Sapling diversifier for the canonical recipient");
    assert!(ValueCommitment::zcash_deserialize(&valid_point[..]).is_ok());
    assert!(EphemeralPublicKey::try_from(valid_point).is_ok());
    assert!(ValidatingKey::try_from(valid_point).is_ok());

    for (r, spend_s, binding_s, canonical) in cases {
        let r = bytes(r);
        let mut signature = [0; 64];
        signature[..32].copy_from_slice(&r);
        signature[32..].copy_from_slice(&bytes(spend_s));
        let spend = (VerificationKeyBytes::<SpendAuth>::from(bytes(SPEND_KEY)),
                     Signature::<SpendAuth>::from(signature), &MESSAGE).into();
        assert_eq!(batch_verifies(spend), canonical, "spendAuthSig R {}", hex::encode(r));
        signature[32..].copy_from_slice(&bytes(binding_s));
        let binding = (VerificationKeyBytes::<Binding>::from(bytes(BINDING_KEY)),
                       Signature::<Binding>::from(signature), &MESSAGE).into();
        assert_eq!(batch_verifies(binding), canonical, "bindingSig R {}", hex::encode(r));

        // The canonical identity is forbidden for pk*_d and small-order
        // cv/rk/ephemeralKey, even though it can encode R in a valid signature.
        out[..32].copy_from_slice(&r);
        if canonical {
            let identity = SaplingDomain::extract_pk_d(&OutPlaintextBytes(out)).unwrap();
            assert!(domain.parse_note_plaintext_without_memo_ovk(&identity, &plaintext).is_none());
        } else {
            assert!(SaplingDomain::extract_pk_d(&OutPlaintextBytes(out)).is_none(), "pk*_d {}", hex::encode(r));
        }
        assert!(ValueCommitment::zcash_deserialize(&r[..]).is_err(), "cv {}", hex::encode(r));
        assert!(EphemeralPublicKey::try_from(r).is_err(), "ephemeralKey {}", hex::encode(r));
        assert!(ValidatingKey::try_from(r).is_err(), "rk {}", hex::encode(r));
    }
}
