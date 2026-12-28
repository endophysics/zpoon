//! Observable form of Zebra's pinned `groth16::joinsplit_to_item` constructor.
//!
//! Zebra (534549fe6b4c851b4785515fd03380cbea9e1a23) keeps the packed rows
//! private. Expose them at the construction boundary instead of verifying an
//! opaque item and separately inferring what it consumed. Keep Zebra's item,
//! selected key, and the same locked proof reader and multipacker.

use std::sync::LazyLock;

use bellman::{gadgets::multipack, VerificationError};
use bls12_381::{Bls12, Scalar};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use zcash_primitives::transaction::components::sprout::JsDescription;
use zebra_consensus::{error::TransactionError, groth16 as zebra_groth16};

const PERSONALIZATION: &[u8; 16] = b"ZcashComputehSig";
const KEY_BYTES: &[u8] = include_bytes!(
    "../../../../vendor/zebra/zebra-consensus/src/primitives/groth16/sprout-groth16.vk"
);
// Zebra's SPROUT (groth16/params.rs) prepares the key from these same bytes.
static KEY_SHA256: LazyLock<String> = LazyLock::new(|| hex::encode(Sha256::digest(KEY_BYTES)));

struct JoinSplitCall<'a> {
    h_sig_message: [[u8; 32]; 4],
    h_sig: [u8; 32],
    public_bytes: [u8; 272],
    inputs: Vec<Scalar>,
    proof_bytes: &'a [u8],
    proof: groth16::Proof<Bls12>,
}

impl<'a> JoinSplitCall<'a> {
    fn new(js: &'a JsDescription, key: &[u8; 32]) -> Result<Self, TransactionError> {
        let [nf1, nf2] = js.nullifiers();
        let h_sig_message = [*js.random_seed(), *nf1, *nf2, *key];
        let h_sig = blake2b_simd::Params::new()
            .hash_length(32)
            .personal(PERSONALIZATION)
            .hash(h_sig_message.as_flattened())
            .as_bytes()
            .try_into()
            .expect("32-byte hSig");

        let [mac1, mac2] = js.macs();
        let [cm1, cm2] = js.commitments();
        let mut public_bytes = [0; 272];
        let (words, amounts) = public_bytes.split_at_mut(256);
        for (out, word) in words
            .chunks_exact_mut(32)
            .zip([js.anchor(), &h_sig, nf1, mac1, nf2, mac2, cm1, cm2])
        {
            out.copy_from_slice(word);
        }
        amounts[..8].copy_from_slice(&js.vpub_old().to_i64_le_bytes());
        amounts[8..].copy_from_slice(&js.vpub_new().to_i64_le_bytes());
        // MSB first within each byte; the first bit of each 254-bit chunk is
        // the low scalar bit. The key supplies the implicit-one term.
        let inputs = multipack::compute_multipacking(&multipack::bytes_to_bits(&public_bytes));
        let proof_bytes = js.groth_proof_bytes().ok_or_else(|| {
            TransactionError::MalformedGroth16(
                "expected Groth16 proof in JoinSplit but found PHGR13 (wrong transaction version?)"
                    .into(),
            )
        })?;
        let proof = groth16::Proof::read(&proof_bytes[..])
            .map_err(|error| TransactionError::MalformedGroth16(error.to_string()))?;
        Ok(Self {
            h_sig_message,
            h_sig,
            public_bytes,
            inputs,
            proof_bytes,
            proof,
        })
    }

    fn verify(self, branch: u32) -> Result<Value, VerificationError> {
        // Nine rows for 2176 bits at 254 bits/row. Record the canonical
        // encodings before ownership of these very scalars moves to Item.
        let mut inputs = [[0; 32]; 9];
        for (out, scalar) in inputs.iter_mut().zip(&self.inputs) {
            *out = scalar.to_bytes();
        }
        zebra_groth16::Item::from((self.proof, self.inputs))
            .verify_single(zebra_groth16::SPROUT.prepared_verifying_key())?;
        Ok(json!({
            "source": "sprout-proof-v1",
            "format": 4,
            "branchId": branch,
            "revision": "groth16",
            "keySha256": KEY_SHA256.as_str(),
            "proof": hex::encode(self.proof_bytes),
            "hSigPersonalization": hex::encode(PERSONALIZATION),
            "hSigMessage": hex::encode(self.h_sig_message.as_flattened()),
            "hSig": hex::encode(self.h_sig),
            "publicBytes": hex::encode(self.public_bytes),
            "inputs": inputs.map(hex::encode),
        }))
    }
}

pub(super) fn verify(
    js: &JsDescription,
    joinsplit_key: &[u8; 32],
    branch: u32,
) -> Result<Option<Value>, String> {
    match JoinSplitCall::new(js, joinsplit_key) {
        Ok(call) => match call.verify(branch) {
            Ok(observation) => Ok(Some(observation)),
            Err(VerificationError::InvalidProof) => Ok(None),
            Err(error) => Err(format!("verifying Sprout Groth16 item: {error}")),
        },
        Err(TransactionError::MalformedGroth16(_)) => Ok(None),
        Err(error) => Err(format!("constructing Sprout Groth16 item: {error}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zebra_chain::{block::Block, serialization::ZcashDeserialize};

    #[test]
    fn sprout_groth16_matches_pinned_zebra() {
        let block =
            Block::zcash_deserialize(zebra_test::vectors::BLOCK_MAINNET_419201_BYTES.as_slice())
                .expect("pinned mainnet block");
        let bundle = block.transactions[8]
            .sprout_bundle()
            .expect("pinned V4 Sprout bundle");
        let js = &bundle.joinsplits[0];
        let key = bundle.joinsplit_pubkey;
        const SAPLING_BRANCH: u32 = 0x76b8_09bb;
        let vk = zebra_groth16::SPROUT.prepared_verifying_key();

        zebra_groth16::joinsplit_to_item(js, &key)
            .expect("original proof encoding")
            .verify_single(vk)
            .expect("original proof");
        let observation = verify(js, &key, SAPLING_BRANCH)
            .unwrap()
            .expect("original proof on observable path");
        // Independently computed from wire slices, a BLAKE2b-256 parameter
        // block, and MSB-first bits packed with successive powers of two.
        assert_eq!(
            observation["hSig"],
            "4115b4e72edb5ae99f4b0d54862d96bc39eb0eae4bb430fda073fe04a7c66945"
        );
        assert_eq!(
            observation["inputs"],
            json!([
                "7caa777d3a06bb56f59d7f4fbf534c7ce644762673bf9faf28b58e325b976f2b",
                "08a2b69cd36d6b5de64bc3aa84d1a6f5705ec3d549b730fc1638ff81948f590a",
                "aa9f946ed8c6f129af6c19faffd4a4e7cead8d38e3193bf347b773e67fde5804",
                "9ea92a000fbd9f7b8fa016860c8e779b9799a48a4d390612d3c220716aa6fe1d",
                "b3346c3c4aa1572817373b8ed3a0a003284f1d54c0e5b003cbc4577464f0230d",
                "ea99417b7b8cfb5b8064404c0dea15781e3f527bf50567c35d4c405f0a1b8d21",
                "e8994158cbc653accb9c8165e8ddfed9333b80bce098843a07fbd9c45a23bc26",
                "b3ac381a9f39b93024a6dfa3fbdc74f4338e84e2d2ebec07856a6488009e5b00",
                "2656000000000000000003e61fe0000000000000000000000000000000000000",
            ])
        );
        println!("{observation}");

        let mut wrong_key = key;
        wrong_key[0] ^= 1;
        assert!(matches!(
            zebra_groth16::joinsplit_to_item(js, &wrong_key)
                .unwrap()
                .verify_single(vk),
            Err(VerificationError::InvalidProof)
        ));
        assert!(verify(js, &wrong_key, SAPLING_BRANCH).unwrap().is_none());

        let mut raw = Vec::new();
        js.write(&mut raw).unwrap();
        // Two amounts and nine 32-byte fields precede the proof on the wire.
        let proof_start = 2 * 8 + 9 * 32;
        raw[proof_start..proof_start + 192].fill(0);
        let malformed = JsDescription::read(raw.as_slice(), true).unwrap();
        assert!(matches!(
            zebra_groth16::joinsplit_to_item(&malformed, &key),
            Err(TransactionError::MalformedGroth16(_))
        ));
        assert!(verify(&malformed, &key, SAPLING_BRANCH).unwrap().is_none());
    }
}
