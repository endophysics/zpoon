//! Opt-in Ironwood V3 recovery over ordered, original Action encodings.
use orchard::{
    keys::OutgoingViewingKey,
    note::{ExtractedNoteCommitment, Nullifier, TransmittedNoteCiphertext},
    note_encryption::{IronwoodDomain, NoteBytesData},
    primitives::redpallas::{SpendAuth, VerificationKey},
    value::ValueCommitment,
    Action, NoteVersion,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use zcash_note_encryption::Domain;

#[path = "../../offline-native/src/historical/ironwood_recovery.rs"]
mod ironwood_recovery;

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Request {
    recovery: String,
    raw_sha256: String,
    branch_id: u32,
    actions: Vec<String>,
}

fn action(raw: &[u8; 820]) -> Result<Action<()>, String> {
    let cv = Option::from(ValueCommitment::from_bytes(raw[0..32].try_into().unwrap()))
        .ok_or("invalid Action value commitment")?;
    let nf = Option::from(Nullifier::from_bytes(raw[32..64].try_into().unwrap()))
        .ok_or("invalid Action nullifier")?;
    let rk = VerificationKey::<SpendAuth>::try_from(<[u8; 32]>::try_from(&raw[64..96]).unwrap())
        .map_err(|_| "invalid Action randomized key")?;
    let cmx = Option::from(ExtractedNoteCommitment::from_bytes(
        raw[96..128].try_into().unwrap(),
    ))
    .ok_or("invalid Action note commitment")?;
    let encrypted = TransmittedNoteCiphertext {
        epk_bytes: raw[128..160].try_into().unwrap(),
        enc_ciphertext: NoteBytesData(raw[160..740].try_into().unwrap()),
        out_ciphertext: raw[740..820].try_into().unwrap(),
    };
    Action::from_parts(nf, rk, cmx, encrypted, cv, ()).map_err(|e| format!("invalid Action: {e:?}"))
}

pub fn recover(request: Request) -> Result<Value, String> {
    if request.recovery != "ironwood-v3" {
        return Err("unsupported recovery capability".into());
    }
    if request.raw_sha256.len() != 64
        || !request
            .raw_sha256
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        return Err("rawSha256 must be 64 lowercase hex characters".into());
    }
    let mut actions = Vec::with_capacity(request.actions.len());
    for encoded in &request.actions {
        if encoded.len() != 1640 || !encoded.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err("Action must be 820 bytes in wire-order hex".into());
        }
        let mut raw = [0; 820];
        hex::decode_to_slice(encoded, &mut raw).map_err(|_| "invalid Action hex")?;
        let parsed = action(&raw)?;
        actions.push((raw, parsed));
    }
    let ovk = OutgoingViewingKey::from([0; 32]);
    let mut recovered = Vec::with_capacity(actions.len());
    let mut traces = Vec::with_capacity(actions.len());
    for (index, (raw, parsed)) in actions.iter().enumerate() {
        let Some((note, recipient, memo)) = zcash_note_encryption::try_output_recovery_with_ovk(
            &IronwoodDomain::for_action(parsed),
            &ovk,
            parsed,
            parsed.cv_net(),
            &parsed.encrypted_note().out_ciphertext,
        ) else {
            return Ok(
                json!({"ok":false,"code":"invalid-note","request":request,"actionIndex":index}),
            );
        };
        if note.version() != NoteVersion::V3 {
            return Ok(
                json!({"ok":false,"code":"invalid-note","request":request,"actionIndex":index}),
            );
        }
        let plaintext = IronwoodDomain::note_plaintext_bytes(&note, &memo);
        traces.push(
            ironwood_recovery::trace(
                &request.raw_sha256,
                request.branch_id,
                index,
                raw,
                &plaintext.0,
                &recipient.to_raw_address_bytes(),
            )
            .map_err(|e| {
                format!("Ironwood recovery trace contradicts SDK success at Action {index}: {e}")
            })?,
        );
        recovered.push(
            json!({"outputIndex":index,"recipient":hex::encode(recipient.to_raw_address_bytes()),
            "value":note.value().inner(),"plaintextVersion":3}),
        );
    }
    Ok(json!({"ok":true,"ironwoodRecovery":traces,"recoveredOutputs":recovered}))
}

#[cfg(all(test, feature = "fixture-factory"))]
mod tests {
    use super::*;
    use blake2b_simd::Params;
    use chacha20poly1305::{AeadInOut, ChaCha20Poly1305, KeyInit, Nonce};

    fn encrypt(key: &[u8], plaintext: &[u8]) -> Vec<u8> {
        let mut body = plaintext.to_vec();
        let tag = ChaCha20Poly1305::new_from_slice(key)
            .unwrap()
            .encrypt_inout_detached(&Nonce::default(), &[], body.as_mut_slice().into())
            .unwrap();
        body.extend_from_slice(&tag);
        body
    }

    fn digest(personal: &[u8; 16], input: &[u8]) -> Vec<u8> {
        Params::new()
            .hash_length(32)
            .personal(personal)
            .hash(input)
            .as_bytes()
            .to_vec()
    }

    fn call(trace: &Value, role: &str) -> Vec<u8> {
        let row = trace["calls"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["role"] == role)
            .unwrap();
        hex::decode(row["output"].as_str().unwrap()).unwrap()
    }

    fn rewrite_out(raw: &mut [u8; 820], outgoing: &[u8]) {
        let mut message = vec![0; 32];
        message.extend_from_slice(&raw[..32]);
        message.extend_from_slice(&raw[96..160]);
        let key = digest(b"Zcash_Orchardock", &message);
        raw[740..820].copy_from_slice(&encrypt(&key, outgoing));
    }

    #[test]
    fn encrypted_negative_controls_reach_consistency_checks() {
        let fixture = crate::protocol_fixture::fixture("recoverable-coinbase", &[]).unwrap();
        let effect = hex::decode(fixture["effect"].as_str().unwrap()).unwrap();
        assert_eq!(effect[0], 2);
        let original: [u8; 820] = effect[1..821].try_into().unwrap();
        let other: [u8; 820] = effect[821..1641].try_into().unwrap();
        let request = |raw: &[u8; 820]| Request {
            recovery: "ironwood-v3".into(),
            raw_sha256: "00".repeat(32),
            branch_id: 0x42e13092,
            actions: vec![hex::encode(raw)],
        };
        let success = recover(request(&original)).unwrap();
        assert_eq!(success["ok"], true);
        let trace = &success["ironwoodRecovery"][0];
        let plaintext = hex::decode(trace["sdkPlaintext"].as_str().unwrap()).unwrap();
        let recipient: [u8; 43] = hex::decode(
            success["recoveredOutputs"][0]["recipient"]
                .as_str()
                .unwrap(),
        )
        .unwrap()
        .try_into()
        .unwrap();
        let outgoing = call(trace, "out");

        // Reauthenticate outgoing ciphertext under the substituted commitment. The
        // plaintext remains authentic, so this is not an AEAD-failure control.
        let mut commitment = original;
        commitment[96..128].copy_from_slice(&other[96..128]);
        rewrite_out(&mut commitment, &outgoing);
        assert_eq!(
            ironwood_recovery::trace(
                &"00".repeat(32),
                0x42e13092,
                0,
                &commitment,
                &plaintext,
                &recipient
            )
            .unwrap_err(),
            "note commitment differs"
        );
        let rejected = recover(request(&commitment)).unwrap();
        assert_eq!(
            rejected,
            json!({"ok":false, "code":"invalid-note",
            "request":request(&commitment), "actionIndex":0})
        );

        // Reauthenticate both ciphertexts for the substituted ephemeral key.
        let mut key = original;
        key[128..160].copy_from_slice(&other[128..160]);
        rewrite_out(&mut key, &outgoing);
        let mut kdf_input = call(trace, "shared");
        kdf_input.extend_from_slice(&key[128..160]);
        let note_key = digest(b"Zcash_OrchardKDF", &kdf_input);
        key[160..740].copy_from_slice(&encrypt(&note_key, &plaintext));
        assert_eq!(
            ironwood_recovery::trace(
                &"00".repeat(32),
                0x42e13092,
                0,
                &key,
                &plaintext,
                &recipient
            )
            .unwrap_err(),
            "ephemeral key differs"
        );
        assert_eq!(recover(request(&key)).unwrap()["code"], "invalid-note");

        // An authenticated but wrong plaintext lead byte reaches the format check.
        let mut format = original;
        let mut wrong_plaintext = plaintext.clone();
        wrong_plaintext[0] = 2;
        format[160..740].copy_from_slice(&encrypt(&call(trace, "kdf"), &wrong_plaintext));
        assert_eq!(
            ironwood_recovery::trace(
                &"00".repeat(32),
                0x42e13092,
                0,
                &format,
                &wrong_plaintext,
                &recipient
            )
            .unwrap_err(),
            "invalid Ironwood plaintext version"
        );
        assert_eq!(recover(request(&format)).unwrap()["code"], "invalid-note");

        // SDK success combined with a contradictory provider transcript is operational.
        let mut wrong_recipient = recipient;
        wrong_recipient[0] ^= 1;
        assert_eq!(
            ironwood_recovery::trace(
                &"00".repeat(32),
                0x42e13092,
                0,
                &original,
                &plaintext,
                &wrong_recipient
            )
            .unwrap_err(),
            "SDK recipient differs"
        );
    }
}
