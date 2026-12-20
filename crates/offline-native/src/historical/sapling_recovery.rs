//! Reconstructed primitive transcript, checked against the actual SDK recovery.
//! An error after SDK success is a provider contradiction, not consensus failure.
use blake2b_simd::Params;
use chacha20poly1305::{AeadInOut, ChaCha20Poly1305, KeyInit, Nonce};
use ff::PrimeField;
use pasta_curves::group::{Group, GroupEncoding};
use sapling_crypto::{Diversifier, Note, PaymentAddress, Rseed, value::NoteValue};
use serde_json::{json, Value};

fn record(calls: &mut Vec<Value>, role: &str, input: &[u8], output: &[u8]) {
    calls.push(json!({"role": role, "input": hex::encode(input), "output": hex::encode(output)}));
}

fn hash(calls: &mut Vec<Value>, role: &str, personal: &[u8; 16], message: &[u8], size: usize) -> Vec<u8> {
    let mut input = Vec::with_capacity(16 + message.len());
    input.extend_from_slice(personal);
    input.extend_from_slice(message);
    let output = Params::new().hash_length(size).personal(personal).hash(message).as_bytes().to_vec();
    record(calls, role, &input, &output);
    output
}

fn decrypt(calls: &mut Vec<Value>, role: &str, key: &[u8], ciphertext: &[u8]) -> Result<Vec<u8>, String> {
    let (body, tag) = ciphertext.split_at(ciphertext.len() - 16);
    let mut plaintext = body.to_vec();
    let tag: [u8; 16] = tag.try_into().map_err(|_| "invalid tag")?;
    ChaCha20Poly1305::new_from_slice(key).map_err(|_| "invalid key")?
        .decrypt_inout_detached(&Nonce::default(), &[], plaintext.as_mut_slice().into(), &tag.into())
        .map_err(|_| format!("{role} authentication failed"))?;
    let mut input = Vec::with_capacity(44 + ciphertext.len());
    input.extend_from_slice(key);
    input.extend_from_slice(&[0; 12]);
    input.extend_from_slice(ciphertext);
    record(calls, role, &input, &plaintext);
    Ok(plaintext)
}

/// SDK failure is a consensus recovery failure; any subsequent trace disagreement
/// is an operational error. The readback function is identity in the provider and
/// permits the consumer test to exercise a contradictory successful SDK readback.
pub(super) fn recover_output(
    ovk: &sapling_crypto::keys::OutgoingViewingKey,
    output: &sapling_crypto::bundle::OutputDescription<sapling_crypto::bundle::GrothProofBytes>,
    enforcement: sapling_crypto::note_encryption::Zip212Enforcement,
    source: Option<(&str, u32, u32, usize, usize, &[u8])>,
    readback: impl FnOnce([u8; 564], [u8; 43]) -> ([u8; 564], [u8; 43]),
) -> Result<Option<(Note, PaymentAddress, Option<Value>)>, String> {
    let Some((note, recipient, memo)) =
        sapling_crypto::note_encryption::try_sapling_output_recovery(ovk, output, enforcement)
    else {
        return Ok(None);
    };
    let trace = if let Some((raw_sha256, branch, format, index, start, bytes)) = source {
        let plaintext = <sapling_crypto::note_encryption::SaplingDomain as
            zcash_note_encryption::Domain>::note_plaintext_bytes(&note, &memo);
        let (plaintext, recipient_bytes) = readback(plaintext.0, recipient.to_bytes());
        Some(trace(raw_sha256, branch, format, index, start, bytes, &plaintext, &recipient_bytes)
            .map_err(|e| format!("Sapling output {index} contradicts SDK recovery: {e}"))?)
    } else {
        None
    };
    Ok(Some((note, recipient, trace)))
}

/// The `output` is the exact original V5/V6 756-byte output occurrence.
pub(super) fn trace(raw_sha256: &str, branch: u32, format: u32, index: usize, start: usize,
    output: &[u8], sdk_plaintext: &[u8], sdk_recipient: &[u8; 43]) -> Result<Value, String> {
    if output.len() != 756 { return Err("invalid output extent".into()); }
    let (cv, cmu, epk) = (&output[..32], &output[32..64], &output[64..96]);
    let mut calls = Vec::with_capacity(11);
    let mut message = Vec::with_capacity(128);
    message.extend_from_slice(&[0; 32]);
    message.extend_from_slice(cv);
    message.extend_from_slice(cmu);
    message.extend_from_slice(epk);
    let ock = hash(&mut calls, "ock", b"Zcash_Derive_ock", &message, 32);
    let out = decrypt(&mut calls, "out", &ock, &output[676..756])?;
    let pkd_bytes: [u8; 32] = out[..32].try_into().unwrap();
    let esk_bytes: [u8; 32] = out[32..].try_into().unwrap();
    let esk = Option::<jubjub::Fr>::from(jubjub::Fr::from_repr(esk_bytes)).ok_or("invalid esk")?;
    let pkd = Option::<jubjub::SubgroupPoint>::from(jubjub::SubgroupPoint::from_bytes(&pkd_bytes)).ok_or("invalid pkd subgroup")?;
    if bool::from(pkd.is_identity()) || pkd.to_bytes() != pkd_bytes { return Err("non-canonical or identity pkd".into()); }
    record(&mut calls, "pkd", &pkd_bytes, &pkd.to_bytes());
    // The trace binds the integer 8*esk, not its scalar-field reduction.
    let mut eight_esk = [0u8; 32];
    let mut carry = 0u16;
    for (dst, src) in eight_esk.iter_mut().zip(esk_bytes) {
        let n = (src as u16) * 8 + carry;
        *dst = n as u8;
        carry = n >> 8;
    }
    if carry != 0 { return Err("cofactored scalar overflow".into()); }
    let shared = (pkd * (esk * jubjub::Fr::from(8u64))).to_bytes();
    let mut shared_input = Vec::with_capacity(64);
    shared_input.extend_from_slice(&eight_esk);
    shared_input.extend_from_slice(&pkd_bytes);
    record(&mut calls, "shared", &shared_input, &shared);
    message.clear();
    message.extend_from_slice(&shared);
    message.extend_from_slice(epk);
    let key = hash(&mut calls, "kdf", b"Zcash_SaplingKDF", &message, 32);
    let plaintext = decrypt(&mut calls, "note", &key, &output[96..676])?;
    if plaintext != sdk_plaintext { return Err("complete SDK plaintext differs".into()); }
    if plaintext[0] != 2 { return Err("invalid modern plaintext version".into()); }
    if sdk_recipient[..11] != plaintext[1..12] || sdk_recipient[11..] != pkd_bytes { return Err("SDK recipient differs".into()); }
    let mut expand = Vec::with_capacity(33);
    expand.extend_from_slice(&plaintext[20..52]);
    expand.push(5);
    let esk_hash: [u8; 64] = hash(&mut calls, "esk", b"Zcash_ExpandSeed", &expand, 64).try_into().unwrap();
    if jubjub::Fr::from_bytes_wide(&esk_hash) != esk { return Err("derived esk differs".into()); }
    expand[32] = 4;
    let rcm_hash: [u8; 64] = hash(&mut calls, "rcm", b"Zcash_ExpandSeed", &expand, 64).try_into().unwrap();
    let rcm = jubjub::Fr::from_bytes_wide(&rcm_hash);
    let d: [u8; 11] = plaintext[1..12].try_into().unwrap();
    let gd = Diversifier(d).g_d().ok_or("invalid diversifier")?;
    let gd_bytes = gd.to_bytes();
    record(&mut calls, "gd", &d, &gd_bytes);
    let mut recipient_bytes = [0; 43];
    recipient_bytes[..11].copy_from_slice(&d);
    recipient_bytes[11..].copy_from_slice(&pkd_bytes);
    let recipient = PaymentAddress::from_bytes(&recipient_bytes).ok_or("invalid recipient")?;
    let value = u64::from_le_bytes(plaintext[12..20].try_into().unwrap());
    // Construct with the independently derived rcm, not the SDK's note or seed.
    let cm = Note::from_parts(recipient, NoteValue::from_raw(value), Rseed::BeforeZip212(rcm)).cmu().to_bytes();
    let mut commit_input = Vec::with_capacity(104);
    commit_input.extend_from_slice(&rcm.to_repr());
    commit_input.extend_from_slice(&gd_bytes);
    commit_input.extend_from_slice(&pkd_bytes);
    commit_input.extend_from_slice(&value.to_le_bytes());
    record(&mut calls, "commit", &commit_input, &cm);
    if cm != cmu { return Err("note commitment differs".into()); }
    let derived_epk = (gd * esk).to_bytes();
    let mut epk_input = Vec::with_capacity(64);
    epk_input.extend_from_slice(&esk_bytes);
    epk_input.extend_from_slice(&gd_bytes);
    record(&mut calls, "epk", &epk_input, &derived_epk);
    if derived_epk != epk { return Err("ephemeral key differs".into()); }
    Ok(json!({"rawSha256": raw_sha256, "branchId": branch, "format": format, "outputIndex": index,
        "start": start, "output": hex::encode(output), "calls": calls, "sdkPlaintext": hex::encode(sdk_plaintext)}))
}

#[test]
fn sapling_recovery_checks_all_sdk_bytes() {
    let v: Value = serde_json::from_str(include_str!("../../../../fixtures/golden/sapling-recovery-model.json")).unwrap();
    let expected = &v["trace"];
    let mut plain = hex::decode(expected["sdkPlaintext"].as_str().unwrap()).unwrap();
    let mut recipient: [u8; 43] = hex::decode(v["record"]["recipient"].as_str().unwrap()).unwrap().try_into().unwrap();
    let output = hex::decode(v["output"].as_str().unwrap()).unwrap();
    let run = |plaintext: &[u8], address: &[u8; 43]| {
        trace(expected["rawSha256"].as_str().unwrap(), expected["branchId"].as_u64().unwrap() as u32,
            5, 0, expected["start"].as_u64().unwrap() as usize, &output, plaintext, address)
    };
    assert_eq!(&run(&plain, &recipient).unwrap(), expected);
    plain[563] ^= 1;
    assert_eq!(run(&plain, &recipient).unwrap_err(), "complete SDK plaintext differs");
    plain[563] ^= 1;
    recipient[42] ^= 1;
    assert_eq!(run(&plain, &recipient).unwrap_err(), "SDK recipient differs");

    // Make the model output admissible to the real SDK by replacing its
    // arbitrary model value commitment and re-encrypting the outgoing plaintext.
    use sapling_crypto::{
        bundle::OutputDescription, note::ExtractedNoteCommitment,
        value::{ValueCommitment, ValueCommitTrapdoor},
    };
    let cv = ValueCommitment::derive(
        NoteValue::from_raw(1),
        Option::from(ValueCommitTrapdoor::from_bytes(jubjub::Fr::from(2).to_repr())).unwrap(),
    );
    let mut source = output.clone();
    source[..32].copy_from_slice(&cv.to_bytes());
    let mut message = vec![0; 32];
    message.extend_from_slice(&source[..96]);
    let ock = Params::new().hash_length(32).personal(b"Zcash_Derive_ock").hash(&message);
    let out_call = expected["calls"].as_array().unwrap().iter()
        .find(|call| call["role"] == "out").unwrap();
    let mut outgoing = hex::decode(out_call["output"].as_str().unwrap()).unwrap();
    let tag = ChaCha20Poly1305::new_from_slice(ock.as_bytes()).unwrap()
        .encrypt_inout_detached(&Nonce::default(), &[], outgoing.as_mut_slice().into()).unwrap();
    source[676..740].copy_from_slice(&outgoing);
    source[740..756].copy_from_slice(&tag);
    let sdk_output = OutputDescription::from_parts(
        cv,
        Option::from(ExtractedNoteCommitment::from_bytes(&source[32..64].try_into().unwrap())).unwrap(),
        zcash_note_encryption::EphemeralKeyBytes(source[64..96].try_into().unwrap()),
        source[96..676].try_into().unwrap(), source[676..756].try_into().unwrap(), [0; 192],
    );
    let ovk = sapling_crypto::keys::OutgoingViewingKey([0; 32]);
    let enforce = sapling_crypto::note_encryption::Zip212Enforcement::On;
    let metadata = || Some((expected["rawSha256"].as_str().unwrap(),
        expected["branchId"].as_u64().unwrap() as u32, 5, 0,
        expected["start"].as_u64().unwrap() as usize, source.as_slice()));
    let positive = recover_output(&ovk, &sdk_output, enforce, metadata(), |p, r| (p, r))
        .unwrap().expect("real SDK recovery must succeed");
    assert!(positive.2.is_some());
    let error = recover_output(&ovk, &sdk_output, enforce, metadata(), |mut p, r| {
        p[563] ^= 1;
        (p, r)
    }).unwrap_err();
    assert_eq!(error, "Sapling output 0 contradicts SDK recovery: complete SDK plaintext differs");
    let error = recover_output(&ovk, &sdk_output, enforce, metadata(), |p, mut r| {
        r[42] ^= 1;
        (p, r)
    }).unwrap_err();
    assert_eq!(error, "Sapling output 0 contradicts SDK recovery: SDK recipient differs");
    let wrong_ovk = sapling_crypto::keys::OutgoingViewingKey([1; 32]);
    assert!(recover_output(&wrong_ovk, &sdk_output, enforce, metadata(), |p, r| (p, r))
        .unwrap().is_none());
}
