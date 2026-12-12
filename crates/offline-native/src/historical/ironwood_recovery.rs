//! Independent, byte-bound primitive transcript for a successful SDK recovery.
//! Errors here are provider failures, not consensus rejections: the SDK has
//! already accepted the same Action before this code is called.

use blake2b_simd::Params;
use chacha20poly1305::{AeadInOut, ChaCha20Poly1305, KeyInit, Nonce};
use ff::{Field, FromUniformBytes, PrimeField};
use pasta_curves::{
    arithmetic::{CurveAffine, CurveExt},
    group::{Curve, Group, GroupEncoding},
    pallas,
};
use serde_json::{json, Value};

fn record(calls: &mut Vec<Value>, role: &str, input: &[u8], output: &[u8]) {
    calls.push(json!({"role": role, "input": hex::encode(input), "output": hex::encode(output)}));
}

fn hash(
    calls: &mut Vec<Value>,
    role: &str,
    personal: &[u8; 16],
    message: &[u8],
    size: usize,
) -> Vec<u8> {
    let mut input = Vec::with_capacity(personal.len() + message.len());
    input.extend_from_slice(personal);
    input.extend_from_slice(message);
    let output = Params::new()
        .hash_length(size)
        .personal(personal)
        .hash(message)
        .as_bytes()
        .to_vec();
    record(calls, role, &input, &output);
    output
}

fn decrypt(
    calls: &mut Vec<Value>,
    role: &str,
    key: &[u8],
    ciphertext: &[u8],
) -> Result<Vec<u8>, String> {
    let (body, tag) = ciphertext.split_at(ciphertext.len() - 16);
    let mut plaintext = body.to_vec();
    let tag: [u8; 16] = tag.try_into().map_err(|_| "invalid tag length")?;
    ChaCha20Poly1305::new_from_slice(key)
        .map_err(|_| "invalid AEAD key")?
        .decrypt_inout_detached(
            &Nonce::default(),
            &[],
            plaintext.as_mut_slice().into(),
            &tag.into(),
        )
        .map_err(|_| format!("{role} authentication failed"))?;
    let mut input = Vec::with_capacity(44 + ciphertext.len());
    input.extend_from_slice(key);
    input.extend_from_slice(&[0; 12]);
    input.extend_from_slice(ciphertext);
    record(calls, role, &input, &plaintext);
    Ok(plaintext)
}

fn bits(bytes: &[u8], len: usize) -> impl Iterator<Item = bool> + '_ {
    (0..len).map(move |i| (bytes[i / 8] >> (i % 8)) & 1 != 0)
}

pub(super) fn trace(
    raw_sha256: &str,
    branch: u32,
    index: usize,
    action: &[u8],
    sdk_plaintext: &[u8],
    sdk_recipient: &[u8; 43],
) -> Result<Value, String> {
    let cv = &action[0..32];
    let nf = &action[32..64];
    let cmx = &action[96..128];
    let epk = &action[128..160];
    let enc = &action[160..740];
    let out = &action[740..820];
    let mut calls = Vec::with_capacity(12);

    let mut ock_message = Vec::with_capacity(128);
    ock_message.extend_from_slice(&[0; 32]);
    ock_message.extend_from_slice(cv);
    ock_message.extend_from_slice(cmx);
    ock_message.extend_from_slice(epk);
    let ock = hash(&mut calls, "ock", b"Zcash_Orchardock", &ock_message, 32);
    let outgoing = decrypt(&mut calls, "out", &ock, out)?;
    let pkd_bytes: [u8; 32] = outgoing[..32].try_into().unwrap();
    let esk_bytes: [u8; 32] = outgoing[32..].try_into().unwrap();
    let pkd = Option::<pallas::Point>::from(pallas::Point::from_bytes(&pkd_bytes))
        .ok_or("invalid pkd")?;
    if bool::from(pkd.is_identity()) || pkd.to_bytes() != pkd_bytes {
        return Err("non-canonical or identity pkd".into());
    }
    let coordinates = Option::<pasta_curves::arithmetic::Coordinates<pallas::Affine>>::from(
        pkd.to_affine().coordinates(),
    )
    .ok_or("identity pkd")?;
    let mut xy = [0; 64];
    xy[..32].copy_from_slice(&coordinates.x().to_repr());
    xy[32..].copy_from_slice(&coordinates.y().to_repr());
    record(&mut calls, "pkd", &pkd_bytes, &xy);
    let esk = Option::<pallas::Scalar>::from(pallas::Scalar::from_repr(esk_bytes))
        .ok_or("invalid esk")?;
    if bool::from(esk.is_zero()) {
        return Err("zero esk".into());
    }
    let shared = (pkd * esk).to_bytes();
    let mut shared_input = Vec::with_capacity(64);
    shared_input.extend_from_slice(&esk_bytes);
    shared_input.extend_from_slice(&pkd_bytes);
    record(&mut calls, "shared", &shared_input, &shared);
    let mut kdf_message = Vec::with_capacity(64);
    kdf_message.extend_from_slice(&shared);
    kdf_message.extend_from_slice(epk);
    let key = hash(&mut calls, "kdf", b"Zcash_OrchardKDF", &kdf_message, 32);
    let plaintext = decrypt(&mut calls, "note", &key, enc)?;
    if plaintext != sdk_plaintext {
        return Err("complete SDK plaintext differs".into());
    }
    if plaintext[0] != 3 {
        return Err("invalid Ironwood plaintext version".into());
    }
    let d = &plaintext[1..12];
    if sdk_recipient[..11] != *d || sdk_recipient[11..] != pkd_bytes {
        return Err("SDK recipient differs".into());
    }
    let value = &plaintext[12..20];
    let seed = &plaintext[20..52];
    let mut expand = Vec::with_capacity(169);
    expand.extend_from_slice(seed);
    expand.push(4);
    expand.extend_from_slice(nf);
    let esk_hash: [u8; 64] = hash(&mut calls, "esk", b"Zcash_ExpandSeed", &expand, 64)
        .try_into()
        .unwrap();
    if pallas::Scalar::from_uniform_bytes(&esk_hash) != esk {
        return Err("derived esk differs".into());
    }
    let hasher = pallas::Point::hash_to_curve("z.cash:Orchard-gd");
    let mut gd = hasher(d);
    if bool::from(gd.is_identity()) {
        gd = hasher(&[]);
    }
    if bool::from(gd.is_identity()) {
        return Err("identity diversified base".into());
    }
    let gd_bytes = gd.to_bytes();
    let mut gd_input = b"z.cash:Orchard-gd".to_vec();
    gd_input.extend_from_slice(d);
    record(&mut calls, "gd", &gd_input, &gd_bytes);
    expand[32] = 9;
    let psi_hash: [u8; 64] = hash(&mut calls, "psi", b"Zcash_ExpandSeed", &expand, 64)
        .try_into()
        .unwrap();
    let psi = pallas::Base::from_uniform_bytes(&psi_hash).to_repr();
    expand.truncate(32);
    expand.push(11);
    expand.extend_from_slice(&gd_bytes);
    expand.extend_from_slice(&pkd_bytes);
    expand.extend_from_slice(value);
    expand.extend_from_slice(nf);
    expand.extend_from_slice(&psi);
    let rcm_hash: [u8; 64] = hash(&mut calls, "rcm", b"Zcash_ExpandSeed", &expand, 64)
        .try_into()
        .unwrap();
    let rcm = pallas::Scalar::from_uniform_bytes(&rcm_hash);
    let mut commit_input = b"z.cash:Orchard-NoteCommit".to_vec();
    commit_input.extend_from_slice(&rcm.to_repr());
    commit_input.extend_from_slice(&gd_bytes);
    commit_input.extend_from_slice(&pkd_bytes);
    commit_input.extend_from_slice(value);
    commit_input.extend_from_slice(nf);
    commit_input.extend_from_slice(&psi);
    let message = bits(&gd_bytes, 256)
        .chain(bits(&pkd_bytes, 256))
        .chain(bits(value, 64))
        .chain(bits(nf, 255))
        .chain(bits(&psi, 255));
    let commitment = Option::<pallas::Base>::from(
        sinsemilla::CommitDomain::new("z.cash:Orchard-NoteCommit").short_commit(message, &rcm),
    )
    .ok_or("exceptional note commitment")?
    .to_repr();
    record(&mut calls, "commit", &commit_input, &commitment);
    if commitment.as_slice() != cmx {
        return Err("note commitment differs".into());
    }
    let derived_epk = (gd * esk).to_bytes();
    let mut epk_input = Vec::with_capacity(64);
    epk_input.extend_from_slice(&esk_bytes);
    epk_input.extend_from_slice(&gd_bytes);
    record(&mut calls, "epk", &epk_input, &derived_epk);
    if derived_epk.as_slice() != epk {
        return Err("ephemeral key differs".into());
    }
    Ok(json!({
        "rawSha256": raw_sha256, "branchId": branch, "actionIndex": index,
        "action": hex::encode(action), "calls": calls, "sdkPlaintext": hex::encode(sdk_plaintext),
    }))
}
