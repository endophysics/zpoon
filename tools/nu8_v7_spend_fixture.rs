//! Qualification only: open the public deterministic test recipient's H603
//! Ironwood output, prove its spend once, and sign the original V7 messages.
//! No production key or arbitrary recipient is accepted on the input channel.
use std::{env, fs, io::{self, BufRead, Write}};
use orchard::{
    builder::{Builder, BundleType},
    bundle::{BundleVersion, Flags},
    circuit::{OrchardCircuitVersion, ProvingKey},
    keys::{FullViewingKey, PreparedIncomingViewingKey, Scope, SpendAuthorizingKey, SpendingKey},
    note::{ExtractedNoteCommitment, Nullifier, TransmittedNoteCiphertext},
    note_encryption::{IronwoodDomain, NoteBytesData},
    primitives::redpallas::{SpendAuth, VerificationKey},
    tree::{MerkleHashOrchard, MerklePath},
    value::ValueCommitment,
    Action,
};
use rand::{rngs::StdRng, SeedableRng};
use serde_json::{json, Value};
use zcash_note_encryption::try_note_decryption;

fn action(raw: &[u8; 820]) -> Action<()> {
    let cv = ValueCommitment::from_bytes(raw[..32].try_into().unwrap()).unwrap();
    let nf = Nullifier::from_bytes(raw[32..64].try_into().unwrap()).unwrap();
    let rk = VerificationKey::<SpendAuth>::try_from(<[u8; 32]>::try_from(&raw[64..96]).unwrap()).unwrap();
    let cmx = ExtractedNoteCommitment::from_bytes(raw[96..128].try_into().unwrap()).unwrap();
    let ciphertext = TransmittedNoteCiphertext {
        epk_bytes: raw[128..160].try_into().unwrap(),
        enc_ciphertext: NoteBytesData(raw[160..740].try_into().unwrap()),
        out_ciphertext: raw[740..].try_into().unwrap(),
    };
    Action::from_parts(nf, rk, cmx, ciphertext, cv, ()).unwrap()
}

fn bytes<const N: usize>(value: &Value) -> [u8; N] {
    hex::decode(value.as_str().unwrap()).unwrap().try_into().unwrap()
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let [_, input]: [String; 2] = env::args().collect::<Vec<_>>().try_into().map_err(|_| "expected fixture input")?;
    let input: Value = serde_json::from_slice(&fs::read(input)?)?;
    let key = SpendingKey::from_bytes([0x42; 32]).unwrap();
    let fvk = FullViewingKey::from(&key);
    let ivk = PreparedIncomingViewingKey::new(&fvk.to_ivk(Scope::External));
    let creators = input["actions"].as_array().ok_or("fixture Action rows")?;
    let mut notes = Vec::new();
    for (index, fields) in creators.iter().enumerate() {
        let a = action(&bytes(&fields["effect"]));
        if let Some((note, address, _)) = try_note_decryption(&IronwoodDomain::for_action(&a), &ivk, &a) {
            if note.value().inner() == 3 && address == fvk.address_at(0u32, Scope::External) {
                assert_eq!(ExtractedNoteCommitment::from(note.commitment()), *a.cmx());
                assert_eq!(note.rho().to_bytes(), a.nullifier().to_bytes());
                notes.push((index, fields, note));
            }
        }
    }
    let [(creator, fields, note)] = notes.try_into().map_err(|_| "expected exactly one positive fixture output")?;
    let position: u32 = fields["position"].as_u64().ok_or("fixture position")?.try_into()?;
    let siblings = fields["siblings"].as_array().ok_or("fixture path")?;
    assert_eq!(siblings.len(), 32);
    let path = MerklePath::from_parts(position, std::array::from_fn(|i| MerkleHashOrchard::from_bytes(&bytes(&siblings[i])).unwrap()));
    let anchor = path.root(note.commitment().into());
    assert_eq!(anchor.to_bytes(), bytes(&input["anchor"]));
    let nf = note.nullifier(&fvk).to_bytes();
    let commitment = ExtractedNoteCommitment::from(note.commitment()).to_bytes();
    let mut rng = StdRng::from_seed([0xb4; 32]);
    let mut builder = Builder::new(BundleType::DEFAULT, BundleVersion::ironwood_v3(), Flags::ENABLED, anchor)?;
    builder.add_spend(fvk, note, path)?;
    let (b, meta) = builder.build::<i64>(&mut rng)?.ok_or("missing Ironwood bundle")?;
    let spend = meta.spend_action_index(0).ok_or("missing real spend")?;
    let b = b.create_proof(&ProvingKey::build(OrchardCircuitVersion::PostNu6_3), &mut rng)?;
    let ask = SpendAuthorizingKey::from(&key);
    let base = b.clone().apply_signatures(&mut rng, [0; 32], std::slice::from_ref(&ask))?;
    let count = base.actions().len();
    assert_eq!(*base.value_balance(), 3);
    assert_eq!(base.actions().iter().nth(spend).unwrap().nullifier().to_bytes(), nf);
    let witness = json!({"creatorAction":creator, "position":position, "anchor":hex::encode(anchor.to_bytes()),
        "commitment":hex::encode(commitment),"nullifier":hex::encode(nf),"oldValue":3,"spendAction":spend});
    let mut effect = vec![u8::try_from(count)?];
    for action in base.actions().iter() {
        effect.extend_from_slice(&action.cv_net().to_bytes());
        effect.extend_from_slice(&action.nullifier().to_bytes());
        effect.extend_from_slice(&<[u8; 32]>::from(action.rk()));
        effect.extend_from_slice(&action.cmx().to_bytes());
        let ct = action.encrypted_note();
        effect.extend_from_slice(&ct.epk_bytes);
        effect.extend_from_slice(&ct.enc_ciphertext.0);
        effect.extend_from_slice(&ct.out_ciphertext);
    }
    effect.push(base.flag_byte());
    let proof = base.authorization().proof().as_ref();
    let mut prefix = anchor.to_bytes().to_vec();
    prefix.push(253);
    prefix.extend_from_slice(&u16::try_from(proof.len())?.to_le_bytes());
    prefix.extend_from_slice(proof);
    let out = io::stdout();
    let mut out = out.lock();
    for line in io::stdin().lock().lines() {
        let request: Value = serde_json::from_str(&line?)?;
        let messages = request["messages"].as_array().ok_or("fixture messages")?;
        assert!(messages.is_empty() || messages.len() == count + 1);
        let mut auth = prefix.clone();
        for i in 0..=count {
            auth.extend_from_slice(&[1, 0]);
            let signature = if messages.is_empty() { [0u8; 64] } else {
                let signed = b.clone().apply_signatures(&mut rng, bytes(&messages[i]), std::slice::from_ref(&ask))?;
                if i == count { signed.authorization().binding_signature().into() }
                else { signed.actions().iter().nth(i).unwrap().authorization().into() }
            };
            auth.extend_from_slice(&signature);
        }
        serde_json::to_writer(&mut out, &json!({"effect":hex::encode(&effect), "auth":hex::encode(auth), "balance":3, "known":witness}))?;
        writeln!(out)?;
        out.flush()?;
    }
    Ok(())
}
