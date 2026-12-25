//! Source-bound historical test-note proof factory. Public keys only.
//! JSONL protocol: {"fixture":"sapling-historical"|"orchard-historical","messages":[hex32,...]}.
//! CORPUS alone selects the frozen withdrawal fixtures. CORPUS SEED32 CHANGE
//! generates the broader proofs once, then signs each supplied site's message
//! against those same proven bundles. Empty messages emit unsigned proof material.
use std::{collections::BTreeSet,env,fs,io::{self,BufRead,Write},path::Path};
use incrementalmerkletree::{frontier::CommitmentTree,witness::IncrementalWitness};
use rand::{rngs::StdRng,SeedableRng};
use sapling_crypto::{note_encryption::{try_sapling_note_decryption,Zip212Enforcement},Node as SaplingNode};
use zcash_note_encryption::try_note_decryption;
use zebra_chain::{block::Block,serialization::ZcashDeserialize};
use serde_json::{json,Value};

type Recovered = (
    sapling_crypto::Note, sapling_crypto::MerklePath,
    orchard::Note, orchard::tree::MerklePath, [Value;2],
);

fn orchard_note(note: &orchard::Note) -> Value {
    json!({
        "version":format!("{:?}", note.version()), "value":note.value().inner(),
        "recipient":hex::encode(note.recipient().to_raw_address_bytes()),
        "rho":hex::encode(note.rho().to_bytes()), "rseed":hex::encode(note.rseed().as_bytes()),
        "commitmentWire":hex::encode(orchard::note::ExtractedNoteCommitment::from(note.commitment()).to_bytes()),
    })
}

fn recover(root:&Path)->Result<Recovered,String>{
    let sx=sapling_crypto::zip32::ExtendedSpendingKey::master(&[0xf4;32]).ok_or("sapling key")?;
    let sk=sx.to_diversifiable_full_viewing_key();
    let si=sapling_crypto::note_encryption::PreparedIncomingViewingKey::new(&sk.fvk().vk.ivk());
    let ok=Option::<orchard::keys::SpendingKey>::from(orchard::keys::SpendingKey::from_bytes([0xd0;32])).ok_or("orchard key")?;
    let of=orchard::keys::FullViewingKey::from(&ok);
    let oi=orchard::keys::PreparedIncomingViewingKey::new(&of.to_ivk(orchard::keys::Scope::Internal));
    let mut st=CommitmentTree::<SaplingNode,32>::empty();
    let mut ot=CommitmentTree::<orchard::tree::MerkleHashOrchard,32>::empty();
    let mut sn=None; let mut on=None;
    let mut spent_sapling = BTreeSet::new();
    let mut spent_orchard = BTreeSet::new();
    for h in 0..=599u32 {
        let raw=fs::read(root.join(format!("blocks/{h:010}.raw"))).map_err(|e|e.to_string())?;
        let block=Block::zcash_deserialize(raw.as_slice()).map_err(|e|e.to_string())?;
        for (ordinal,tx) in block.transactions.iter().enumerate() {
            spent_sapling.extend(tx.sapling_spends().map(|s| s.nullifier().0));
            for (index,output) in tx.sapling_outputs().enumerate(){
                let node=SaplingNode::from_cmu(output.cmu());
                if let Some((_,w,_))=&mut sn { let w:&mut IncrementalWitness<SaplingNode,32>=w; w.append(node).map_err(|_|"sapling witness full")?; }
                let pos=st.size(); st.append(node).map_err(|_|"sapling tree full")?;
                if h==426 && pos==120 {
                    let (note,_,_)=try_sapling_note_decryption(&si,output,Zip212Enforcement::On).ok_or("sapling note decryption")?;
                    let origin = (ordinal,index,hex::encode(tx.hash().0));
                    sn=Some((note,IncrementalWitness::from_tree(st.clone()).ok_or("sapling witness")?,origin));
                }
            }
            for (index,action) in tx.orchard_actions().enumerate(){
                spent_orchard.insert(action.nullifier().to_bytes());
                let node=orchard::tree::MerkleHashOrchard::from_cmx(action.cmx());
                if let Some((_,w,_))=&mut on { let w:&mut IncrementalWitness<orchard::tree::MerkleHashOrchard,32>=w; w.append(node).map_err(|_|"orchard witness full")?; }
                let pos=ot.size();ot.append(node).map_err(|_|"orchard tree full")?;
                if h==483 && pos==21 {
                    let (note,_,_)=try_note_decryption(&orchard::note_encryption::OrchardDomain::for_action(action),&oi,action).ok_or("orchard note decryption")?;
                    let origin = (ordinal,index,hex::encode(tx.hash().0));
                    on=Some((note,IncrementalWitness::from_tree(ot.clone()).ok_or("orchard witness")?,origin));
                }
            }
        }
    }
    let (sap,sw,(si,sj,stid))=sn.ok_or("missing historical sapling note")?;
    let (orch,ow,(oi,oj,otid))=on.ok_or("missing historical orchard note")?;
    if sap.value().inner()!=50000 || orch.value().inner()!=723380 {return Err("historical note value mismatch".into());}
    if hex::encode(sw.root().to_bytes())!="36accd3d23e9aa4d746216175ced024ce1fc909ebe55bead7e5030443ab8762f" || hex::encode(ow.root().to_bytes())!="e8e1083d6b67d3192e6b60ee0d75946164e430f220d159909acba362cd7b181f" {return Err("historical anchor mismatch".into());}
    let sp=sw.path().ok_or("sapling path")?;
    let op=ow.path().ok_or("orchard path")?;
    let nf_s = sap.nf(sk.fvk().vk.nk(), u64::from(sp.position())).0;
    let nf_o = orch.nullifier(&of).to_bytes();
    if spent_sapling.contains(&nf_s) || spent_orchard.contains(&nf_o) {
        return Err("historical test note already spent".into());
    }
    let seed = match sap.rseed() {
        sapling_crypto::Rseed::AfterZip212(seed) => hex::encode(seed),
        _ => return Err("expected ZIP-212 note seed".into()),
    };
    let origins = [
        json!({"height":426,"ordinal":si,"index":sj,"txidWire":stid,"keySeed":244,
            "position":u64::from(sp.position()),"value":sap.value().inner(),"rseed":seed,
            "recipient":hex::encode(sap.recipient().to_bytes()),"nullifierWire":hex::encode(nf_s),
            "commitmentWire":hex::encode(sap.cmu().to_bytes()),"anchorWire":hex::encode(sw.root().to_bytes()),
            "pathWire":sp.path_elems().iter().map(|n| hex::encode(n.to_bytes())).collect::<Vec<_>>()}),
        json!({"height":483,"ordinal":oi,"index":oj,"txidWire":otid,"keySeed":208,"scope":"internal",
            "position":u64::from(op.position()),"note":orchard_note(&orch),"nullifierWire":hex::encode(nf_o),
            "anchorWire":hex::encode(ow.root().to_bytes()),
            "pathWire":op.path_elems().iter().map(|n| hex::encode(n.to_bytes())).collect::<Vec<_>>()}),
    ];
    Ok((sap,sp,orch,op.into(),origins))
}

type SBundle=sapling_crypto::Bundle<sapling_crypto::builder::InProgress<sapling_crypto::builder::Proven,sapling_crypto::builder::Unsigned>,i64>;
type OBundle=orchard::bundle::Bundle<orchard::builder::InProgress<orchard::Proof,orchard::builder::Unauthorized>,i64>;
fn messages(v:&Value,count:usize)->Result<Vec<[u8;32]>,String>{
    let arr=v["messages"].as_array().ok_or("messages")?;
    if !arr.is_empty() && arr.len()!=count {return Err("message count".into());}
    arr.iter().map(|x|{let b=hex::decode(x.as_str().ok_or("message string")?).map_err(|e|e.to_string())?;b.try_into().map_err(|_|"message width".to_string())}).collect()
}
fn sapling(bundle:&SBundle,key:&sapling_crypto::zip32::ExtendedSpendingKey,anchor:sapling_crypto::Anchor,v:&Value)->Result<Value,String>{
    let spends=bundle.shielded_spends();let outputs=bundle.shielded_outputs();let msgs=messages(v,spends.len()+1)?;
    let mut sigs=Vec::new();
    for i in 0..=spends.len(){
        if msgs.is_empty(){sigs.push([0u8;64]);continue;}
        let signed=bundle.clone().apply_signatures(&mut StdRng::from_seed([0x80+i as u8;32]),msgs[i],&[key.expsk().ask().clone()]).map_err(|e|e.to_string())?;
        sigs.push(if i<spends.len(){(*signed.shielded_spends()[i].spend_auth_sig()).into()}else{signed.authorization().binding_sig.into()});
    }
    let mut effect=vec![spends.len() as u8];
    for s in spends {effect.extend_from_slice(&s.cv().to_bytes());effect.extend_from_slice(&s.nullifier().0);effect.extend_from_slice(&<[u8;32]>::from(*s.rk()));}
    effect.push(outputs.len() as u8);
    for o in outputs {effect.extend_from_slice(&o.cv().to_bytes());effect.extend_from_slice(&o.cmu().to_bytes());effect.extend_from_slice(&o.ephemeral_key().0);effect.extend_from_slice(o.enc_ciphertext());effect.extend_from_slice(o.out_ciphertext());}
    let mut auth=anchor.to_bytes().to_vec();
    for s in spends {auth.extend_from_slice(s.zkproof());}
    for sig in &sigs[..spends.len()] {auth.extend_from_slice(&[1,0]);auth.extend_from_slice(sig);}
    for o in outputs {auth.extend_from_slice(o.zkproof());}
    auth.extend_from_slice(&[1,0]);auth.extend_from_slice(&sigs[spends.len()]);
    Ok(json!({"effect":hex::encode(effect),"auth":hex::encode(auth),"balance":*bundle.value_balance()}))
}
fn compact(out:&mut Vec<u8>,n:usize){if n<253{out.push(n as u8)}else{out.push(253);out.extend_from_slice(&(n as u16).to_le_bytes())}}
fn orchard(bundle:&OBundle,key:&orchard::keys::SpendingKey,v:&Value)->Result<Value,String>{
    let ask=orchard::keys::SpendAuthorizingKey::from(key);let count=bundle.actions().len();let msgs=messages(v,count+1)?;
    let base=bundle.clone().apply_signatures(StdRng::from_seed([41;32]),[0;32],std::slice::from_ref(&ask)).map_err(|e|format!("{e:?}"))?;
    let mut effect=Vec::new();compact(&mut effect,count);
    for a in base.actions().iter(){let e=a.encrypted_note();effect.extend_from_slice(&a.cv_net().to_bytes());effect.extend_from_slice(&a.nullifier().to_bytes());effect.extend_from_slice(&<[u8;32]>::from(a.rk()));effect.extend_from_slice(&a.cmx().to_bytes());effect.extend_from_slice(&e.epk_bytes);effect.extend_from_slice(&e.enc_ciphertext.0);effect.extend_from_slice(&e.out_ciphertext);}
    effect.push(base.flag_byte());let mut auth=base.anchor().to_bytes().to_vec();let proof=base.authorization().proof().as_ref();compact(&mut auth,proof.len());auth.extend_from_slice(proof);
    for i in 0..=count {auth.extend_from_slice(&[1,0]);if msgs.is_empty(){auth.extend_from_slice(&[0;64]);continue;}
        let mut seed=[42;32];seed[..8].copy_from_slice(&(i as u64).to_le_bytes());
        let signed=bundle.clone().apply_signatures(StdRng::from_seed(seed),msgs[i],std::slice::from_ref(&ask)).map_err(|e|format!("{e:?}"))?;
        let sig=if i==count{<[u8;64]>::from(signed.authorization().binding_signature())}else{<[u8;64]>::from(signed.actions().iter().nth(i).ok_or("action")?.authorization())};auth.extend_from_slice(&sig);
    }
    Ok(json!({"effect":hex::encode(effect),"auth":hex::encode(auth),"balance":*bundle.value_balance()}))
}
fn main()->Result<(),Box<dyn std::error::Error>>{
    let args:Vec<_>=env::args().collect();
    let broad = match args.as_slice() {
        [_,_] => None,
        [_,_,seed,change] => {
            let seed:[u8;32] = hex::decode(seed)?.try_into().map_err(|_|"proof seed width")?;
            let change:u64 = change.parse()?;
            if !(1..723380).contains(&change) {return Err("Orchard change must leave a net withdrawal".into());}
            Some((seed,change))
        }
        _ => return Err("usage: nu8-suffix-spends-factory CORPUS [SEED32 CHANGE]".into()),
    };
    let (sn,sp,on,op,origins)=recover(Path::new(&args[1]))?;
    let sk=sapling_crypto::zip32::ExtendedSpendingKey::master(&[0xf4;32]).ok_or("sapling key")?;
    let sa=sapling_crypto::Anchor::from(sp.root(SaplingNode::from_cmu(&sn.cmu())));
    let mut sb=sapling_crypto::builder::Builder::new(Zip212Enforcement::On,sapling_crypto::builder::BundleType::Transactional{bundle_required:false},sa);
    sb.add_spend(sk.to_diversifiable_full_viewing_key().fvk().clone(),sn,sp).map_err(|e|e.to_string())?;
    let mut rng=StdRng::from_seed(broad.map_or([0x81;32], |(seed,_)| seed));
    let (sb,_)=sb.build::<zcash_proofs::prover::LocalTxProver,zcash_proofs::prover::LocalTxProver,_,i64>(&[sk.clone()],&mut rng).map_err(|e|e.to_string())?.ok_or("sapling bundle")?;
    let prover=zcash_proofs::prover::LocalTxProver::bundled();let sb=sb.create_proofs(&prover,&prover,&mut rng,());
    let ok=Option::<orchard::keys::SpendingKey>::from(orchard::keys::SpendingKey::from_bytes([0xd0;32])).ok_or("orchard key")?;let of=orchard::keys::FullViewingKey::from(&ok);
    let oa=op.root(on.commitment().into());
    let mut ob=orchard::builder::Builder::new(orchard::builder::BundleType::Transactional{bundle_required:true,pad_to_minimum:Some(2)},orchard::bundle::BundleVersion::orchard_v3(),orchard::bundle::Flags::CROSS_ADDRESS_DISABLED,oa).map_err(|e|format!("{e:?}"))?;
    let owner = orchard::keys::Scope::Internal;
    let change_recipient = of.address_at(0u32,owner);
    ob.add_spend(of.clone(),on,op).map_err(|e|format!("{e:?}"))?;
    if let Some((_,change)) = broad {
        ob.add_change_output(of.clone(),None,change_recipient,orchard::value::NoteValue::from_raw(change),[0;512])
            .map_err(|e|format!("{e:?}"))?;
    }
    let (ob,meta)=ob.build::<i64>(&mut rng).map_err(|e|format!("{e:?}"))?.ok_or("orchard bundle")?;
    let metadata = if let Some((_,change)) = broad {
        let spend = meta.spend_action_index(0).ok_or("historical Orchard input index")?;
        let index = meta.output_action_index(0).ok_or("Orchard change output index")?;
        let ivk = orchard::keys::PreparedIncomingViewingKey::new(&of.to_ivk(owner));
        let action = ob.actions().iter().nth(index).ok_or("Orchard change action")?;
        let (note,recipient,_) = try_note_decryption(
            &orchard::note_encryption::OrchardDomain::for_action(action),&ivk,action,
        ).ok_or("cannot recover internal change")?;
        if note.value().inner()!=change || recipient!=change_recipient {
            return Err("restricted Orchard change disagrees with selection".into());
        }
        Some(json!({
            "sapling":{"origin":origins[0],"realSpend":0,"circuit":"Sapling/Groth16"},
            "orchard":{"origin":origins[1],"realSpend":spend,"changeOutput":index,
                "change":orchard_note(&note),"circuit":"Orchard-v3/PostNu6_3"}
        }))
    } else {None};
    let pk=orchard::circuit::ProvingKey::build(orchard::circuit::OrchardCircuitVersion::PostNu6_3);let ob=ob.create_proof(&pk,&mut rng).map_err(|e|format!("{e:?}"))?;
    let stdin=io::stdin();let mut out=io::BufWriter::new(io::stdout().lock());
    for line in stdin.lock().lines() {
        let v:Value=serde_json::from_str(&line?)?;
        let result=match v["fixture"].as_str() {
            Some("sapling-historical")=>sapling(&sb,&sk,sa,&v),
            Some("orchard-historical")=>orchard(&ob,&ok,&v),
            Some("note-provenance")=>metadata.clone().ok_or_else(||"requires broad proof mode".into()),
            _=>Err("unknown fixture".into()),
        };
        let value=match result{Ok(x)=>x,Err(e)=>json!({"error":e})};
        serde_json::to_writer(&mut out,&value)?;
        writeln!(out)?;
        out.flush()?;
    }
    Ok(())
}
