//! Real re-mined consensus mutations and repairable receipt-protocol controls.

use crate::{
    historical_corpus::{self, Corpus},
    historical_io::{compare_snapshots, snapshot, write_json},
    historical_replay::{self, array, number, require_outcome, require_string, require_u64, string, validate_operational_transport_response, Archive, Candidate, Live, Options, Progress},
};
use validation_core::historical::{validate_hex, LoadedProfile, PrefixEntry, MAX_BLOCK_BYTES};
use anyhow::{bail, ensure, Context, Result};
use serde::Serialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::time::{Duration, Instant};

#[derive(Serialize)]
#[serde(rename_all="camelCase")]
struct MutateRequest<'a>{schema_version:u32,command:&'static str,raw_block:&'a str,kind:&'a str,seed:u64}
#[derive(Serialize)]
#[serde(rename_all="camelCase")]
struct FinalizeRequest<'a>{schema_version:u32,command:&'static str,receipts:&'a [Value]}

pub(crate) fn at_parent(options:&Options,archive:&mut Archive,profile:&LoadedProfile,corpus:&Corpus,
    live:&mut Live,lane:&str,parent:&PrefixEntry,row:&PrefixEntry,raw_hex:&str,progress:&mut Progress)->Result<()> {
    let seeds=corpus.manifest.coverage.get("fuzzSeeds").and_then(Value::as_array).context("era corpus omits declared fuzz seeds")?;
    let selected=seeds.iter().find(|seed|seed.get("height").and_then(Value::as_u64)==Some(u64::from(row.height)));
    let Some(selected)=selected else{return Ok(());};
    ensure!(selected.get("era").and_then(Value::as_str)==Some(profile.document.consensus.activations.era_at(row.height)),
        "fuzz seed has the wrong actual era");
    let projected=live.candidate.project(raw_hex)?;
    require_outcome(&projected,"ok")?;
    let block=projected.get("block").context("fuzz seed projection missing")?;
    let mut kinds=vec!["header_version","merkle","coinbase_value"];
    for transaction in array(block,"transactions")?.iter().skip(1){
        if !array(transaction,"joinSplits")?.is_empty(){kinds.push("joinsplit_signature");}
        if !array(transaction,"saplingSpends")?.is_empty() || !array(transaction,"saplingCommitments")?.is_empty(){kinds.push("sapling_proof");}
        if !array(transaction,"inputs")?.is_empty(){kinds.push("script");}
        if transaction.get("overwintered")==Some(&Value::Bool(true)){kinds.push("expiry");}
    }
    kinds.sort_unstable();kinds.dedup();
    let seconds=options.fuzz_seconds.div_ceil(6).max(1);
    let started=Instant::now();
    let duration=Duration::from_secs(seconds);
    let mut random=options.fuzz_seed ^ u64::from(row.height).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let mut iterations=0u64;
    let mut mutation_counts=std::collections::BTreeMap::new();
    while started.elapsed()<duration {
        random^=random<<13;random^=random>>7;random^=random<<17;
        let kind=kinds[(random%kinds.len() as u64) as usize];
        let name=format!("fuzz-{:010}-{iterations:010}",row.height);
        let mutation_seed = if kind == "expiry" { u64::from(row.height) } else { random };
        let mut mutated=live.candidate.primitives.call(&MutateRequest{schema_version:2,command:"mutate",raw_block:raw_hex,kind,seed:mutation_seed})?;
        require_outcome(&mutated,"ok")?;
        let encoded=mutated.get_mut("rawBlock").context("mutator omitted original raw bytes")?.take();
        let Value::String(encoded)=encoded else{bail!("mutator raw block is not hexadecimal");};
        validate_hex(&encoded,None,"mutated raw block")?;
        let raw=hex::decode(&encoded)?;
        ensure!(!raw.is_empty() && raw.len()<=MAX_BLOCK_BYTES,"mutator exceeded consensus block domain");
        let sha=hex::encode(Sha256::digest(&raw));
        let path=format!("fuzz/{name}.raw");
        historical_corpus::retain_raw(&archive.root.join("inputs"),&path,&raw)?;
        let mutant=PrefixEntry{height:row.height,block_hash:String::new(),raw_sha256:sha.clone(),path:path.clone()};
        write_json(&archive.root.join("inputs/fuzz").join(format!("{name}.json")),&json!({"schemaVersion":2,
            "name":name,"kind":kind,"seed":mutation_seed,"selectionSeed":random,"parent":parent,"candidate":mutant,"expectedOutcome":"rejected"}))?;
        progress.control=Some(name.clone());progress.attempted_height=Some(row.height);progress.raw_sha256=Some(sha);
        progress.phase="remined_consensus_fuzz".to_owned();
        let before=historical_replay::compare_state(archive,live,lane,parent.height,&format!("{name}-before"))?;
        let candidate=live.candidate.decide(profile,&mutant,&encoded,corpus.manifest.received_at)?;
        let references=live.reference(&encoded,false)?;
        let source_negative=references.iter().any(|response|response.get("outcome").and_then(Value::as_str)==Some("rejected"));
        let observed_negative=candidate.outcome=="rejected" && source_negative;
        archive.record(&json!({"kind":"randomized_consensus_fuzz","lane":lane,"name":name,"mutation":kind,"seed":mutation_seed,"selectionSeed":random,
            "parentHeight":parent.height,"height":row.height,"rawSha256":mutant.raw_sha256,"rawPath":format!("inputs/{path}"),
            "candidate":candidate,"references":references,"observedConsensusNegative":observed_negative,
            "construction":"actual configured Equihash/target re-solved; normal candidate and independent full-source paths"}))?;
        ensure!(observed_negative,"re-mined fuzz case{name} was a differential mismatch or invalid negative construction");
        let after=historical_replay::compare_state(archive,live,lane,parent.height,&format!("{name}-after"))?;
        compare_snapshots(&before,&after,&archive.root.join("diagnostics").join(format!("{lane}-{name}-nonmutation.json")))?;
        *mutation_counts.entry(kind).or_insert(0u64)+=1;
        iterations=iterations.checked_add(1).context("fuzz iteration counter overflow")?;
    }
    ensure!(iterations>0,"fuzz lane did not execute any actual consensus cases");
    archive.record(&json!({"kind":"era_fuzz_campaign","lane":lane,"era":profile.document.consensus.activations.era_at(row.height),
        "height":row.height,"seed":options.fuzz_seed,"requestedSeconds":seconds,"observedSeconds":started.elapsed().as_secs_f64(),
        "iterations":iterations,"mutations":mutation_counts,"fixtureCasesCredited":0,"setupCredited":false}))?;
    progress.control=None;
    Ok(())
}

pub(crate) fn receipt_controls(options:&Options,archive:&mut Archive,profile:&LoadedProfile,corpus:&Corpus,progress:&mut Progress)->Result<()> {
    progress.lane="receipt-controls".to_owned();progress.phase="receipt_protocol".to_owned();
    let mut candidate=Candidate::start(options,archive,profile,"receipt-controls")?;
    candidate.initialize(profile)?;
    let initialized=snapshot(&mut candidate.lean,&archive.root.join("snapshots/receipt-controls/initialized"))?;
    check_transport_rejection(archive,&mut candidate,"unsupported_schema_version",
        &json!({"schemaVersion":3,"command":"snapshot"}),&initialized,progress)?;
    check_transport_rejection(archive,&mut candidate,"malformed_receipt_shape",
        &json!({"schemaVersion":2,"command":"finalize","receipts":[{"job":null}]}),&initialized,progress)?;
    check_transport_rejection(archive,&mut candidate,"unexpected_error_shape",
        &json!({"schemaVersion":2,"command":"snapshot","reason":{"code":"forged"}}),&initialized,progress)?;
    check_operational(archive,&mut candidate,"finalize_before_prepare",&json!({"schemaVersion":2,"command":"finalize","receipts":[]}),
        "prepare required",&initialized,progress)?;
    let (repeated_initialize, _) = candidate.initialize_with_receipt(profile)?;
    require_outcome(&repeated_initialize,"operational")?;
    require_string(&repeated_initialize,"reason","already initialized")?;
    let after_reinitialize=snapshot(&mut candidate.lean,&archive.root.join("snapshots/receipt-controls/already-initialized"))?;
    compare_snapshots(&initialized,&after_reinitialize,&archive.root.join("diagnostics/receipt-already-initialized.json"))?;
    archive.record(&json!({"kind":"receipt_protocol_lifecycle","name":"already_initialized_genuine_request",
        "expectedOutcome":"operational","expectedReason":"already initialized","response":repeated_initialize,
        "acceptedStateUnchanged":true,"genuineGenesisRequest":true,"consensusNegativeEvidence":false}))?;

    let mut index=corpus.index()?;
    let genesis=index.next()?.context("receipt probe lacks original genesis")?;
    let genesis_raw=corpus.raw(&genesis.path,&genesis.raw_sha256)?;
    historical_corpus::retain_raw(&archive.root.join("inputs/corpus"),&genesis.path,&genesis_raw)?;
    let canopy=profile.document.consensus.activations.canopy.context("receipt probe needs Canopy")?;
    let probe_height=corpus.manifest.coverage.get("receiptProbeHeight").map(|value|
        value.as_u64().context("receiptProbeHeight must be unsigned").and_then(|height|Ok(u32::try_from(height)?)))
        .transpose()?.unwrap_or(canopy.checked_add(1).context("receipt probe height overflow")?);
    ensure!(probe_height>canopy && probe_height<=corpus.manifest.last_height,
        "receipt probe must be a post-activation Canopy block with parent history context");
    progress.last_agreed_height=Some(0);progress.control=None;
    let mut prefix=Vec::new();
    let (row,encoded)=loop {
        let row=index.next()?.context("receipt probe lacks its original candidate")?;
        let raw=corpus.raw(&row.path,&row.raw_sha256)?;
        historical_corpus::retain_raw(&archive.root.join("inputs/corpus"),&row.path,&raw)?;
        let encoded=hex::encode(&raw);
        progress.attempted_height=Some(row.height);progress.raw_sha256=Some(row.raw_sha256.clone());
        if row.height==probe_height {break (row,encoded);}
        progress.phase="receipt_prefix".to_owned();
        let accepted=candidate.decide(profile,&row,&encoded,corpus.manifest.received_at)?;
        ensure!(accepted.outcome=="accepted","original receipt-probe prefix was not accepted");
        progress.last_agreed_height=Some(row.height);
        prefix.push(row);
    };
    let parent=prefix.last().context("receipt probe has no accepted parent")?;
    ensure!(row.height==parent.height.checked_add(1).context("receipt probe parent height overflow")?
        && row.block_hash.len()==64,"receipt probe does not follow its accepted original parent");
    progress.phase="receipt_protocol".to_owned();
    let before=snapshot(&mut candidate.lean,&archive.root.join("snapshots/receipt-controls/before"))?;
    let (prepared,mut receipts)=candidate.prepare_execute(profile,&row,&encoded,corpus.manifest.received_at)?;
    require_outcome(&prepared,"prepared")?;
    ensure!(!receipts.is_empty() && receipts.iter().all(|receipt|receipt.get("ok")==Some(&Value::Bool(true))),
        "receipt controls require actual healthy primitive results");
    check_pending_snapshot(archive,&mut candidate,&before,"snapshot_pending_parent",progress)?;
    let projected=candidate.project(&encoded)?;
    require_outcome(&projected,"ok")?;
    let block=projected.get("block").context("receipt probe projection missing")?;
    check_operational(archive,&mut candidate,"prepare_while_pending",
        &json!({"schemaVersion":2,"command":"prepare","block":block,"receivedAt":corpus.manifest.received_at}),
        "finalize required",&before,progress)?;

    let missing=receipts.pop().context("missing receipt probe work")?;
    check_poison(archive,&mut candidate,&receipts,"missing_job",&before,progress)?;
    receipts.push(missing);
    let duplicate=receipts[0].clone();
    receipts.insert(0,duplicate);
    check_poison(archive,&mut candidate,&receipts,"duplicate_job",&before,progress)?;
    receipts.remove(0);
    if receipts.len()>1 {
        receipts.swap(0,1);
        check_poison(archive,&mut candidate,&receipts,"reordered_jobs",&before,progress)?;
        receipts.swap(0,1);
    }
    for field in ["profileSha256","parentHash","rawSha256","blockHash"] {
        let job=receipts[0].get_mut("job").and_then(Value::as_object_mut).context("receipt job missing")?;
        let original=job.get_mut(field).context("receipt binding field missing")?.take();
        let wrong=if original==Value::String("0".repeat(64)){"1".repeat(64)}else{"0".repeat(64)};
        job.insert(field.to_owned(),Value::String(wrong));
        check_poison(archive,&mut candidate,&receipts,field,&before,progress)?;
        receipts[0].get_mut("job").and_then(Value::as_object_mut).context("receipt job missing")?.insert(field.to_owned(),original);
    }
    poison_job_coordinate(archive,&mut candidate,&mut receipts,"height",u64::from(row.height).checked_add(1)
        .context("receipt probe height overflow")?,&before,progress)?;
    let first_job=receipts[0].get("job").context("receipt job missing")?;
    let kind=number(first_job,"kind")?;
    let kind_upper = receipts.iter().filter_map(|receipt| receipt.pointer("/job/kind").and_then(Value::as_u64))
        .max().context("receipt probe has no primitive kinds")?;
    poison_job_coordinate(archive,&mut candidate,&mut receipts,"kind",(kind+1)%(kind_upper+1),&before,progress)?;
    for field in ["txIndex","joinSplitIndex"] {
        let current=number(receipts[0].get("job").context("receipt job missing")?,field)?;
        poison_job_coordinate(archive,&mut candidate,&mut receipts,field,current.checked_add(1)
            .context("receipt coordinate overflow")?,&before,progress)?;
    }
    for field in ["sproutFrontier","saplingFrontier"] {
        let context=receipts.iter().position(|receipt|receipt.get("job").and_then(|job|job.get(field))
            .and_then(Value::as_str).is_some_and(|value|!value.is_empty()))
            .with_context(||format!("receipt probe needs actual populated {field} context"))?;
        let job=receipts[context].get_mut("job").and_then(Value::as_object_mut).context("receipt job missing")?;
        let original=job.get_mut(field).context("receipt tree context missing")?.take();
        job.insert(field.to_owned(),Value::String(String::new()));
        check_poison(archive,&mut candidate,&receipts,&format!("wrong_{field}_context"),&before,progress)?;
        receipts[context].get_mut("job").and_then(Value::as_object_mut).context("receipt job missing")?.insert(field.to_owned(),original);
    }
    let history=receipts.iter().position(|receipt|receipt.get("job").and_then(|job|job.get("kind")).and_then(Value::as_u64)==Some(9))
        .context("receipt probe must include an actual history append")?;
    let history_job=receipts[history].get_mut("job").and_then(Value::as_object_mut).context("history receipt job missing")?;
    let history_context=history_job.get_mut("history").and_then(Value::as_object_mut).context("history receipt lacks actual parent context")?;
    let original=history_context.get_mut("root").context("history parent root missing")?.take();
    let wrong=if original==Value::String("0".repeat(64)){"1".repeat(64)}else{"0".repeat(64)};
    history_context.insert("root".to_owned(),Value::String(wrong));
    check_poison(archive,&mut candidate,&receipts,"wrong_history_context",&before,progress)?;
    receipts[history].get_mut("job").and_then(Value::as_object_mut).context("history receipt job missing")?
        .get_mut("history").and_then(Value::as_object_mut).context("history receipt lacks actual parent context")?
        .insert("root".to_owned(),original);
    let sapling=receipts.iter().position(|receipt|receipt.get("job").and_then(|job|job.get("kind")).and_then(Value::as_u64)==Some(6))
        .context("receipt probe must include an actual Sapling verification job")?;
    for field in ["proofs","spendSignatures","bindingSignatures"] {
        let original=receipts[sapling].get_mut(field).context("Sapling receipt count missing")?.take();
        receipts[sapling][field]=json!(original.as_u64().context("Sapling receipt count is not unsigned")?
            .checked_add(1).context("Sapling count poison overflow")?);
        check_poison(archive,&mut candidate,&receipts,&format!("sapling_{field}"),&before,progress)?;
        receipts[sapling][field]=original;
    }
    let recovery=receipts.iter().position(|receipt|receipt.get("job").and_then(|job|job.get("kind")).and_then(Value::as_u64)==Some(10))
        .context("receipt probe must include actual zero-OVK coinbase recovery")?;
    let original=receipts[recovery].get_mut("recoveredOutputs").context("recovery output list missing")?.take();
    ensure!(original.as_array().is_some_and(|outputs|!outputs.is_empty()),"receipt probe needs a shielded coinbase output");
    receipts[recovery]["recoveredOutputs"]=json!([]);
    check_poison(archive,&mut candidate,&receipts,"recovery_missing_outputs",&before,progress)?;
    receipts[recovery]["recoveredOutputs"]=original;
    let original=receipts[recovery]["recoveredOutputs"][0]["outputIndex"].take();
    receipts[recovery]["recoveredOutputs"][0]["outputIndex"]=json!(1);
    check_poison(archive,&mut candidate,&receipts,"recovery_wrong_index",&before,progress)?;
    receipts[recovery]["recoveredOutputs"][0]["outputIndex"]=original;
    let original=receipts[history].get_mut("history").context("history receipt field missing")?.take();
    check_poison(archive,&mut candidate,&receipts,"missing_history_result",&before,progress)?;
    receipts[history]["history"]=original;

    ensure!(prefix.len()>=2,"receipt probe lacks a pre-Canopy parent for foreign receipt provenance");
    let foreign_row=parent;
    let foreign_raw=corpus.raw(&foreign_row.path,&foreign_row.raw_sha256)?;
    historical_corpus::retain_raw(&archive.root.join("inputs/corpus"),&foreign_row.path,&foreign_raw)?;
    let foreign_encoded=hex::encode(&foreign_raw);
    let mut other=Candidate::start(options,archive,profile,"receipt-controls-other-block")?;
    other.initialize(profile)?;
    replay_prefix(&mut other,archive,profile,corpus,&prefix[..prefix.len()-1])?;
    let (other_prepared,other_receipts)=other.prepare_execute(profile,foreign_row,&foreign_encoded,corpus.manifest.received_at)?;
    require_outcome(&other_prepared,"prepared")?;
    ensure!(!other_receipts.is_empty() && other_receipts.iter().all(|receipt|receipt.get("ok")==Some(&Value::Bool(true))),
        "foreign receipt session omitted genuine healthy primitive receipts");
    let source=receipt_provenance(&other_receipts)?;
    let target=receipt_provenance(&receipts)?;
    ensure!(source.get("blockHash")!=target.get("blockHash") && source.get("parentHash")!=target.get("parentHash"),
        "foreign receipt provenance does not identify a different original block and parent");
    let old = std::mem::replace(&mut receipts[0], other_receipts.into_iter().next().context("foreign header receipt missing")?);
    let foreign_response=check_poison(archive,&mut candidate,&receipts,"genuine_other_block_parent_receipts",&before,progress)?;
    receipts[0]=old;
    archive.record(&json!({"kind":"receipt_protocol_foreign_receipt","name":"genuine_other_block_parent_receipts",
        "source":source,"targetPending":target,"response":foreign_response,"actualOriginalReceipts":true,
        "independentlyReplayedSourceParent":true,"sameSelectedProfile":true,"consensusNegativeEvidence":false}))?;
    other.close()?;
    let mut alternate_options=options.clone();
    alternate_options.profile=options.root.join("profiles/zcash-historical-mainnet-v2.json");
    let alternate_profile=LoadedProfile::load(&alternate_options.profile)?;
    ensure!(alternate_profile.sha256!=profile.sha256,"receipt probe requires a genuinely different profile");
    let mut alternate=Candidate::start(&alternate_options,archive,&alternate_profile,"receipt-controls-other-profile")?;
    let (initialized, alternate_receipt)=alternate.initialize_with_receipt(&alternate_profile)?;
    require_outcome(&initialized,"initialized")?;
    let alternate_source=receipt_provenance(std::slice::from_ref(&alternate_receipt))?;
    let old=std::mem::replace(&mut receipts[0],alternate_receipt);
    let alternate_response=check_poison(archive,&mut candidate,&receipts,"genuine_other_profile_receipt",&before,progress)?;
    receipts[0]=old;
    archive.record(&json!({"kind":"receipt_protocol_profile_provenance","name":"genuine_other_profile_receipt",
        "source":alternate_source,"targetPending":target,"alternateInitialized":initialized,
        "response":alternate_response,"actualOriginalReceipt":true,"consensusNegativeEvidence":false}))?;
    alternate.close()?;

    let repaired=candidate.lean.call(&FinalizeRequest{schema_version:2,command:"finalize",receipts:&receipts})?;
    require_outcome(&repaired,"accepted")?;
    ensure!(number(&repaired,"height")?==u64::from(row.height),"repaired pending certificate failed to advance");
    require_string(&repaired,"blockHash",&row.block_hash)?;
    let after_repair=snapshot(&mut candidate.lean,&archive.root.join("snapshots/receipt-controls/repaired"))?;
    let repeated_finalize=check_operational(archive,&mut candidate,"repeated_finalize_after_repair",
        &json!({"schemaVersion":2,"command":"finalize","receipts":receipts}),"prepare required",&after_repair,progress)?;
    archive.record(&json!({"kind":"receipt_protocol_recovery","response":repaired,"repeatedFinalizeResponse":repeated_finalize,
        "actualOriginalReceipts":true,"providerForgeryClaim":false,"poisonsAreConsensusNegatives":false}))?;

    // Only the fast corpus has a healthy transparent spend with populated
    // prevouts. The full-PoW corpus supplies the Canopy overlap instead.
    let previous_outputs=if profile.document.consensus.pow.equihash_n==48 {
        Some(populated_previous_output_control(options,archive,profile,corpus,&prefix,progress)?)
    } else { None };
    let native_index=prefix.iter().position(|entry|entry.height==canopy)
        .context("receipt probe prefix lacks the Canopy activation block")?;
    let native_parent=native_index.checked_sub(1).and_then(|index|prefix.get(index))
        .context("receipt probe prefix lacks the Canopy activation parent")?;
    let native_row=&prefix[native_index];
    let native_raw=corpus.raw(&native_row.path,&native_row.raw_sha256)?;
    native_invalid_repair(options,archive,profile,corpus,&prefix[..native_index],native_parent,native_row,
        &hex::encode(native_raw),progress)?;
    let nu62_orchard_context = if profile.document.consensus.activations.nu6_2
        .is_some_and(|height| height <= corpus.manifest.last_height)
    {
        Some(nu62_orchard_receipt_context_controls(options, archive, profile, corpus, progress)?)
    } else {
        None
    };
    archive.record(&json!({"kind":"receipt_protocol_context_inventory","probe":receipt_provenance(&receipts)?,
        "actualPreviousOutputs":previous_outputs,"actualTreeContexts":["sproutFrontier","saplingFrontier"],
        "actualHistoryContext":true,"genuineOtherBlockParentReceipt":true,"genuineOtherProfileReceiptObserved":true,
        "nu62OrchardContext":nu62_orchard_context}))?;
    progress.control=None;
    candidate.close()
}

fn nu62_orchard_receipt_context_controls(options:&Options,archive:&mut Archive,profile:&LoadedProfile,
    corpus:&Corpus,progress:&mut Progress)->Result<Value> {
    let nu6_2 = profile.document.consensus.activations.nu6_2
        .context("NU6.2 receipt context control lacks activation")?;
    let nu5 = profile.document.consensus.activations.nu5
        .context("NU6.2 receipt context control lacks NU5 activation")?;
    ensure!(nu6_2 <= corpus.manifest.last_height,
        "NU6.2 receipt context control is outside the original corpus");
    let nu63 = profile.document.consensus.activations.nu6_3
        .filter(|&height| height <= corpus.manifest.last_height);
    progress.lane="receipt-controls-nu62".to_owned();
    progress.phase="receipt_nu62_context".to_owned();
    let mut candidate=Candidate::start(options,archive,profile,"receipt-controls-nu62")?;
    candidate.initialize(profile)?;
    let mut index=corpus.index()?;
    let genesis=index.next()?.context("NU6.2 receipt probe lacks original genesis")?;
    let genesis_raw=corpus.raw(&genesis.path,&genesis.raw_sha256)?;
    historical_corpus::retain_raw(&archive.root.join("inputs/corpus"),&genesis.path,&genesis_raw)?;
    let mut modern_started=false;
    let mut old_orchard_receipt=None;
    let mut nu62_result = None;
    while let Some(row)=index.next()? {
        let raw=corpus.raw(&row.path,&row.raw_sha256)?;
        historical_corpus::retain_raw(&archive.root.join("inputs/corpus"),&row.path,&raw)?;
        let raw_hex=hex::encode(raw);
        if row.height == nu5 {
            candidate.start_modern(options,archive,profile,"receipt-controls-nu62")?;
            modern_started=true;
        }
        progress.attempted_height=Some(row.height);progress.raw_sha256=Some(row.raw_sha256.clone());
        if nu63.and_then(|height| height.checked_add(2)) == Some(row.height) {
            nu63_v5_restriction_controls(archive, &mut candidate, profile, corpus, &row, &raw_hex)?;
            continue;
        }
        let (prepared,mut receipts)=candidate.prepare_execute(profile,&row,&raw_hex,corpus.manifest.received_at)?;
        require_outcome(&prepared,"prepared")?;
        ensure!(!receipts.is_empty() && receipts.iter().all(|receipt|receipt.get("ok")==Some(&Value::Bool(true))),
            "NU6.2 receipt context control requires actual healthy primitive receipts");
        if nu63 == Some(row.height) {
            nu63_activation_receipt_controls(archive, &mut candidate, profile, corpus, &row, &raw_hex, &mut receipts)?;
            continue;
        }
        let orchard=receipts.iter().position(|receipt| receipt.get("job")
            .and_then(|job|job.get("kind")).and_then(Value::as_u64)==Some(11));
        if row.height < nu6_2 {
            if let Some(orchard)=orchard {
                old_orchard_receipt=Some((row.clone(),receipts[orchard].clone()));
            }
        } else if let (Some((source_row,source_receipt)),Some(orchard)) = (&old_orchard_receipt,orchard) {
            ensure!(modern_started && source_row.height < nu6_2,
                "NU6.2 receipt context did not retain a genuinely pre-NU6.2 Orchard receipt");
            let before=snapshot(&mut candidate.lean,&archive.root.join("snapshots/receipt-controls")
                .join(format!("nu62-orchard-before-{}",row.height)))?;
            let source_job=source_receipt.get("job").context("old Orchard receipt lacks job")?.clone();
            let target_job=receipts[orchard].get("job").context("NU6.2 Orchard receipt lacks job")?.clone();
            ensure!(number(&source_job,"kind")?==11 && number(&target_job,"kind")?==11,
                "receipt context did not select Orchard primitive kind 11");
            let mut field_rejections=serde_json::Map::new();
            for field in ["height","profileSha256","parentHash","rawSha256"] {
                let job=receipts[orchard].get_mut("job").and_then(Value::as_object_mut)
                    .context("NU6.2 Orchard receipt job missing")?;
                let original=job.get_mut(field).with_context(||format!("NU6.2 Orchard receipt {field} missing"))?.take();
                let wrong=if field=="height" {
                    Value::from(original.as_u64().context("NU6.2 Orchard receipt height is not unsigned")?
                        .checked_add(1).context("NU6.2 Orchard receipt height overflow")?)
                } else if original==Value::String("0".repeat(64)) {
                    Value::String("1".repeat(64))
                } else {
                    Value::String("0".repeat(64))
                };
                job.insert(field.to_owned(),wrong);
                let name=format!("nu62_orchard_receipt_wrong_{field}");
                let response=check_poison(archive,&mut candidate,&receipts,&name,&before,progress)?;
                field_rejections.insert(field.to_owned(),response);
                receipts[orchard].get_mut("job").and_then(Value::as_object_mut)
                    .context("NU6.2 Orchard receipt job missing")?.insert(field.to_owned(),original);
            }
            let healthy=std::mem::replace(&mut receipts[orchard],source_receipt.clone());
            let reuse=check_poison(archive,&mut candidate,&receipts,"nu62_orchard_receipt_reused_pre_nu62",&before,progress)?;
            receipts[orchard]=healthy;
            let repaired=candidate.lean.call(&FinalizeRequest{schema_version:2,command:"finalize",receipts:&receipts})?;
            require_outcome(&repaired,"accepted")?;
            require_u64(&repaired,"height",u64::from(row.height))?;
            let result=json!({"source":job_provenance(&source_job)?,"target":job_provenance(&target_job)?,
                "targetedNativeKind":11,"fieldRejections":field_rejections,"reuseRejection":reuse,
                "rejectionStage":"finalize_receipt_coverage","acceptedStateUnchangedDuringPoisons":true,
                "repairResponse":repaired,"actualOriginalReceipts":true,
                "sourcePreNu62":true,"targetAtOrAfterNu62":true});
            archive.record(&json!({"kind":"receipt_protocol_orchard_context",
                "name":"nu62_orchard_receipt_bound_context","evidence":result.clone(),
                "consensusNegativeEvidence":false}))?;
            if nu63.is_none() {
                candidate.close()?;
                return Ok(result);
            }
            nu62_result = Some(result);
            old_orchard_receipt = None;
            continue;
        }
        if let (Some(earlier), Some(orchard)) = (&nu62_result, orchard) {
            let kind_at = |receipt: &Value| receipt.pointer("/job/kind").and_then(Value::as_u64);
            let tx_index = number(&receipts[orchard]["job"], "txIndex")?;
            if let Some(ironwood) = receipts.iter().position(|receipt| kind_at(receipt) == Some(15)
                && receipt.pointer("/job/txIndex").and_then(Value::as_u64) == Some(tx_index))
            {
                let before = snapshot(&mut candidate.lean, &archive.root.join("snapshots/receipt-controls/nu63-mixed-before"))?;
                let original = [&receipts[orchard]["job"], &receipts[ironwood]["job"]];
                let bindings = [job_provenance(original[0])?, job_provenance(original[1])?];
                receipts.swap(orchard, ironwood);
                let proof_swap = check_poison(archive, &mut candidate, &receipts, "nu63_swap_action_proof_receipts", &before, progress)?;
                receipts.swap(orchard, ironwood);
                let orchard_append = receipts.iter().find(|receipt| kind_at(receipt) == Some(12))
                    .context("mixed block lacks an Orchard append receipt")?;
                let wrong_frontier = orchard_append["job"]["orchardFrontier"].clone();
                let ironwood_append = receipts.iter().position(|receipt| kind_at(receipt) == Some(16))
                    .context("mixed block lacks an Ironwood append receipt")?;
                let frontier = &mut receipts[ironwood_append]["job"]["ironwoodFrontier"];
                ensure!(wrong_frontier.is_string() && frontier.is_string() && &wrong_frontier != frontier,
                    "mixed block must have distinct, populated pool frontier contexts");
                let healthy = std::mem::replace(frontier, wrong_frontier);
                let frontier_swap = check_poison(archive, &mut candidate, &receipts, "nu63_swap_action_frontier", &before, progress)?;
                receipts[ironwood_append]["job"]["ironwoodFrontier"] = healthy;
                let repaired = candidate.lean.call(&FinalizeRequest { schema_version: 2, command: "finalize", receipts: &receipts })?;
                require_outcome(&repaired, "accepted")?;
                require_u64(&repaired, "height", u64::from(row.height))?;
                require_string(&repaired, "blockHash", &row.block_hash)?;
                archive.record(&json!({"kind":"receipt_protocol_nu63_pool_binding","name":"nu63_action_proof_receipt_binding",
                    "jobs":bindings,"txIndex":tx_index,"proofSwap":proof_swap,"frontierSwap":frontier_swap,
                    "repairResponse":repaired,
                    "actualOriginalReceipts":true,"acceptedStateUnchangedDuringPoison":true,"consensusNegativeEvidence":false}))?;
                candidate.close()?;
                return Ok(earlier.clone());
            }
        }
        let accepted=candidate.lean.call(&FinalizeRequest{schema_version:2,command:"finalize",receipts:&receipts})?;
        require_outcome(&accepted,"accepted")?;
    }
    candidate.close()?;
    bail!("missing the required original Orchard circuit or mixed Ironwood receipt witnesses")
}

fn nu63_activation_receipt_controls(archive: &mut Archive, candidate: &mut Candidate, profile: &LoadedProfile,
    corpus: &Corpus, row: &PrefixEntry, raw: &str, receipts: &mut [Value]) -> Result<()> {
    let path = archive.root.join("snapshots/receipt-controls");
    let before = snapshot(&mut candidate.lean, &path.join("nu63-activation-before"))?;
    let staged = std::env::var_os(historical_replay::HISTORY_BLAKE2B_ENV).is_some();
    let mut checked = Vec::new();
    let mut checks = Vec::with_capacity(4);
    for (name, checked_name, kind, key, reason) in [
        ("nu63_wrong_recovery_version", None, 17, "/recoveredOutputs/0/plaintextVersion", "coinbase"),
        ("nu63_wrong_v3_node_count", Some("history-malformed-native-node-count"), 9, "/history/nodeCount", "history"),
        ("nu63_wrong_v3_entry_width", Some("history-malformed-native-entry-width"), 9, "/history/peaks/0/entry", "history"),
        ("nu63_wrong_auth_commitment", None, 13, "/blockCommitment", "commitment"),
    ] {
        let index = receipts.iter().position(|receipt| receipt.pointer("/job/kind").and_then(Value::as_u64) == Some(kind))
            .with_context(|| format!("activation lacks successful job {kind}"))?;
        let job = job_provenance(&receipts[index]["job"])?;
        let field = receipts[index].pointer_mut(key).with_context(|| format!("activation receipt lacks {key}"))?;
        let altered = match name {
            "nu63_wrong_recovery_version" if field.as_u64() == Some(3) => json!(2),
            "nu63_wrong_v3_node_count" if field.as_u64() == Some(1) => json!(2),
            "nu63_wrong_v3_entry_width" => {
                let entry = field.as_str().filter(|entry| entry.len() == 2 * 326).context("expected a V3 entry")?;
                json!(&entry[..2 * 253])
            }
            "nu63_wrong_auth_commitment" if field.as_str().is_some_and(|hash| hash.len() == 64) =>
                json!(if *field == json!("0".repeat(64)) {"1".repeat(64)} else {"0".repeat(64)}),
            _ => bail!("activation receipt has wrong original {key}"),
        };
        let original = std::mem::replace(field, altered.clone());
        let response = candidate.lean.call(&FinalizeRequest { schema_version: 2, command: "finalize", receipts })?;
        if let Some(checked_name) = checked_name.filter(|_| staged) {
            require_outcome(&response, "operational")?;
            require_string(&response, "reason", "native history receipt malformed")?;
            checked.push(json!({"name":checked_name,"stage":"native-history-shape","response":response,"fields":[
                {"field":key,"job":job,"before":original,"supplied":altered}]}));
        } else {
            require_outcome(&response, "rejected")?;
            require_string(&response, "stage", "finalize")?;
            require_string(&response, "reasonCode", reason)?;
        }
        let after = snapshot(&mut candidate.lean, &path.join(name))?;
        compare_snapshots(&before, &after, &archive.root.join("diagnostics").join(format!("{name}.json")))?;
        *receipts[index].pointer_mut(key).context("activation receipt field disappeared")? = original.clone();
        let (prepared, restored) = candidate.prepare_execute(profile, row, raw, corpus.manifest.received_at)?;
        require_outcome(&prepared, "prepared")?;
        ensure!(restored.as_slice() == &*receipts, "activation repair changed a healthy native receipt");
        checks.push(json!({"name":name,"job":job,"field":key,"before":original,"supplied":altered,"response":response}));
    }
    if staged {
        let history = receipts.iter().position(|receipt| receipt.pointer("/job/kind") == Some(&json!(9)))
            .context("checked activation lacks a native history receipt")?;
        let orchard = receipts.iter().position(|receipt| receipt.pointer("/job/kind") == Some(&json!(12)))
            .context("checked activation lacks an Orchard completion")?;
        let ironwood = receipts.iter().position(|receipt| receipt.pointer("/job/kind") == Some(&json!(16)))
            .context("checked activation lacks an Ironwood completion")?;
        let orchard_root = string(&receipts[orchard], "orchardRoot")?.to_owned();
        let ironwood_root = string(&receipts[ironwood], "ironwoodRoot")?.to_owned();
        ensure!(orchard_root.len() == 64 && ironwood_root.len() == 64 && orchard_root != ironwood_root,
                "checked activation requires distinguishable exact-width post-pool roots");
        let original_root = string(&receipts[history]["history"], "root")?;
        ensure!(original_root.len() == 64, "checked activation requires a valid-width history root");
        let replacement = if original_root.starts_with('0') { "1" } else { "0" };
        let wrong_root = format!("{}{}", replacement, &original_root[1..]);
        ensure!(receipts[history].pointer("/history/branchId") == Some(&json!(0x37a5165bu32)),
                "checked activation requires the original NU6.3 history branch");
        // The substituted NU7 branch also has V3 entry width: only the branch is wrong.
        for (name, stage, reason, changes) in [
            ("history-malformed-native-branch", "native-history-shape", "native history receipt malformed",
             vec![(history, "/history/branchId", json!(0x77190ad9u32))]),
            ("history-altered-native-result", "constructed-history-comparison", "history receipt disagrees",
             vec![(history, "/history/root", json!(wrong_root))]),
            ("history-swapped-post-pool-roots", "constructed-history-comparison", "history receipt disagrees",
             vec![(orchard, "/orchardRoot", json!(ironwood_root)), (ironwood, "/ironwoodRoot", json!(orchard_root))]),
        ] {
            let mut fields = Vec::with_capacity(changes.len());
            for (index, key, wrong) in changes {
                let job = job_provenance(&receipts[index]["job"])?;
                let field = receipts[index].pointer_mut(key).with_context(|| format!("missing {key}"))?;
                let original = std::mem::replace(field, wrong.clone());
                fields.push((index, key, job, original, wrong));
            }
            let response = candidate.lean.call(&FinalizeRequest { schema_version: 2, command: "finalize", receipts })?;
            require_outcome(&response, "operational")?;
            require_string(&response, "reason", reason)?;
            let after = snapshot(&mut candidate.lean, &path.join(name))?;
            compare_snapshots(&before, &after, &archive.root.join("diagnostics").join(format!("{name}.json")))?;
            for (index, key, _, original, _) in &fields {
                *receipts[*index].pointer_mut(key).context("checked activation receipt field disappeared")? = original.clone();
            }
            let (prepared, restored) = candidate.prepare_execute(profile, row, raw, corpus.manifest.received_at)?;
            require_outcome(&prepared, "prepared")?;
            ensure!(restored.as_slice() == &*receipts, "checked activation repair changed a healthy native receipt");
            let fields = fields.into_iter().map(|(_, key, job, before, supplied)|
                json!({"field":key,"job":job,"before":before,"supplied":supplied})).collect::<Vec<_>>();
            checked.push(json!({"name":name,"stage":stage,"fields":fields,"response":response}));
        }
    }
    let repaired = candidate.lean.call(&FinalizeRequest { schema_version: 2, command: "finalize", receipts })?;
    require_outcome(&repaired, "accepted")?;
    require_u64(&repaired, "height", u64::from(row.height))?;
    require_string(&repaired, "blockHash", &row.block_hash)?;
    if !checked.is_empty() {
        archive.record(&json!({"kind":"receipt_protocol_checked_history","controls":checked,"repairResponse":repaired,
            "acceptedStateUnchangedDuringPoisons":true,"consensusNegativeEvidence":false}))?;
    }
    archive.record(&json!({"kind":"receipt_protocol_nu63_activation","controls":checks,"repairResponse":repaired,
        "acceptedStateUnchangedDuringPoisons":true,"consensusNegativeEvidence":false}))
}

fn nu63_v5_restriction_controls(archive: &mut Archive, candidate: &mut Candidate, profile: &LoadedProfile,
    corpus: &Corpus, row: &PrefixEntry, raw: &str) -> Result<()> {
    let reply = candidate.project(raw)?;
    require_outcome(&reply, "ok")?;
    let original = reply.get("block").context("V5 restriction probe lacks its original block projection")?;
    require_string(original, "hash", &row.block_hash)?;
    require_string(original, "rawSha256", &row.raw_sha256)?;
    let transactions = array(original, "transactions")?;
    ensure!(transactions.len() == 2 && number(&transactions[1], "version")? == 5,
        "V5 restriction probe needs the actual H422 V5 Orchard spend");
    let ordinary = &transactions[1];
    let orchard = ordinary.get("orchard").filter(|bundle| bundle.is_object())
        .context("V5 restriction probe lacks an Orchard bundle")?;
    let path = archive.root.join("snapshots/receipt-controls/v5-restriction");
    let before = snapshot(&mut candidate.lean, &path.join("before"))?;
    require_u64(&before.state, "height", u64::from(row.height) - 1)?;
    require_string(&before.state, "tip", string(original, "parentHash")?)?;

    let mut checks = Vec::with_capacity(2);
    for (name, reason) in [("v5-orchard-inflow", "orchard_restricted"), ("v5-orchard-coinbase", "coinbase")] {
        let mut supplied = original.clone();
        if name == "v5-orchard-inflow" {
            supplied["transactions"][1]["orchard"]["valueBalance"] = json!(-1);
        } else {
            let coinbase = &mut supplied["transactions"][0];
            for field in ["version", "versionGroupId", "consensusBranchId", "overwintered", "authDigest"] {
                coinbase[field] = ordinary.get(field).with_context(|| format!("original V5 lacks {field}"))?.clone();
            }
            let mut bundle = orchard.clone();
            bundle["enableSpends"] = json!(false);
            bundle["enableOutputs"] = json!(true);
            bundle["valueBalance"] = json!(0);
            coinbase["orchard"] = bundle;
        }
        let response = candidate.lean.call(&json!({"schemaVersion":2,"command":"prepare",
            "block":supplied,"receivedAt":corpus.manifest.received_at}))?;
        require_outcome(&response, "rejected")?;
        require_string(&response, "stage", "prepare")?;
        require_string(&response, "reasonCode", reason)?;
        let after = snapshot(&mut candidate.lean, &path.join(name))?;
        compare_snapshots(&before, &after, &archive.root.join("diagnostics").join(format!("{name}-nonmutation.json")))?;
        checks.push(json!({"name":name,"response":response,"after":after.receipt()}));
    }

    let repair = candidate.decide(profile, row, raw, corpus.manifest.received_at)?;
    require_outcome(&repair.response, "accepted")?;
    require_string(&repair.response, "blockHash", &row.block_hash)?;
    archive.record(&json!({"kind":"receipt_protocol_nu63_v5_restrictions","lane":"receipt-controls-nu62",
        "scope":"supplied-projection","original":row,"profileSha256":profile.sha256,"before":before.receipt(),
        "controls":checks,"repairResponse":repair.response,"consensusNegativeEvidence":false}))
}

fn job_provenance(job:&Value)->Result<Value> {
    Ok(json!({"height":number(job,"height")?,"blockHash":string(job,"blockHash")?,
        "parentHash":string(job,"parentHash")?,"rawSha256":string(job,"rawSha256")?,
        "profileSha256":string(job,"profileSha256")?,"kind":number(job,"kind")?}))
}

fn replay_prefix(candidate:&mut Candidate,archive:&mut Archive,profile:&LoadedProfile,corpus:&Corpus,prefix:&[PrefixEntry])->Result<()> {
    for row in prefix {
        let raw=corpus.raw(&row.path,&row.raw_sha256)?;
        historical_corpus::retain_raw(&archive.root.join("inputs/corpus"),&row.path,&raw)?;
        let decision=candidate.decide(profile,row,&hex::encode(raw),corpus.manifest.received_at)?;
        ensure!(decision.outcome=="accepted","independent receipt-control prefix did not accept original height{}",row.height);
    }
    Ok(())
}

fn receipt_provenance(receipts:&[Value])->Result<Value> {
    let job=receipts.first().and_then(|receipt|receipt.get("job")).context("receipt provenance lacks a job")?;
    Ok(json!({"receiptCount":receipts.len(),"height":number(job,"height")?,"blockHash":string(job,"blockHash")?,
        "parentHash":string(job,"parentHash")?,"rawSha256":string(job,"rawSha256")?,"profileSha256":string(job,"profileSha256")?}))
}

fn check_pending_snapshot(archive:&mut Archive,candidate:&mut Candidate,before:&crate::historical_io::Snapshot,name:&str,
    progress:&mut Progress)->Result<()> {
    progress.control=Some(name.to_owned());
    let after=snapshot(&mut candidate.lean,&archive.root.join("snapshots/receipt-controls").join(name))?;
    compare_snapshots(before,&after,&archive.root.join("diagnostics").join(format!("receipt-{name}.json")))?;
    archive.record(&json!({"kind":"receipt_protocol_pending_snapshot","name":name,"observedOutcome":"snapshot_begin",
        "parentHeight":number(&before.state,"height")?,"parentHash":string(&before.state,"tip")?,
        "acceptedStateUnchanged":true,"consensusNegativeEvidence":false}))
}

fn check_transport_rejection(archive:&mut Archive,candidate:&mut Candidate,name:&str,request:&Value,
    before:&crate::historical_io::Snapshot,progress:&mut Progress)->Result<()> {
    progress.control=Some(name.to_owned());
    let response=candidate.lean.call(request)?;
    validate_operational_transport_response(&response)?;
    let after=snapshot(&mut candidate.lean,&archive.root.join("snapshots/receipt-controls").join(name))?;
    compare_snapshots(before,&after,&archive.root.join("diagnostics").join(format!("receipt-{name}.json")))?;
    archive.record(&json!({"kind":"historical_worker_transport_rejection","name":name,
        "request":request,"response":response,"responseLayout":"schemaVersion/outcome/reason",
        "acceptedStateUnchanged":true,"consensusNegativeEvidence":false}))
}

fn check_operational(archive:&mut Archive,candidate:&mut Candidate,name:&str,request:&Value,expected_reason:&str,
    before:&crate::historical_io::Snapshot,progress:&mut Progress)->Result<Value> {
    progress.control=Some(name.to_owned());
    let response=candidate.lean.call(request)?;
    require_outcome(&response,"operational")?;
    require_string(&response,"reason",expected_reason)?;
    let after=snapshot(&mut candidate.lean,&archive.root.join("snapshots/receipt-controls").join(name))?;
    compare_snapshots(before,&after,&archive.root.join("diagnostics").join(format!("receipt-{name}.json")))?;
    archive.record(&json!({"kind":"receipt_protocol_lifecycle","name":name,"expectedOutcome":"operational",
        "expectedReason":expected_reason,"response":response.clone(),"acceptedStateUnchanged":true,"consensusNegativeEvidence":false}))?;
    Ok(response)
}

fn poison_job_coordinate(archive:&mut Archive,candidate:&mut Candidate,receipts:&mut [Value],field:&str,value:u64,
    before:&crate::historical_io::Snapshot,progress:&mut Progress)->Result<()> {
    let job=receipts[0].get_mut("job").and_then(Value::as_object_mut).context("receipt job missing")?;
    let original=job.get_mut(field).with_context(||format!("receipt {field} missing"))?.take();
    job.insert(field.to_owned(),Value::from(value));
    check_poison(archive,candidate,receipts,&format!("wrong_{field}"),before,progress)?;
    receipts[0].get_mut("job").and_then(Value::as_object_mut).context("receipt job missing")?.insert(field.to_owned(),original);
    Ok(())
}

fn populated_previous_output_control(options:&Options,archive:&mut Archive,profile:&LoadedProfile,corpus:&Corpus,
    prefix:&[PrefixEntry],progress:&mut Progress)->Result<Value> {
    let mut context=Candidate::start(options,archive,profile,"receipt-controls-previous-outputs")?;
    context.initialize(profile)?;
    for row in prefix {
        let raw=corpus.raw(&row.path,&row.raw_sha256)?;
        historical_corpus::retain_raw(&archive.root.join("inputs/corpus"),&row.path,&raw)?;
        let encoded=hex::encode(raw);
        let (prepared,mut receipts)=context.prepare_execute(profile,row,&encoded,corpus.manifest.received_at)?;
        require_outcome(&prepared,"prepared")?;
        ensure!(!receipts.is_empty() && receipts.iter().all(|receipt|receipt.get("ok")==Some(&Value::Bool(true))),
            "previous-output control prefix omitted healthy primitive results");
        let Some(index)=receipts.iter().position(|receipt|receipt.get("job").and_then(|job|job.get("previousOutputs"))
            .and_then(Value::as_array).is_some_and(|outputs|!outputs.is_empty())) else {
            let accepted=context.lean.call(&FinalizeRequest{schema_version:2,command:"finalize",receipts:&receipts})?;
            require_outcome(&accepted,"accepted")?;
            continue;
        };
        let job=receipts[index].get("job").context("previous-output receipt job missing")?.clone();
        let before=snapshot(&mut context.lean,&archive.root.join("snapshots/receipt-controls/previous-outputs-before"))?;
        let original=receipts[index].get_mut("job").and_then(Value::as_object_mut).context("previous-output receipt job missing")?
            .get_mut("previousOutputs").context("previous-output job context missing")?.take();
        let count=original.as_array().context("previous-output job context is not an array")?.len();
        receipts[index]["job"]["previousOutputs"]=json!([]);
        let response=check_poison(archive,&mut context,&receipts,"wrong_actual_previous_outputs",&before,progress)?;
        receipts[index]["job"]["previousOutputs"]=original;
        let repaired=context.lean.call(&FinalizeRequest{schema_version:2,command:"finalize",receipts:&receipts})?;
        require_outcome(&repaired,"accepted")?;
        ensure!(number(&repaired,"height")?==u64::from(row.height),"previous-output control repair did not advance");
        let evidence=json!({"job":job,"previousOutputCount":count,"response":response,"repairResponse":repaired,
            "actualOriginalReceipt":true,"acceptedStateUnchangedDuringPoison":true});
        archive.record(&json!({"kind":"receipt_protocol_actual_previous_outputs","name":"wrong_actual_previous_outputs",
            "evidence":evidence.clone(),"consensusNegativeEvidence":false}))?;
        context.close()?;
        return Ok(evidence);
    }
    context.close()?;
    bail!("receipt-control corpus does not provide an actual populated previous-output job")
}

fn native_invalid_repair(options:&Options,archive:&mut Archive,profile:&LoadedProfile,corpus:&Corpus,prefix:&[PrefixEntry],
    parent:&PrefixEntry,row:&PrefixEntry,healthy_raw:&str,progress:&mut Progress)->Result<()> {
    let control=corpus.controls.get(&parent.height).and_then(|controls|controls.iter()
        .find(|control|control.target=="sapling_proof" && control.targeted_native_kind==Some(6)))
        .context("receipt probe parent lacks a re-mined Sapling proof control")?;
    ensure!(control.parent_hash==parent.block_hash && control.parent_height==parent.height,
        "re-mined Sapling control does not share the genuine Canopy parent");
    let raw=corpus.raw(&control.path,&control.raw_sha256)?;
    historical_corpus::retain_raw(&archive.root.join("inputs/corpus"),&control.path,&raw)?;
    progress.control=Some("genuine_native_invalid_sapling_proof".to_owned());progress.phase="receipt_native_invalid".to_owned();
    progress.attempted_height=Some(row.height);progress.raw_sha256=Some(control.raw_sha256.clone());
    let mut candidate=Candidate::start(options,archive,profile,"receipt-controls-native-invalid")?;
    candidate.initialize(profile)?;
    replay_prefix(&mut candidate,archive,profile,corpus,prefix)?;
    let before=snapshot(&mut candidate.lean,&archive.root.join("snapshots/receipt-controls/native-invalid-before"))?;
    let (prepared,invalid_receipts)=candidate.prepare_execute(profile,&PrefixEntry{height:row.height,block_hash:String::new(),
        raw_sha256:control.raw_sha256.clone(),path:control.path.clone()},&hex::encode(raw),corpus.manifest.received_at)?;
    require_outcome(&prepared,"prepared")?;
    let failed=invalid_receipts.iter().find(|receipt|receipt.get("ok")==Some(&Value::Bool(false)))
        .context("re-mined Sapling proof control did not produce a genuine native failure")?;
    ensure!(failed.get("job").and_then(|job|job.get("kind")).and_then(Value::as_u64)==Some(6),
        "re-mined Sapling proof failed outside the Sapling native job");
    require_string(failed,"code","sapling")?;
    let rejected=candidate.lean.call(&FinalizeRequest{schema_version:2,command:"finalize",receipts:&invalid_receipts})?;
    require_outcome(&rejected,"rejected")?;
    require_string(&rejected,"stage","finalize")?;
    require_string(&rejected,"reasonCode","native_invalid")?;
    let after_rejection=snapshot(&mut candidate.lean,&archive.root.join("snapshots/receipt-controls/native-invalid-after"))?;
    compare_snapshots(&before,&after_rejection,&archive.root.join("diagnostics/receipt-native-invalid-nonmutation.json"))?;
    let (healthy_prepared,healthy_receipts)=candidate.prepare_execute(profile,row,healthy_raw,corpus.manifest.received_at)?;
    require_outcome(&healthy_prepared,"prepared")?;
    ensure!(!healthy_receipts.is_empty() && healthy_receipts.iter().all(|receipt|receipt.get("ok")==Some(&Value::Bool(true))),
        "healthy repair preparation did not receive genuine healthy primitive receipts");
    let repaired=candidate.lean.call(&FinalizeRequest{schema_version:2,command:"finalize",receipts:&healthy_receipts})?;
    require_outcome(&repaired,"accepted")?;
    ensure!(number(&repaired,"height")?==u64::from(row.height),"healthy repair after native invalidity did not advance");
    let after_repair=snapshot(&mut candidate.lean,&archive.root.join("snapshots/receipt-controls/native-invalid-repaired"))?;
    let repeated=check_operational(archive,&mut candidate,"repeated_finalize_after_native_repair",
        &json!({"schemaVersion":2,"command":"finalize","receipts":healthy_receipts}),"prepare required",&after_repair,progress)?;
    archive.record(&json!({"kind":"receipt_protocol_native_invalid_repair","control":control,"failedReceipt":failed,
        "rejection":rejected,"acceptedParentUnchanged":true,"pendingClearedByHealthyPreparation":true,
        "healthyPreparation":healthy_prepared,"repairResponse":repaired,"repeatedFinalizeResponse":repeated,
        "sameCanopyAncestry":true,"genuineReMinedControl":true,
        "construction":"retained source-generator Sapling proof mutation with configured Equihash re-solve",
        "consensusNegativeEvidence":false}))?;
    candidate.close()
}

fn check_poison(archive:&mut Archive,candidate:&mut Candidate,receipts:&[Value],name:&str,before:&crate::historical_io::Snapshot,
    progress:&mut Progress)->Result<Value> {
    progress.control=Some(name.to_owned());
    let response=candidate.lean.call(&FinalizeRequest{schema_version:2,command:"finalize",receipts})?;
    require_outcome(&response,"operational")?;
    require_string(&response,"reason","receipt coverage failed")?;
    let after=snapshot(&mut candidate.lean,&archive.root.join("snapshots/receipt-controls").join(name))?;
    compare_snapshots(before,&after,&archive.root.join("diagnostics").join(format!("receipt-{name}.json")))?;
    archive.record(&json!({"kind":"receipt_protocol_poison","name":name,"expectedOutcome":"operational",
        "expectedReason":"receipt coverage failed","rejectionStage":"finalize_receipt_coverage",
        "response":response.clone(),"acceptedStateUnchanged":true,
        "consensusNegativeEvidence":false,"providerForgeryClaim":false}))?;
    Ok(response)
}

pub(crate) fn replay_retained(options:&Options,archive:&mut Archive,profile:&LoadedProfile,corpus:&Corpus,
    live:&mut Live,parent:&PrefixEntry,progress:&mut Progress)->Result<()> {
    let Some(case)=options.retained_case.as_ref() else{return Ok(());};
    let Some(name)=options.focus_control.as_deref().filter(|name|name.starts_with("fuzz-")) else{return Ok(());};
    let metadata_raw = historical_corpus::read_bounded(&case.join("inputs/fuzz").join(format!("{name}.json")),1024*1024)?;
    let metadata:Value=serde_json::from_slice(&metadata_raw)?;
    let retained_parent:PrefixEntry=serde_json::from_value(metadata.get("parent").context("retained fuzz parent missing")?.clone())?;
    if retained_parent.height!=parent.height{return Ok(());}
    ensure!(retained_parent.block_hash==parent.block_hash,"retained fuzz parent differs from reconstructed history");
    let mutant:PrefixEntry=serde_json::from_value(metadata.get("candidate").context("retained fuzz candidate missing")?.clone())?;
    ensure!(parent.height.checked_add(1) == Some(mutant.height), "retained fuzz candidate changes its fixed parent height");
    ensure!(!profile.document.consensus.activations.unsupported_nu8_at(mutant.height),
        "retained fuzz candidate reaches unsupported nu8");
    let raw=historical_corpus::read_bounded(&case.join("inputs").join(&mutant.path),MAX_BLOCK_BYTES)?;
    ensure!(hex::encode(Sha256::digest(&raw))==mutant.raw_sha256,"retained fuzz candidate bytes changed");
    historical_corpus::retain_raw(&archive.root.join("inputs"),&mutant.path,&raw)?;
    historical_corpus::retain_raw(&archive.root.join("inputs"), &format!("fuzz/{name}.json"), &metadata_raw)?;
    let encoded=hex::encode(&raw);
    progress.control=Some(name.to_owned());progress.phase="retained_fuzz_reproduction".to_owned();
    progress.attempted_height=Some(mutant.height);progress.raw_sha256=Some(mutant.raw_sha256.clone());
    let candidate=live.candidate.decide(profile,&mutant,&encoded,corpus.manifest.received_at)?;
    let references=live.reference(&encoded,false)?;
    archive.record(&json!({"kind":"retained_fuzz_reproduction","name":name,"height":mutant.height,
        "parentHeight":parent.height,"rawSha256":mutant.raw_sha256,"candidate":candidate,"references":references,
        "originalCaseStatus":"unchanged","originalOperationalFailureRecreated":false}))?;
    ensure!(candidate.outcome=="rejected" && references.iter().any(|response|response.get("outcome").and_then(Value::as_str)==Some("rejected")),
        "retained fuzz candidate remains a differential mismatch");
    Ok(())
}
