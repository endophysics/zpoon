//! Genesis-derived configured NU5 through NU7 fixture producer.
//!
//! The producer only extends a byte-checked, source-generated Canopy corpus. It
//! replays that exact prefix into Zebra state and builds candidates using the live
//! contextual template. Positive blocks and semantic controls recompute the merkle
//! root, ZIP-244 commitment, and genuine Equihash solution. Parser controls retain
//! the original header after one byte-level malformed transaction change, so decoding
//! fails before any commitment or verification work.

mod checkpoint;
mod engine;
mod nu5_primitives;
mod nu61_fixture;
mod nu62_fixture;
mod nu63_fixture;
mod nu7_fixture;
 mod sapling_recovery_fixture;
 mod v4_sapling_fixture;
 mod profile;
mod snapshot;
#[path = "reward_fixture.rs"]
mod reward_fixture;

use std::{
    collections::BTreeSet,
    convert::Infallible,
    env,
    fs::{self, File},
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::ExitCode,
    sync::{Arc, OnceLock},
};

use hex::FromHex;
use incrementalmerkletree::{frontier::CommitmentTree, witness::IncrementalWitness};
use rand::{rngs::StdRng, SeedableRng};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use zcash_note_encryption::try_note_decryption;
use zcash_primitives::{
    transaction::{
        builder::{BuildConfig, Builder, BundlePadding},
        fees::fixed::FeeRule,
        Authorized, TransactionData, TxVersion,
    },
};
use zcash_script::script::{Code, FromChain};
use zcash_protocol::{
    consensus::{BlockHeight, BranchId},
    memo::MemoBytes,
    value::Zatoshis,
};
use zcash_transparent::{
    address::TransparentAddress,
    builder::TransparentSigningSet,
    bundle::{self, OutPoint, TxIn, TxOut},
    keys::{AccountPrivKey, NonHardenedChildIndex},
};
use zebra_chain::{
    block::{Block, ChainHistoryBlockTxAuthCommitmentHash, ChainHistoryMmrRootHash, Header, Height},
    parameters::{
        subsidy::{
            block_subsidy_with_parent_pools, funding_stream_address, funding_stream_values,
            miner_subsidy, FundingStreamReceiver,
        },
        Network,
    },
    serialization::{BytesInDisplayOrder, ZcashDeserialize, ZcashSerialize},
    transaction::Transaction,
    work::equihash::{Solution, SolverCancelled},
};
use zip32::AccountId;

use crate::engine::{Arguments as EngineArguments, CandidateResult, CandidateTemplate, Engine};
use validation_core::historical::{LoadedProfile, PrefixEntry, ZEBRA_PIN};
const SHORT_PROFILE_ID: &str = "configured-regtest-nu5";
const SHORT_CANOPY_PROFILE_ID: &str = "zcash-historical-canopy-pow-regtest-v4";
const FUNDED_SPROUT_PROFILE_ID: &str = "configured-regtest-nu5-sprout";
const NU6_PROFILE_ID: &str = "configured-regtest-nu6";
const NU61_PROFILE_ID: &str = "configured-regtest-nu61";
const NU62_PROFILE_ID: &str = "configured-regtest-nu62";
const NU63_PROFILE_ID: &str = "configured-regtest-nu63";
const NU7_PROFILE_ID: &str = "configured-regtest-nu7";
const NU7_FUNDING_PROFILE_ID: &str = "configured-regtest-nu7-funding";
const TRANSPARENT_SPEND_FEE: u64 = 10_000;
const SPROUT_WITHDRAWALS_FILE: &str = "sprout-withdrawals.json";
const MAX_INDEX_LINE_BYTES: usize = 1024 * 1024;

type Result<T, E = String> = std::result::Result<T, E>;

#[derive(Debug)]
struct Arguments {
    profile: PathBuf,
    canopy_profile: PathBuf,
    canopy_corpus: PathBuf,
    output: PathBuf,
    state_dir: PathBuf,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum FixtureFlavor {
    Nu5,
    Nu6,
    Nu61,
    Nu62,
    Nu63,
    Nu7,
    Nu7Funding,
}

#[derive(Clone, Copy)]
struct FixtureSchedule {
    canopy_parent: u32,
    canopy_last: u32,
    nu5: u32,
    nu6: u32,
    nu6_1: Option<u32>,
    nu6_2: Option<u32>,
    nu6_3: Option<u32>,
    nu7: Option<u32>,
    orchard_restriction_start: Option<u32>,
    funded_sprout_height: Option<u32>,
    flavor: FixtureFlavor,
}

impl FixtureSchedule {
    fn last(self) -> u32 {
        match self.flavor {
            FixtureFlavor::Nu61 => self.nu6_2.expect("NU6.1 fixture requires NU6.2") - 1,
            FixtureFlavor::Nu62 => self.nu6_3.expect("NU6.2 fixture requires NU6.3") - 1,
            FixtureFlavor::Nu63 => self.nu7.expect("NU6.3 fixture requires NU7") - 1,
            FixtureFlavor::Nu7 => nu7_fixture::PRIMARY_TERMINAL_HEIGHT,
            FixtureFlavor::Nu7Funding => nu7_fixture::FUNDING_TERMINAL_HEIGHT,
            FixtureFlavor::Nu5 | FixtureFlavor::Nu6 => self.nu6_1.unwrap_or(self.nu6) - 1,
        }
    }

    fn source_last(self) -> u32 {
        match self.flavor {
            FixtureFlavor::Nu62 | FixtureFlavor::Nu7Funding => {
                self.nu6_2.expect("fixture requires the NU6.2 activation") - 1
            }
            FixtureFlavor::Nu63 => self.nu6_3.expect("NU6.3 fixture requires NU6.3") - 1,
            FixtureFlavor::Nu7 => self.nu7.expect("NU7 fixture requires NU7") - 1,
            FixtureFlavor::Nu5 | FixtureFlavor::Nu6 | FixtureFlavor::Nu61 => self.canopy_last,
        }
    }

    fn withdrawal_height(self) -> u32 {
        if self.nu6_1.is_some() { self.nu6 + 1 } else { self.nu5 + 1 }
    }
}

struct SproutWithdrawals {
    good: Arc<Transaction>,
    malformed: Arc<Transaction>,
    wrong_anchor: Arc<Transaction>,
    bad_authorization: Arc<Transaction>,
    repeated_nullifier: Arc<Transaction>,
    old_branch_authorization: Option<Arc<Transaction>>,
    sidecar_sha256: String,
}

struct TransparentKey {
    account: AccountPrivKey,
    address: TransparentAddress,
}

#[derive(Clone)]
struct OwnedOrchard {
    key: orchard::keys::SpendingKey,
    note: orchard::Note,
    anchor: orchard::Anchor,
    path: orchard::tree::MerklePath,
    value: Zatoshis,
    commitment: orchard::tree::MerkleHashOrchard,
}

#[derive(Clone)]
struct SpendableTransparent {
    transaction: Arc<Transaction>,
    output: TxOut,
    output_index: u32,
    value: Zatoshis,
}

struct PendingControl {
    name: &'static str,
    parent_height: u32,
    parent_hash: String,
    raw: Vec<u8>,
    target: &'static str,
    targeted_native_kind: Option<u32>,
    source_code: &'static str,
    source_stage: &'static str,
    source_detail: Option<String>,
    witness_height: Option<u32>,
}

#[tokio::main]
async fn main() -> ExitCode {
    match run().await {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("historical-nu5-fixture: {error}");
            ExitCode::FAILURE
        }
    }
}

 async fn run() -> Result<()> {
     let mut arguments = env::args_os().skip(1).peekable();
     if arguments.peek().is_some_and(|arg| {
         arg == "--v4-sapling-prefix" || arg == "--v4-sapling-extend" || arg == "--v4-sapling-nu7"
     }) {
         let mode = arguments.next().expect("selected fixture mode");
         return v4_sapling_fixture::run(mode, arguments.collect()).await;
     }
    if arguments.peek().is_some_and(|arg| arg == "--retarget-block") {
        arguments.next();
        let (Some(input), Some(parent_hash), Some(parent_root), Some(time), Some(bits), Some(output), None) = (
            arguments.next(),
            arguments.next(),
            arguments.next(),
            arguments.next(),
            arguments.next(),
            arguments.next(),
            arguments.next(),
        ) else {
            return Err("usage: historical-nu5-fixture --retarget-block INPUT PARENT_HASH PARENT_HISTORY_ROOT TIME NBITS OUTPUT".into());
        };
        let raw = fs::read(input).map_err(display)?;
        let mut block = parse_block(&raw)?;
        ensure(serialize_block(&block)? == raw, "fixture block does not exactly round-trip")?;
        let parent_hash = zebra_chain::block::Hash::from_hex(
            parent_hash.to_str().ok_or("parent hash must be hexadecimal")?,
        ).map_err(display)?;
        let parent_root = ChainHistoryMmrRootHash::from_hex(
            parent_root.to_str().ok_or("parent history root must be hexadecimal")?,
        ).map_err(display)?;
        let time = time.to_str().ok_or("time must be decimal")?
            .parse::<i64>().map_err(display)?;
        let time = chrono::DateTime::<chrono::Utc>::from_timestamp(time, 0)
            .ok_or("timestamp out of range")?;
        let bits = zebra_chain::work::difficulty::CompactDifficulty::from_hex(
            bits.to_str().ok_or("nBits must be hexadecimal")?,
        ).map_err(display)?;
        let header = Arc::make_mut(&mut block.header);
        header.previous_block_hash = parent_hash;
        header.time = time;
        header.difficulty_threshold = bits;
        recommit_and_mine(&mut block, parent_root)?;
        let mut file = File::options().create_new(true).write(true).open(output).map_err(display)?;
        file.write_all(&serialize_block(&block)?).map_err(display)?;
        return Ok(());
    }
     if arguments.peek().is_some_and(|arg| arg == "--sapling-recovery") {
        arguments.next();
        let (Some(profile), Some(corpus), Some(output), None) =
            (arguments.next(), arguments.next(), arguments.next(), arguments.next())
        else {
            return Err("usage: historical-nu5-fixture --sapling-recovery PROFILE CORPUS NEW_OUTPUT_DIR".into());
        };
        return sapling_recovery_fixture::generate(profile.into(), corpus.into(), output.into()).await;
    }
    if arguments.peek().is_some_and(|arg| arg == "--action-context" || arg == "--sapling-context" || arg == "--ironwood-context") {
        let mode = match arguments.next().as_deref() {
            Some(arg) if arg == "--sapling-context" => nu63_fixture::ContextMode::Sapling,
            Some(arg) if arg == "--ironwood-context" => nu63_fixture::ContextMode::Ironwood,
            _ => nu63_fixture::ContextMode::Action,
        };
        let (Some(profile), Some(corpus), Some(output), None) =
            (arguments.next(), arguments.next(), arguments.next(), arguments.next())
        else {
            return Err("usage: historical-nu5-fixture (--action-context|--sapling-context|--ironwood-context) PROFILE CORPUS NEW_OUTPUT_DIR".into());
        };
        return nu63_fixture::generate_context(profile.into(), corpus.into(), output.into(), mode).await;
    }
    let arguments = parse_arguments(arguments)?;
    let evidence_dir = arguments.state_dir.with_extension("evidence");
    ensure(
        !arguments.output.exists(),
        format!("output already exists: {}", arguments.output.display()),
    )?;
    ensure(
        !arguments.state_dir.exists(),
        format!("state directory already exists: {}", arguments.state_dir.display()),
    )?;
    ensure(
        !evidence_dir.exists(),
        format!("evidence directory already exists: {}", evidence_dir.display()),
    )?;
    let profile = LoadedProfile::load(&arguments.profile).map_err(display)?;
    let canopy_profile = LoadedProfile::load(&arguments.canopy_profile).map_err(display)?;
    let schedule = verify_profile_pair(&profile, &canopy_profile)?;
    ensure(
        !profile.document.consensus.activations.unsupported_nu8_at(schedule.last()),
        "fixture endpoint reaches unsupported nu8",
    )?;
    let mut copied = copy_canopy_corpus(
        &arguments.canopy_corpus,
        &arguments.output,
        &canopy_profile,
        schedule,
    )?;
    if schedule.flavor == FixtureFlavor::Nu63 {
        nu63_fixture::assert_retained_prefix(&copied.entries, &copied.source_index_sha256)?;
    }
    let withdrawals = if matches!(
        schedule.flavor,
        FixtureFlavor::Nu62
            | FixtureFlavor::Nu63
            | FixtureFlavor::Nu7
            | FixtureFlavor::Nu7Funding
    ) {
        None
    } else {
        load_sprout_withdrawals(&arguments.canopy_corpus, &arguments.output, schedule)?
    };

    let mut engine = Engine::initialize(&EngineArguments {
        profile: arguments.profile.clone(),
        prefix_index: arguments.canopy_corpus.join("prefix.index.jsonl"),
        corpus_root: arguments.canopy_corpus.clone(),
        lookahead_root: arguments.canopy_corpus.clone(),
        state_dir: arguments.state_dir.clone(),
        evidence_dir,
        parent_height: schedule.canopy_parent,
    })
    .await
    .map_err(|error| format!("initializing Zebra NU5 fixture state: {error:?}"))?;

    let mut index = std::mem::take(&mut copied.entries);
    let inherited_controls = std::mem::take(&mut copied.controls);
    let mut generated_controls = Vec::new();

    // These source-generated original bytes establish the parent from which
    // every NU5 candidate is built. The writable producer state is never an
    // accepted-history substitute.
    for entry in index.iter().filter(|entry| entry.height > schedule.canopy_parent) {
        let raw = checked_raw(&arguments.output, entry)?;
        commit(&mut engine, &raw, entry.height, &entry.block_hash).await?;
    }

    let transparent_key = transparent_key(engine.network())?;
    let mut clock = schedule.nu6_1.map(|_| {
        let parent = index.last().ok_or("fixture has no Canopy parent")?;
        Ok::<_, String>(parse_block(&checked_raw(&arguments.output, parent)?)?.header.time)
    }).transpose()?;

    if schedule.flavor == FixtureFlavor::Nu62 {
        nu62_fixture::extend(
            &mut engine,
            &arguments.output,
            &mut index,
            &mut generated_controls,
            &mut clock,
            &transparent_key,
            schedule,
        )
        .await?;
        write_indexes_and_manifest(
            &arguments.output,
            &profile,
            &index,
            &inherited_controls,
            &generated_controls,
            schedule,
            &copied,
            None,
            None,
        )?;
        return Ok(());
    }

    if schedule.flavor == FixtureFlavor::Nu63 {
        nu63_fixture::extend(
            &mut engine,
            &arguments.output,
            &mut index,
            &mut generated_controls,
            &mut clock,
            &transparent_key,
            schedule,
        )
        .await?;
        write_indexes_and_manifest(
            &arguments.output,
            &profile,
            &index,
            &inherited_controls,
            &generated_controls,
            schedule,
            &copied,
            None,
            None,
        )?;
        return Ok(());
    }

    if matches!(schedule.flavor, FixtureFlavor::Nu7 | FixtureFlavor::Nu7Funding) {
        if schedule.flavor == FixtureFlavor::Nu7Funding {
            nu62_fixture::extend(
                &mut engine,
                &arguments.output,
                &mut index,
                &mut generated_controls,
                &mut clock,
                &transparent_key,
                schedule,
            )
            .await?;
            nu63_fixture::extend(
                &mut engine,
                &arguments.output,
                &mut index,
                &mut generated_controls,
                &mut clock,
                &transparent_key,
                schedule,
            )
            .await?;
        }
        let plan = nu7_fixture::plan(&profile, schedule)?;
        let evidence = nu7_fixture::extend(
            &mut engine,
            &arguments.output,
            &mut index,
            &mut generated_controls,
            &mut clock,
            &transparent_key,
            plan,
        )
        .await?;
        write_indexes_and_manifest(
            &arguments.output,
            &profile,
            &index,
            &inherited_controls,
            &generated_controls,
            schedule,
            &copied,
            None,
            Some(&evidence),
        )?;
        return Ok(());
    }

    let activation_template = next_template(&engine, &mut clock).await?;
    require_template_height(&activation_template, schedule.nu5)?;
    let (activation_coinbase, initial_note) = orchard_coinbase(
        engine.network(),
        &activation_template,
        0x32,
        true,
        &transparent_key.address,
        &[],
    )?;
    let activation = candidate(&activation_template, vec![activation_coinbase])?;
    let activation_raw = serialize_block(&activation)?;

    generated_controls.push(
        rejected_control(
            &mut engine,
            "nu5-wrong-branch-id",
            &activation_template,
            replace_v5_branch_id(
                &activation_raw,
                0,
                BranchId::Nu6,
                activation_template.parent_history_root,
            )?,
            "nu5_branch_id",
            None,
        )
        .await?,
    );
    let context_coinbase = transparent_coinbase(
        engine.network(),
        &activation_template,
        0x61,
        &transparent_key.address,
    )?;
    for (name, claimed_height) in [
        ("nu5-false-pre-upgrade-height", schedule.canopy_last),
        ("nu5-false-nu6-height", schedule.nu6),
    ] {
        let coinbase = coinbase_with_height_claim(&context_coinbase, claimed_height)?;
        generated_controls.push(
            rejected_control(
                &mut engine,
                name,
                &activation_template,
                serialize_block(&candidate(&activation_template, vec![coinbase])?)?,
                "coinbase_height",
                None,
            )
            .await?,
        );
    }
    let (nonzero_ovk_coinbase, _) = orchard_coinbase(
        engine.network(),
        &activation_template,
        0x72,
        false,
        &transparent_key.address,
        &[],
    )?;
    generated_controls.push(
        rejected_control(
            &mut engine,
            "orchard-coinbase-zero-ovk",
            &activation_template,
            serialize_block(&candidate(&activation_template, vec![nonzero_ovk_coinbase])?)?,
            "orchard_recovery",
            Some(14),
        )
        .await?,
    );
    append_accepted(
        &mut engine,
        &arguments.output,
        &mut index,
        activation_raw,
        schedule.nu5,
    )
    .await?;

    let spend_template = next_template(&engine, &mut clock).await?;
    require_template_height(&spend_template, schedule.nu5 + 1)?;
    let spend_value = split_value(initial_note.value, 2, 0)?;
    let change_value = split_value(initial_note.value, 2, 1)?;
    let control_change = Zatoshis::from_u64(1).map_err(display)?;
    let control_transparent_value = subtract_value(initial_note.value, control_change)?;
    let (first_orchard_spend, change_note, _) = orchard_spend_to_transparent(
        engine.network(),
        &spend_template,
        &initial_note,
        change_value,
        spend_value,
        &transparent_key.address,
        0x33,
        &[initial_note.commitment],
        None,
    )?;
    let spend_coinbase = transparent_coinbase(
        engine.network(),
        &spend_template,
        0x33,
        &transparent_key.address,
    )?;
    let mut spend_transactions = vec![spend_coinbase, first_orchard_spend];
    if let Some(withdrawals) = withdrawals.as_ref().filter(|_| schedule.nu6_1.is_none()) {
        spend_transactions.push(withdrawals.good.clone());
    }
    let spend_block = candidate(&spend_template, spend_transactions)?;
    let spend_raw = serialize_block(&spend_block)?;

    generated_controls.push(
        rejected_control(
            &mut engine,
            "orchard-spend-proof",
            &spend_template,
            mutate_orchard_field(
                &spend_raw,
                1,
                OrchardField::Proof,
                spend_template.parent_history_root,
            )?,
            "orchard_proof",
            Some(11),
        )
        .await?,
    );
    generated_controls.push(
        rejected_control(
            &mut engine,
            "orchard-spend-auth",
            &spend_template,
            mutate_orchard_field(
                &spend_raw,
                1,
                OrchardField::SpendAuth,
                spend_template.parent_history_root,
            )?,
            "orchard_spend_auth",
            Some(11),
        )
        .await?,
    );
    generated_controls.push(
        rejected_control(
            &mut engine,
            "orchard-binding-signature",
            &spend_template,
            mutate_orchard_field(
                &spend_raw,
                1,
                OrchardField::BindingSignature,
                spend_template.parent_history_root,
            )?,
            "orchard_binding",
            Some(11),
        )
        .await?,
    );

    let (_, alternate_path) = orchard_witness(&[initial_note.commitment, change_note.commitment], 0)?;
    let alternate_note = OwnedOrchard {
        path: alternate_path,
        anchor: orchard_witness(&[initial_note.commitment, change_note.commitment], 0)?.0,
        ..initial_note.clone()
    };
    let (wrong_anchor_spend, _, _) = orchard_spend_to_transparent(
        engine.network(),
        &spend_template,
        &alternate_note,
        control_change,
        control_transparent_value,
        &transparent_key.address,
        0x73,
        &[initial_note.commitment],
        None,
    )?;
    let wrong_anchor_coinbase = transparent_coinbase(
        engine.network(),
        &spend_template,
        0x74,
        &transparent_key.address,
    )?;
    generated_controls.push(
        rejected_control(
            &mut engine,
            "orchard-unknown-anchor",
            &spend_template,
            serialize_block(&candidate(
                &spend_template,
                vec![wrong_anchor_coinbase, wrong_anchor_spend],
            )?)?,
            "orchard_anchor",
            None,
        )
        .await?,
    );

    let (duplicate_left, _, _) = orchard_spend_to_transparent(
        engine.network(),
        &spend_template,
        &initial_note,
        control_change,
        control_transparent_value,
        &TransparentAddress::PublicKeyHash([0x75; 20]),
        0x75,
        &[initial_note.commitment],
        None,
    )?;
    let (duplicate_right, _, _) = orchard_spend_to_transparent(
        engine.network(),
        &spend_template,
        &initial_note,
        control_change,
        control_transparent_value,
        &TransparentAddress::PublicKeyHash([0x76; 20]),
        0x76,
        &[initial_note.commitment],
        None,
    )?;
    let duplicate_coinbase = transparent_coinbase(
        engine.network(),
        &spend_template,
        0x77,
        &transparent_key.address,
    )?;
    generated_controls.push(
        rejected_control(
            &mut engine,
            "duplicate-orchard-nullifier",
            &spend_template,
            serialize_block(&candidate(
                &spend_template,
                vec![duplicate_coinbase, duplicate_left, duplicate_right],
            )?)?,
            "duplicate_nullifier",
            None,
        )
        .await?,
    );
    if let Some(withdrawals) = withdrawals.as_ref().filter(|_| schedule.nu6_1.is_none()) {
        for (name, transaction, target, kind, domain) in [
            (
                "nu5-malformed-sprout-groth16",
                withdrawals.malformed.clone(),
                "sprout_groth16",
                Some(5),
                0x81,
            ),
            (
                "nu5-sprout-unknown-anchor",
                withdrawals.wrong_anchor.clone(),
                "unknown_anchor",
                Some(8),
                0x82,
            ),
            (
                "nu5-sprout-authorization",
                withdrawals.bad_authorization.clone(),
                "joinsplit_signature",
                Some(2),
                0x83,
            ),
        ] {
            let coinbase = transparent_coinbase(
                engine.network(),
                &spend_template,
                domain,
                &transparent_key.address,
            )?;
            generated_controls.push(
                rejected_control(
                    &mut engine,
                    name,
                    &spend_template,
                    serialize_block(&candidate(&spend_template, vec![coinbase, transaction])?)?,
                    target,
                    kind,
                )
                .await?,
            );
        }
        let coinbase = transparent_coinbase(
            engine.network(),
            &spend_template,
            0x85,
            &transparent_key.address,
        )?;
        generated_controls.push(
            rejected_control(
                &mut engine,
                "nu5-sprout-repeated-nullifier",
                &spend_template,
                serialize_block(&candidate(
                    &spend_template,
                    vec![coinbase, withdrawals.good.clone(), withdrawals.repeated_nullifier.clone()],
                )?)?,
                "duplicate_nullifier",
                None,
            )
            .await?,
        );
    }
    append_accepted(
        &mut engine,
        &arguments.output,
        &mut index,
        spend_raw,
        schedule.nu5 + 1,
    )
    .await?;

    let mixed_template = next_template(&engine, &mut clock).await?;
    require_template_height(&mixed_template, schedule.nu5 + 2)?;
    let retained_value = if schedule.nu6_1.is_some() {
        split_value(change_note.value, 2, 0)?
    } else {
        control_change
    };
    let (second_orchard_spend, retained_note, transparent_output) = orchard_spend_to_transparent(
        engine.network(),
        &mixed_template,
        &change_note,
        retained_value,
        subtract_value(change_note.value, retained_value)?,
        &transparent_key.address,
        0x84,
        &[initial_note.commitment, change_note.commitment],
        None,
    )?;
    let v4_spend = v4_transparent_spend(
        engine.network(),
        &mixed_template,
        &transparent_output,
        &transparent_key,
        0x34,
    )?;
    let mixed_coinbase = transparent_coinbase(
        engine.network(),
        &mixed_template,
        0x34,
        &transparent_key.address,
    )?;
    let mixed = candidate(
        &mixed_template,
        vec![mixed_coinbase, second_orchard_spend, v4_spend],
    )?;
    let mut wrong_order = mixed.clone();
    wrong_order.transactions.swap(1, 2);
    recommit_and_mine(&mut wrong_order, mixed_template.parent_history_root)?;
    generated_controls.push(rejected_control(
        &mut engine, "nu5-forward-transparent-spend", &mixed_template,
        serialize_block(&wrong_order)?, "forward_transparent_spend", None,
    ).await?);
    let mut wrong_commitment = mixed.clone();
    Arc::make_mut(&mut wrong_commitment.header).commitment_bytes =
        <[u8; 32]>::from(mixed_template.parent_history_root).into();
    mine_header(&mut wrong_commitment)?;
    generated_controls.push(rejected_control(
        &mut engine, "nu5-parent-root-without-auth", &mixed_template,
        serialize_block(&wrong_commitment)?, "header_commitment", None,
    ).await?);
    append_accepted(
        &mut engine,
        &arguments.output,
        &mut index,
        serialize_block(&mixed)?,
        schedule.nu5 + 2,
    )
    .await?;

    for height in schedule.nu5 + 3..schedule.nu6 {
        let continuation_template = next_template(&engine, &mut clock).await?;
        require_template_height(&continuation_template, height)?;
        let mut continuation_coinbase = transparent_coinbase(
            engine.network(),
            &continuation_template,
            0x35,
            &transparent_key.address,
        )?;
        if schedule.nu6_1.is_some() && height == schedule.nu6 - 1 {
            continuation_coinbase = reward_fixture::pre_nu6_underclaim(
                &mut engine, &mut generated_controls, &continuation_template, &continuation_coinbase,
            ).await?;
        }
        let continuation = candidate(&continuation_template, vec![continuation_coinbase])?;
        append_accepted(
            &mut engine,
            &arguments.output,
            &mut index,
            serialize_block(&continuation)?,
            height,
        )
        .await?;
    }

    if let Some(boundary) = schedule.nu6_1 {
        let nu6_state = reward_fixture::extend(
            &mut engine, &arguments.output, &mut index, &mut generated_controls, &mut clock,
            &transparent_key, schedule.nu6, boundary,
            withdrawals.as_ref().ok_or("NU6 fixture requires a funded Sprout withdrawal")?,
            retained_note, [initial_note.commitment, change_note.commitment],
        ).await?;
        if schedule.flavor == FixtureFlavor::Nu61 {
            nu61_fixture::extend(
                &mut engine,
                &arguments.output,
                &mut index,
                &mut generated_controls,
                &mut clock,
                &transparent_key,
                schedule,
                nu6_state,
            )
            .await?;
        } else {
            let template = next_template(&engine, &mut clock).await?;
            require_template_height(&template, boundary)?;
            let coinbase = transparent_coinbase(engine.network(), &template, 0xaf, &transparent_key.address)?;
            let false_height = coinbase_with_height_claim(&coinbase, boundary - 1)?;
            let raw = serialize_block(&candidate(&template, vec![false_height])?)?;
            generated_controls.push(rejected_control(
                &mut engine, "nu61-false-nu6-height", &template, raw, "coinbase_height", None,
            ).await?);
        }
    }

    write_indexes_and_manifest(
        &arguments.output,
        &profile,
        &index,
        &inherited_controls,
        &generated_controls,
        schedule,
        &copied,
        withdrawals.as_ref(),
        None,
    )?;
    Ok(())
}

fn parse_arguments(mut arguments: impl Iterator<Item = std::ffi::OsString>) -> Result<Arguments> {
    let mut profile = None;
    let mut canopy_profile = None;
    let mut canopy_corpus = None;
    let mut output = None;
    let mut state_dir = None;
    while let Some(argument) = arguments.next() {
        let value = argument.to_string_lossy();
        if value == "--help" {
            return Err("usage: historical-nu5-fixture --profile PATH --canopy-profile PATH --canopy-corpus PATH --output PATH --state-dir PATH\n       historical-nu5-fixture (--action-context|--sapling-context|--ironwood-context) PROFILE CORPUS NEW_OUTPUT_DIR".into());
        }
        let destination = match value.as_ref() {
            "--profile" => &mut profile,
            "--canopy-profile" => &mut canopy_profile,
            "--canopy-corpus" => &mut canopy_corpus,
            "--output" => &mut output,
            "--state-dir" => &mut state_dir,
            _ => return Err(format!("unknown argument: {value}")),
        };
        ensure(destination.is_none(), format!("argument supplied twice: {value}"))?;
        *destination = Some(PathBuf::from(
            arguments
                .next()
                .ok_or_else(|| format!("argument requires a path: {value}"))?,
        ));
    }
    Ok(Arguments {
        profile: profile.ok_or("missing --profile")?,
        canopy_profile: canopy_profile.ok_or("missing --canopy-profile")?,
        canopy_corpus: canopy_corpus.ok_or("missing --canopy-corpus")?,
        output: output.ok_or("missing --output")?,
        state_dir: state_dir.ok_or("missing --state-dir")?,
    })
}
fn funding_streams_equivalent_through(
    source: &[validation_core::historical::FundingStream],
    candidate: &[validation_core::historical::FundingStream],
    cutoff: u32,
) -> bool {
    let matches_source = |source: &validation_core::historical::FundingStream,
                          candidate: &validation_core::historical::FundingStream| {
        source.id == candidate.id
            && source.start_height == candidate.start_height
            && source.numerator == candidate.numerator
            && source.denominator == candidate.denominator
            && candidate.recipients.starts_with(&source.recipients)
            && (source.end_height == candidate.end_height
                || (source.end_height == cutoff && candidate.end_height > cutoff))
    };
    source
        .iter()
        .filter(|stream| stream.start_height < cutoff)
        .all(|source| candidate.iter().any(|candidate| matches_source(source, candidate)))
        && candidate
            .iter()
            .filter(|stream| stream.start_height < cutoff)
            .all(|candidate| source.iter().any(|source| matches_source(source, candidate)))
}


fn verify_profile_pair(profile: &LoadedProfile, canopy: &LoadedProfile) -> Result<FixtureSchedule> {
    let activations = &profile.document.consensus.activations;
    let canopy_height = activations.canopy.ok_or("NU5 profile omits Canopy")?;
    let nu5 = activations.nu5.ok_or("NU5 profile omits NU5")?;
    let nu6 = activations.nu6.ok_or("NU5 profile omits NU6")?;
    let nu6_1 = activations.nu6_1;
    let nu6_2 = activations.nu6_2;
    let nu6_3 = activations.nu6_3;
    let nu7 = activations.nu7;
    let orchard_restriction_start = profile.document.consensus.orchard_restriction_start;
    let canopy_parent = canopy_height.checked_sub(1).ok_or("Canopy cannot activate at genesis")?;
    let canopy_last = canopy_height.checked_add(1).ok_or("Canopy fixture endpoint overflow")?;
    ensure(
        nu5 == canopy_last.checked_add(1).ok_or("NU5 fixture boundary overflow")?,
        "NU5 must immediately follow the source-generated Canopy prefix",
    )?;
    ensure(
        nu6 > nu5.checked_add(2).ok_or("NU5 fixture continuation overflow")?,
        "NU6 must leave room for the NU5 activation, withdrawal, and mixed blocks",
    )?;

    let flavor = match profile.document.profile_id.as_str() {
        SHORT_PROFILE_ID => FixtureFlavor::Nu5,
        FUNDED_SPROUT_PROFILE_ID => FixtureFlavor::Nu6,
        NU6_PROFILE_ID => FixtureFlavor::Nu6,
        NU61_PROFILE_ID => FixtureFlavor::Nu61,
        NU62_PROFILE_ID => FixtureFlavor::Nu62,
        NU63_PROFILE_ID => FixtureFlavor::Nu63,
        NU7_PROFILE_ID => FixtureFlavor::Nu7,
        NU7_FUNDING_PROFILE_ID => FixtureFlavor::Nu7Funding,
        _ => return Err("NU5 fixture received an unrecognized configured profile".into()),
    };
    ensure(
        profile
            .document
            .consensus
            .subsidy
            .funding_streams
            .iter()
            .all(|stream| {
                stream.start_height == canopy_height
                    || (nu6_1.is_some() && stream.start_height == nu6)
                    || (matches!(
                        flavor,
                        FixtureFlavor::Nu61
                            | FixtureFlavor::Nu62
                            | FixtureFlavor::Nu63
                            | FixtureFlavor::Nu7
                            | FixtureFlavor::Nu7Funding
                    ) && Some(stream.start_height) == nu6_1)
            }),
        "configured funding epochs must begin at Canopy, NU6, or NU6.1",
    )?;

    let funded_sprout_height = match flavor {
        FixtureFlavor::Nu5 => {
            ensure(
                canopy.document.profile_id == SHORT_CANOPY_PROFILE_ID,
                "--canopy-profile is not the configured short Canopy producer profile",
            )?;
            ensure(
                canopy.document.consensus.activations.nu5.is_none()
                    && canopy.document.consensus.activations.nu6.is_none(),
                "short Canopy source profile unexpectedly enables a later network upgrade",
            )?;
            ensure(
                profile.document.consensus.genesis == canopy.document.consensus.genesis
                    && profile.document.consensus.pow == canopy.document.consensus.pow
                    && profile.document.consensus.subsidy == canopy.document.consensus.subsidy
                    && profile.document.consensus.exceptions == canopy.document.consensus.exceptions
                    && profile.document.consensus.activations.overwinter
                        == canopy.document.consensus.activations.overwinter
                    && profile.document.consensus.activations.sapling
                        == canopy.document.consensus.activations.sapling
                    && profile.document.consensus.activations.blossom
                        == canopy.document.consensus.activations.blossom
                    && profile.document.consensus.activations.heartwood
                        == canopy.document.consensus.activations.heartwood
                    && profile.document.consensus.activations.canopy
                        == canopy.document.consensus.activations.canopy
                    && profile.document.network.kind == canopy.document.network.kind
                    && profile.document.network.address_network == canopy.document.network.address_network
                    && profile.document.network.magic == canopy.document.network.magic
                    && profile.document.network.zebra_compatible == canopy.document.network.zebra_compatible
                    && profile.document.sources == canopy.document.sources
                    && profile.document.parameters == canopy.document.parameters,
                "short NU5 profile changes pre-NU5 configured consensus inputs",
            )?;
            None
        }
        FixtureFlavor::Nu6 => {
            ensure(
                profile.document.profile_id != NU6_PROFILE_ID || nu6_1.is_some(),
                "the extended fixture requires the NU6.1 activation",
            )?;
            ensure(
                profile.sha256 == canopy.sha256 && profile.document == canopy.document,
                "funded Sprout fixture requires the exact same profile for both source generators",
            )?;
            Some(
                profile
                    .document
                    .consensus
                    .subsidy
                    .coinbase_maturity
                    .checked_add(1)
                    .ok_or("funded Sprout height overflow")?,
            )
        }
        FixtureFlavor::Nu61 => {
            let nu6_1_height = nu6_1.ok_or("NU6.1 fixture omits its activation")?;
            let nu6_2_height = nu6_2.ok_or("NU6.1 fixture omits its NU6.2 cutoff")?;
            let restriction = orchard_restriction_start
                .ok_or("NU6.1 fixture omits its Orchard restriction")?;
            ensure(
                canopy.document.profile_id == NU6_PROFILE_ID,
                "NU6.1 fixture must derive its original prefix from the retained NU6 profile",
            )?;
            ensure(
                nu6_1_height == 296
                    && restriction == 408
                    && nu6_2_height == 412
                    && nu6_1_height < restriction
                    && restriction < nu6_2_height,
                "NU6.1 fixture has an unexpected configured boundary schedule",
            )?;
            ensure(
                profile.document.consensus.genesis == canopy.document.consensus.genesis
                    && profile.document.consensus.pow == canopy.document.consensus.pow
                    && profile.document.consensus.exceptions == canopy.document.consensus.exceptions
                    && profile.document.consensus.activations.overwinter
                        == canopy.document.consensus.activations.overwinter
                    && profile.document.consensus.activations.sapling
                        == canopy.document.consensus.activations.sapling
                    && profile.document.consensus.activations.blossom
                        == canopy.document.consensus.activations.blossom
                    && profile.document.consensus.activations.heartwood
                        == canopy.document.consensus.activations.heartwood
                    && profile.document.consensus.activations.canopy
                        == canopy.document.consensus.activations.canopy
                    && profile.document.consensus.activations.nu5
                        == canopy.document.consensus.activations.nu5
                    && profile.document.consensus.activations.nu6
                        == canopy.document.consensus.activations.nu6
                    && profile.document.consensus.activations.nu6_1
                        == canopy.document.consensus.activations.nu6_1
                    && profile.document.consensus.subsidy.max_money
                        == canopy.document.consensus.subsidy.max_money
                    && profile.document.consensus.subsidy.max_subsidy
                        == canopy.document.consensus.subsidy.max_subsidy
                    && profile.document.consensus.subsidy.slow_start_interval
                        == canopy.document.consensus.subsidy.slow_start_interval
                    && profile.document.consensus.subsidy.pre_blossom_halving_interval
                        == canopy.document.consensus.subsidy.pre_blossom_halving_interval
                    && profile.document.consensus.subsidy.post_blossom_halving_interval
                        == canopy.document.consensus.subsidy.post_blossom_halving_interval
                    && profile.document.consensus.subsidy.coinbase_maturity
                        == canopy.document.consensus.subsidy.coinbase_maturity
                    && profile.document.consensus.subsidy.coinbase_must_be_shielded
                        == canopy.document.consensus.subsidy.coinbase_must_be_shielded
                    && profile.document.consensus.subsidy.founders
                        == canopy.document.consensus.subsidy.founders
                    && profile.document.consensus.subsidy.funding_period_length
                        == canopy.document.consensus.subsidy.funding_period_length
                    && profile.document.consensus.subsidy.funding_streams.iter()
                        .filter(|stream| stream.start_height < nu6_1_height)
                        .eq(canopy.document.consensus.subsidy.funding_streams.iter()
                            .filter(|stream| stream.start_height < nu6_1_height))
                    && profile.document.network.kind == canopy.document.network.kind
                    && profile.document.network.address_network == canopy.document.network.address_network
                    && profile.document.network.magic == canopy.document.network.magic
                    && profile.document.network.zebra_compatible == canopy.document.network.zebra_compatible
                    && profile.document.sources == canopy.document.sources
                    && profile.document.parameters == canopy.document.parameters,
                "NU6.1 profile changes effective pre-activation consensus inputs",
            )?;
            Some(
                profile
                    .document
                    .consensus
                    .subsidy
                    .coinbase_maturity
                    .checked_add(1)
                    .ok_or("funded Sprout height overflow")?,
            )
        }
        FixtureFlavor::Nu62 => {
            let nu6_1_height = nu6_1.ok_or("NU6.2 fixture omits the NU6.1 activation")?;
            let nu6_2_height = nu6_2.ok_or("NU6.2 fixture omits its activation")?;
            let nu6_3_height = nu6_3.ok_or("NU6.2 fixture omits its NU6.3 cutoff")?;
            let restriction = orchard_restriction_start
                .ok_or("NU6.2 fixture omits its Orchard restriction")?;
            ensure(
                canopy.document.profile_id == NU61_PROFILE_ID,
                "NU6.2 fixture must derive its prefix from the regenerated NU6.1 fixture",
            )?;
            ensure(
                (nu6, nu6_1_height, restriction, nu6_2_height, nu6_3_height)
                    == (280, 296, 408, 412, 420),
                "NU6.2 fixture has an unexpected configured boundary schedule",
            )?;
            ensure(
                profile.document.consensus.genesis == canopy.document.consensus.genesis
                    && profile.document.consensus.pow == canopy.document.consensus.pow
                    && profile.document.consensus.subsidy == canopy.document.consensus.subsidy
                    && profile.document.consensus.exceptions == canopy.document.consensus.exceptions
                    && profile.document.consensus.orchard_restriction_start
                        == canopy.document.consensus.orchard_restriction_start
                    && profile.document.consensus.activations.overwinter
                        == canopy.document.consensus.activations.overwinter
                    && profile.document.consensus.activations.sapling
                        == canopy.document.consensus.activations.sapling
                    && profile.document.consensus.activations.blossom
                        == canopy.document.consensus.activations.blossom
                    && profile.document.consensus.activations.heartwood
                        == canopy.document.consensus.activations.heartwood
                    && profile.document.consensus.activations.canopy
                        == canopy.document.consensus.activations.canopy
                    && profile.document.consensus.activations.nu5
                        == canopy.document.consensus.activations.nu5
                    && profile.document.consensus.activations.nu6
                        == canopy.document.consensus.activations.nu6
                    && profile.document.consensus.activations.nu6_1
                        == canopy.document.consensus.activations.nu6_1
                    && profile.document.consensus.activations.nu6_2
                        == canopy.document.consensus.activations.nu6_2
                    && canopy.document.consensus.activations.nu6_3.is_none()
                    && profile.document.network.kind == canopy.document.network.kind
                    && profile.document.network.address_network == canopy.document.network.address_network
                    && profile.document.network.magic == canopy.document.network.magic
                    && profile.document.network.zebra_compatible == canopy.document.network.zebra_compatible
                    && profile.document.sources == canopy.document.sources
                    && profile.document.parameters == canopy.document.parameters,
                "NU6.2 profile changes effective pre-NU6.2 consensus inputs",
            )?;
            None
        }
        FixtureFlavor::Nu63 => {
            let nu6_1_height = nu6_1.ok_or("NU6.3 fixture omits the NU6.1 activation")?;
            let nu6_2_height = nu6_2.ok_or("NU6.3 fixture omits the NU6.2 activation")?;
            let nu6_3_height = nu6_3.ok_or("NU6.3 fixture omits its activation")?;
            let nu7_height = nu7.ok_or("NU6.3 fixture omits its NU7 cutoff")?;
            let restriction = orchard_restriction_start
                .ok_or("NU6.3 fixture omits its Orchard restriction")?;
            ensure(
                canopy.document.profile_id == NU62_PROFILE_ID,
                "NU6.3 fixture must derive its prefix from the retained NU6.2 corpus",
            )?;
            ensure(
                (nu6, nu6_1_height, restriction, nu6_2_height, nu6_3_height, nu7_height)
                    == (280, 296, 408, 412, 420, 480),
                "NU6.3 fixture has an unexpected configured boundary schedule",
            )?;
            ensure(
                profile.document.consensus.genesis == canopy.document.consensus.genesis
                    && profile.document.consensus.pow == canopy.document.consensus.pow
                    && profile.document.consensus.subsidy == canopy.document.consensus.subsidy
                    && profile.document.consensus.exceptions == canopy.document.consensus.exceptions
                    && profile.document.consensus.orchard_restriction_start
                        == canopy.document.consensus.orchard_restriction_start
                    && profile.document.consensus.activations.overwinter
                        == canopy.document.consensus.activations.overwinter
                    && profile.document.consensus.activations.sapling
                        == canopy.document.consensus.activations.sapling
                    && profile.document.consensus.activations.blossom
                        == canopy.document.consensus.activations.blossom
                    && profile.document.consensus.activations.heartwood
                        == canopy.document.consensus.activations.heartwood
                    && profile.document.consensus.activations.canopy
                        == canopy.document.consensus.activations.canopy
                    && profile.document.consensus.activations.nu5
                        == canopy.document.consensus.activations.nu5
                    && profile.document.consensus.activations.nu6
                        == canopy.document.consensus.activations.nu6
                    && profile.document.consensus.activations.nu6_1
                        == canopy.document.consensus.activations.nu6_1
                    && profile.document.consensus.activations.nu6_2
                        == canopy.document.consensus.activations.nu6_2
                    && profile.document.consensus.activations.nu6_3
                        == canopy.document.consensus.activations.nu6_3
                    && canopy.document.consensus.activations.nu7.is_none()
                    && profile.document.network.kind == canopy.document.network.kind
                    && profile.document.network.address_network == canopy.document.network.address_network
                    && profile.document.network.magic == canopy.document.network.magic
                    && profile.document.network.zebra_compatible == canopy.document.network.zebra_compatible
                    && profile.document.sources == canopy.document.sources
                    && profile.document.parameters == canopy.document.parameters,
                "NU6.3 profile changes effective pre-activation consensus inputs",
            )?;
            None
        }
        FixtureFlavor::Nu7 => {
            let nu6_1_height = nu6_1.ok_or("NU7 fixture omits NU6.1")?;
            let nu6_2_height = nu6_2.ok_or("NU7 fixture omits NU6.2")?;
            let nu6_3_height = nu6_3.ok_or("NU7 fixture omits NU6.3")?;
            let nu7_height = nu7.ok_or("NU7 fixture omits its activation")?;
            ensure(
                canopy.document.profile_id == NU63_PROFILE_ID,
                "primary NU7 fixture must derive from the retained NU6.3 corpus",
            )?;
            ensure(
                (nu6, nu6_1_height, orchard_restriction_start, nu6_2_height, nu6_3_height, nu7_height)
                    == (280, 296, Some(408), 412, 420, 480),
                "primary NU7 fixture has an unexpected configured boundary schedule",
            )?;
            ensure(
                profile.document.consensus.genesis == canopy.document.consensus.genesis
                    && profile.document.consensus.pow == canopy.document.consensus.pow
                    && profile.document.consensus.subsidy == canopy.document.consensus.subsidy
                    && profile.document.consensus.exceptions == canopy.document.consensus.exceptions
                    && profile.document.consensus.orchard_restriction_start
                        == canopy.document.consensus.orchard_restriction_start
                    && profile.document.consensus.activations.overwinter
                        == canopy.document.consensus.activations.overwinter
                    && profile.document.consensus.activations.sapling
                        == canopy.document.consensus.activations.sapling
                    && profile.document.consensus.activations.blossom
                        == canopy.document.consensus.activations.blossom
                    && profile.document.consensus.activations.heartwood
                        == canopy.document.consensus.activations.heartwood
                    && profile.document.consensus.activations.canopy
                        == canopy.document.consensus.activations.canopy
                    && profile.document.consensus.activations.nu5
                        == canopy.document.consensus.activations.nu5
                    && profile.document.consensus.activations.nu6
                        == canopy.document.consensus.activations.nu6
                    && profile.document.consensus.activations.nu6_1
                        == canopy.document.consensus.activations.nu6_1
                    && profile.document.consensus.activations.nu6_2
                        == canopy.document.consensus.activations.nu6_2
                    && profile.document.consensus.activations.nu6_3
                        == canopy.document.consensus.activations.nu6_3
                    && profile.document.network.kind == canopy.document.network.kind
                    && profile.document.network.address_network == canopy.document.network.address_network
                    && profile.document.network.magic == canopy.document.network.magic
                    && profile.document.network.zebra_compatible == canopy.document.network.zebra_compatible
                    && profile.document.sources == canopy.document.sources
                    && profile.document.parameters == canopy.document.parameters,
                "primary NU7 profile changes the retained H0-H479 consensus inputs",
            )?;
            None
        }
        FixtureFlavor::Nu7Funding => {
            let nu6_1_height = nu6_1.ok_or("funding NU7 fixture omits NU6.1")?;
            let nu6_2_height = nu6_2.ok_or("funding NU7 fixture omits NU6.2")?;
            let nu6_3_height = nu6_3.ok_or("funding NU7 fixture omits NU6.3")?;
            let nu7_height = nu7.ok_or("funding NU7 fixture omits NU7")?;
            ensure(
                canopy.document.profile_id == NU61_PROFILE_ID,
                "funding NU7 fixture must replay the compatible NU6.1 H0-H411 corpus",
            )?;
            ensure(
                (nu6, nu6_1_height, orchard_restriction_start, nu6_2_height, nu6_3_height, nu7_height)
                    == (280, 296, Some(408), 412, 420, 480),
                "funding NU7 fixture has an unexpected configured boundary schedule",
            )?;
            ensure(
                profile.document.consensus.genesis == canopy.document.consensus.genesis
                    && profile.document.consensus.pow == canopy.document.consensus.pow
                    && profile.document.consensus.exceptions == canopy.document.consensus.exceptions
                    && profile.document.consensus.orchard_restriction_start
                        == canopy.document.consensus.orchard_restriction_start
                    && profile.document.consensus.activations.overwinter
                        == canopy.document.consensus.activations.overwinter
                    && profile.document.consensus.activations.sapling
                        == canopy.document.consensus.activations.sapling
                    && profile.document.consensus.activations.blossom
                        == canopy.document.consensus.activations.blossom
                    && profile.document.consensus.activations.heartwood
                        == canopy.document.consensus.activations.heartwood
                    && profile.document.consensus.activations.canopy
                        == canopy.document.consensus.activations.canopy
                    && profile.document.consensus.activations.nu5
                        == canopy.document.consensus.activations.nu5
                    && profile.document.consensus.activations.nu6
                        == canopy.document.consensus.activations.nu6
                    && profile.document.consensus.activations.nu6_1
                        == canopy.document.consensus.activations.nu6_1
                    && profile.document.consensus.subsidy.max_money
                        == canopy.document.consensus.subsidy.max_money
                    && profile.document.consensus.subsidy.max_subsidy
                        == canopy.document.consensus.subsidy.max_subsidy
                    && profile.document.consensus.subsidy.slow_start_interval
                        == canopy.document.consensus.subsidy.slow_start_interval
                    && profile.document.consensus.subsidy.pre_blossom_halving_interval
                        == canopy.document.consensus.subsidy.pre_blossom_halving_interval
                    && profile.document.consensus.subsidy.post_blossom_halving_interval
                        == canopy.document.consensus.subsidy.post_blossom_halving_interval
                    && profile.document.consensus.subsidy.coinbase_maturity
                        == canopy.document.consensus.subsidy.coinbase_maturity
                    && profile.document.consensus.subsidy.coinbase_must_be_shielded
                        == canopy.document.consensus.subsidy.coinbase_must_be_shielded
                    && profile.document.consensus.subsidy.founders
                        == canopy.document.consensus.subsidy.founders
                    && profile.document.consensus.subsidy.funding_period_length
                        == canopy.document.consensus.subsidy.funding_period_length
                    && funding_streams_equivalent_through(
                        &canopy.document.consensus.subsidy.funding_streams,
                        &profile.document.consensus.subsidy.funding_streams,
                        412,
                    )
                    && profile.document.network.kind == canopy.document.network.kind
                    && profile.document.network.address_network == canopy.document.network.address_network
                    && profile.document.network.magic == canopy.document.network.magic
                    && profile.document.network.zebra_compatible == canopy.document.network.zebra_compatible
                    && profile.document.sources == canopy.document.sources
                    && profile.document.parameters == canopy.document.parameters,
                "funding NU7 profile changes effective pre-H412 consensus inputs",
            )?;
            None
        }
    };
    if let Some(height) = funded_sprout_height {
        ensure(
            height < canopy_height,
            "funded Sprout deposit must precede Canopy",
        )?;
    }
    Ok(FixtureSchedule {
        canopy_parent,
        canopy_last,
        nu5,
        nu6,
        nu6_1,
        nu6_2,
        nu6_3,
        nu7,
        orchard_restriction_start,
        funded_sprout_height,
        flavor,
    })
}

struct CopiedCorpus {
    entries: Vec<PrefixEntry>,
    controls: Vec<Value>,
    received_at: u64,
    source_profile_id: String,
    source_profile_sha256: String,
    source_manifest_sha256: String,
    source_index_sha256: String,
    source_controls_sha256: String,
    source_last_height: u32,
}

fn copy_canopy_corpus(
    root: &Path,
    output: &Path,
    canopy_profile: &LoadedProfile,
    schedule: FixtureSchedule,
) -> Result<CopiedCorpus> {
    let source_last = schedule.source_last();
    let manifest_path = root.join("manifest.json");
    let manifest = read_json(&manifest_path)?;
    let source_manifest_sha256 = sha256_file(&manifest_path)?;
    let source_index_sha256 = sha256_file(&root.join("prefix.index.jsonl"))?;
    let source_controls_sha256 = sha256_file(&root.join("controls.index.jsonl"))?;
    ensure(
        manifest.get("profileId").and_then(Value::as_str) == Some(&canopy_profile.document.profile_id)
            && manifest.get("profileSha256").and_then(Value::as_str) == Some(&canopy_profile.sha256),
        "Canopy corpus is not bound to the supplied source profile",
    )?;
    ensure(
        manifest.get("indexSha256").and_then(Value::as_str) == Some(&source_index_sha256)
            && manifest.get("controlsSha256").and_then(Value::as_str) == Some(&source_controls_sha256),
        "Canopy manifest does not bind its source indexes",
    )?;
    ensure(
        manifest.get("firstHeight").and_then(Value::as_u64) == Some(0)
            && manifest.get("lastHeight").and_then(Value::as_u64) == Some(u64::from(source_last)),
        "source corpus does not end at the configured fixture handoff",
    )?;
    let received_at = manifest
        .get("receivedAt")
        .and_then(Value::as_u64)
        .ok_or("Canopy manifest omits receivedAt")?;

    fs::create_dir(output).map_err(display)?;
    fs::create_dir(output.join("blocks")).map_err(display)?;
    fs::create_dir(output.join("controls")).map_err(display)?;

    let entries = read_index(&root.join("prefix.index.jsonl"))?;
    ensure(
        entries.len() == usize::try_from(source_last.checked_add(1).ok_or("source index length overflow")?).map_err(display)?,
        "source index length differs from its configured endpoint",
    )?;
    for (expected, entry) in entries.iter().enumerate() {
        ensure(entry.height == u32::try_from(expected).map_err(display)?, "Canopy index is not contiguous")?;
        copy_checked_raw(root, output, &entry.path, &entry.raw_sha256)?;
    }

    let controls = read_controls(&root.join("controls.index.jsonl"))?;
    if schedule.flavor == FixtureFlavor::Nu62 {
        ensure(
            controls.iter().all(|control| {
                control.get("name").and_then(Value::as_str) != Some("nu6_2-actual-boundary")
            }),
            "NU6.2 fixture requires a regenerated NU6.1 source without the obsolete H412 control",
        )?;
    }
    let retired_names: BTreeSet<&str> = match schedule.flavor {
        FixtureFlavor::Nu63 => BTreeSet::from([
            "nu6_3-actual-boundary",
            "nu6_3-false-claimed-height",
        ]),
        FixtureFlavor::Nu7 => BTreeSet::from([
            "nu7-actual-boundary",
            "nu7-false-claimed-height",
        ]),
        _ => BTreeSet::new(),
    };
    let controls = if retired_names.is_empty() {
        controls
    } else {
        let retired = controls
            .iter()
            .filter_map(|control| control.get("name").and_then(Value::as_str))
            .filter(|name| retired_names.contains(name))
            .collect::<BTreeSet<_>>();
        ensure(
            retired == retired_names,
            "fixture source does not contain the exact retired capability controls",
        )?;
        controls
            .into_iter()
            .filter(|control| {
                !control
                    .get("name")
                    .and_then(Value::as_str)
                    .is_some_and(|name| retired_names.contains(name))
            })
            .collect()
    };
    for control in &controls {
        let path = control
            .get("path")
            .and_then(Value::as_str)
            .ok_or("Canopy control omits path")?;
        let sha256 = control
            .get("rawSha256")
            .and_then(Value::as_str)
            .ok_or("Canopy control omits rawSha256")?;
        copy_checked_raw(root, output, path, sha256)?;
    }
    Ok(CopiedCorpus {
        entries,
        controls,
        received_at,
        source_profile_id: canopy_profile.document.profile_id.clone(),
        source_profile_sha256: canopy_profile.sha256.clone(),
        source_manifest_sha256,
        source_index_sha256,
        source_controls_sha256,
        source_last_height: source_last,
    })
}

fn load_sprout_withdrawals(
    root: &Path,
    output: &Path,
    schedule: FixtureSchedule,
) -> Result<Option<SproutWithdrawals>> {
    if schedule.funded_sprout_height.is_none() {
        return Ok(None);
    }
    let path = root.join(SPROUT_WITHDRAWALS_FILE);
    let raw = fs::read(&path).map_err(display)?;
    let sidecar: Value = serde_json::from_slice(&raw).map_err(display)?;
    let object = sidecar
        .as_object()
        .ok_or("Sprout withdrawal sidecar is not an object")?;
    let mut expected = ["good", "malformed", "wrongAnchor", "badAuthorization", "repeatedNullifier"]
        .into_iter()
        .collect::<BTreeSet<_>>();
    if schedule.nu6_1.is_some() {
        expected.insert("oldBranchAuthorization");
    }
    ensure(
        object.keys().map(String::as_str).collect::<BTreeSet<_>>() == expected,
        "Sprout withdrawal sidecar has the wrong transaction set",
    )?;
    let transaction = |name: &str| -> Result<Arc<Transaction>> {
        let encoded = object
            .get(name)
            .and_then(Value::as_str)
            .ok_or_else(|| format!("Sprout withdrawal sidecar omits {name}"))?;
        let raw = hex::decode(encoded).map_err(display)?;
        ensure(hex::encode(&raw) == encoded, format!("Sprout withdrawal {name} is not canonical hex"))?;
        let transaction = Arc::new(Transaction::zcash_deserialize(raw.as_slice()).map_err(display)?);
        ensure(
            serialize_transaction(&transaction)? == raw,
            format!("Sprout withdrawal {name} is not canonical V4 transaction bytes"),
        )?;
        ensure(
            transaction.version() == 4 && transaction.joinsplit_count() > 0,
            format!("Sprout withdrawal {name} is not a JoinSplit-bearing V4 transaction"),
        )?;
        Ok(transaction)
    };
    let good = transaction("good")?;
    ensure(
        good.input_values_from_sprout().iter().any(|value| *value > 0),
        "funded Sprout withdrawal has no positive vpubNew",
    )?;
    let malformed = transaction("malformed")?;
    let wrong_anchor = transaction("wrongAnchor")?;
    let bad_authorization = transaction("badAuthorization")?;
    let repeated_nullifier = transaction("repeatedNullifier")?;
    ensure(
        serialize_transaction(&good)? != serialize_transaction(&repeated_nullifier)?,
        "repeated-nullifier transaction is not independently constructed",
    )?;
    let repeated = repeated_nullifier.sprout_nullifiers().collect::<Vec<_>>();
    ensure(
        good.sprout_nullifiers().any(|nullifier| repeated.contains(&nullifier)),
        "repeated-nullifier transaction does not spend the funded withdrawal note",
    )?;

    let provenance = output.join("provenance");
    fs::create_dir(&provenance).map_err(display)?;
    fs::write(provenance.join(SPROUT_WITHDRAWALS_FILE), raw).map_err(display)?;
    Ok(Some(SproutWithdrawals {
        good,
        malformed,
        wrong_anchor,
        bad_authorization,
        repeated_nullifier,
        old_branch_authorization: schedule.nu6_1.map(|_| transaction("oldBranchAuthorization")).transpose()?,
        sidecar_sha256: sha256_file(&path)?,
    }))
}

fn read_index(path: &Path) -> Result<Vec<PrefixEntry>> {
    let input = File::open(path).map_err(display)?;
    let mut entries = Vec::new();
    for line in BufReader::new(input).lines() {
        let line = line.map_err(display)?;
        ensure(line.len() <= MAX_INDEX_LINE_BYTES, "historical index line exceeds operational limit")?;
        entries.push(serde_json::from_str(&line).map_err(display)?);
    }
    Ok(entries)
}

fn read_controls(path: &Path) -> Result<Vec<Value>> {
    let input = File::open(path).map_err(display)?;
    let mut controls = Vec::new();
    for line in BufReader::new(input).lines() {
        let line = line.map_err(display)?;
        ensure(line.len() <= MAX_INDEX_LINE_BYTES, "historical control line exceeds operational limit")?;
        controls.push(serde_json::from_str(&line).map_err(display)?);
    }
    Ok(controls)
}

fn checked_raw(root: &Path, entry: &PrefixEntry) -> Result<Vec<u8>> {
    let raw = fs::read(root.join(&entry.path)).map_err(display)?;
    ensure(
        hex::encode(Sha256::digest(&raw)) == entry.raw_sha256,
        format!("raw block changed: {}", entry.path),
    )?;
    Ok(raw)
}

fn copy_checked_raw(root: &Path, output: &Path, relative: &str, expected_sha256: &str) -> Result<()> {
    ensure(
        Path::new(relative)
            .components()
            .all(|part| matches!(part, std::path::Component::Normal(_))),
        "source corpus path escapes its root",
    )?;
    let raw = fs::read(root.join(relative)).map_err(display)?;
    ensure(
        hex::encode(Sha256::digest(&raw)) == expected_sha256,
        format!("source raw checksum differs: {relative}"),
    )?;
    let path = output.join(relative);
    let parent = path.parent().ok_or("output raw has no parent")?;
    fs::create_dir_all(parent).map_err(display)?;
    fs::write(path, raw).map_err(display)
}

fn transparent_key(network: &Network) -> Result<TransparentKey> {
    transparent_key_from_seed(network, [0x51; 32])
}

fn lockbox_key(network: &Network) -> Result<TransparentKey> {
    transparent_key_from_seed(network, [0x62; 32])
}

fn transparent_key_from_seed(network: &Network, seed: [u8; 32]) -> Result<TransparentKey> {
    let account = AccountPrivKey::from_seed(network, &seed, AccountId::ZERO).map_err(display)?;
    let secret = account
        .derive_external_secret_key(NonHardenedChildIndex::ZERO)
        .map_err(display)?;
    let mut set = TransparentSigningSet::new();
    let public = set.add_key(secret);
    Ok(TransparentKey {
        account,
        address: TransparentAddress::PublicKeyHash(zcash_transparent::util::hash160::hash(
            &public.serialize(),
        )),
    })
}

fn lockbox_signing_set(key: &TransparentKey) -> Result<(TransparentSigningSet, TransparentAddress, Vec<u8>)> {
    let secret = key
        .account
        .derive_external_secret_key(NonHardenedChildIndex::ZERO)
        .map_err(display)?;
    let mut signing = TransparentSigningSet::new();
    let public = signing.add_key(secret);
    let mut redeem = Vec::with_capacity(37);
    redeem.extend([0x51, 0x21]);
    redeem.extend(public.serialize());
    redeem.extend([0x51, 0xae]);
    let address = TransparentAddress::ScriptHash(zcash_transparent::util::hash160::hash(&redeem));
    Ok((signing, address, redeem))
}

fn orchard_coinbase(
    network: &Network,
    template: &CandidateTemplate,
    domain: u8,
    zero_ovk: bool,
    miner_address: &TransparentAddress,
    prior_commitments: &[orchard::tree::MerkleHashOrchard],
) -> Result<(Arc<Transaction>, OwnedOrchard)> {
    let height = template.candidate_height;
    let subsidy = block_subsidy_with_parent_pools(height, network, template.parent_pools)
        .map_err(display)?;
    let lockbox_outputs = lockbox_outputs(network, height)?;
    let miner_reward = miner_coordinate(network, height, subsidy)?;
    let orchard_value = split_value(miner_reward, 3, 0)?;
    let sapling_value = split_value(miner_reward, 3, 1)?;
    let transparent_value = split_value(miner_reward, 3, 2)?;
    ensure(orchard_value != Zatoshis::ZERO && sapling_value != Zatoshis::ZERO
        && transparent_value != Zatoshis::ZERO, "configured miner reward cannot fund the shielded coinbase")?;

    let key = Option::<orchard::keys::SpendingKey>::from(orchard::keys::SpendingKey::from_bytes([domain; 32]))
        .ok_or("invalid deterministic Orchard spending key")?;
    let fvk = orchard::keys::FullViewingKey::from(&key);
    let address = fvk.address_at(0u32, orchard::keys::Scope::External);
    let mut builder = Builder::new(
        network,
        BlockHeight::from_u32(height.0),
        BuildConfig::Coinbase { miner_data: None },
    );
    builder
        .add_transparent_output(miner_address, transparent_value)
        .map_err(display)?;
    let funding = funding_stream_values(height, network, subsidy).map_err(display)?;
    for receiver in [
        FundingStreamReceiver::Ecc,
        FundingStreamReceiver::ZcashFoundation,
        FundingStreamReceiver::MajorGrants,
    ] {
        let Some(value) = funding.get(&receiver) else { continue };
        let address = funding_stream_address(height, network, receiver)
            .ok_or("configured direct funding stream has no recipient")?;
        let address = TransparentAddress::try_from(*address).map_err(display)?;
        builder
            .add_transparent_output(&address, Zatoshis::try_from(*value).map_err(display)?)
            .map_err(display)?;
    }
    for (address, value) in &lockbox_outputs {
        builder
            .add_transparent_output(address, *value)
            .map_err(display)?;
    }

    let ovk = if zero_ovk {
        orchard::keys::OutgoingViewingKey::from([0; 32])
    } else {
        orchard::keys::OutgoingViewingKey::from([domain; 32])
    };
    builder
        .add_orchard_output::<Infallible>(Some(ovk), address, orchard_value, MemoBytes::empty())
        .map_err(display)?;
    let sapling_key = sapling_crypto::zip32::ExtendedSpendingKey::master(&[domain; 32])
        .ok_or("invalid deterministic Sapling spending key")?;
    let (_, sapling_address) = sapling_key.default_address();
    builder.add_sapling_output::<Infallible>(
        Some(sapling_crypto::keys::OutgoingViewingKey([0; 32])),
        sapling_address, sapling_value, MemoBytes::empty(),
    ).map_err(display)?;

    // Pin the builder cache to the exact branch-selected circuit. This prevents
    // fixture proof construction from following the latest library default.
    let _ = zcash_primitives::transaction::builder::cached_orchard_proving_key(
        orchard_circuit_for_height(network, height)?,
    );
    let built = builder
        .build(
            &TransparentSigningSet::new(),
            &[],
            &[],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(Zatoshis::ZERO),
        )
        .map_err(display)?;
    let transaction = parsed_transaction(built.transaction())?;
    ensure(
        transaction.version() == 5
            && transaction.consensus_branch_id() == BranchId::for_height(network, BlockHeight::from_u32(height.0))
            && transaction
                .orchard_flags()
                .is_some_and(|flags| flags.outputs_enabled() && !flags.spends_enabled()),
        "Orchard coinbase is not an output-only V5 transaction on the active branch",
    )?;
    let owned = owned_orchard_output(
        &built,
        key,
        orchard_value,
        prior_commitments,
        orchard::keys::Scope::External,
    )?;
    Ok((transaction, owned))
}

fn coinbase_with_height_claim(coinbase: &Transaction, claimed_height: u32) -> Result<Arc<Transaction>> {
    // Preserve the actual format, branch and expiry so BIP34 is the first failing
    // contextual check. This builder has no shielded bundle.
    let outputs = coinbase.transparent_bundle().ok_or("height control requires transparent coinbase")?.vout.clone();
    rebuild_transparent_coinbase(coinbase, claimed_height, outputs)
}

fn rebuild_transparent_coinbase(
    data: &Transaction,
    claimed_height: u32,
    outputs: Vec<TxOut>,
) -> Result<Arc<Transaction>> {
    ensure(data.is_coinbase() && data.sapling_bundle().is_none() && data.orchard_bundle().is_none(),
        "transparent coinbase rewrite would discard shielded effects")?;
    let claimed = TxIn::coinbase(BlockHeight::from_u32(claimed_height), None).map_err(display)?;
    let transparent = bundle::Bundle {
        vin: vec![TxIn::from_parts(OutPoint::NULL, claimed.script_sig().into(), claimed.sequence())],
        vout: outputs,
        authorization: bundle::Authorized,
    };
    let data: &TransactionData<Authorized> = data;
    let transaction = TransactionData::<Authorized>::from_parts(
        data.version(), data.consensus_branch_id(), data.lock_time(), data.expiry_height(),
        Some(transparent), None, None, None,
    ).freeze().map_err(display)?;
    parsed_transaction(&transaction)
}

fn transparent_coinbase(
    network: &Network,
    template: &CandidateTemplate,
    domain: u8,
    miner_address: &TransparentAddress,
) -> Result<Arc<Transaction>> {
    let height = template.candidate_height;
    let subsidy = block_subsidy_with_parent_pools(height, network, template.parent_pools)
        .map_err(display)?;
    let lockbox_outputs = lockbox_outputs(network, height)?;
    let miner_reward = miner_coordinate(network, height, subsidy)?;
    let mut builder = Builder::new(
        network,
        BlockHeight::from_u32(height.0),
        BuildConfig::Coinbase { miner_data: None },
    );
    builder
        .add_transparent_output(miner_address, miner_reward)
        .map_err(display)?;
    let funding = funding_stream_values(height, network, subsidy).map_err(display)?;
    for receiver in [
        FundingStreamReceiver::Ecc,
        FundingStreamReceiver::ZcashFoundation,
        FundingStreamReceiver::MajorGrants,
    ] {
        let Some(value) = funding.get(&receiver) else { continue };
        let address = funding_stream_address(height, network, receiver)
            .ok_or("configured direct funding stream has no recipient")?;
        let address = TransparentAddress::try_from(*address).map_err(display)?;
        builder
            .add_transparent_output(&address, Zatoshis::try_from(*value).map_err(display)?)
            .map_err(display)?;
    }
    for (address, value) in &lockbox_outputs {
        builder
            .add_transparent_output(address, *value)
            .map_err(display)?;
    }

    let built = builder
        .build(
            &TransparentSigningSet::new(),
            &[],
            &[],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(Zatoshis::ZERO),
        )
        .map_err(display)?;
    parsed_transaction(built.transaction())
}
fn lockbox_outputs(
    network: &Network,
    height: Height,
) -> Result<Vec<(TransparentAddress, Zatoshis)>> {
    network
        .lockbox_disbursements(height)
        .into_iter()
        .map(|(address, amount)| {
            Ok((
                TransparentAddress::try_from(address).map_err(display)?,
                Zatoshis::try_from(amount).map_err(display)?,
            ))
        })
        .collect()
}

fn miner_coordinate(
    network: &Network,
    height: Height,
    subsidy: zebra_chain::amount::Amount<zebra_chain::amount::NonNegative>,
) -> Result<Zatoshis> {
    // A NU6.1 lockbox output is offset by the same subtraction from the
    // deferred-pool balance change. It must not inflate MinerSubsidy.
    Zatoshis::try_from(miner_subsidy(height, network, subsidy).map_err(display)?).map_err(display)
}

fn orchard_circuit_for_height(
    network: &Network,
    height: Height,
) -> Result<orchard::circuit::OrchardCircuitVersion> {
    match BranchId::for_height(network, BlockHeight::from_u32(height.0)) {
        BranchId::Nu5 | BranchId::Nu6 | BranchId::Nu6_1 => {
            Ok(orchard::circuit::OrchardCircuitVersion::InsecurePreNu6_2)
        }
        BranchId::Nu6_2 => Ok(orchard::circuit::OrchardCircuitVersion::FixedPostNu6_2),
        BranchId::Nu6_3 | BranchId::Nu7 => Ok(orchard::circuit::OrchardCircuitVersion::PostNu6_3),
        branch => Err(format!("fixture does not support Orchard circuit selection for {branch:?}")),
    }
}

fn orchard_spend_to_transparent(
    network: &Network,
    template: &CandidateTemplate,
    owned: &OwnedOrchard,
    change_value: Zatoshis,
    transparent_value: Zatoshis,
    transparent_address: &TransparentAddress,
    domain: u8,
    prior_commitments: &[orchard::tree::MerkleHashOrchard],
    sapling_value: Option<Zatoshis>,
) -> Result<(Arc<Transaction>, OwnedOrchard, SpendableTransparent)> {
    orchard_spend_to_transparent_with_fee_and_sapling(
        network,
        template,
        owned,
        change_value,
        transparent_value,
        transparent_address,
        domain,
        prior_commitments,
        sapling_value,
        Zatoshis::ZERO,
    )
}

#[allow(clippy::too_many_arguments)]
fn orchard_spend_to_transparent_with_fee(
    network: &Network,
    template: &CandidateTemplate,
    owned: &OwnedOrchard,
    change_value: Zatoshis,
    transparent_value: Zatoshis,
    transparent_address: &TransparentAddress,
    domain: u8,
    prior_commitments: &[orchard::tree::MerkleHashOrchard],
    fee: Zatoshis,
) -> Result<(Arc<Transaction>, OwnedOrchard, SpendableTransparent)> {
    orchard_spend_to_transparent_with_fee_and_sapling(
        network,
        template,
        owned,
        change_value,
        transparent_value,
        transparent_address,
        domain,
        prior_commitments,
        None,
        fee,
    )
}

#[allow(clippy::too_many_arguments)]
fn orchard_spend_to_transparent_with_fee_and_sapling(
    network: &Network,
    template: &CandidateTemplate,
    owned: &OwnedOrchard,
    change_value: Zatoshis,
    transparent_value: Zatoshis,
    transparent_address: &TransparentAddress,
    domain: u8,
    prior_commitments: &[orchard::tree::MerkleHashOrchard],
    sapling_value: Option<Zatoshis>,
    fee: Zatoshis,
) -> Result<(Arc<Transaction>, OwnedOrchard, SpendableTransparent)> {
    ensure(
        u64::from(change_value)
            .checked_add(u64::from(transparent_value))
            .and_then(|value| value.checked_add(u64::from(sapling_value.unwrap_or(Zatoshis::ZERO))))
            .and_then(|value| value.checked_add(u64::from(fee)))
            == Some(u64::from(owned.value)),
        "Orchard spend does not conserve its input, outputs, and fee",
    )?;
    let fvk = orchard::keys::FullViewingKey::from(&owned.key);
    let mut builder = Builder::new(
        network,
        BlockHeight::from_u32(template.candidate_height.0),
        BuildConfig::Standard {
            sapling_anchor: sapling_value.map(|_| sapling_crypto::Anchor::empty_tree()),
            orchard_anchor: Some(owned.anchor),
            ironwood_anchor: None,
            orchard_padding: BundlePadding::UNPADDED,
            ironwood_padding: BundlePadding::UNPADDED,
        },
    );
    builder
        .add_orchard_spend::<Infallible>(fvk.clone(), owned.note.clone(), owned.path.clone())
        .map_err(display)?;
    let change_address = fvk.address_at(1u32, orchard::keys::Scope::Internal);
    builder
        .add_orchard_change_output::<Infallible>(
            fvk,
            None,
            change_address,
            change_value,
            MemoBytes::empty(),
        )
        .map_err(display)?;
    builder
        .add_transparent_output(transparent_address, transparent_value)
        .map_err(display)?;
    if let Some(value) = sapling_value {
        let key = sapling_crypto::zip32::ExtendedSpendingKey::master(&[domain; 32])
            .ok_or("invalid deterministic Sapling spending key")?;
        builder.add_sapling_output::<Infallible>(None, key.default_address().1, value, MemoBytes::empty())
            .map_err(display)?;
    }
    builder.propose_version::<Infallible>(TxVersion::V5).map_err(display)?;
    let _ = zcash_primitives::transaction::builder::cached_orchard_proving_key(
        orchard_circuit_for_height(network, template.candidate_height)?,
    );
    let authorizing_key = orchard::keys::SpendAuthorizingKey::from(&owned.key);
    let built = builder
        .build(
            &TransparentSigningSet::new(),
            &[],
            &[authorizing_key],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(fee),
        )
        .map_err(display)?;
    let transaction = parsed_transaction(built.transaction())?;
    ensure(
        transaction.version() == 5
            && transaction.consensus_branch_id()
                == BranchId::for_height(network, BlockHeight::from_u32(template.candidate_height.0))
            && transaction.orchard_bundle().is_some(),
        "Orchard spend is not a V5 transaction on the active branch",
    )?;
    let mut commitments = prior_commitments.to_vec();
    let output = built
        .transaction()
        .orchard_bundle()
        .and_then(|bundle| bundle.actions().get(built.orchard_meta().output_action_index(0)?))
        .map(|action| orchard::tree::MerkleHashOrchard::from_cmx(action.cmx()))
        .ok_or("Orchard spend has no change action")?;
    commitments.push(output);
    let change = owned_orchard_output(
        &built,
        owned.key.clone(),
        change_value,
        &commitments[..commitments.len() - 1],
        orchard::keys::Scope::Internal,
    )?;
    let output = TxOut::new(transparent_value, transparent_address.script().into());
    Ok((
        transaction.clone(),
        change,
        SpendableTransparent { transaction, output, output_index: 0, value: transparent_value },
    ))
}

fn owned_orchard_output(
    built: &zcash_primitives::transaction::builder::BuildResult,
    key: orchard::keys::SpendingKey,
    value: Zatoshis,
    prior_commitments: &[orchard::tree::MerkleHashOrchard],
    scope: orchard::keys::Scope,
) -> Result<OwnedOrchard> {
    let fvk = orchard::keys::FullViewingKey::from(&key);
    let ivk = orchard::keys::PreparedIncomingViewingKey::new(&fvk.to_ivk(scope));
    let position = built
        .orchard_meta()
        .output_action_index(0)
        .ok_or("Orchard builder omitted output metadata")?;
    let bundle = built.transaction().orchard_bundle()
        .ok_or("Orchard transaction has no bundle")?;
    let action = bundle.actions().get(position).ok_or("Orchard transaction has no output action")?;
    let domain = orchard::note_encryption::OrchardDomain::for_action(action);
    let note = try_note_decryption(&domain, &ivk, action)
        .map(|(note, _, _)| note)
        .ok_or("could not decrypt deterministic Orchard output")?;
    let commitment = orchard::tree::MerkleHashOrchard::from_cmx(action.cmx());
    let mut commitments = prior_commitments.to_vec();
    commitments.extend(bundle.actions().iter().map(|action| orchard::tree::MerkleHashOrchard::from_cmx(action.cmx())));
    let (anchor, path) = orchard_witness(&commitments, prior_commitments.len() + position)?;
    Ok(OwnedOrchard { key, note, anchor, path, value, commitment })
}

fn orchard_witness(
    commitments: &[orchard::tree::MerkleHashOrchard],
    position: usize,
) -> Result<(orchard::Anchor, orchard::tree::MerklePath)> {
    let mut tree = CommitmentTree::<orchard::tree::MerkleHashOrchard, 32>::empty();
    for commitment in commitments.iter().take(position + 1) {
        tree.append(*commitment)
            .map_err(|()| "Orchard witness tree overflow".to_owned())?;
    }
    let mut witness = IncrementalWitness::from_tree(tree).ok_or("Orchard witness unavailable")?;
    for commitment in commitments.iter().skip(position + 1) {
        witness
            .append(*commitment)
            .map_err(|()| "Orchard witness append overflow".to_owned())?;
    }
    let anchor = witness.root().into();
    let path = witness.path().ok_or("Orchard witness path unavailable")?.into();
    Ok((anchor, path))
}

fn v4_transparent_spend(
    network: &Network,
    template: &CandidateTemplate,
    previous: &SpendableTransparent,
    key: &TransparentKey,
    domain: u8,
) -> Result<Arc<Transaction>> {
    let mut signing = TransparentSigningSet::new();
    let secret = key
        .account
        .derive_external_secret_key(NonHardenedChildIndex::ZERO)
        .map_err(display)?;
    let public = signing.add_key(secret);
    let mut builder = Builder::new(
        network,
        BlockHeight::from_u32(template.candidate_height.0),
        BuildConfig::Standard {
            sapling_anchor: Some(sapling_crypto::Anchor::empty_tree()),
            orchard_anchor: None,
            ironwood_anchor: None,
            orchard_padding: BundlePadding::UNPADDED,
            ironwood_padding: BundlePadding::UNPADDED,
        },
    );
    builder
        .add_transparent_p2pkh_input(
            public,
            OutPoint::new(previous.transaction.hash().0, previous.output_index),
            previous.output.clone(),
        )
        .map_err(display)?;
    let shielded = Zatoshis::from_u64(1).map_err(display)?;
    let fee = Zatoshis::from_u64(TRANSPARENT_SPEND_FEE).map_err(display)?;
    let transparent = subtract_value(subtract_value(previous.value, shielded)?, fee)?;
    builder
        .add_transparent_output(&TransparentAddress::PublicKeyHash([domain; 20]), transparent)
        .map_err(display)?;
    let sapling_key = sapling_crypto::zip32::ExtendedSpendingKey::master(&[domain; 32])
        .ok_or("invalid deterministic Sapling spending key")?;
    builder.add_sapling_output::<Infallible>(None, sapling_key.default_address().1,
        shielded, MemoBytes::empty()).map_err(display)?;
    builder.propose_version::<Infallible>(TxVersion::V4).map_err(display)?;
    let built = builder
        .build(
            &signing,
            &[],
            &[],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(fee),
        )
        .map_err(display)?;
    let transaction = parsed_transaction(built.transaction())?;
    // V4 does not serialize a branch ID. Zebra verifies the signature against
    // the active branch when this original is committed.
    ensure(transaction.version() == 4, "mixed ordinary transaction is not V4")?;
    Ok(transaction)
}

fn v4_lockbox_spend(
    network: &Network,
    template: &CandidateTemplate,
    previous: &SpendableTransparent,
    key: &TransparentKey,
    domain: u8,
) -> Result<Arc<Transaction>> {
    let (signing, address, redeem) = lockbox_signing_set(key)?;
    ensure(
        previous.output.script_pubkey() == &address.script().into(),
        "lockbox spend does not bind its configured P2SH output",
    )?;
    let redeem = FromChain::parse(&Code(redeem)).map_err(display)?;
    let fee = Zatoshis::from_u64(TRANSPARENT_SPEND_FEE).map_err(display)?;
    let value = subtract_value(previous.value, fee)?;
    let mut builder = Builder::new(
        network,
        BlockHeight::from_u32(template.candidate_height.0),
        BuildConfig::Standard {
            sapling_anchor: None,
            orchard_anchor: None,
            ironwood_anchor: None,
            orchard_padding: BundlePadding::UNPADDED,
            ironwood_padding: BundlePadding::UNPADDED,
        },
    );
    builder
        .add_transparent_p2sh_input(
            redeem,
            OutPoint::new(previous.transaction.hash().0, previous.output_index),
            previous.output.clone(),
        )
        .map_err(display)?;
    builder
        .add_transparent_output(&TransparentAddress::PublicKeyHash([domain; 20]), value)
        .map_err(display)?;
    builder.propose_version::<Infallible>(TxVersion::V4).map_err(display)?;
    let built = builder
        .build(
            &signing,
            &[],
            &[],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(fee),
        )
        .map_err(display)?;
    let transaction = parsed_transaction(built.transaction())?;
    ensure(transaction.version() == 4, "lockbox spend is not V4")?;
    Ok(transaction)
}

async fn next_template(
    engine: &Engine,
    clock: &mut Option<chrono::DateTime<chrono::Utc>>,
) -> Result<CandidateTemplate> {
    let mut template = engine.candidate_template().await?;
    if let Some(parent_time) = clock {
        // Preserve the target calculated by Zebra for its verified time window.
        // Use nominal spacing rather than Regtest's minimum timestamp.
        let time = (*parent_time + chrono::Duration::seconds(75)).clamp(template.time, template.max_time);
        template.time = time;
        *parent_time = time;
    }
    Ok(template)
}

 fn candidate(template: &CandidateTemplate, transactions: Vec<Arc<Transaction>>) -> Result<Block> {
     candidate_with_workers(template, transactions, fixture_mining_workers())
 }

 fn candidate_with_workers(
     template: &CandidateTemplate,
     transactions: Vec<Arc<Transaction>>,
     workers: usize,
 ) -> Result<Block> {
     let mut block = Block {
        header: Arc::new(Header {
            version: 4,
            previous_block_hash: template.parent_hash,
            merkle_root: transactions.iter().map(|transaction| transaction.hash()).collect(),
            commitment_bytes: [0; 32].into(),
            time: template.time,
            difficulty_threshold: template.expected_difficulty,
            nonce: [0; 32].into(),
            solution: Solution::for_proposal(),
        }),
        transactions,
    };
     recommit_with_workers(&mut block, template.parent_history_root, workers)?;
     Ok(block)
 }

 fn recommit_and_mine(block: &mut Block, parent_history_root: ChainHistoryMmrRootHash) -> Result<()> {
     recommit_with_workers(block, parent_history_root, fixture_mining_workers())
 }

 fn recommit_with_workers(block: &mut Block, parent_history_root: ChainHistoryMmrRootHash, workers: usize) -> Result<()> {
     let commitment = ChainHistoryBlockTxAuthCommitmentHash::from_commitments(
         &parent_history_root,
         &block.auth_data_root(),
     );
     let merkle_root = block.transactions.iter().map(|transaction| transaction.hash()).collect();
     let header = Arc::make_mut(&mut block.header);
     header.merkle_root = merkle_root;
     header.commitment_bytes = <[u8; 32]>::from(commitment).into();
     header.solution = Solution::for_proposal();
     mine_header_with_workers(block, workers)
 }

 fn fixture_mining_workers() -> usize {
     std::thread::available_parallelism().map_or(1, |n| n.get().min(6))
 }

 fn mine_header(block: &mut Block) -> Result<()> {
     mine_header_with_workers(block, fixture_mining_workers())
 }

 fn mine_header_with_workers(block: &mut Block, workers: usize) -> Result<()> {
     let winner = OnceLock::new();
     let base = *block.header;
     let workers = workers.max(1);
    std::thread::scope(|scope| {
        for shard in 0..workers {
            let winner = &winner;
            scope.spawn(move || {
                let mut header = base;
                let mut nonce = *header.nonce;
                // Zebra increments in big-endian order. Disjoint high bytes
                // give each solver its own nonce range.
                nonce[0] = shard as u8;
                header.nonce = nonce.into();
                if let Ok(found) = Solution::solve(header, || {
                    if winner.get().is_some() { Err(SolverCancelled) } else { Ok(()) }
                }) {
                    if let Some(header) = found.into_iter().next() {
                        let _ = winner.set(header);
                    }
                }
            });
        }
    });
    let header = winner.into_inner().ok_or("Equihash 200,9 solver cancelled without a solution")?;
    block.header = Arc::new(header);
    Ok(())
}

async fn append_accepted(
    engine: &mut Engine,
    output: &Path,
    index: &mut Vec<PrefixEntry>,
    raw: Vec<u8>,
    height: u32,
) -> Result<()> {
    let hash = commit(engine, &raw, height, "").await?;
    let path = format!("blocks/{height:010}.raw");
    fs::write(output.join(&path), &raw).map_err(display)?;
    index.push(PrefixEntry {
        height,
        block_hash: hash,
        raw_sha256: hex::encode(Sha256::digest(&raw)),
        path,
    });
    Ok(())
}

async fn commit(engine: &mut Engine, raw: &[u8], height: u32, expected_hash: &str) -> Result<String> {
    match engine.validate(raw.to_vec(), true).await {
        CandidateResult::Accepted { height: actual_height, block_hash } => {
            ensure(actual_height == height, "Zebra accepted the wrong fixture height")?;
            if !expected_hash.is_empty() {
                ensure(block_hash == expected_hash, "Zebra changed an inherited Canopy block hash")?;
            }
            Ok(block_hash)
        }
        CandidateResult::Rejected { reason } => Err(format!("Zebra rejected positive height {height}: {reason}")),
        CandidateResult::Unsupported { height, reason } => Err(format!("history fixture reaches {reason} at {height}")),
        CandidateResult::Operational { reason } => Err(format!("Zebra failed positive height {height}: {reason}")),
    }
}

async fn rejected_control(
    engine: &mut Engine,
    name: &'static str,
    template: &CandidateTemplate,
    raw: Vec<u8>,
    target: &'static str,
    targeted_native_kind: Option<u32>,
) -> Result<PendingControl> {
    match engine.validate(raw.clone(), false).await {
        CandidateResult::Rejected { reason } => Ok(PendingControl {
            name,
            parent_height: template.candidate_height.0 - 1,
            parent_hash: hex::encode(template.parent_hash.bytes_in_display_order()),
            raw,
            target,
            targeted_native_kind,
            source_code: "zebra_rejected",
            source_stage: "commit",
            source_detail: Some(reason),
            witness_height: None,
        }),
        CandidateResult::Accepted { .. } => Err(format!("control {name} was accepted")),
        CandidateResult::Unsupported { height, reason } => Err(format!("control {name} reached {reason} at {height}")),
        CandidateResult::Operational { reason } => Err(format!("control {name} was operational: {reason}")),
    }
}

async fn unsupported_control(
    engine: &mut Engine,
    name: &'static str,
    template: &CandidateTemplate,
    raw: Vec<u8>,
    target: &'static str,
    source_code: &'static str,
) -> Result<PendingControl> {
    match engine.validate(raw.clone(), false).await {
        CandidateResult::Unsupported { height, reason } => {
            ensure(reason == source_code, "capability control reported the wrong reason")?;
            ensure(height == template.candidate_height.0, "capability control reported the wrong height")?;
            Ok(PendingControl {
                name,
                parent_height: template.candidate_height.0 - 1,
                parent_hash: hex::encode(template.parent_hash.bytes_in_display_order()),
                raw,
                target,
                targeted_native_kind: None,
                source_code,
                source_stage: "capability",
                source_detail: None,
                witness_height: Some(height),
            })
        }
        CandidateResult::Accepted { .. } => Err(format!("control {name} was accepted")),
        CandidateResult::Rejected { reason } => Err(format!("control {name} was rejected: {reason}")),
        CandidateResult::Operational { reason } => Err(format!("control {name} was operational: {reason}")),
    }
}

enum OrchardField {
    Proof,
    SpendAuth,
    BindingSignature,
}

fn mutate_orchard_field(
    raw: &[u8],
    transaction_index: usize,
    field: OrchardField,
    parent_history_root: ChainHistoryMmrRootHash,
) -> Result<Vec<u8>> {
    let parsed = parse_block(raw)?;
    let transaction = parsed
        .transactions
        .get(transaction_index)
        .ok_or("Orchard control transaction is absent")?;
    let bytes = match field {
        OrchardField::Proof => transaction
            .orchard_bundle()
            .map(|bundle| bundle.authorization().proof().as_ref().to_vec())
            .ok_or("Orchard proof control has no bundle")?,
        OrchardField::SpendAuth => transaction
            .orchard_bundle()
            .map(|bundle| <[u8; 64]>::from(bundle.actions().first().authorization()).to_vec())
            .ok_or("Orchard spend authorization control has no action")?,
        OrchardField::BindingSignature => transaction
            .orchard_bundle()
            .map(|bundle| <[u8; 64]>::from(bundle.authorization().binding_signature()).to_vec())
            .ok_or("Orchard binding control has no bundle")?,
    };
    mutate_transaction_field(raw, transaction_index, &bytes, parent_history_root)
}

fn mutate_transaction_field(
    raw: &[u8],
    transaction_index: usize,
    field: &[u8],
    parent_history_root: ChainHistoryMmrRootHash,
) -> Result<Vec<u8>> {
    ensure(!field.is_empty(), "control field is empty")?;
    let parsed = parse_block(raw)?;
    let transaction = parsed
        .transactions
        .get(transaction_index)
        .ok_or("control transaction is absent")?;
    let transaction_bytes = serialize_transaction(transaction)?;
    let transaction_offset = unique_offset(raw, &transaction_bytes, "canonical transaction")?;
    let field_offset = unique_offset(&transaction_bytes, field, "control field")?;
    let mut mutated = raw.to_vec();
    for offset in 0..field.len() {
        let index = transaction_offset + field_offset + offset;
        mutated[index] ^= 1;
        if let Ok(mut block) = parse_block(&mutated) {
            recommit_and_mine(&mut block, parent_history_root)?;
            return serialize_block(&block);
        }
        mutated[index] ^= 1;
    }
    Err("no canonical one-byte transaction-field mutation is available".into())
}

fn replace_v5_branch_id(
    raw: &[u8],
    transaction_index: usize,
    branch: BranchId,
    parent_history_root: ChainHistoryMmrRootHash,
) -> Result<Vec<u8>> {
    let parsed = parse_block(raw)?;
    let transaction = parsed
        .transactions
        .get(transaction_index)
        .ok_or("branch-id control transaction is absent")?;
    ensure(transaction.version() == 5, "branch-id control requires V5 transaction")?;
    let transaction_bytes = serialize_transaction(transaction)?;
    let transaction_offset = unique_offset(raw, &transaction_bytes, "canonical transaction")?;
    let branch_offset = transaction_offset + 8;
    let mut mutated = raw.to_vec();
    let expected = u32::from(transaction.consensus_branch_id()).to_le_bytes();
    ensure(
        mutated.get(branch_offset..branch_offset + 4) == Some(expected.as_slice()),
        "V5 transaction does not encode its branch ID at the canonical offset",
    )?;
    mutated[branch_offset..branch_offset + 4].copy_from_slice(&u32::from(branch).to_le_bytes());
    let mut block = parse_block(&mutated)?;
    recommit_and_mine(&mut block, parent_history_root)?;
    serialize_block(&block)
}

fn unique_offset(haystack: &[u8], needle: &[u8], label: &str) -> Result<usize> {
    ensure(!needle.is_empty(), format!("{label} is empty"))?;
    let mut found = None;
    for (offset, candidate) in haystack.windows(needle.len()).enumerate() {
        if candidate == needle {
            ensure(found.replace(offset).is_none(), format!("{label} is not unique"))?;
        }
    }
    found.ok_or_else(|| format!("{label} not found"))
}

fn parse_block(raw: &[u8]) -> Result<Block> {
    Block::zcash_deserialize(raw).map_err(display)
}

fn parsed_transaction(transaction: &zcash_primitives::transaction::Transaction) -> Result<Arc<Transaction>> {
    let mut raw = Vec::new();
    transaction.write(&mut raw).map_err(display)?;
    Ok(Arc::new(Transaction::zcash_deserialize(raw.as_slice()).map_err(display)?))
}

fn serialize_transaction(transaction: &Transaction) -> Result<Vec<u8>> {
    let mut raw = Vec::new();
    transaction.zcash_serialize(&mut raw).map_err(display)?;
    Ok(raw)
}

fn serialize_block(block: &Block) -> Result<Vec<u8>> {
    let mut raw = Vec::new();
    block.zcash_serialize(&mut raw).map_err(display)?;
    Ok(raw)
}

fn split_value(value: Zatoshis, divisor: u64, remainder_index: u64) -> Result<Zatoshis> {
    ensure(divisor > 0 && remainder_index < divisor, "invalid deterministic value split")?;
    let value = u64::from(value);
    let quotient = value / divisor;
    let remainder = value % divisor;
    Zatoshis::from_u64(quotient + u64::from(remainder_index < remainder)).map_err(display)
}

fn subtract_value(value: Zatoshis, amount: Zatoshis) -> Result<Zatoshis> {
    let value = u64::from(value);
    let amount = u64::from(amount);
    let result = value.checked_sub(amount).ok_or("Orchard change exceeds the spent note value")?;
    ensure(result != 0, "Orchard spend would create a zero-valued transparent output")?;
    Zatoshis::from_u64(result).map_err(display)
}

fn require_template_height(template: &CandidateTemplate, height: u32) -> Result<()> {
    ensure(
        template.candidate_height == Height(height),
        format!("state template height {} differs from fixture height {height}", template.candidate_height.0),
    )
}

fn write_indexes_and_manifest(
    output: &Path,
    profile: &LoadedProfile,
    index: &[PrefixEntry],
    inherited_controls: &[Value],
    generated_controls: &[PendingControl],
    schedule: FixtureSchedule,
    copied: &CopiedCorpus,
    withdrawals: Option<&SproutWithdrawals>,
    nu7_evidence: Option<&nu7_fixture::Evidence>,
) -> Result<()> {
    let last_height = schedule.last();
    ensure(
        index.last().map(|entry| entry.height) == Some(last_height),
        "fixture did not retain the required continuation height",
    )?;
    write_json_lines(&output.join("prefix.index.jsonl"), index)?;

    let mut controls = inherited_controls.to_vec();
    for control in generated_controls {
        let path = format!("controls/{}.raw", control.name);
        fs::write(output.join(&path), &control.raw).map_err(display)?;
        let mut row = json!({
            "name": control.name,
            "parentHeight": control.parent_height,
            "parentHash": control.parent_hash,
            "rawSha256": hex::encode(Sha256::digest(&control.raw)),
            "path": path,
            "target": control.target,
            "sourceCode": control.source_code,
            "sourceStage": control.source_stage,
            "targetedNativeKind": control.targeted_native_kind,
        });
        if let Some(detail) = &control.source_detail {
            row["sourceDetail"] = json!(detail);
        }
        if let Some(height) = control.witness_height {
            row["witnessHeight"] = json!(height);
        }
        controls.push(row);
    }
    let names = controls
        .iter()
        .map(|control| control.get("name").and_then(Value::as_str).map(str::to_owned))
        .collect::<Option<BTreeSet<_>>>()
        .ok_or("control metadata omits name")?;
    ensure(names.len() == controls.len(), "duplicate control names")?;
    controls.sort_by(|left, right| {
        left.get("name")
            .and_then(Value::as_str)
            .cmp(&right.get("name").and_then(Value::as_str))
    });
    write_json_lines(&output.join("controls.index.jsonl"), &controls)?;

    let controls_sha256 = sha256_file(&output.join("controls.index.jsonl"))?;
    let index_sha256 = sha256_file(&output.join("prefix.index.jsonl"))?;
    let snapshots = selected_snapshots(profile, schedule)?;
    let mut positive = vec![
        "nu5-activation-orchard-and-sapling-zero-ovk-coinbase",
        "nu5-orchard-spend-to-transparent",
        "nu5-mixed-v4-v5-ordinary-block-with-sapling-and-fee",
        "nu5-continuation",
    ];
    if schedule.nu6_1.is_some() {
        positive.extend(["nu6-pre-activation-underclaim", "nu6-funding-and-history-transition",
            "nu6-mixed-v4-v5-ordinary-block-with-sapling-orchard-sprout-and-fees",
            "nu6-halving-and-recipient-rotation", "nu6-extra-direct-output", "nu6-no-funding-tail"]);
    } else if withdrawals.is_some() {
        positive.push("nu5-positive-v4-sprout-withdrawal");
    }
    if matches!(
        schedule.flavor,
        FixtureFlavor::Nu61
            | FixtureFlavor::Nu62
            | FixtureFlavor::Nu63
            | FixtureFlavor::Nu7
            | FixtureFlavor::Nu7Funding
    ) {
        positive.extend([
            "nu61-activation-lockbox-and-funding",
            "nu61-allowed-orchard-before-restriction",
            "nu61-mature-lockbox-p2sh-spend",
            "nu61-non-orchard-continuation",
        ]);
    }
    if matches!(schedule.flavor, FixtureFlavor::Nu62 | FixtureFlavor::Nu7Funding) {
        positive.extend([
            "nu62-fixed-circuit-activation",
            "nu62-spend-retained-orchard-note",
            "nu62-v4-v5-continuation",
            "nu62-multi-action-ordinary",
            "nu62-final-supported-tip",
        ]);
    }
    if matches!(schedule.flavor, FixtureFlavor::Nu63 | FixtureFlavor::Nu7Funding) {
        positive.extend([
            "nu63-retained-nu62-prefix",
            "nu63-ironwood-coinbase-recovery-and-history-reset",
            "nu63-ironwood-spend",
            "nu63-v5-orchard-post-nu63-circuit",
            "nu63-v4-continuation",
            "nu63-v6-orchard-to-ironwood-fee-transfer",
            "nu63-v6-sapling-output-only-anchor-digest-format",
            "nu63-v6-sapling-ancestor-output",
            "nu63-v6-sapling-spend-from-h425",
            "nu63-absent-ironwood-continuation",
            "nu63-multiple-ironwood-transactions-and-history-carry",
            "nu63-final-supported-tip",
        ]);
    }
    if nu7_evidence.is_some() {
        positive.extend([
            "nu7-activation-seed-and-v5-coinbase",
            "nu7-aggregate-fee-contribution-and-v5-repair",
            "nu7-v6-mixed-orchard-ironwood-repair",
            "nu7-delayed-parent-reserve-reissuance",
            "nu7-configured-halving",
            "nu7-full-header-context",
        ]);
        if schedule.flavor == FixtureFlavor::Nu7Funding {
            positive.extend([
                "nu7-live-direct-and-deferred-funding",
                "nu7-live-recipient-rotation",
                "nu7-live-exclusive-funding-end-and-repair",
            ]);
        }
    }
    let generated_control_names = generated_controls
        .iter()
        .map(|control| control.name)
        .collect::<Vec<_>>();
    let mut generation = json!({
        "producer": "historical-nu5-fixture",
        "preNu5": {
            "profileId": copied.source_profile_id,
            "profileSha256": copied.source_profile_sha256,
            "manifestSha256": copied.source_manifest_sha256,
            "indexSha256": copied.source_index_sha256,
            "controlsSha256": copied.source_controls_sha256,
            "lastHeight": copied.source_last_height
        },
        "activations": {
            "canopy": schedule.canopy_parent + 1,
            "nu5": schedule.nu5,
            "nu6": schedule.nu6
        },
        "circuit": "InsecurePreNu6_2",
        "pow": "equihash-200-9",
        "parent": "derived-by-replaying-original-canopy-bytes"
    });
    // The modern fixture can mine past the prefix producer's local-clock
    // allowance. Bind the full corpus to the time it was actually captured.
    let mut received_at = copied.received_at;
    if let Some(boundary) = schedule.nu6_1 {
        generation["activations"]["nu6_1"] = json!(boundary);
        generation["preNu5"]["receivedAt"] = json!(copied.received_at);
        received_at = u64::try_from(chrono::Utc::now().timestamp()).map_err(display)?
            .max(received_at);
    }
    if let Some(boundary) = schedule.nu6_2 {
        generation["activations"]["nu6_2"] = json!(boundary);
    }
    if let Some(boundary) = schedule.nu6_3 {
        generation["activations"]["nu6_3"] = json!(boundary);
    }
    if let Some(boundary) = schedule.nu7 {
        generation["activations"]["nu7"] = json!(boundary);
    }
    if let Some(height) = schedule.orchard_restriction_start {
        generation["orchardRestrictionStart"] = json!(height);
    }
    if schedule.flavor == FixtureFlavor::Nu62 {
        generation["sourcePrefix"] = generation["preNu5"].clone();
        generation["circuit"] = json!("FixedPostNu6_2");
        generation["parent"] = json!("derived-by-replaying-checked-nu61-bytes");
        generation["fixedProofs"] = json!({
            "activation": {
                "height": 412,
                "blockPath": "blocks/0000000412.raw",
                "transactionIndex": 0,
                "actionCount": 1,
                "canonicalProofBytes": 4992,
                "circuit": "FixedPostNu6_2"
            },
            "retainedSpend": {
                "height": 413,
                "blockPath": "blocks/0000000413.raw",
                "transactionIndex": 1,
                "actionCount": 1,
                "canonicalProofBytes": 4992,
                "circuit": "FixedPostNu6_2",
                "noteOriginHeight": 407
            },
            "multiAction": {
                "height": 415,
                "blockPath": "blocks/0000000415.raw",
                "transactionIndex": 1,
                "actionCount": 2,
                "canonicalProofBytes": 7264,
                "circuit": "FixedPostNu6_2"
            },
            "absentBundle": {
                "height": 416,
                "blockPath": "blocks/0000000416.raw",
                "transactionIndex": 0,
                "orchardBundle": false
            }
        });
        generation["provisioning"] = json!({
            "profile": "profiles/configured-regtest-nu62.json",
            "sourceProfile": "profiles/configured-regtest-nu61.json",
            "sourceCorpus": "checked --canopy-corpus",
            "stateDirectory": "fresh --state-dir"
        });
    }
    if schedule.flavor == FixtureFlavor::Nu63 {
        generation["sourcePrefix"] = generation["preNu5"].clone();
        generation["circuit"] = json!("PostNu6_3");
        generation["parent"] = json!("derived-by-replaying-authenticated-nu62-bytes");
        generation["retainedNu62Prefix"] = json!({
            "firstHeight": 0,
            "lastHeight": 419,
            "indexSha256": "f92eed3586dc37b443615d985f2a84f944d52479512e3098e6e223a77ed77ce5",
            "tipHash": "001a6a8bb20b81b235589de8ddeefaefcda2feaf68c769c607bda40b9a0da7f5"
        });
        generation["nu63Proofs"] = json!({
            "activationIronwoodCoinbase": {
                "height": 420,
                "blockPath": "blocks/0000000420.raw",
                "transactionIndex": 0,
                "pool": "ironwood",
                "actionCount": 1,
                "canonicalProofBytes": 4992,
                "circuit": "PostNu6_3",
                "recoveredWithZeroOvk": true
            },
            "postActivationIronwoodSpend": {
                "height": 421,
                "blockPath": "blocks/0000000421.raw",
                "transactionIndex": 1,
                "pool": "ironwood",
                "actionCount": 1,
                "canonicalProofBytes": 4992
            },
            "postNu63V5Orchard": {
                "height": 422,
                "blockPath": "blocks/0000000422.raw",
                "transactionIndex": 1,
                "pool": "orchard",
                "actionCount": 2,
                "canonicalProofBytes": 7264,
                "noteOriginHeight": 413,
                "circuit": "PostNu6_3"
            },
            "mixedV6Transfer": {
                "height": 424,
                "blockPath": "blocks/0000000424.raw",
                "transactionIndex": 1,
                "orchard": {"actionCount": 2, "canonicalProofBytes": 7264},
                "ironwood": {"actionCount": 1, "canonicalProofBytes": 4992},
                "feeZat": 10000
            },
            "v6SaplingOutputOnly": {
                "height": 425,
                "blockPath": "blocks/0000000425.raw",
                "transactionIndex": 1,
                "spendCount": 0,
                "outputCount": 2,
                "anchorPresent": false,
                "orchardBundle": false,
                "ironwoodBundle": false
            },
            "v6SaplingAncestorOutput": {
                "height": 426,
                "blockPath": "blocks/0000000426.raw",
                "transactionIndex": 2,
                "spendCount": 0,
                "outputCount": 2,
                "anchorPresent": false,
                "transparentInputCount": 1,
                "extendsH425SaplingAncestry": true
            },
            "v6SaplingSpend": {
                "height": 429,
                "blockPath": "blocks/0000000429.raw",
                "transactionIndex": 1,
                "spendCount": 1,
                "outputCount": 2,
                "anchorPresent": true,
                "transparentInputCount": 0,
                "noteOriginHeight": 425,
                "notePosition": "reconstructed-from-accepted-H0-428-raw-ancestry",
                "anchorIntroducedAtHeight": 426,
                "alternateKnownAnchorHeight": 425
            },
            "mixedIronwoodProofNegative": {
                "control": "nu63-mixed-ironwood-proof-invalid",
                "height": 424,
                "transactionIndex": 1,
                "orchard": {"valid": true, "actionCount": 2},
                "ironwood": {"proofBytes": 4992, "mutated": true, "targetedNativeKind": 15}
            },
            "v6SaplingKnownAnchorProofBinding": {
                "control": "nu63-v6-sapling-known-anchor-proof-binding",
                "height": 429,
                "transactionIndex": 1,
                "proofSourceAnchorHeight": 426,
                "transactionAnchorHeight": 425,
                "sameTxid": true,
                "targetedNativeKind": 6
            },
            "absentIronwood": {
                "height": 427,
                "blockPath": "blocks/0000000427.raw",
                "transactionIndex": 0,
                "ironwoodBundle": false
            },
            "multipleIronwood": {
                "height": 428,
                "blockPath": "blocks/0000000428.raw",
                "transactionIndices": [1, 2],
                "ironwoodTransactionCount": 2
            }
        });
        generation["provisioning"] = json!({
            "profile": "profiles/configured-regtest-nu63.json",
            "sourceProfile": "profiles/configured-regtest-nu62.json",
            "sourceCorpus": "checked H0-419 --canopy-corpus",
            "stateDirectory": "fresh --state-dir",
            "unsupportedBoundary": "nu7 at H480"
        });
    }
    if let Some(evidence) = nu7_evidence {
        generation["circuit"] = json!("PostNu6_3");
        generation["parent"] = json!("pinned-zebra-commit-over-byte-checked-original-raw-prefix");
        generation["nu7"] = evidence.manifest();
        generation["nu7"]["sourceRawPrefix"] = json!({
            "profileId": copied.source_profile_id,
            "profileSha256": copied.source_profile_sha256,
            "manifestSha256": copied.source_manifest_sha256,
            "indexSha256": copied.source_index_sha256,
            "controlsSha256": copied.source_controls_sha256,
            "lastHeight": copied.source_last_height,
        });
        if schedule.flavor == FixtureFlavor::Nu7Funding {
            generation["regeneratedAfterHeight"] = json!(411);
        }
        generation["provisioning"] = match schedule.flavor {
            FixtureFlavor::Nu7 => json!({
                "profile": "profiles/configured-regtest-nu7.json",
                "sourceProfile": "profiles/configured-regtest-nu63.json",
                "sourceCorpus": "checked H0-H479 --canopy-corpus",
                "stateDirectory": "fresh --state-dir",
                "retainedPrefix": {"firstHeight": 0, "lastHeight": 479, "indexUnchanged": true}
            }),
            FixtureFlavor::Nu7Funding => json!({
                "profile": "profiles/configured-regtest-nu7-funding.json",
                "sourceProfile": "profiles/configured-regtest-nu61.json",
                "sourceCorpus": "checked H0-H411 --canopy-corpus",
                "stateDirectory": "fresh --state-dir",
                "regeneratedAfterHeight": 411,
                "physicallyDifferentPost411Ancestry": true
            }),
            _ => return Err("NU7 evidence supplied for a non-NU7 fixture".into()),
        };
    }
    if let Some(withdrawals) = withdrawals {
        let sidecar = output.join("provenance").join(SPROUT_WITHDRAWALS_FILE);
        ensure(
            sha256_file(&sidecar)? == withdrawals.sidecar_sha256,
            "copied Sprout withdrawal sidecar changed",
        )?;
        generation["sproutWithdrawalSidecar"] = json!({
            "path": format!("provenance/{SPROUT_WITHDRAWALS_FILE}"),
            "sha256": withdrawals.sidecar_sha256,
            "fundingHeight": schedule.funded_sprout_height,
            "withdrawalHeight": schedule.withdrawal_height()
        });
    }
    let manifest = json!({
        "schemaVersion": 2,
        "profileId": profile.document.profile_id,
        "profileSha256": profile.sha256,
        "sourcePin": ZEBRA_PIN,
        "firstHeight": 0,
        "lastHeight": last_height,
        "receivedAt": received_at,
        "indexSha256": index_sha256,
        "controlsSha256": controls_sha256,
        "selectedSnapshots": snapshots,
        "generation": generation,
        "coverage": {
            "positive": positive,
            "controls": generated_control_names
        }
    });
    write_json(&output.join("manifest.json"), &manifest)
}

fn selected_snapshots(profile: &LoadedProfile, schedule: FixtureSchedule) -> Result<Vec<u32>> {
    let last_height = schedule.last();
    let mut snapshots = BTreeSet::new();
    snapshots.insert(0);
    snapshots.insert(last_height);
    for (_, activation) in profile.document.consensus.activations.ordered() {
        let Some(activation) = activation else { continue };
        for height in [activation.checked_sub(1), Some(activation), activation.checked_add(1)]
            .into_iter()
            .flatten()
            .filter(|height| *height <= last_height)
        {
            snapshots.insert(height);
        }
    }
    match schedule.flavor {
        FixtureFlavor::Nu7 => {
            snapshots.extend([479, 480, 481, 592, 593, 599, 600, 601, 749, 750, 751, 780]);
        }
        FixtureFlavor::Nu7Funding => {
            snapshots.extend([411, 479, 480, 481, 485, 486, 487, 497, 498, 499, 505, 506, 507]);
        }
        _ => {}
    }
    if let Some(funding_height) = schedule.funded_sprout_height {
        for height in [
            funding_height.checked_sub(1),
            Some(funding_height),
            funding_height.checked_add(1),
        ]
        .into_iter()
        .flatten()
        {
            snapshots.insert(height);
        }
    }
    if schedule.nu6_1.is_some()
        && !matches!(schedule.flavor, FixtureFlavor::Nu7 | FixtureFlavor::Nu7Funding)
    {
        snapshots.extend(schedule.nu6 - 2..=last_height);
    }
    let withdrawal_height = schedule.withdrawal_height();
    for height in [
        withdrawal_height.checked_sub(1),
        Some(withdrawal_height),
        withdrawal_height.checked_add(1),
    ]
    .into_iter()
    .flatten()
    .filter(|height| *height <= last_height)
    {
        snapshots.insert(height);
    }
    Ok(snapshots.into_iter().collect())
}

fn write_json_lines<T: serde::Serialize>(path: &Path, values: &[T]) -> Result<()> {
    let mut output = File::create(path).map_err(display)?;
    for value in values {
        serde_json::to_writer(&mut output, value).map_err(display)?;
        output.write_all(b"\n").map_err(display)?;
    }
    output.flush().map_err(display)
}

fn read_json(path: &Path) -> Result<Value> {
    let raw = fs::read(path).map_err(display)?;
    serde_json::from_slice(&raw).map_err(display)
}

fn write_json(path: &Path, value: &Value) -> Result<()> {
    let mut output = File::create(path).map_err(display)?;
    serde_json::to_writer_pretty(&mut output, value).map_err(display)?;
    output.write_all(b"\n").map_err(display)?;
    output.flush().map_err(display)
}

fn sha256_file(path: &Path) -> Result<String> {
    let raw = fs::read(path).map_err(display)?;
    Ok(hex::encode(Sha256::digest(raw)))
}

fn ensure(condition: bool, message: impl Into<String>) -> Result<()> {
    condition.then_some(()).ok_or_else(|| message.into())
}

fn display(error: impl std::fmt::Display) -> String {
    error.to_string()
}
