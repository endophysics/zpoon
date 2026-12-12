//! Real projected-worker qualification on the immutable configured NU7 prefix.
use super::*;

const LAST_SUPPORTED: u32 = 481;
const CUTOFF: u32 = LAST_SUPPORTED + 1;

pub(crate) fn run(root: PathBuf, args: &[String]) -> Result<()> {
    if args == ["--help"] {
        print_help("history-nu8");
        return Ok(());
    }
    let options = parse_options(root, args, false)?;
    ensure!(options.stop_height.is_none() && options.retained_case.is_none() && options.fuzz_seconds == 0,
        "history-nu8 takes only a bounded original prefix, without replay or fuzz options");
    ensure!(std::env::var_os(HISTORY_BLAKE2B_ENV).is_some(), "history-nu8 requires the checked history backend");
    let profile = LoadedProfile::load(&options.profile)?;
    let activations = &profile.document.consensus.activations;
    ensure!(profile.document.network.kind == NetworkKind::ConfiguredRegtest
        && activations.nu7 == Some(LAST_SUPPORTED - 1) && matches!(activations.nu8, None | Some(CUTOFF)),
        "history-nu8 needs the configured NU7 activation and optional cutoff at H482");
    let corpus = Corpus::open(&options.corpus, &profile)?;
    ensure!(corpus.manifest.last_height == LAST_SUPPORTED && corpus.controls.is_empty(),
        "history-nu8 requires the bounded H0..481 original prefix, without historical controls");
    let mut index = corpus.index()?;
    let genesis = index.next()?.context("NU8 witness lacks configured genesis")?;
    ensure!(corpus.raw(&genesis.path, &genesis.raw_sha256)? == profile.genesis_raw, "wrong original genesis");
    let archive = Archive::create(&options.output, options.measure_io)?;
    corpus.retain_metadata(&archive.input_root())?;
    let identity = identities(&options, &profile)?;
    let mut candidate = Candidate::start(&options, &archive, &profile, "nu8")?;
    let (initialized, genesis_receipt) = candidate.initialize_with_receipt(&profile)?;
    require_outcome(&initialized, "initialized")?;

    let mut primitive_jobs = 0;
    let mut supported = None;
    while let Some(row) = index.next()? {
        if Some(row.height) == activations.nu5 {
            candidate.start_modern(&options, &archive, &profile, "nu8")?;
        }
        let raw_hex = hex::encode(corpus.raw(&row.path, &row.raw_sha256)?);
        let decision = candidate.decide(&profile, &row, &raw_hex, corpus.manifest.received_at)
            .with_context(|| format!("projected worker at H{}", row.height))?;
        require_outcome(&decision.response, "accepted")?;
        require_string(&decision.response, "blockHash", &row.block_hash)?;
        primitive_jobs += decision.receipts.len();
        if row.height == LAST_SUPPORTED {
            supported = Some((row, raw_hex, decision));
        }
    }
    let (row, historical_raw, decision) = supported.context("NU8 witness never completed H481")?;
    ensure!(!decision.receipts.is_empty() && decision.response.get("historyStage").is_some(),
        "last supported block did not complete native jobs and checked history");
    let before = snapshot(&mut candidate.lean, &options.output.join("snapshots/supported"))?;
    require_u64(&before.state, "height", u64::from(LAST_SUPPORTED))?;
    require_string(&before.state, "tip", &row.block_hash)?;
    require_string(&before.state, "era", "nu7")?;
    require_string(&before.state, "profileSha256", &profile.sha256)?;
    let mut refusals = Vec::new();
    if activations.nu8.is_some() {
        // Replay the exact accepted NU7 block, including its H481 coinbase,
        // against the committed H481 parent. Its claimed height cannot select an era.
        for attempt in 1..=2 {
            let refused = candidate.decide(&profile, &row, &historical_raw, corpus.manifest.received_at)?;
            ensure!(refused.response == json!({"schemaVersion":2,"outcome":"unsupported",
                "stage":"capability","reasonCode":"nu8"}), "missing projected-worker NU8 refusal: {}", refused.response);
            ensure!(refused.receipts.is_empty() && refused.projection == decision.projection,
                "expected one stateless projection, but no dispatched jobs");
            // A snapshot alone cannot distinguish .ready state (some prepared).
            let pending = candidate.lean.call(&FinalizeRequest { schema_version: 2, command: "finalize", receipts: &[] })?;
            ensure!(pending == json!({"schemaVersion":2,"outcome":"operational","reason":"prepare required"}),
                "cutoff left unexpected pending work: {pending}");
            let after = snapshot(&mut candidate.lean, &options.output.join(format!("snapshots/refused-{attempt}")))?;
            compare_snapshots(&before, &after, &options.output.join(format!("diagnostics/refused-{attempt}.json")))?;
            refusals.push(json!({"attempt":attempt,"parentHeight":LAST_SUPPORTED,"successorHeight":CUTOFF,
                "candidateCoinbaseHeight":row.height,"rawSha256":row.raw_sha256,"response":refused.response,
                "projections":1,"primitiveJobs":refused.receipts.len(),"pending":pending,"snapshot":after.receipt()}));
        }
    }
    candidate.close()?;
    close_identities(&options, &profile, &identity, &options.output)?;
    write_json(&options.output.join("nu8-projected-worker.json"), &json!({"schemaVersion":1,
        "scope":"projected worker after stateless projection; no acceptance at or above the cutoff",
        "identities":identity,"cutoffHeight":activations.nu8,"initialized":initialized,
        "genesisReceipt":genesis_receipt,"acceptedRange":[0,LAST_SUPPORTED],"primitiveJobs":primitive_jobs,
        "supported":decision.response,"supportedReceipts":decision.receipts,
        "supportedRawSha256":row.raw_sha256,"snapshot":before.receipt(),"refusals":refusals}))
}
