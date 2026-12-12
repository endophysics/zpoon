use crate::{
    compare, context, fuzzing, seeded,
    process::{self, Config},
    tools,
};
use anyhow::{bail, ensure, Context, Result};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};
use validation_core::{self as core, Case};

#[derive(Serialize)]
struct Receipt {
    schema_version: u32,
    check: String,
    status: String,
    executions: u64,
    failures: u64,
    elapsed_ms: f64,
    artifacts: Value,
    metadata: Value,
}

struct CheckRun {
    executions: u64,
    metadata: Value,
}

fn parse(root: &Path, args: &[String]) -> Result<(Config, PathBuf, bool)> {
    let mut config = Config::new(root.to_path_buf());
    let mut output = None;
    let mut profile = None;
    let mut seen = BTreeSet::new();
    let mut values = args.iter();
    while let Some(name) = values.next() {
        ensure!(seen.insert(name.as_str()), "duplicate option {name}");
        let value = values.next().with_context(|| format!("{name} needs a value"))?;
        ensure!(!value.starts_with("--"), "{name} needs a value");
        match name.as_str() {
            "--output" => {
                let path = PathBuf::from(value);
                output = Some(if path.is_absolute() { path } else { root.join(path) });
            }
            "--profile" => profile = Some(value.as_str()),
            "--timeout-ms" => {
                let timeout = Duration::from_millis(value.parse()?);
                ensure!(!timeout.is_zero() && timeout <= Duration::from_secs(10),
                    "worker timeout must be positive and at most 10000ms");
                config.candidate_timeout = timeout;
                config.oracle_timeout = timeout;
            }
            "--max-file-bytes" => config.limits.max_file_bytes = value.parse()?,
            "--max-cases" => config.limits.max_cases = value.parse()?,
            "--max-transactions" => config.limits.max_transactions = value.parse()?,
            "--max-inputs" => config.limits.max_inputs = value.parse()?,
            "--max-total-inputs" => config.limits.max_total_inputs = value.parse()?,
            "--case" => {}
            _ => bail!("unknown semantic-check option {name}"),
        }
    }
    config.limits.validate()?;
    let output = output.context("semantic checks require --output FRESH_DIRECTORY")?;
    ensure!(!output.exists(), "--output must name a fresh directory: {}", output.display());
    let extended = match profile.unwrap_or("default") {
        "default" => false,
        "extended" => true,
        other => bail!("unknown profile {other}; use default or extended"),
    };
    fs::create_dir_all(&output)?;
    config.output = Some(output.clone());
    Ok((config, output, extended))
}

fn artifacts(config: &Config) -> Value {
    let counts = config.worker_counts.lock().ok()
        .and_then(|counts| serde_json::to_value(&*counts).ok())
        .unwrap_or(Value::Null);
    json!({
        "candidate":{"path":config.candidate,"sha256":tools::binary_hash(&config.candidate)},
        "provider":{"path":config.oracle,"sha256":tools::binary_hash(&config.oracle)},
        "candidate_source_sha256":tools::candidate_source(&config.root).ok(),
        "worker_process_counts":counts,
    })
}

fn write(output: &Path, receipt: &Receipt) -> Result<()> {
    fs::write(output.join("result.json"), serde_json::to_vec_pretty(receipt)?)?;
    println!("{}", serde_json::to_string_pretty(receipt)?);
    Ok(())
}

fn observe(
    check: &str,
    config: Config,
    output: PathBuf,
    run: impl FnOnce(&Config) -> Result<CheckRun>,
) -> Result<()> {
    let started = Instant::now();
    match run(&config) {
        Ok(run) if run.executions > 0 => write(&output, &Receipt {
            schema_version: 1, check: check.into(), status: "passed".into(),
            executions: run.executions, failures: 0,
            elapsed_ms: started.elapsed().as_secs_f64() * 1000.0,
            artifacts: artifacts(&config), metadata: run.metadata,
        }),
        Ok(run) => {
            write(&output, &Receipt {
                schema_version: 1, check: check.into(), status: "failed".into(),
                executions: 0, failures: 1,
                elapsed_ms: started.elapsed().as_secs_f64() * 1000.0,
                artifacts: artifacts(&config), metadata: run.metadata,
            })?;
            bail!("{check} completed with zero executions")
        }
        Err(error) => {
            write(&output, &Receipt {
                schema_version: 1, check: check.into(), status: "failed".into(),
                executions: process::worker_invocations(&config).unwrap_or(0), failures: 1,
                elapsed_ms: started.elapsed().as_secs_f64() * 1000.0,
                artifacts: artifacts(&config), metadata: json!({"error":format!("{error:#}")}),
            })?;
            Err(error)
        }
    }
}

fn layout_cases(
    config: &Config,
    cases: &[Case],
    suites: &mut BTreeMap<String, u64>,
    families: &mut BTreeMap<String, u64>,
) -> Result<u64> {
    ensure!(!cases.is_empty(), "layout check selected zero cases");
    let mut executed = 0;
    for batch in compare::case_batches(config, cases) {
        let batch = batch?;
        let result = compare::evaluate(config, batch)?;
        ensure!(!compare::is_failure(result.class),
            "layout comparison failed: {:?}: {}", result.class, result.detail);
        for case in batch {
            *suites.entry(case.suite.clone()).or_default() += 1;
            *families.entry("wire-identity".into()).or_default() += 1;
            match case.expected {
                core::RuleResult::FirstNotCoinbase => {
                    *families.entry("first-coinbase".into()).or_default() += 1;
                }
                core::RuleResult::LaterNullPrevout => {
                    *families.entry("later-null-prevout".into()).or_default() += 1;
                }
                _ => {}
            }
            executed += 1;
        }
    }
    Ok(executed)
}

fn layout_check(config: &Config, extended: bool) -> Result<CheckRun> {
    tools::build_workers(config)?;
    tools::validate_build(config)?;
    let cases = core::core_cases(&config.root, extended)?;
    let expected = if extended { 104_212 } else { 8_308 };
    ensure!(cases.len() == expected, "layout corpus count changed: {} versus {expected}", cases.len());
    let mut suites = BTreeMap::new();
    let mut families = BTreeMap::new();
    let mut executions = layout_cases(config, &cases, &mut suites, &mut families)?;
    #[derive(Deserialize)]
    struct Export { cases: Vec<Case>, entries: usize, mutations: usize, projection_verified: bool }
    let fixture_output = config.output_dir("layout").join("upstream-fixtures.json");
    let invocation = process::supervise(config, &config.oracle, &[
        "upstream".into(),
        config.root.join("fixtures/upstream").to_string_lossy().into_owned(),
        fixture_output.to_string_lossy().into_owned(),
    ], Some(&fixture_output), 8 * 1024 * 1024, config.oracle_timeout);
    ensure!(invocation.success(), "layout fixture oracle export failed: {:?}", invocation.detail);
    let fixtures: Export = serde_json::from_slice(
        invocation.response.as_deref().context("fresh layout fixture output")?)?;
    ensure!(fixtures.entries > 0 && fixtures.mutations > 0 && fixtures.projection_verified,
        "layout fixture oracle returned incomplete actual observations");
    ensure!(fixtures.cases.len() == fixtures.entries + fixtures.mutations,
        "layout fixture export count disagrees with actual cases");
    executions += layout_cases(config, &fixtures.cases, &mut suites, &mut families)?;
    let regressions = compare::regressions(&config.root)?;
    if !regressions.is_empty() {
        executions += layout_cases(config, &regressions, &mut suites, &mut families)?;
    }
    Ok(CheckRun { executions, metadata: json!({
        "domain":"layout",
        "profile":if extended {"extended"} else {"default"},
        "families":families,
        "actual_suite_executions":suites,
        "actual_fixture_observations":{
            "original_entries":fixtures.entries,
            "post_parse_mutations":fixtures.mutations,
            "raw_projection_verified":fixtures.projection_verified,
        },
        "actual_regression_executions":regressions.len(),
        "fixture_oracle_invocation":invocation,
    })})
}

fn context_check(config: &Config) -> Result<CheckRun> {
    let summary = context::check(config)?;
    Ok(CheckRun {
        executions: summary["executions"].as_u64()
            .context("context summary omitted actual execution count")?,
        metadata: summary,
    })
}

fn seeded_check(config: &Config) -> Result<CheckRun> {
    let summary = seeded::check(config)?;
    Ok(CheckRun {
        executions: summary["executions"].as_u64()
            .context("seeded summary omitted actual execution count")?,
        metadata: summary,
    })
}

fn layout_fuzz(config: &Config, extended: bool) -> Result<CheckRun> {
    tools::build_workers(config)?;
    tools::validate_build(config)?;
    let lanes = fuzzing::run(config, extended)?;
    let executions = lanes.iter().map(|lane| lane.executed).sum();
    ensure!(!lanes.is_empty() && lanes.iter().all(|lane| lane.passed && lane.executed > 0),
        "layout fuzz includes a failed or unexecuted lane");
    Ok(CheckRun { executions, metadata: json!({"domain":"layout","actual_fuzz_lanes":lanes}) })
}

fn case_arg(args: &[String], command: &str) -> Result<PathBuf> {
    let mut case = None;
    let mut values = args.iter();
    while let Some(name) = values.next() {
        let value = values.next().with_context(|| format!("{name} needs a value"))?;
        if name == "--case" {
            ensure!(case.replace(PathBuf::from(value)).is_none(), "duplicate --case");
        }
    }
    case.with_context(|| format!("{command} requires --case PATH"))
}

fn layout_replay(config: &Config, args: &[String], shrink: bool) -> Result<CheckRun> {
    tools::build_workers(config)?;
    let path = case_arg(args, if shrink { "layout-shrink" } else { "layout-replay" })?;
    let before = process::worker_invocations(config)?;
    let metadata = if shrink {
        let shrunk = compare::shrink(config, &path)?;
        json!({"case":path,"shrunk":shrunk})
    } else {
        compare::replay(config, &path)?;
        json!({"case":path})
    };
    Ok(CheckRun {
        executions: process::worker_invocations(config)?.saturating_sub(before),
        metadata,
    })
}

fn seeded_replay(config: &Config, args: &[String]) -> Result<CheckRun> {
    let path = case_arg(args, "seeded-replay")?;
    let before = process::worker_invocations(config)?;
    seeded::replay(config, &path)?;
    Ok(CheckRun {
        executions: process::worker_invocations(config)?.saturating_sub(before),
        metadata: json!({"case":path,"domain":"seeded"}),
    })
}

fn seeded_fuzz(config: &Config, extended: bool) -> Result<CheckRun> {
    let before = process::worker_invocations(config)?;
    seeded::fuzz(config, extended, None)?;
    Ok(CheckRun {
        executions: process::worker_invocations(config)?.saturating_sub(before),
        metadata: json!({"domain":"seeded","profile":if extended {"extended"} else {"default"}}),
    })
}

fn help() {
    println!(
        "cargo xtask layout-check --output FRESH_DIRECTORY [--profile default|extended] [LIMITS]\n\
         cargo xtask context-check --output FRESH_DIRECTORY [LIMITS]\n\
         cargo xtask seeded-check --output FRESH_DIRECTORY [LIMITS]\n\
         cargo xtask layout-fuzz|seeded-fuzz --output FRESH_DIRECTORY [--profile default|extended]\n\
         cargo xtask layout-replay|layout-shrink|seeded-replay --output FRESH_DIRECTORY --case PATH\n\
         cargo xtask history-verify|history-replay|history-minimize --help\n\
         cargo xtask history-nu8 --help\n\
         LIMITS: --timeout-ms N --max-file-bytes N --max-cases N --max-transactions N --max-inputs N --max-total-inputs N"
    );
}

pub fn run(args: Vec<String>) -> Result<()> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().and_then(Path::parent)
        .context("workspace directory")?.canonicalize()?;
    let command = args.first().map(String::as_str).unwrap_or("help");
    match command {
        "history-verify" => return crate::historical_replay::historical_qualify(root, &args[1..]),
        "history-replay" => return crate::historical_replay::historical_replay(root, &args[1..]),
        "history-nu8" => return crate::historical_replay::nu8_qualification::run(root, &args[1..]),
        "history-minimize" => return crate::historical_minimize::run(root, &args[1..]),
        "help" | "--help" => return Ok(help()),
        _ => {}
    }
    let (mut config, output, extended) = parse(&root, &args[1..])?;
    match command {
        "context-check" => {
            config.candidate = root.join("lean/.lake/build/bin/context_worker");
            config.oracle = config.target.join("release/context-oracle");
            observe("context", config, output, context_check)
        }
        "seeded-check" | "seeded-fuzz" | "seeded-replay" => {
            config.candidate = root.join("lean/.lake/build/bin/seeded_worker");
            config.oracle = config.target.join("release/seeded-provider");
            match command {
                "seeded-check" => observe("seeded", config, output, seeded_check),
                "seeded-fuzz" => observe("seeded-fuzz", config, output, |config| seeded_fuzz(config, extended)),
                "seeded-replay" => observe("seeded-replay", config, output, |config| seeded_replay(config, &args[1..])),
                _ => unreachable!(),
            }
        }
        "layout-check" => observe("layout", config, output, |config| layout_check(config, extended)),
        "layout-fuzz" => observe("layout-fuzz", config, output, |config| layout_fuzz(config, extended)),
        "layout-replay" => observe("layout-replay", config, output, |config| layout_replay(config, &args[1..], false)),
        "layout-shrink" => observe("layout-shrink", config, output, |config| layout_replay(config, &args[1..], true)),
        other => bail!("unknown semantic command {other}; run cargo xtask --help"),
    }
}
