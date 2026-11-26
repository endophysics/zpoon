use crate::{
    process::{self, Config},
    report::Control,
};
use anyhow::{bail, ensure, Context, Result};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    fs,
    io::Read,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

pub const ZEBRA_COMMIT: &str = "534549fe6b4c851b4785515fd03380cbea9e1a23";
pub const EMPTY_SHA: &str = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
pub const PROFILE_MANIFEST: &str = "profiles/standalone-layout.json";
pub const LEAN_TOOLCHAIN: &str = "leanprover/lean4:v4.35.0";

pub fn hash_bytes(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

pub fn hash_file(path: &Path) -> Result<String> {
    let mut file = fs::File::open(path).with_context(|| format!("opening {}", path.display()))?;
    let mut hash = Sha256::new();
    let mut buffer = [0u8; 32_768];
    loop {
        let read = file.read(&mut buffer)?;
        if read == 0 {
            break;
        }
        hash.update(&buffer[..read]);
    }
    Ok(hex::encode(hash.finalize()))
}

pub fn binary_hash(path: &Path) -> Option<String> {
    type Cached = std::collections::BTreeMap<PathBuf, (u64, std::time::SystemTime, String)>;
    static CACHE: std::sync::LazyLock<std::sync::Mutex<Cached>> =
        std::sync::LazyLock::new(Default::default);
    let metadata = path.metadata().ok()?;
    let modified = metadata.modified().ok()?;
    let mut cache = CACHE.lock().ok()?;
    if let Some((size, time, digest)) = cache.get(path) {
        if *size == metadata.len() && *time == modified {
            return Some(digest.clone());
        }
    }
    let digest = hash_file(path).ok()?;
    cache.insert(path.to_owned(), (metadata.len(), modified, digest.clone()));
    Some(digest)
}

fn collect(path: &Path, files: &mut Vec<PathBuf>) -> Result<()> {
    if path.is_file() {
        files.push(path.to_owned());
        return Ok(());
    }
    for entry in fs::read_dir(path).with_context(|| format!("reading {}", path.display()))? {
        let entry = entry?;
        let kind = entry.file_type()?;
        if kind.is_symlink() {
            bail!(
                "source symlinks are unsupported: {}",
                entry.path().display()
            );
        }
        if kind.is_dir() {
            collect(&entry.path(), files)?;
        } else {
            files.push(entry.path());
        }
    }
    Ok(())
}

pub fn tree_hash(root: &Path, paths: &[&str]) -> Result<String> {
    let mut files = Vec::new();
    for path in paths {
        collect(&root.join(path), &mut files)?;
    }
    files.sort();
    let mut hash = Sha256::new();
    for path in files {
        hash.update(path.strip_prefix(root)?.as_os_str().as_encoded_bytes());
        hash.update([0]);
        hash.update(hash_file(&path)?.as_bytes());
        hash.update([0]);
    }
    Ok(hex::encode(hash.finalize()))
}

pub fn lean_root(config: &Config) -> PathBuf {
    config.root.join("lean")
}

pub fn text(config: &Config, program: &str, args: &[&str], seconds: u64) -> Result<String> {
    text_at(config, &config.root, program, args, seconds)
}

pub fn text_at(
    config: &Config,
    working_directory: &Path,
    program: &str,
    args: &[&str],
    seconds: u64,
) -> Result<String> {
    let args: Vec<String> = args.iter().map(|argument| (*argument).to_owned()).collect();
    let got = process::supervise_at(
        config,
        working_directory,
        Path::new(program),
        &args,
        None,
        0,
        Duration::from_secs(seconds),
    );
    ensure!(
        got.success(),
        "{program} {:?}: {:?}; stdout={} stderr={}",
        args,
        got.detail,
        String::from_utf8_lossy(&got.stdout),
        String::from_utf8_lossy(&got.stderr)
    );
    Ok(format!(
        "{}{}",
        String::from_utf8_lossy(&got.stdout),
        String::from_utf8_lossy(&got.stderr)
    ))
}

fn build_environment() -> std::collections::BTreeMap<String, Option<String>> {
    [
        "CC",
        "CXX",
        "CFLAGS",
        "CXXFLAGS",
        "CPATH",
        "LIBRARY_PATH",
        "LDFLAGS",
        "LIBCLANG_PATH",
        "LLVM_CONFIG_PATH",
        "RUSTFLAGS",
        "CARGO_ENCODED_RUSTFLAGS",
    ]
    .into_iter()
    .map(|key| (key.to_owned(), std::env::var(key).ok()))
    .collect()
}

pub fn candidate_source(root: &Path) -> Result<String> {
    tree_hash(
        root,
        &[
            "lean/lakefile.toml",
            "lean/lake-manifest.json",
            "lean/lean-toolchain",
            "lean/Zcash",
            "lean/Tests/Controls",
            "lean/Tests/Workers",
            "toolchains.lock.toml",
        ],
    )
}

pub fn oracle_source(root: &Path) -> Result<String> {
    tree_hash(
        root,
        &[
            "crates/validation-core",
            "crates/zebra-oracle",
            "Cargo.toml",
            "Cargo.lock",
            "toolchains.lock.toml",
        ],
    )
}

pub fn profile_manifest_hash(root: &Path) -> Result<String> {
    hash_file(&root.join(PROFILE_MANIFEST))
}

pub fn identities(root: &Path) -> Value {
    let config = Config::new(root.to_path_buf());
    let lean = lean_root(&config);
    let head = text(&config, "git", &["rev-parse", "HEAD"], 10)
        .ok()
        .map(|output| output.trim().to_owned());
    json!({
        "project_head": head,
        "project_sources_sha256": tree_hash(root, &[
            "Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "toolchains.lock.toml",
            "crates", "xtask", "lean/lakefile.toml", "lean/lake-manifest.json",
            "lean/lean-toolchain", "lean/Zcash", "lean/Tests", "fixtures",
        ]).ok(),
        "runner_source_sha256": tree_hash(root, &["crates/validation-runner", "crates/validation-core", ".cargo/config.toml"]).ok(),
        "runner_binary_sha256": std::env::current_exe().ok().and_then(|path| binary_hash(&path)),
        "zebra_commit": ZEBRA_COMMIT,
        "zebra_revision": ZEBRA_COMMIT,
        "adapter_patch_sha256": EMPTY_SHA,
        "candidate_binary_sha256": hash_file(&config.candidate).ok(),
        "oracle_binary_sha256": hash_file(&config.oracle).ok(),
        "lean_toolchain": fs::read_to_string(lean.join("lean-toolchain")).ok().map(|value| value.trim().to_owned()),
        "lake": text_at(&config, &lean, "lake", &["--version"], 10).ok(),
        "rustc": text(&config, "rustc", &["--version", "--verbose"], 10).ok(),
        "clang": text(&config, "clang", &["--version"], 10).ok(),
        "platform": format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH),
    })
}

#[derive(Serialize, Deserialize)]
pub struct BuildManifest {
    pub candidate_source_sha256: String,
    pub oracle_source_sha256: String,
    pub candidate_binary_sha256: String,
    pub oracle_binary_sha256: String,
    pub lean_toolchain: String,
    pub lake_version: String,
    pub clang: String,
    pub environment: std::collections::BTreeMap<String, Option<String>>,
    pub rustc: String,
    pub lean_compile_ms: f64,
    pub oracle_compile_ms: f64,
}

fn current_toolchain(config: &Config) -> Result<String> {
    let value = fs::read_to_string(lean_root(config).join("lean-toolchain"))?;
    ensure!(
        value.trim() == LEAN_TOOLCHAIN,
        "wrong Lean toolchain: {}",
        value.trim()
    );
    Ok(value.trim().to_owned())
}

fn current_lake_version(config: &Config) -> Result<String> {
    text_at(config, &lean_root(config), "lake", &["--version"], 20)
}

pub fn validate_build(config: &Config) -> Result<BuildManifest> {
    let manifest: BuildManifest = serde_json::from_slice(
        &fs::read(config.target.join("workers.json"))
            .context("run a semantic check to build the layout worker first")?,
    )?;
    ensure!(
        manifest.candidate_source_sha256 == candidate_source(&config.root)?,
        "Lean worker sources changed; rebuild workers"
    );
    ensure!(
        manifest.oracle_source_sha256 == oracle_source(&config.root)?,
        "oracle/core sources or lockfiles changed; rebuild workers"
    );
    ensure!(
        manifest.candidate_binary_sha256 == hash_file(&config.candidate)?,
        "Lean worker executable missing or changed"
    );
    ensure!(
        manifest.oracle_binary_sha256 == hash_file(&config.oracle)?,
        "oracle executable missing or changed"
    );
    ensure!(
        manifest.lean_toolchain == current_toolchain(config)?,
        "Lean toolchain changed"
    );
    ensure!(
        manifest.lake_version == current_lake_version(config)?,
        "Lake executable changed"
    );
    ensure!(
        manifest.rustc == text(config, "rustc", &["--version"], 10)?,
        "Rust compiler changed"
    );
    ensure!(
        manifest.clang == text(config, "clang", &["--version"], 10)?,
        "C compiler changed"
    );
    ensure!(
        manifest.environment == build_environment(),
        "native build environment changed"
    );
    Ok(manifest)
}

pub fn build_workers(config: &Config) -> Result<()> {
    let previous = fs::read(config.target.join("workers.json"))
        .ok()
        .and_then(|bytes| serde_json::from_slice::<BuildManifest>(&bytes).ok());
    let candidate_source_sha256 = candidate_source(&config.root)?;
    let oracle_source_sha256 = oracle_source(&config.root)?;
    let lean_toolchain = current_toolchain(config)?;
    let lake_version = current_lake_version(config)?;
    let clang = text(config, "clang", &["--version"], 10)?;
    let rustc = text(config, "rustc", &["--version"], 10)?;
    let environment = build_environment();
    let candidate_cached = previous.as_ref().is_some_and(|old| {
        old.candidate_source_sha256 == candidate_source_sha256
            && old.lean_toolchain == lean_toolchain
            && old.lake_version == lake_version
            && old.clang == clang
            && old.environment == environment
            && hash_file(&config.candidate)
                .is_ok_and(|digest| digest == old.candidate_binary_sha256)
    });
    let oracle_cached = previous.as_ref().is_some_and(|old| {
        old.oracle_source_sha256 == oracle_source_sha256
            && old.rustc == rustc
            && old.clang == clang
            && old.environment == environment
            && hash_file(&config.oracle).is_ok_and(|digest| digest == old.oracle_binary_sha256)
    });
    if candidate_cached && oracle_cached {
        println!("Lean and Zebra worker sources, toolchains, environment and artifact hashes unchanged; reusing native artifacts.");
        return Ok(());
    }
    fs::create_dir_all(&config.target)?;
    let build_output = config.output_dir("layout").join("build");
    fs::create_dir_all(&build_output)?;
    let mut log = Vec::new();
    let mut run = |label: &str,
                   working_directory: &Path,
                   exe: &Path,
                   args: Vec<String>|
     -> Result<f64> {
        let got = process::supervise_at(
            config,
            working_directory,
            exe,
            &args,
            None,
            0,
            Duration::from_secs(3600),
        );
        log.extend_from_slice(&got.stdout);
        log.extend_from_slice(&got.stderr);
        fs::write(build_output.join("workers.log"), &log)?;
        fs::write(
            build_output.join(format!("{label}.json")),
            serde_json::to_vec_pretty(&got)?,
        )?;
        ensure!(
            got.success(),
            "worker build failed: {:?}; invocation and bounded logs saved in the build output\n{}\n{}",
            got.detail,
            String::from_utf8_lossy(&got.stdout),
            String::from_utf8_lossy(&got.stderr)
        );
        Ok(got.elapsed_ms)
    };
    let lean_ms = if candidate_cached {
        previous
            .as_ref()
            .expect("cached Lean manifest")
            .lean_compile_ms
    } else {
        run(
            "layout-worker",
            &lean_root(config),
            Path::new("lake"),
            vec!["build".into(), "layout_worker".into()],
        )?
    };
    let oracle_ms = if oracle_cached {
        previous
            .as_ref()
            .expect("cached oracle manifest")
            .oracle_compile_ms
    } else {
        run(
            "zebra",
            &config.root,
            Path::new("cargo"),
            vec![
                "build".into(),
                "--offline".into(),
                "--locked".into(),
                "--release".into(),
                "-p".into(),
                "zebra-oracle".into(),
            ],
        )?
    };
    let manifest = BuildManifest {
        candidate_source_sha256,
        oracle_source_sha256,
        candidate_binary_sha256: hash_file(&config.candidate)?,
        oracle_binary_sha256: hash_file(&config.oracle)?,
        lean_toolchain,
        lake_version,
        clang,
        environment,
        rustc,
        lean_compile_ms: lean_ms,
        oracle_compile_ms: oracle_ms,
    };
    fs::write(build_output.join("workers.log"), log)?;
    fs::write(
        config.target.join("workers.json"),
        serde_json::to_vec_pretty(&manifest)?,
    )?;
    println!("Built native Lean and genuine Zebra workers; hashes in the selected target cache");
    Ok(())
}

/// Requires the complete reference checkout to match the selected upstream pin.
pub(crate) fn validate_zebra_source(config: &Config) -> Result<&'static str> {
    let commit = text(
        config,
        "git",
        &["-C", "vendor/zebra", "rev-parse", "HEAD"],
        10,
    )?;
    ensure!(
        commit.trim() == ZEBRA_COMMIT,
        "Zebra source pin differs: {commit}"
    );
    let diff = text(
        config,
        "git",
        &["-C", "vendor/zebra", "diff", "--binary", "HEAD"],
        10,
    )?;
    ensure!(
        hash_bytes(diff.as_bytes()) == EMPTY_SHA,
        "unexpected tracked oracle changes"
    );
    let untracked = text(
        config,
        "git",
        &[
            "-C",
            "vendor/zebra",
            "ls-files",
            "--others",
            "--exclude-standard",
        ],
        10,
    )?;
    ensure!(
        untracked.is_empty(),
        "unexpected untracked oracle files: {untracked}"
    );
    Ok(ZEBRA_COMMIT)
}

pub fn doctor(config: &Config) -> Vec<Control> {
    let mut checks = Vec::new();
    let mut check = |name: &str, run: &mut dyn FnMut() -> Result<String>| {
        let start = Instant::now();
        let (passed, detail) = match run() {
            Ok(detail) => (true, detail),
            Err(error) => (false, format!("{error:#}")),
        };
        let mut control = Control::new(format!("doctor/{name}"), passed, 1, detail);
        control.elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        checks.push(control);
    };
    check("zebra-pin-and-clean-source", &mut || {
        validate_zebra_source(config)?;
        Ok(format!(
            "{ZEBRA_COMMIT}; unchanged upstream predicate; fuzzing visibility feature"
        ))
    });
    check("rust", &mut || {
        let version = text(config, "rustc", &["--version"], 10)?;
        ensure!(
            version.starts_with("rustc 1.91.0 "),
            "expected Rust 1.91.0: {version}"
        );
        Ok(version)
    });
    check("nextest", &mut || {
        let version = text(config, "cargo", &["nextest", "--version"], 10)?;
        ensure!(
            version.contains("cargo-nextest 0.9.143 "),
            "expected nextest 0.9.143: {version}"
        );
        Ok(version)
    });
    check("c-compiler", &mut || {
        let compiler =
            std::env::var("CC").context("set CC to the C compiler from the selected toolchain")?;
        text(config, &compiler, &["--version"], 10)
    });
    check("libclang", &mut || {
        let paths = [
            std::env::var("LIBCLANG_PATH").ok(),
            Some("/usr/lib/llvm-18/lib".into()),
            Some("/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/lib".into()),
        ];
        for directory in paths.into_iter().flatten() {
            let path = Path::new(&directory);
            if ["libclang.so", "libclang.dylib", "libclang.so.1"]
                .iter()
                .any(|file| path.join(file).is_file())
            {
                return Ok(format!(
                    "shared library present at {directory}; adapter build exercises bindings"
                ));
            }
        }
        bail!("libclang shared library not found; set LIBCLANG_PATH")
    });
    check("lean-toolchain", &mut || {
        let toolchain = current_toolchain(config)?;
        let lake = current_lake_version(config)?;
        Ok(format!("{toolchain}; {lake}"))
    });
    check("fuzz-tools", &mut || {
        let fuzz = text(config, "cargo", &["fuzz", "--version"], 10)?;
        ensure!(fuzz.contains("0.13.1"), "wrong cargo-fuzz version");
        let nightly = text(config, "rustc", &["+nightly-2026-10-06", "--version"], 10)?;
        Ok(format!("{fuzz}{nightly}"))
    });
    checks
}
