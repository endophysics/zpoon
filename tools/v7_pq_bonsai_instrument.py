"""Instrument a throwaway copy of the exact selected verifier; never edit the vendor."""
import collections
import copy
import hashlib
import json
import shutil
import subprocess
from pathlib import Path

# This is a selected platform and artifact, not a claim of cross-platform
# reproducible builds. The observer is separate from the production worker.
PLATFORM = {
    "platform": "aarch64-apple-darwin-rust-1.98.1-observer-v1",
    "host": "aarch64-apple-darwin",
    "target": "aarch64-apple-darwin",
    "rustc": "rustc 1.98.1 (48a229cea 2026-09-01)\nbinary: rustc\n"
             "commit-hash: 48a229ceaefd4985c50990b14116b6d856af0985\n"
             "commit-date: 2026-09-01\nhost: aarch64-apple-darwin\n"
             "release: 1.98.1\nLLVM version: 22.1.8",
    "cargo": "cargo 1.98.1 (797e8a9bc 2026-08-05)",
    "rustc_sha256": "766eda9d8f53afd6fc7f27b3cd2e444dd22afacb5afa710a5625fc8e45b8c941",
    "cargo_sha256": "6e17e865f3a20dd55a1d212f849f58b77124179f0de7c52973096d84ba34118d",
    "clang": "Apple clang version 21.0.0 (clang-2100.3.34.2)\n"
             "Target: arm64-apple-darwin27.0.0\nThread model: posix\n"
             "InstalledDir: /Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/bin",
    "sdk_version": "27.0",
    "command": ["cargo", "+1.98.1", "build", "--release", "--locked", "--offline",
                "--target", "aarch64-apple-darwin", "--features", "instrument",
                "--target-dir", "<overlay>/build-target"],
    "features": ["instrument", "zpq-blake2-160/std"],
    "environment": {"PATH": "<cargo-bin>:/usr/bin:/bin:/usr/sbin:/sbin",
                    "HOME": "<home>", "RUSTUP_HOME": "<home>/.rustup",
                    "CARGO_HOME": "<workspace>/cargo-home",
                    "RUSTFLAGS": "--remap-path-prefix=<workspace>=/pq-build",
                    "SOURCE_DATE_EPOCH": "0"},
    "source_sha256": "0510ce34dd87b85e5dc072881bf471e70d09088e64c65bd7772edae75f1a4e06",
    "overlay_tree_sha256": "ae9e3ee2b047fe2f5df89fc4bb5dc757b22b8bbcbd148f97238ea1490ec11ae6",
    "lock_sha256": "6bb2ad7239a2c4d3fcdb1df84025538ba3e459dbe0f20d10884de4deb130f29a",
    "overlay_sha256": {
        "Cargo.toml": "49c49e1fa9ebf21f50f5e75cd98c2809be724be3b6f878da544b6d6a26dfe467",
        "vendor/bonsai/src/hash.rs": "9a32c187132e52d965351b8d942dc22f5b3a2d1ee3d445a3e2bb226680340393",
        "vendor/bonsai/src/wots.rs": "92325a9ebc159aeb90f34df4b7e438957391cd8a9e7e9fceb0bb5aa2901c94ad"},
    "artifact": "bonsai-observer",
    "binary_sha256": "eb6fb537b614bd495b91da8556c2f96d29127da0f04d2c8bf4bca7c10d8c8412",
}


def _sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _tree_sha(path):
    entries = sorted((p.relative_to(path).as_posix(), _sha(p)) for p in path.rglob("*")
                     if p.is_file() and "target" not in p.relative_to(path).parts
                     and ".git" not in p.relative_to(path).parts)
    return hashlib.sha256(json.dumps(entries, separators=(",", ":")).encode()).hexdigest()


def validate_identity(metadata, binary_sha256, lock_sha256):
    if metadata != PLATFORM or binary_sha256 != PLATFORM["binary_sha256"] or lock_sha256 != PLATFORM["lock_sha256"]:
        raise ValueError("unselected observer identity or artifact")


def identity_controls(metadata, binary_sha256, lock_sha256):
    """Exercise exact selected identity, including independent artifact readback."""
    validate_identity(metadata, binary_sha256, lock_sha256)
    substitutions = {
        "platform": "other-reviewed-platform",
        "rustc": metadata["rustc"].replace("1.98.1", "1.98.2"),
        "cargo": metadata["cargo"].replace("1.98.1", "1.98.2"),
        "rustc_sha256": "0" * 64, "cargo_sha256": "0" * 64,
        "clang": metadata["clang"].replace("21.0.0", "21.0.1"),
        "sdk_version": "27.1", "host": "x86_64-apple-darwin",
        "target": "x86_64-apple-darwin",
        "command": [arg for arg in metadata["command"] if arg != "--offline"],
        "features": metadata["features"] + ["fixture-factory"],
        "environment": dict(metadata["environment"], SOURCE_DATE_EPOCH="1"),
        "source_sha256": "0" * 64, "overlay_tree_sha256": "0" * 64,
        "overlay_sha256": dict(metadata["overlay_sha256"], **{"Cargo.toml": "0" * 64}),
        "lock_sha256": "0" * 64, "binary_sha256": "0" * 64,
        "artifact": "other-observer",
    }
    rows = []
    for field, substitute in substitutions.items():
        altered = copy.deepcopy(metadata)
        altered[field] = substitute
        try:
            validate_identity(altered, binary_sha256, lock_sha256)
        except ValueError:
            rows.append({"id": "observer-substitution-" + field.replace("_", "-"),
                         "family": "bonsai-observer-identity", "outcome": "rejected"})
        else:
            raise ValueError("observer substitution survived: " + field)
    for name, binary, lock in (("artifact-bytes", "0" * 64, lock_sha256),
                               ("record-lock", binary_sha256, "0" * 64)):
        try:
            validate_identity(metadata, binary, lock)
        except ValueError:
            rows.append({"id": "observer-substitution-" + name,
                         "family": "bonsai-observer-identity", "outcome": "rejected"})
        else:
            raise ValueError("observer substitution survived: " + name)
    altered = copy.deepcopy(metadata)
    altered["binary_sha256"] = "0" * 64
    try:
        validate_identity(altered, "0" * 64, lock_sha256)
    except ValueError:
        rows.append({"id": "observer-substitution-matched-binary",
                     "family": "bonsai-observer-identity", "outcome": "rejected"})
    else:
        raise ValueError("matched observer binary substitution survived")
    return rows


def _replace(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        raise ValueError(f"instrumentation anchor mismatch: {path.name}: {old[:60]}")
    path.write_text(text.replace(old, new))


def prepare(root: Path, destination: Path):
    source = Path(root) / "crates" / "bonsai-native"
    shutil.copytree(source, destination, ignore=shutil.ignore_patterns("target"))
    manifest = destination / "Cargo.toml"
    _replace(manifest, 'fixture-factory = ["zpq-blake2-160/sign"]',
             'fixture-factory = ["zpq-blake2-160/sign"]\ninstrument = ["zpq-blake2-160/std"]')
    h = destination / "vendor" / "bonsai" / "src" / "hash.rs"
    text = h.read_text()
    text += '''
// Qualification-only instrumentation, in a disposable copy.
pub(crate) fn pqlog(person: &[u8], input: &[u8], output: &[u8]) {
    fn hex(bytes: &[u8]) -> std::string::String {
        use std::fmt::Write;
        let mut out = std::string::String::new();
        for b in bytes { write!(&mut out, "{b:02x}").unwrap(); }
        out
    }
    std::eprintln!("PQTRACE {} {} {}", hex(person), hex(input), hex(output));
}
'''
    h.write_text(text)
    _replace(h, '''        truncate(
            &Blake2s256::from_core(self.short.clone())
                .chain_update(address)
                .chain_update(value)
                .finalize(),
        )''', '''        let output = Blake2s256::from_core(self.short.clone())
            .chain_update(address).chain_update(value).finalize();
        let input = [&self.pk_seed[..], &[0u8; 44], &address, value].concat();
        pqlog(&[0; 8], &input, &output);
        truncate(&output)''')
    _replace(h, '''        truncate(
            &Blake2s256::from_core(self.short.clone())
                .chain_update(address)
                .chain_update(left)
                .chain_update(right)
                .finalize(),
        )''', '''        let output = Blake2s256::from_core(self.short.clone())
            .chain_update(address).chain_update(left).chain_update(right).finalize();
        let input = [&self.pk_seed[..], &[0u8; 44], &address, left, right].concat();
        pqlog(&[0; 8], &input, &output);
        truncate(&output)''')
    _replace(h, '''        truncate(
            &Blake2b512::from_core(self.long.clone())
                .chain_update(address)
                .chain_update(nodes.as_flattened())
                .finalize(),
        )''', '''        let output = Blake2b512::from_core(self.long.clone())
            .chain_update(address).chain_update(nodes.as_flattened()).finalize();
        let input = [&self.pk_seed[..], &[0u8; 108], &address, nodes.as_flattened()].concat();
        pqlog(&[0; 16], &input, &output);
        truncate(&output)''')
    _replace(h, '''    PersonalizedBlake2b512::new(MESSAGE_PERSONALIZATION)
        .chain_update(randomizer)
        .chain_update(public_key)
        .chain_update(header)
        .chain_update(context)
        .chain_update(message)
        .finalize()''', '''    let input = [&randomizer[..], &public_key[..], &header, context, message].concat();
    let output = PersonalizedBlake2b512::new(MESSAGE_PERSONALIZATION).chain_update(&input).finalize();
    pqlog(MESSAGE_PERSONALIZATION, &input, &output);
    output''')
    _replace(h, '''    PersonalizedBlake2b512::new(DIGEST_PERSONALIZATION)
        .chain_update(randomizer)
        .chain_update(&public_key[..N])
        .chain_update(&inner_hash(randomizer, public_key, message_with_context))
        .finalize()''', '''    let inner = inner_hash(randomizer, public_key, message_with_context);
    let input = [&randomizer[..], &public_key[..N], &inner].concat();
    let output = PersonalizedBlake2b512::new(DIGEST_PERSONALIZATION).chain_update(&input).finalize();
    pqlog(DIGEST_PERSONALIZATION, &input, &output);
    output''')
    w = destination / "vendor" / "bonsai" / "src" / "wots.rs"
    _replace(w, '''    let digest = group.digest(&counter[2..]);
    let digits =''', '''    let digest = group.digest(&counter[2..]);
    let address = key.address(Kind::WotsChain, [key.leaf, 0, 0]);
    let input = [&hashes.pk_seed[..], &address, message, counter].concat();
    crate::hash::pqlog(WOTS_PERSONALIZATION, &input, &digest);
    let digits =''')
    return {p.relative_to(destination).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in (manifest, h, w)}


def build(root: Path, destination: Path):
    source = Path(root) / "crates" / "bonsai-native"
    overlay = prepare(root, destination)

    home = Path.home()
    cargo_bin = home / ".cargo" / "bin"
    workspace = destination.parent.resolve()
    cargo_home = workspace / "cargo-home"
    cargo_home.mkdir()
    # Provisioning is separate from the offline build. Only already-cached
    # Cargo registry/git data are visible; no user Cargo configuration is read.
    for name in ("registry", "git"):
        cached = home / ".cargo" / name
        if cached.exists():
            (cargo_home / name).symlink_to(cached, target_is_directory=True)
    env = {"PATH": f"{cargo_bin}:/usr/bin:/bin:/usr/sbin:/sbin", "HOME": str(home),
           "RUSTUP_HOME": str(home / ".rustup"), "CARGO_HOME": str(cargo_home),
           "RUSTFLAGS": f"--remap-path-prefix={workspace}=/pq-build", "SOURCE_DATE_EPOCH": "0"}

    def output(args):
        return subprocess.check_output(args, env=env, text=True).strip()

    rustc = Path(output(["rustup", "which", "--toolchain", "1.98.1", "rustc"]))
    cargo = Path(output(["rustup", "which", "--toolchain", "1.98.1", "cargo"]))
    target = destination / "build-target"
    command = ["cargo", "+1.98.1", "build", "--release", "--locked", "--offline",
               "--target", PLATFORM["target"], "--features", "instrument", "--target-dir", str(target)]
    version = output(["rustc", "+1.98.1", "-Vv"])
    recorded_env = {k: v.replace(str(workspace), "<workspace>").replace(str(cargo_bin), "<cargo-bin>")
                     .replace(str(home), "<home>") for k, v in env.items()}
    metadata = dict(platform=PLATFORM["platform"], artifact=PLATFORM["artifact"],
                    rustc=version, cargo=output(["cargo", "+1.98.1", "-V"]),
                    host=next(line[6:] for line in version.splitlines() if line.startswith("host: ")),
                    target=command[command.index("--target") + 1], features=PLATFORM["features"],
                    rustc_sha256=_sha(rustc), cargo_sha256=_sha(cargo),
                    clang=output(["xcrun", "clang", "--version"]), sdk_version=output(["xcrun", "--show-sdk-version"]),
                    environment=recorded_env, command=[s.replace(str(destination), "<overlay>") for s in command],
                    source_sha256=_tree_sha(source), overlay_sha256=overlay,
                    overlay_tree_sha256=_tree_sha(destination), lock_sha256=_sha(destination / "Cargo.lock"))
    if metadata != {k: v for k, v in PLATFORM.items() if k != "binary_sha256"}:
        raise ValueError("unselected observer toolchain, command or source")
    subprocess.run(command, cwd=destination, env=env, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    binary = target / metadata["target"] / "release" / "bonsai-native"
    metadata["binary_sha256"] = _sha(binary)
    validate_identity(metadata, metadata["binary_sha256"], _sha(source / "Cargo.lock"))
    return binary, metadata


def capture(binary, request):
    import json
    process = subprocess.run([str(binary)], input=json.dumps(request) + "\n", text=True,
                             capture_output=True, check=True)
    calls = []
    for line in process.stderr.splitlines():
        if not line.startswith("PQTRACE "):
            raise ValueError(f"unexpected instrumentation output: {line}")
        _, person, data, result = line.split(" ")
        calls.append((bytes.fromhex(person), bytes.fromhex(data), bytes.fromhex(result)))
    return json.loads(process.stdout), calls


def compare(expected, actual):
    if collections.Counter(expected) != collections.Counter(actual):
        raise ValueError("instrumented native full-hash transcript disagrees with independent verifier")
