"""Test isolated spend-signature omissions against the sealed prepared provider.

Two narrowly scoped omission operators run against copies of the pinned
Orchard 0.16.0 dependency, each built once and submitted frozen valid and
negative jobs over the prepared native protocol together with the unmodified
shipping provider:

* ``first`` omits Action spend-signature slot 0 from ``add_bundle``.
* ``final`` omits each bundle's final Action spend signature (dynamic index).

The test oracle for invalid material stays ``Reject`` throughout. Each
recorded row is classified from its actual expected and observed outcome —
omitted-check incorrect acceptance, retained-check rejection, valid-positive
acceptance, proof rejection, or binding rejection — never from an unverified
hint or the input's corrupted ordinal alone. The mutation's omitted slot/rule
is recorded separately from every input's corrupted-signature ordinal. Baseline
and mutant refusals of independently invalid aggregate-proof and binding
material, together with unchanged valid counterparts and unaffected mixed-pool
siblings, establish that untouched checks survive each operator. Public patch,
overlay, private-lock, build-log, provenance, and session artifacts are
retained under the qualification output, transient mutant executables are
removed in ``finally``, and all session transcripts are replayed from disk
after cleanup before native evidence is awarded.
"""
from __future__ import annotations

from collections import Counter
from contextlib import ExitStack
from dataclasses import dataclass
from hashlib import sha256 as _hash_sha256
import json
import os
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory
from typing import TYPE_CHECKING
import tomllib

from historical_capture import SessionCapture, records
from historical_mutation import RUST_IGNORES, Edit, _cargo_inventory, isolated_dependency, run_bounded, rust_inventory
from historical_v5_bytes import _dump, _strict_equal, _strict_load
from observations import canonical_hash, identity
from orchard_action_context import _encoded, _session
from orchard_action_prepared import (
    DIRECT_IDS, _Candidate, _candidate, _execute, _file_fields, _hello, _MANIFEST, _project, _SCHEMA,
)
from orchard_action_reference import PALLAS_Q, _base
from orchard_action_witness import _G, _R, _redpallas
from qualification import QualificationError, require
from qualification_concurrency import mutation_jobs, ordered_mutation_map

if TYPE_CHECKING:
    from mixed_block_context import _Stage

FAMILY = "orchard-action-native-omission"
CONTROLS = "orchard-action-native-omission-controls"
UNIT_CONTROLS = "orchard-action-omission-unit-controls"
FAMILIES = frozenset({FAMILY, CONTROLS})
BASELINE = "omission-baseline"
MUTANT = "omission-mutant"
PROGRAMS = (BASELINE, MUTANT)
FIRST = "first"
FINAL = "final"
OPERATORS = (FIRST, FINAL)
OMITTED_TIER = "omitted-check-incorrect-acceptance"
RETAINED_TIER = "retained-check-rejection"
POSITIVE_TIER = "valid-positive-acceptance"
PROOF_TIER = "proof-rejection"
BINDING_TIER = "binding-rejection"
TIERS = frozenset({OMITTED_TIER, RETAINED_TIER, POSITIVE_TIER, PROOF_TIER, BINDING_TIER})
KIND_POSITIVE = "positive"
KIND_SPEND = "spend-signature"
KIND_PROOF = "proof"
KIND_BINDING = "binding-signature"
KINDS = frozenset({KIND_POSITIVE, KIND_SPEND, KIND_PROOF, KIND_BINDING})
DEPENDENCY = ("orchard", "0.16.0")
_ADD_BUNDLE = "    pub fn add_bundle<V: Copy + Into<i64>>("
_LOOP_BODY = """        for (index, action) in bundle.actions().iter().enumerate() {
"""
_SKIP_FIRST = """            if index == 0 {
                continue;
            }
"""
_SKIP_FINAL = """            let final_index = bundle.actions().len().saturating_sub(1);
            if index == final_index {
                continue;
            }
"""
_BUILD_CLOSURE = (
    Path("Cargo.toml"), Path("Cargo.lock"), Path("crates"), Path("xtask"),
    Path("profiles"), Path("vendor/zebra"), Path("requirements/vendor-zebra.json"),
)
_OPTIONAL_ROOTS = (Path(".cargo/config.toml"), Path("rust-toolchain.toml"))
_STREAM_KEYS = ("stdin", "stdout", "stderr", "frames")
_HUNK_HEADER = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")


@dataclass(frozen=True)
class _Trial:
    facts: dict
    original: _Candidate
    negative: _Candidate
    target: int

    @property
    def id(self) -> str:
        return self.facts["id"]

    @property
    def kind(self) -> str:
        return self.facts["kind"]


def _edits(operator: str) -> tuple[Edit, ...]:
    """Narrow single-rule omission inside a copied ``add_bundle``."""
    skip = _SKIP_FIRST if operator == FIRST else _SKIP_FINAL
    require(operator in OPERATORS, f"unknown omission operator: {operator}")
    return (Edit(
        path="src/bundle/batch.rs",
        declaration=_ADD_BUNDLE,
        before="""        for action in bundle.actions().iter() {
            self.signatures.push(BundleSignature {
""",
        after=f"""{_LOOP_BODY}{skip}            self.signatures.push(BundleSignature {{
"""),)


def _omitted_for(operator: str, action_count: int) -> int:
    """The slot this operator's rule omits on one bundle.

    ``action_count`` is the *Action* count of the targeted bundle, never the
    pool count: a one-Action bundle's only slot is simultaneously its first
    and last, so the final-slot rule applies to it like the first-slot rule.
    """
    return 0 if operator == FIRST else max(action_count - 1, 0)


def _registry() -> Path:
    home = os.environ.get("CARGO_HOME", str(Path.home() / ".cargo"))
    return Path(home) / "registry"


def _provenance_dir(output: Path, operator: str) -> Path:
    path = output / "provenance" / operator
    path.mkdir(parents=True, exist_ok=True)
    return path


def _register(path: Path, artifacts: list) -> dict:
    artifact = identity(path)
    artifacts.append(artifact)
    return artifact


def _relative_artifact(path: Path, base: Path, artifact: dict | None = None) -> dict:
    info = identity(path) if artifact is None else artifact
    resolved_base = base.resolve()
    rel = Path(info["path"]).resolve().relative_to(resolved_base).as_posix()
    return {"path": rel, "bytes": info["bytes"], "sha256": info["sha256"]}


def _copy_required(source: Path, destination: Path, artifacts: list, role: str) -> dict:
    require(source.is_file() and not source.is_symlink(), f"{role} is missing: {source}")
    shutil.copyfile(source, destination)
    return _register(destination, artifacts)


def _verify_patch_reconstruction(baseline_dir: Path, patch_path: Path, consumed_dir: Path,
                                 changes: list[dict], expected_mutant_sha: str) -> None:
    """Verify the retained patch transforms the pinned baseline into the consumed source."""
    require(patch_path.is_file() and not patch_path.is_symlink(), f"missing retained patch: {patch_path}")
    prefix_a = f"--- a/[registry:{DEPENDENCY[0]}-{DEPENDENCY[1]}]/"
    prefix_b = f"+++ b/[registry:{DEPENDENCY[0]}-{DEPENDENCY[1]}]/"
    lines = patch_path.read_text(encoding="utf-8").splitlines(keepends=True)
    reconstructed: dict[str, bytes] = {}
    index = 0
    while index < len(lines):
        header_a = lines[index]
        require(header_a.startswith(prefix_a) and index + 1 < len(lines), f"malformed patch header at line {index + 1}")
        header_b = lines[index + 1]
        path_a = header_a[len(prefix_a):].rstrip("\n")
        require(header_b.startswith(prefix_b) and header_b[len(prefix_b):].rstrip("\n") == path_a,
                f"patch header mismatch for {path_a}")
        index += 2
        baseline_file = baseline_dir / path_a
        require(baseline_file.is_file() and not baseline_file.is_symlink(),
                f"patch references missing baseline file: {path_a}")
        base_lines = baseline_file.read_text(encoding="utf-8").splitlines(keepends=True)
        cursor = 0
        out: list[str] = []
        saw_hunk = False
        while index < len(lines) and not lines[index].startswith(prefix_a):
            match = _HUNK_HEADER.match(lines[index])
            require(match is not None, f"expected patch hunk header at line {index + 1}")
            saw_hunk = True
            old_start = int(match.group(1))
            old_count = 1 if match.group(2) is None else int(match.group(2))
            new_count = 1 if match.group(4) is None else int(match.group(4))
            target_old = 0 if old_count == 0 else old_start - 1
            require(target_old >= cursor and target_old <= len(base_lines),
                    f"patch hunk out of bounds for {path_a}")
            out.extend(base_lines[cursor:target_old])
            cursor = target_old
            index += 1
            seen_old = seen_new = 0
            while seen_old < old_count or seen_new < new_count:
                require(index < len(lines), f"truncated patch hunk in {path_a}")
                row = lines[index]
                index += 1
                require(row and row[0] in (" ", "-", "+"), f"unexpected patch operation in {path_a}")
                if row[0] == " ":
                    require(cursor < len(base_lines) and base_lines[cursor] == row[1:],
                            f"patch context mismatch in {path_a}")
                    out.append(row[1:])
                    cursor += 1
                    seen_old += 1
                    seen_new += 1
                elif row[0] == "-":
                    require(cursor < len(base_lines) and base_lines[cursor] == row[1:],
                            f"patch removal mismatch in {path_a}")
                    cursor += 1
                    seen_old += 1
                else:
                    out.append(row[1:])
                    seen_new += 1
        require(saw_hunk, f"patch file {path_a} contained no hunks")
        out.extend(base_lines[cursor:])
        reconstructed[path_a] = "".join(out).encode("utf-8")
    require(changes and {row["path"] for row in changes} == set(reconstructed),
            "retained patch changed-file set disagrees with sealed change list")
    baseline_inv = _cargo_inventory(baseline_dir)
    for row in changes:
        rel = row["path"]
        require(baseline_inv.get(rel) == row["before"], f"{rel}: baseline file disagrees with change record")
        data = reconstructed[rel]
        actual_hash = _hash_sha256(data).hexdigest()
        require(actual_hash == row["after"], f"{rel}: retained patch does not reconstruct sealed after digest")
        consumed_file = consumed_dir / rel
        require(consumed_file.is_file() and consumed_file.read_bytes() == data,
                f"{rel}: consumed build copy differs from patch-reconstructed source")
    require(canonical_hash({**baseline_inv, **{row["path"]: row["after"] for row in changes}}) == expected_mutant_sha,
            "retained patch does not reconstruct the sealed consumed dependency closure")


def _validate_private_lock(baseline_lock_path: Path, private_lock_path: Path) -> dict:
    """Compare complete Cargo.lock graphs, allowing only Orchard's isolated path patch."""
    baseline_lock = tomllib.loads(baseline_lock_path.read_text(encoding="utf-8"))
    private_lock = tomllib.loads(private_lock_path.read_text(encoding="utf-8"))
    require(baseline_lock.keys() == private_lock.keys(),
            "private lock top-level sections differ from baseline lock")
    for key in baseline_lock:
        if key != "package":
            _strict_equal(private_lock[key], baseline_lock[key], f"private lock {key}")
    base_packages = baseline_lock.get("package")
    priv_packages = private_lock.get("package")
    require(isinstance(base_packages, list) and isinstance(priv_packages, list),
            "Cargo.lock must contain a package array")
    base_keys = [(row.get("name"), row.get("version")) for row in base_packages]
    priv_keys = [(row.get("name"), row.get("version")) for row in priv_packages]
    require(len(set(base_keys)) == len(base_keys) and len(set(priv_keys)) == len(priv_keys),
            "Cargo.lock has duplicate (name, version) package entries")
    require(priv_keys == base_keys,
            "private lock added, removed, or reordered packages compared to baseline lock")
    for key, base_row, priv_row in zip(base_keys, base_packages, priv_packages, strict=True):
        if key == DEPENDENCY:
            require(base_row.get("source") == "registry+https://github.com/rust-lang/crates.io-index"
                    and isinstance(base_row.get("checksum"), str),
                    "baseline lock orchard dependency must be registry-pinned")
            require("source" not in priv_row and "checksum" not in priv_row,
                    "private lock must resolve patched orchard without registry source or checksum")
            _strict_equal({k: v for k, v in priv_row.items() if k not in ("source", "checksum")},
                          {k: v for k, v in base_row.items() if k not in ("source", "checksum")},
                          "private lock orchard package metadata")
        else:
            _strict_equal(priv_row, base_row, f"private lock dependency {key[0]} {key[1]} drifted")
    return {"orchard": {"version": DEPENDENCY[1]}, "pathResolvedWithoutRegistry": True,
            "otherPackagesUnchanged": True, "packageCount": len(priv_packages)}


def _closure_roots(root: Path) -> tuple[Path, ...]:
    return tuple(rel for rel in (*_BUILD_CLOSURE, *_OPTIONAL_ROOTS) if (root / rel).exists())


def _write_provenance_manifest(provenance: Path, output: Path, evidence: dict, artifacts: list) -> dict:
    manifest_path = provenance / "changes.json"
    fields = ("declaration", "semanticFault", "operator", "status", "error", "resolvedDependency", "changes",
              "baselineDependencySha256", "mutantDependencySha256", "consumedCopySha256",
              "consumedCopyPostBuildSha256", "baselineLock", "privateLock", "patchRetained",
              "cargoOverlayRetained", "privateLockRetained", "buildLog_stdout", "buildLog_stderr",
              "buildCommand", "buildCommandRecord", "compilerArtifacts", "mutantExecutable")
    payload: dict = {}
    for key in fields:
        if key not in evidence:
            continue
        value = evidence[key]
        if key in ("patchRetained", "cargoOverlayRetained", "privateLockRetained",
                   "buildLog_stdout", "buildLog_stderr") and isinstance(value, dict) and "path" in value:
            payload[key] = _relative_artifact(Path(value["path"]), output, value)
        elif key == "mutantExecutable" and isinstance(value, dict):
            payload[key] = {k: v for k, v in value.items() if k != "path"}
        else:
            payload[key] = value
    manifest_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return _register(manifest_path, artifacts)


def _mutant(root: Path, output: Path, operator: str, commands: list, artifacts: list,
            exec_dir: Path | None = None) -> dict:
    """Compile one disposable mutant and retain its complete public provenance."""
    provenance = _provenance_dir(output, operator)
    evidence: dict = {"declaration": "orchard::bundle::BatchValidator::add_bundle",
                      "semanticFault": ("Skip Action spend-signature slot 0 before queueing." if operator == FIRST
                                        else "Skip each bundle's final Action spend signature before queueing."),
                      "operator": operator, "status": "failed"}
    target_dir = exec_dir if exec_dir is not None else output
    with TemporaryDirectory(prefix="omission-", dir=output) as temp:
        work = Path(temp)
        receipt: dict = {}
        try:
            with isolated_dependency(work, _registry(), *DEPENDENCY, _edits(operator), receipt) as patched:
                evidence.update({k: receipt[k] for k in ("resolvedDependency", "baselineDependencySha256",
                                                         "mutantDependencySha256", "changes")})
                patch_source = Path(receipt["patch"]["path"])
                retained_patch = provenance / "dependency.patch"
                patch_artifact = _copy_required(patch_source, retained_patch, artifacts, f"{operator} applied patch")
                require(_file_fields(patch_artifact) == _file_fields(receipt["patch"]),
                        f"{operator}: retained patch identity differs from applied patch")
                evidence["patchRetained"] = patch_artifact

                override = work / "patched-orchard"
                shutil.copytree(patched, override)
                consumed_before = _cargo_inventory(override)
                require(canonical_hash(consumed_before) == receipt["mutantDependencySha256"],
                        f"{operator}: consumed build copy differs from the sealed edited dependency")
                evidence["consumedCopySha256"] = receipt["mutantDependencySha256"]

                baseline_dir = _registry() / receipt["resolvedDependency"]
                _verify_patch_reconstruction(baseline_dir, retained_patch, override,
                                             receipt["changes"], receipt["mutantDependencySha256"])

                program, _ = _build(root, work, override, commands, evidence, provenance, artifacts)

                consumed_after = _cargo_inventory(override)
                require(consumed_after == consumed_before
                        and canonical_hash(consumed_after) == receipt["mutantDependencySha256"],
                        f"{operator}: consumed build copy changed during compilation")
                evidence["consumedCopyPostBuildSha256"] = canonical_hash(consumed_after)

                transient = target_dir / f"omission-mutant-{operator}"
                program.replace(transient)
                exe_id = identity(transient, executable=True)
                evidence["mutantExecutable"] = {
                    "name": transient.name, "path": str(transient),
                    "bytes": exe_id["bytes"], "sha256": exe_id["sha256"], "retainedOnDisk": False,
                }
                evidence["status"] = "built"
        except Exception as error:
            evidence["error"] = str(error)
            manifest_art = _write_provenance_manifest(provenance, output, evidence, artifacts)
            evidence["provenanceManifest"] = manifest_art
            raise
    manifest_art = _write_provenance_manifest(provenance, output, evidence, artifacts)
    evidence["provenanceManifest"] = manifest_art
    evidence["provenanceDir"] = f"provenance/{operator}"
    return evidence


def _mutant_worker(root: Path, output: Path, operator: str, exec_dir: Path):
    commands, artifacts = [], []
    try:
        evidence = _mutant(root, output, operator, commands, artifacts, exec_dir=exec_dir)
        return evidence, commands, artifacts, None
    except Exception as error:
        return None, commands, artifacts, error


def _build_mutants(root: Path, output: Path, exec_dir: Path, commands: list, artifacts: list) -> dict:
    jobs = mutation_jobs()
    mutants = {}
    if jobs == 1:
        for operator in OPERATORS:
            mutants[operator] = _mutant(root, output, operator, commands, artifacts, exec_dir=exec_dir)
        return mutants

    results = ordered_mutation_map(
        _mutant_worker, (root for _ in OPERATORS), (output for _ in OPERATORS), OPERATORS,
        (exec_dir for _ in OPERATORS), jobs=jobs,
    )
    failure = None
    for operator, (evidence, local_commands, local_artifacts, error) in zip(OPERATORS, results, strict=True):
        commands.extend(local_commands)
        artifacts.extend(local_artifacts)
        if error is not None:
            if failure is None:
                failure = error
        else:
            mutants[operator] = evidence
    if failure is not None:
        raise failure
    return mutants


def _build(root: Path, work: Path, override: Path, commands: list, evidence: dict, provenance: Path,
           artifacts: list):
    """Offline release build on a private closure; retain lock, overlay, and logs."""
    roots = _closure_roots(root)
    for relative in roots:
        source = root / relative
        destination = work / relative
        if source.is_dir():
            shutil.copytree(source, destination, symlinks=True, ignore=RUST_IGNORES)
        else:
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, destination)
    package = work / "crates/offline-native"
    baseline_lock_path = root / "crates/offline-native/Cargo.lock"
    evidence["baselineLock"] = _relative_artifact(baseline_lock_path, root)
    baseline_lock_id = identity(baseline_lock_path)
    _strict_equal(_file_fields(identity(package / "Cargo.lock")), _file_fields(baseline_lock_id),
                  "copied workspace Cargo.lock differs from baseline")

    config = package / ".cargo"
    config.mkdir(exist_ok=True)
    overlay = config / "config.toml"
    overlay.write_text(f"[patch.crates-io]\norchard = {{ path = '{override}' }}\n", encoding="utf-8")
    retained_overlay = provenance / "cargo-overlay.toml"
    overlay_art = _copy_required(overlay, retained_overlay, artifacts, f"{evidence['operator']} cargo overlay")
    evidence["cargoOverlayRetained"] = overlay_art

    pre_root = rust_inventory(root, roots)
    pre_work = rust_inventory(work, roots)

    target = work / "target"
    program = target / "release/historical-canopy-reference"
    cargo = os.environ.get("ZPOON_CARGO", "cargo")
    cargo_flags = ["build", "--offline", "--release", "--bin", "historical-canopy-reference",
                   "--message-format=json-render-diagnostics"]
    argv = ["env", f"CARGO_TARGET_DIR={target}", cargo, *cargo_flags]
    evidence["buildCommand"] = {"binary": Path(cargo).name, "packageDir": "crates/offline-native",
                                "flags": cargo_flags}
    private_lock = package / "Cargo.lock"
    try:
        _, stdout, status = run_bounded(package, work, "build-omission-mutant", argv,
                                        commands, seconds=1800, memory_mib=4096, check=False)
    finally:
        for stream in ("stdout", "stderr"):
            source = work / f"build-omission-mutant.{stream}.log"
            if source.is_file():
                evidence[f"buildLog_{stream}"] = _copy_required(
                    source, provenance / f"build-omission-mutant.{stream}.log",
                    artifacts, f"{evidence['operator']} build {stream} log")
        if private_lock.is_file():
            evidence["privateLockRetained"] = _copy_required(
                private_lock, provenance / "Cargo.lock.private",
                artifacts, f"{evidence['operator']} private Cargo.lock")

    if commands:
        cmd = commands[-1]
        evidence["buildCommandRecord"] = {
            "label": cmd["label"], "exitCode": cmd["exitCode"], "timedOut": cmd.get("timedOut", False),
            **{stream: _relative_artifact(provenance / f"build-omission-mutant.{stream}.log",
                                          provenance.parents[1], evidence[f"buildLog_{stream}"])
               for stream in ("stdout", "stderr") if f"buildLog_{stream}" in evidence},
        }
    if status != 0:
        detail = [line for line in (Path(stdout).read_text(encoding="utf-8", errors="replace")
                                    + Path(work / "build-omission-mutant.stderr.log").read_text(encoding="utf-8", errors="replace")
                                    ).splitlines() if not line.startswith("{")]
        raise QualificationError("isolated omission mutant did not build: " + " | ".join(detail[-12:]))

    require("buildLog_stdout" in evidence and "buildLog_stderr" in evidence,
            "build logs missing after mutant compilation")
    require("privateLockRetained" in evidence, "private Cargo.lock missing after mutant compilation")
    _strict_equal(rust_inventory(root, roots), pre_root, "live repository changed during mutant compilation")
    post_work = rust_inventory(work, roots)
    changed_work = {k for k in set(pre_work) | set(post_work) if pre_work.get(k) != post_work.get(k)}
    require(changed_work <= {"crates/offline-native/Cargo.lock"},
            f"mutant compilation unexpectedly modified workspace inputs: {sorted(changed_work)}")
    _strict_equal(_file_fields(identity(overlay)), _file_fields(overlay_art),
                  "cargo overlay changed during mutant compilation")

    evidence["privateLock"] = _validate_private_lock(baseline_lock_path, private_lock)

    parsed_rows = [json.loads(line) for line in Path(stdout).read_text(encoding="utf-8").splitlines()
                   if line.startswith("{")]
    program_resolved = program.resolve()
    main_resolved = (package / "src/historical/main.rs").resolve()
    override_manifest = (override / "Cargo.toml").resolve()
    bin_rows = [row for row in parsed_rows
                if row.get("reason") == "compiler-artifact" and row.get("executable")
                and Path(row["executable"]).resolve() == program_resolved]
    if len(bin_rows) != 1 or bin_rows[0].get("fresh") is not False:
        detail = "; ".join(json.dumps({key: row.get(key) for key in ("executable", "fresh")}, sort_keys=True)
                           for row in bin_rows[:6])
        raise QualificationError(f"cargo did not compile the selected omission mutant: {detail or 'no artifact rows'}")
    src_path = bin_rows[0].get("target", {}).get("src_path")
    require(isinstance(src_path, str) and Path(src_path).resolve() == main_resolved,
            f"cargo compiled unexpected binary source path: {src_path}")

    orchard_rows = [row for row in parsed_rows
                    if row.get("reason") == "compiler-artifact" and row.get("manifest_path")
                    and Path(row["manifest_path"]).resolve() == override_manifest]
    require(len(orchard_rows) >= 1 and all(row.get("fresh") is False for row in orchard_rows),
            "cargo did not freshly compile the isolated overridden orchard crate")
    evidence["compilerArtifacts"] = {
        "binary": {"fresh": bin_rows[0]["fresh"], "srcPath": "crates/offline-native/src/historical/main.rs"},
        "dependency": {"fresh": False, "manifest": "patched-orchard/Cargo.toml", "count": len(orchard_rows)},
    }
    return program, evidence


def _authority(stage: "_Stage", profile_path: Path):
    """Re-derive the sealed configured NU6.3 authorities for the omission programs."""
    from orchard_action_evidence import _sealed

    _, authorities = _sealed(stage, profile_path)
    prefix = stage.runtime / "inputs/corpus/prefix.index.jsonl"
    prefix_id = identity(prefix)
    _strict_equal(prefix_id["sha256"], identity(stage.corpus / "prefix.index.jsonl")["sha256"],
                  "omission baseline native original prefix")
    return authorities, prefix, prefix_id


def _slots(report: dict) -> list[dict]:
    """Ordered direct slot rows; production reports carry the full inventory."""
    slots = [*(row for row in report["cases"] if "ordinal" in row), *report["retainedCases"]]
    allowed = set(DIRECT_IDS)
    require(slots and all(row["case"] in allowed for row in slots),
            "omission direct slot inventory contains a foreign case")
    require(len({row["case"] for row in slots}) == len(slots),
            "omission direct slot inventory repeats a case")
    return slots


def _build_trial_catalog(captured, profile: bytes) -> tuple[list[_Trial], list[_Trial]]:
    """Assemble spend-signature, proof-invalid, binding-invalid, and positive trials from genuine fixtures."""
    direct_by_case = {row["case"]: row for row in captured.report.get("cases", [])}
    spend_trials = [
        _Trial(facts={**facts, "kind": KIND_SPEND}, original=original, negative=negative, target=target)
        for facts, original, negative, target in captured.trials
    ]
    positive_trials: list[_Trial] = []
    proof_trials: list[_Trial] = []
    binding_trials: list[_Trial] = []
    seen_bundles: set[tuple] = set()
    for facts, original, _, target in captured.trials:
        bundle_key = (facts["height"], facts["transactionIndex"], facts["pool"],
                      facts["source"]["originalTransactionSha256"])
        if bundle_key in seen_bundles:
            continue
        seen_bundles.add(bundle_key)
        base_name = facts["directCase"].rsplit("/", 1)[0]
        orig_bundle = original.bundles[target]
        obs = orig_bundle.observation
        spans = orig_bundle.source_spans
        height = facts["height"]
        digest = obs["sighash"]
        tx_start, tx_stop = spans["transaction"]
        witness_sha = facts["independent"]["witnessExecutableSha256"]
        all_spends = list(range(len(obs["actions"])))

        require(facts["independent"]["proofVerified"] is True and facts["independent"]["bindingVerified"] is True,
                f"{base_name}: counterpart did not independently verify proof and binding")
        require(_redpallas(obs["bindingKey"], _R, digest, obs["bindingSignature"]),
                f"{base_name}: counterpart binding signature failed independent RedPallas check")
        require([a["ordinal"] for a in obs["actions"]
                 if _redpallas(a["rk"], _G, digest, a["signature"])] == all_spends,
                f"{base_name}: counterpart spend signatures failed independent RedPallas check")

        base_facts = {key: value for key, value in facts.items()
                      if key not in ("id", "directCase", "ordinal", "families", "receiptLevel")}

        # 1. Valid positive counterpart.
        pos_id = f"prepared/{base_name}/original"
        positive_trials.append(_Trial(
            facts={**base_facts, "id": pos_id, "kind": KIND_POSITIVE, "ordinal": None,
                   "source": {**facts["source"], "negativeBlockSha256": facts["source"]["originalBlockSha256"],
                              "negativeTransactionSha256": facts["source"]["originalTransactionSha256"]},
                   "independent": {"proofVerified": True, "bindingVerified": True, "verifiedSpends": all_spends,
                                   "sighash": digest, "sighashUnchanged": True,
                                   "witnessExecutableSha256": witness_sha}},
            original=original, negative=original, target=target,
        ))

        # 2. Invalid aggregate proof (canonical tail scalar f mutation; leaves sighash, anchor,
        #    every spend signature, and binding signature unchanged and valid).
        p_start, p_stop = spans["proof"]
        proof_offset = p_stop - 32
        chosen_mask = chosen_raw = chosen_neg = None
        for mask in (1, 2):
            cand_raw = (original.raw[:proof_offset]
                        + bytes([original.raw[proof_offset] ^ mask])
                        + original.raw[proof_offset + 1:])
            cand = _candidate(cand_raw, profile, height)
            tail = bytes.fromhex(cand.bundles[target].observation["proof"])[-32:]
            if int.from_bytes(tail, "little") < PALLAS_Q:
                chosen_mask, chosen_raw, chosen_neg = mask, cand_raw, cand
                break
        require(chosen_neg is not None, f"{base_name}: could not form canonical tail-scalar proof negative")
        _base(bytes.fromhex(chosen_neg.bundles[target].observation["proof"])[-32:], f"{base_name}.proof.f")
        neg_obs = chosen_neg.bundles[target].observation
        _strict_equal(neg_obs, {**obs, "proof": neg_obs["proof"]}, f"{base_name} proof-only observation delta")
        require(neg_obs["proof"] != obs["proof"] and neg_obs["sighash"] == digest,
                f"{base_name} wrong-proof changed sighash or left proof identical")
        require(_redpallas(neg_obs["bindingKey"], _R, digest, neg_obs["bindingSignature"]),
                f"{base_name} wrong-proof invalidated binding signature")
        require([a["ordinal"] for a in neg_obs["actions"]
                 if _redpallas(a["rk"], _G, digest, a["signature"])] == all_spends,
                f"{base_name} wrong-proof invalidated spend signatures")
        _strict_equal([b.observation for i, b in enumerate(chosen_neg.bundles) if i != target],
                      [b.observation for i, b in enumerate(original.bundles) if i != target],
                      f"{base_name} wrong-proof altered sibling pool")
        _strict_equal(chosen_neg.jobs, [{**job, "rawSha256": chosen_neg.jobs[target]["rawSha256"]}
                                        for job in original.jobs], f"{base_name} wrong-proof job identities")
        proof_trials.append(_Trial(
            facts={**base_facts, "id": f"prepared/{base_name}/wrong-proof", "kind": KIND_PROOF, "ordinal": None,
                   "source": {**facts["source"],
                              "negativeBlockSha256": chosen_neg.jobs[target]["rawSha256"],
                              "negativeTransactionSha256": _hash_sha256(chosen_raw[tx_start:tx_stop]).hexdigest(),
                              "mutatedOffset": proof_offset},
                   "independent": {"proofVerified": False, "originalProofVerified": True, "bindingVerified": True,
                                   "verifiedSpends": all_spends, "mutatedField": "proof",
                                   "offset": proof_offset, "xor": chosen_mask, "sighash": digest,
                                   "sighashUnchanged": True,
                                   "originalProofSha256": _hash_sha256(bytes.fromhex(obs["proof"])).hexdigest(),
                                   "negativeProofSha256": _hash_sha256(bytes.fromhex(neg_obs["proof"])).hexdigest(),
                                   "witnessExecutableSha256": witness_sha}},
            original=original, negative=chosen_neg, target=target,
        ))

        # 2b. Existing V6 wrong-anchor cases (V6 keeps sighash unchanged, so all spend + binding
        #     signatures remain valid while the instance anchor disagrees with the proof).
        anchor_case = f"{base_name}/wrong-anchor"
        if obs["format"] == 6 and anchor_case in direct_by_case:
            direct = direct_by_case[anchor_case]
            anchor_offset = spans["anchor"][0]
            anchor_raw = (original.raw[:anchor_offset]
                          + bytes([original.raw[anchor_offset] ^ 1])
                          + original.raw[anchor_offset + 1:])
            anchor_neg = _candidate(anchor_raw, profile, height)
            anchor_tx_sha = _hash_sha256(anchor_raw[tx_start:tx_stop]).hexdigest()
            _strict_equal(anchor_tx_sha, direct["rawSha256"], f"{anchor_case} transaction sha256")
            _strict_equal(anchor_offset - tx_start, direct["offset"], f"{anchor_case} anchor offset")
            _strict_equal([direct["directRejected"], direct["itemAccepted"], direct["digest"]],
                          ["aggregate-proof", False, digest], f"{anchor_case} direct proof witness")
            anchor_obs = anchor_neg.bundles[target].observation
            require(anchor_obs["sighash"] == digest and anchor_obs["proof"] == obs["proof"]
                    and anchor_obs["anchor"] != obs["anchor"],
                    f"{anchor_case} altered digest or proof")
            require(all(a["instance"][0] != b["instance"][0] and a["instance"][1:] == b["instance"][1:]
                        for a, b in zip(obs["actions"], anchor_obs["actions"], strict=True)),
                    f"{anchor_case} changed non-anchor instance entries")
            require(_redpallas(anchor_obs["bindingKey"], _R, digest, anchor_obs["bindingSignature"]),
                    f"{anchor_case} invalidated binding signature")
            require([a["ordinal"] for a in anchor_obs["actions"]
                     if _redpallas(a["rk"], _G, digest, a["signature"])] == all_spends,
                    f"{anchor_case} invalidated spend signatures")
            proof_trials.append(_Trial(
                facts={**base_facts, "id": f"prepared/{anchor_case}", "kind": KIND_PROOF, "ordinal": None,
                       "source": {**facts["source"],
                                  "negativeBlockSha256": anchor_neg.jobs[target]["rawSha256"],
                                  "negativeTransactionSha256": anchor_tx_sha,
                                  "mutatedOffset": anchor_offset},
                       "independent": {"proofVerified": False, "originalProofVerified": True, "bindingVerified": True,
                                       "verifiedSpends": all_spends, "mutatedField": "anchor",
                                       "offset": anchor_offset, "xor": 1, "sighash": digest,
                                       "sighashUnchanged": True, "directRejected": "aggregate-proof",
                                       "originalAnchor": obs["anchor"], "negativeAnchor": anchor_obs["anchor"],
                                       "witnessExecutableSha256": witness_sha}},
                original=original, negative=anchor_neg, target=target,
            ))

        # 3. Invalid binding signature (bindingSig[32] ^= 1; leaves sighash, proof,
        #    and every spend signature unchanged and valid).
        bs_start, _ = spans["bindingSignature"]
        bs_offset = bs_start + 32
        bs_raw = (original.raw[:bs_offset]
                  + bytes([original.raw[bs_offset] ^ 1])
                  + original.raw[bs_offset + 1:])
        bs_neg = _candidate(bs_raw, profile, height)
        bs_tx_sha = _hash_sha256(bs_raw[tx_start:tx_stop]).hexdigest()
        binding_case = f"{base_name}/wrong-binding-signature"
        if binding_case in direct_by_case:
            direct = direct_by_case[binding_case]
            _strict_equal(bs_tx_sha, direct["rawSha256"], f"{binding_case} transaction sha256")
            _strict_equal(bs_offset - tx_start, direct["offset"], f"{binding_case} binding signature offset")
            _strict_equal([direct["directRejected"], direct["itemAccepted"], direct["digest"]],
                          ["binding-authorization", False, digest], f"{binding_case} direct binding witness")
        bs_obs = bs_neg.bundles[target].observation
        _strict_equal(bs_obs, {**obs, "bindingSignature": bs_obs["bindingSignature"]},
                      f"{base_name} binding-only observation delta")
        require(bs_obs["sighash"] == digest and bs_obs["proof"] == obs["proof"]
                and bs_obs["bindingSignature"] != obs["bindingSignature"],
                f"{base_name} wrong-binding changed digest or proof")
        require(not _redpallas(bs_obs["bindingKey"], _R, digest, bs_obs["bindingSignature"]),
                f"{base_name} wrong-binding signature unexpectedly verified")
        require([a["ordinal"] for a in bs_obs["actions"]
                 if _redpallas(a["rk"], _G, digest, a["signature"])] == all_spends,
                f"{base_name} wrong-binding invalidated spend signatures")
        _strict_equal([b.observation for i, b in enumerate(bs_neg.bundles) if i != target],
                      [b.observation for i, b in enumerate(original.bundles) if i != target],
                      f"{base_name} wrong-binding altered sibling pool")
        _strict_equal(bs_neg.jobs, [{**job, "rawSha256": bs_neg.jobs[target]["rawSha256"]}
                                    for job in original.jobs], f"{base_name} wrong-binding job identities")
        binding_trials.append(_Trial(
            facts={**base_facts, "id": f"prepared/{binding_case}", "kind": KIND_BINDING, "ordinal": None,
                   "source": {**facts["source"],
                              "negativeBlockSha256": bs_neg.jobs[target]["rawSha256"],
                              "negativeTransactionSha256": bs_tx_sha,
                              "mutatedOffset": bs_offset},
                   "independent": {"proofVerified": True, "bindingVerified": False,
                                   "verifiedSpends": all_spends, "mutatedField": "bindingSignature",
                                   "offset": bs_offset, "xor": 1, "sighash": digest,
                                   "sighashUnchanged": True, "bindingKey": obs["bindingKey"],
                                   "originalBindingSignature": obs["bindingSignature"],
                                   "negativeBindingSignature": bs_obs["bindingSignature"],
                                   "witnessExecutableSha256": witness_sha}},
            original=original, negative=bs_neg, target=target,
        ))
    return spend_trials, [*positive_trials, *proof_trials, *binding_trials]


def _flex_execute(native, jobs: list[dict], expected: list, *, accept: bool):
    """One native exchange whose single receipt may legitimately accept or refuse."""
    from orchard_action_reference import match_receipts

    response, frame = native.call({**_SCHEMA, "command": "execute", "jobs": jobs})
    receipts = response.get("receipts")
    require(response.get("outcome") == "ok" and isinstance(receipts, list) and len(receipts) == len(jobs),
            "exchange did not echo the complete ordered schedule")
    _strict_equal([row.get("job") for row in receipts], jobs, "exchange exact job echoes")
    match_receipts(expected, receipts,
                   invalid_action=None if accept else (expected[0].job["txIndex"], expected[0].observation["pool"]))
    native.jobs_submitted += len(jobs)
    native.receipts_observed += len(receipts)
    return receipts, frame


def _sibling_pools(native, negative, target: int) -> dict | None:
    """Acceptance of every unaffected pool under the negative source, retaining full frame/receipts."""
    from orchard_action_prepared import _authorization

    sibling_jobs = negative.jobs[:target] + negative.jobs[target + 1:]
    if not sibling_jobs:
        return None
    bundles = negative.bundles[:target] + negative.bundles[target + 1:]
    receipts, frame = _execute(native, sibling_jobs, bundles)
    sibling = {
        "ok": [row["ok"] for row in receipts],
        "codes": [row["code"] for row in receipts],
        "pools": [row["actionAuthorization"]["pool"] for row in receipts],
        "authorization": _authorization(receipts, frame),
    }
    _strict_equal(sibling["ok"], [True] * len(receipts), "unaffected pool acceptance under the negative source")
    return sibling


def _walk(native, facts: dict, original, negative, target: int, *, program: str, operator: str,
          action_count: int) -> dict:
    """Positive, optional negative, unaffected pool, and retry under one trial."""
    from orchard_action_prepared import _authorization

    kind = facts.get("kind", KIND_SPEND)
    label = facts["id"]
    initial = _project(native, original, facts)
    baseline, first = _execute(native, original.jobs, original.bundles)
    if kind == KIND_POSITIVE:
        restored = _project(native, original, facts)
        retry, last = _execute(native, original.jobs, original.bundles)
        _strict_equal(retry, baseline, f"{label} same-program healthy retry")
        [verdict] = [row for row in baseline if row["job"] == original.jobs[target]]
        sibling_rows = [row for index, row in enumerate(baseline) if index != target]
        sibling = None if not sibling_rows else {
            "ok": [row["ok"] for row in sibling_rows],
            "codes": [row["code"] for row in sibling_rows],
            "pools": [row["actionAuthorization"]["pool"] for row in sibling_rows],
            "authorization": _authorization(sibling_rows, first),
        }
        return {
            "route": {"positive": {"projection": initial, "authorization": _authorization(baseline, first)},
                      "negative": None,
                      "retry": {"projection": restored, "authorization": _authorization(retry, last)}},
            "verdict": {"ok": verdict["ok"], "code": verdict["code"],
                        "actionAuthorization": verdict["actionAuthorization"]},
            "sibling": sibling,
        }

    omitted = _omitted_for(operator, action_count)
    corrupted = facts.get("ordinal")
    changed = _project(native, negative, facts)
    if kind == KIND_SPEND and program != BASELINE:
        refused, bad = _flex_execute(native, [negative.jobs[target]], [negative.bundles[target]],
                                     accept=corrupted == omitted)
    else:
        refused, bad = _execute(native, [negative.jobs[target]], [negative.bundles[target]],
                                invalid=(facts["transactionIndex"], facts["pool"]))
    sibling = _sibling_pools(native, negative, target)
    restored = _project(native, original, facts)
    retry, last = _execute(native, original.jobs, original.bundles)
    _strict_equal(retry, baseline, f"{label} same-program healthy retry")
    [verdict] = [row for row in refused if row["job"] == negative.jobs[target]]
    return {"route": {"positive": {"projection": initial, "authorization": _authorization(baseline, first)},
                      "negative": {"projection": changed, "authorization": _authorization(refused, bad),
                                   "otherPools": None if sibling is None else sibling["authorization"]},
                      "retry": {"projection": restored, "authorization": _authorization(retry, last)}},
            "verdict": {"ok": verdict["ok"], "code": verdict["code"],
                        "actionAuthorization": verdict["actionAuthorization"]},
            "sibling": sibling}


def _session_label(base: str, attempt: int) -> str:
    return base if attempt == 0 else f"{base}-resume{attempt}"


def _classify(program: str, verdict_ok: bool, code: str, pool: str, corrupted: int | None, omitted: int | None,
              tier_hint: str | None = None, *, kind: str | None = None) -> str:
    """Outcome tier from the executed rule and actual verdict, never an unchecked hint."""
    resolved_kind = kind
    if resolved_kind is None:
        if tier_hint == POSITIVE_TIER:
            resolved_kind = KIND_POSITIVE
        elif tier_hint == PROOF_TIER:
            resolved_kind = KIND_PROOF
        elif tier_hint == BINDING_TIER:
            resolved_kind = KIND_BINDING
        else:
            resolved_kind = KIND_SPEND

    if resolved_kind == KIND_POSITIVE:
        require(verdict_ok and code == "ok", f"valid counterpart was refused with {code}")
        return POSITIVE_TIER
    if resolved_kind == KIND_PROOF:
        require(not verdict_ok and code == pool, f"proof-invalid negative was accepted or misclassified: ok={verdict_ok} code={code}")
        return PROOF_TIER
    if resolved_kind == KIND_BINDING:
        require(not verdict_ok and code == pool, f"binding-invalid negative was accepted or misclassified: ok={verdict_ok} code={code}")
        return BINDING_TIER
    require(corrupted is not None and omitted is not None, "spend-signature classification needs ordinals")
    if program == BASELINE:
        require(not verdict_ok and code == pool, f"baseline spend-signature negative was accepted: code={code}")
        return RETAINED_TIER
    if corrupted == omitted:
        require(verdict_ok and code == "ok", f"omitted-check negative was refused with {code}")
        return OMITTED_TIER
    require(not verdict_ok and code == pool, "retained-check negative was accepted")
    return RETAINED_TIER


def _mutate(name: str, row: dict) -> dict:
    """One semantic binding change per control, keeping every other field."""
    if name == "wrong-pool":
        return row | {"pool": "ironwood"}
    if name == "wrong-corrupted-ordinal":
        return row | {"corruptedOrdinal": (row["corruptedOrdinal"] + 1) % 2}
    if name == "wrong-omitted-slot":
        return row | {"omittedSlot": (row["omittedSlot"] + 1) % 2}
    if name == "wrong-tier-renamed-refusal":
        return row | {"receiptLevel": "source-association"}
    if name == "wrong-accepted-tier":
        flipped = RETAINED_TIER if row["receiptLevel"] == OMITTED_TIER else OMITTED_TIER
        return row | {"receiptLevel": flipped}
    if name == "wrong-program":
        programs = row["programSha256"]
        keys = sorted(programs)
        return row | {"programSha256": {keys[0]: programs[keys[1]], keys[1]: programs[keys[0]]}}
    if name == "wrong-operator":
        return row | {"operator": FIRST if row["operator"] == FINAL else FINAL}
    raise QualificationError(f"unknown semantic control: {name}")


SEMANTIC_CONTROLS = ("wrong-pool", "wrong-corrupted-ordinal", "wrong-omitted-slot", "wrong-tier-renamed-refusal",
                     "wrong-accepted-tier", "wrong-program", "wrong-operator")
INVENTORY_CONTROLS = ("duplicate", "missing")


def _misattribution_controls(complete: list[dict], programs: dict) -> list[dict]:
    """Same-count semantic substitutions and distinct inventory deviations."""
    frozen = {row["id"]: row for row in complete}
    target_index = next((i for i, row in enumerate(complete) if row.get("corruptedOrdinal") is not None), 0)
    observations = []
    for name in SEMANTIC_CONTROLS:
        rows = list(complete)
        rows[target_index] = _mutate(name, rows[target_index])
        try:
            _omission_inventory(rows, frozen)
        except QualificationError as error:
            observations.append({"case": name, "tier": "evidence-consumer", "rejected": True, "reason": str(error)})
        else:
            raise QualificationError(f"omission misattribution control escaped: {name}")
    for name, rows in (("duplicate", [complete[0], complete[0], *complete[1:]]),
                       ("missing", complete[1:])):
        try:
            _omission_inventory(rows, frozen)
        except QualificationError as error:
            observations.append({"case": name, "tier": "inventory", "rejected": True, "reason": str(error)})
        else:
            raise QualificationError(f"omission inventory control escaped: {name}")
    return observations


def _weak_checker_detector(complete: list[dict]) -> list[dict]:
    """A checker that drops content validation must not earn the semantic controls."""
    frozen = {row["id"]: row for row in complete}
    target_index = next((i for i, row in enumerate(complete) if row.get("corruptedOrdinal") is not None), 0)

    def ids_only(rows, expected):
        _strict_equal([row.get("id") for row in rows], list(frozen), "ids-only inventory")

    detections = []
    for name in SEMANTIC_CONTROLS:
        rows = list(complete)
        rows[target_index] = _mutate(name, rows[target_index])
        detected = False
        try:
            ids_only(rows, frozen)
        except QualificationError:
            detected = True
        detections.append({"case": name, "checker": "ids-only",
                           "mutationPassedWeakChecker": not detected})
    require(all(row["mutationPassedWeakChecker"] for row in detections),
            "the ids-only checker rejected at least one same-inventory semantic control")
    return detections


def _omission_inventory(rows: list[dict], frozen: dict[str, dict]) -> None:
    _strict_equal([row.get("id") for row in rows], list(frozen),
                  "omission case inventory")
    for row in rows:
        identifier = row.get("id")
        require(identifier in frozen, f"{identifier}: unexpected omission case")
        _strict_equal(row, frozen[identifier], f"{identifier} frozen omission binding")


def _validate_matrix(rows: list[dict], operators: tuple[str, ...] = OPERATORS) -> None:
    """Require each omission operator to cover all verdict tiers and mixed-pool cases."""
    require(bool(rows), "omission matrix cannot be empty")
    seen_ids = set()
    for row in rows:
        identifier = row.get("id")
        require(identifier not in seen_ids, f"duplicate omission row: {identifier}")
        seen_ids.add(identifier)
        tier = row.get("receiptLevel")
        require(tier in TIERS, f"{identifier}: unknown tier {tier}")
        ind = row.get("independentSignatures", {})
        if tier in (OMITTED_TIER, RETAINED_TIER):
            require(row.get("kind", KIND_SPEND) == KIND_SPEND,
                    f"{identifier}: non-spend trial cannot hold tier {tier}")
            require(ind.get("proofVerified") is True and ind.get("bindingVerified") is True,
                    f"{identifier}: spend-signature separation lacks verified proof/binding")
        elif tier == PROOF_TIER:
            require(row.get("kind") == KIND_PROOF, f"{identifier}: wrong kind for proof-rejection")
            require(ind.get("sighashUnchanged") is True and ind.get("proofVerified") is False
                    and ind.get("bindingVerified") is True,
                    f"{identifier}: proof-rejection did not isolate the proof check")
            require(row.get("baselineOutcome", {}).get("ok") is False and row.get("mutantOutcome", {}).get("ok") is False,
                    f"{identifier}: proof-rejection requires baseline and mutant refusal")
        elif tier == BINDING_TIER:
            require(row.get("kind") == KIND_BINDING, f"{identifier}: wrong kind for binding-rejection")
            require(ind.get("sighashUnchanged") is True and ind.get("proofVerified") is True
                    and ind.get("bindingVerified") is False,
                    f"{identifier}: binding-rejection did not isolate the binding signature")
            require(row.get("baselineOutcome", {}).get("ok") is False and row.get("mutantOutcome", {}).get("ok") is False,
                    f"{identifier}: binding-rejection requires baseline and mutant refusal")
        elif tier == POSITIVE_TIER:
            require(row.get("kind") == KIND_POSITIVE, f"{identifier}: wrong kind for positive acceptance")
            require(ind.get("proofVerified") is True and ind.get("bindingVerified") is True,
                    f"{identifier}: positive counterpart lacks verified proof/binding")
            require(row.get("baselineOutcome", {}).get("ok") is True and row.get("mutantOutcome", {}).get("ok") is True,
                    f"{identifier}: positive counterpart must pass on baseline and mutant")
        if row.get("multiPool"):
            sib = row.get("siblingPools")
            require(isinstance(sib, dict) and sib.get("ok") == [True] * len(sib.get("codes", []))
                    and bool(sib.get("codes")),
                    f"{identifier}: mixed-pool case lacks non-null sibling pool acceptance")

    for operator in operators:
        op_rows = [row for row in rows if row.get("operator") == operator]
        for tier in sorted(TIERS):
            require(any(row["receiptLevel"] == tier for row in op_rows),
                    f"omission operator {operator} has zero {tier} observations")
        require(any(row["receiptLevel"] == PROOF_TIER and row.get("format") == 5 for row in op_rows)
                and any(row["receiptLevel"] == PROOF_TIER and row.get("format") == 6 for row in op_rows),
                f"omission operator {operator} proof-rejection must cover both V5 and V6")
        require(any(row["receiptLevel"] == BINDING_TIER and row.get("format") == 5 for row in op_rows)
                and any(row["receiptLevel"] == BINDING_TIER and row.get("format") == 6 for row in op_rows),
                f"omission operator {operator} binding-rejection must cover both V5 and V6")
    final_rows = [row for row in rows if row.get("operator") == FINAL]
    if final_rows:
        require(any(row["receiptLevel"] == OMITTED_TIER and row.get("multiAction") and row["omittedSlot"] > 0
                    for row in final_rows),
                "final operator must verify omitted acceptance on a multi-Action later slot")


def _matrix_controls(complete: list[dict]) -> list[dict]:
    """Verify matrix enforcement refuses missing proof/binding/positive classes and mislabeled separators."""
    observations = []
    challenges = [
        ("missing-proof-class", lambda rows: [r for r in rows if r["receiptLevel"] != PROOF_TIER]),
        ("missing-binding-class", lambda rows: [r for r in rows if r["receiptLevel"] != BINDING_TIER]),
        ("missing-positive-class", lambda rows: [r for r in rows if r["receiptLevel"] != POSITIVE_TIER]),
        ("wrong-proof-binding-swap", lambda rows: [
            ({**r, "receiptLevel": BINDING_TIER} if r["receiptLevel"] == PROOF_TIER else r) for r in rows]),
        ("invalid-context-as-proof", lambda rows: [
            ({**r, "independentSignatures": {**r["independentSignatures"], "sighashUnchanged": False}}
             if r["receiptLevel"] == PROOF_TIER else r) for r in rows]),
        ("spend-negative-as-proof", lambda rows: [
            ({**r, "receiptLevel": PROOF_TIER} if r["receiptLevel"] == RETAINED_TIER else r) for r in rows]),
        ("missing-mixed-sibling", lambda rows: [
            ({**r, "siblingPools": None} if r.get("multiPool") else r) for r in rows]),
    ]
    for name, mutate in challenges:
        altered = mutate(complete)
        try:
            _validate_matrix(altered)
        except QualificationError as error:
            observations.append({"case": name, "tier": "matrix-gate", "rejected": True, "reason": str(error)})
        else:
            raise QualificationError(f"omission matrix control escaped: {name}")
    return observations


def label_of_operator(program: str) -> str:
    return BASELINE if program == BASELINE else MUTANT


class _OmissionReplay:
    """Replay complete adjacent pairs from one native omission session capture."""

    def __init__(self, capture: SessionCapture, session_label: str):
        self.capture = capture
        self.session_label = session_label
        self.calls = Counter()
        self.sequence = 1
        self.jobs_submitted = self.receipts_observed = 0

    def call(self, request: dict) -> tuple[dict, dict]:
        call = (self.sequence + 1) // 2
        sent, received, (req, res) = self.capture.exchange(self.sequence)
        _strict_equal(sent, _encoded(request), f"{self.session_label} replay call {call} {request['command']} request")
        reply, = records(received)
        _strict_equal(reply.get("schemaVersion"), _SCHEMA["schemaVersion"],
                      f"{self.session_label} replay call {call} schema")
        self.sequence += 2
        self.calls[request["command"]] += 1
        return reply, {
            "session": self.session_label, "call": call, "responseFrames": 1,
            "request": {"offset": req["offset"], "bytes": len(sent), "sha256": _hash_sha256(sent).hexdigest()},
            "response": {"offset": res["offset"], "bytes": len(received), "sha256": _hash_sha256(received).hexdigest()},
        }

    def close(self, invocation: dict) -> None:
        reply, _ = self.call({**_SCHEMA, "command": "close"})
        _strict_equal(reply, {**_SCHEMA, "outcome": "closed"}, f"{self.session_label} retained close reply")
        require(self.sequence == len(self.capture.frames) + 1,
                f"{self.session_label} retained stream has unconsumed frames")
        for field in ("requests", "replies"):
            _strict_equal(dict(self.calls), invocation[field], f"{self.session_label} retained {field}")
        _strict_equal([self.jobs_submitted, self.receipts_observed],
                      [invocation["jobsSubmitted"], invocation["receiptsObserved"]],
                      f"{self.session_label} retained job accounting")


def _checked_file(path: Path, seal: dict, label: str) -> Path:
    require(path.is_file() and not path.is_symlink(), f"{label} capture missing regular file: {path.name}")
    _strict_equal(_file_fields(identity(path)), seal, f"{label} capture file {path.name}")
    return path


def _session_files(label: str) -> dict[str, str]:
    return {"stdin": f"{label}.stdin.raw", "stdout": f"{label}.stdout.raw",
            "stderr": f"{label}.stderr.raw", "frames": f"{label}.frames.jsonl"}


def _open_omission_capture(session_dir: Path, seal: dict, *, label: str) -> tuple[dict, _OmissionReplay]:
    path = _checked_file(session_dir / _MANIFEST, seal, label)
    manifest = _strict_load(path.read_text(encoding="utf-8"), f"{label} capture manifest")
    require(type(manifest) is dict, f"{label} capture manifest must be an object")
    _strict_equal([manifest.get(k) for k in ("schemaVersion", "session", "captureStatus")],
                  [1, label, "closed"], f"{label} closed session identity")
    _strict_equal(manifest.get("providerStarts"), 1, f"{label} provider start count")
    expected_files = _session_files(label)
    _strict_equal(sorted(manifest.get("streams", {})), sorted(expected_files), f"{label} stream inventory")
    paths = {}
    for key, name in expected_files.items():
        file_entry = manifest["streams"][key]
        _strict_equal(file_entry.get("file"), name, f"{label} {key} filename")
        paths[key] = _checked_file(session_dir / name, _file_fields(file_entry), label)
    return manifest, _OmissionReplay(SessionCapture(paths["stdin"], paths["stdout"], paths["frames"]), label)


def _replay_session(session_dir: Path, seal: dict, *, label: str, program_name: str, expected_role: str,
                    expected_operator: str | None, expected_program: dict, shipping_provider: dict,
                    expected_authority: dict, plan: list[_Trial],
                    captured_routes: dict[str, dict] | None = None) -> tuple[dict, dict[str, dict]]:
    """Reopen and replay one native omission session after cleanup before awarding evidence."""
    manifest, replay = _open_omission_capture(session_dir, seal, label=label)
    _strict_equal(manifest.get("role"), expected_role, f"{label} manifest role")
    _strict_equal(manifest.get("operator"), expected_operator, f"{label} manifest operator")
    _strict_equal(_file_fields(manifest["executedProgram"]), _file_fields(expected_program),
                  f"{label} manifest executedProgram")
    _strict_equal(manifest.get("shippingProvider"), _file_fields(shipping_provider),
                  f"{label} manifest shippingProvider")
    _strict_equal(manifest.get("authority"), expected_authority, f"{label} manifest authority")

    _hello(replay, expected_authority["profileSha256"], expected_authority["zebraRevision"])
    replayed_routes: dict[str, dict] = {}
    operator_rule = expected_operator or FIRST
    for trial in plan:
        record = _walk(replay, trial.facts, trial.original, trial.negative, trial.target,
                       program=program_name, operator=operator_rule,
                       action_count=len(trial.negative.bundles[trial.target].observation["actions"]))
        if captured_routes is not None:
            _strict_equal(record, captured_routes[trial.id], f"{label} replay disagrees with capture for {trial.id}")
        replayed_routes[trial.id] = record
    replay.close(manifest)

    expected_projects = sum(2 if t.kind == KIND_POSITIVE else 3 for t in plan)
    expected_executes = sum((2 if t.kind == KIND_POSITIVE else 3 + int(len(t.negative.bundles) > 1)) for t in plan)
    expected_jobs = sum(
        (2 * len(t.original.jobs)) if t.kind == KIND_POSITIVE
        else (2 * len(t.original.jobs) + len(t.negative.jobs))
        for t in plan
    )
    expected_calls = {"hello": 1, "project": expected_projects, "execute": expected_executes, "close": 1}
    _strict_equal(dict(replay.calls), expected_calls, f"{label} replayed call inventory")
    _strict_equal([replay.jobs_submitted, replay.receipts_observed], [expected_jobs, expected_jobs],
                  f"{label} replayed job accounting")
    _strict_equal(manifest.get("caseWalks"), len(plan), f"{label} caseWalks accounting")
    return manifest, replayed_routes


def run(root: Path, output: Path, captured, stage: "_Stage", profile_path: Path, artifacts: list) -> tuple[dict, list[dict], list[dict]]:
    """Run both operators through baseline and mutant; clean up; award evidence only after disk replay."""
    _slots(captured.report)
    commands: list[dict] = []
    profile_path = Path(profile_path)
    profile = profile_path.read_bytes()
    authorities, prefix, prefix_id = _authority(stage, profile_path)
    provider = authorities["executables"]["canopy"]
    _strict_equal(_file_fields(provider), captured.invocation["provider"], "omission baseline provider seal")

    spend_trials, unchanged_trials = _build_trial_catalog(captured, profile)
    plans: dict[str, list[_Trial]] = {
        FIRST: [*spend_trials, *unchanged_trials],
        FINAL: [
            *[t for t in spend_trials
              if len(t.original.bundles) > 1 and t.original.bundles[t.target].observation["revision"] == "postNu63"],
            *unchanged_trials,
        ],
    }
    baseline_plan: list[_Trial] = []
    seen_ids: set[str] = set()
    for operator in OPERATORS:
        for trial in plans[operator]:
            if trial.id not in seen_ids:
                seen_ids.add(trial.id)
                baseline_plan.append(trial)

    common_authority = {
        key: captured.invocation[key]
        for key in ("profileId", "profileSha256", "prefixSha256", "contractSha256",
                    "sourceSha256", "zebraRevision", "cargoLockSha256", "witnessSourceSha256")
    }

    mutants: dict[str, dict] = {}
    session_specs: dict[str, dict] = {}
    captured_routes: dict[str, dict[str, dict]] = {}
    session_seals: dict[str, dict] = {}
    session_dirs: dict[str, Path] = {}

    with TemporaryDirectory(prefix="omission-exec-", dir=output) as exec_dir_str:
        exec_dir = Path(exec_dir_str)
        try:
            mutants = _build_mutants(root, output, exec_dir, commands, artifacts)
            for mutant in mutants.values():
                mutant["_label"] = MUTANT

            session_specs = {
                BASELINE: {
                    "label": BASELINE, "role": "baseline", "operator": None,
                    "program": {"path": provider["path"], **_file_fields(provider), "name": Path(provider["path"]).name},
                    "plan": baseline_plan,
                },
                **{
                    f"MUTANT:{operator}": {
                        "label": f"omission-mutant-{operator}", "role": "mutant", "operator": operator,
                        "program": mutants[operator]["mutantExecutable"],
                        "plan": plans[operator],
                    }
                    for operator in OPERATORS
                },
            }

            for program_name, spec in session_specs.items():
                sealer = _OperatorRoutes(
                    program_name, spec["operator"], spec["label"], spec["role"],
                    spec["program"], provider, common_authority, spec["plan"],
                    captured, root, output, profile_path, prefix, authorities, artifacts,
                )
                captured_routes[program_name] = sealer.routes
                session_seals[program_name] = sealer.manifest_seal
                session_dirs[program_name] = sealer.session_dir
        finally:
            for leftover in output.glob("omission-mutant-*"):
                if leftover.is_file() or leftover.is_symlink():
                    leftover.unlink()

    # Post-cleanup boundary: transient mutant executables and build dirs must be gone before replay.
    require(list(output.glob("omission-mutant-*")) == [], "transient mutant executable survived cleanup")
    require(list(output.glob("omission-*")) == [], "temporary omission build directory survived cleanup")
    for operator in OPERATORS:
        exe_path = Path(mutants[operator]["mutantExecutable"]["path"])
        require(not exe_path.exists(), f"{operator}: transient mutant executable still exists after cleanup")

    # Replay all captured sessions strictly from disk after private/transient cleanup.
    replayed_manifests: dict[str, dict] = {}
    replayed_routes: dict[str, dict[str, dict]] = {}
    for program_name, spec in session_specs.items():
        manifest, routes = _replay_session(
            session_dirs[program_name], session_seals[program_name],
            label=spec["label"], program_name=program_name,
            expected_role=spec["role"], expected_operator=spec["operator"],
            expected_program=spec["program"], shipping_provider=provider,
            expected_authority=common_authority, plan=spec["plan"],
            captured_routes=captured_routes[program_name],
        )
        replayed_manifests[spec["label"]] = manifest
        replayed_routes[program_name] = routes

    rows = []
    for operator in OPERATORS:
        mutant = mutants[operator]
        for trial in plans[operator]:
            ident = trial.facts
            identifier = ident["id"]
            bundle = trial.negative.bundles[trial.target]
            count = len(bundle.observation["actions"])
            omitted = _omitted_for(operator, count)
            base_record = replayed_routes[BASELINE][identifier]
            mute_record = replayed_routes[f"MUTANT:{operator}"][identifier]
            base_verdict, mute_verdict = base_record["verdict"], mute_record["verdict"]
            corrupted = ident.get("ordinal")
            kind = trial.kind
            if kind == KIND_POSITIVE:
                _strict_equal([base_verdict["ok"], base_verdict["code"]], [True, "ok"],
                              f"{identifier} baseline positive verdict")
            else:
                _strict_equal([base_verdict["ok"]], [False], f"{identifier} baseline refusal verdict")
                _strict_equal([base_verdict["code"]], [ident["pool"]], f"{identifier} baseline refusal code")

            tier = _classify(MUTANT, mute_verdict["ok"], mute_verdict["code"], ident["pool"],
                             corrupted, omitted, kind=kind)
            if tier in (OMITTED_TIER, POSITIVE_TIER):
                _strict_equal(mute_verdict["actionAuthorization"], bundle.observation,
                              f"{identifier} accepted statement differs from bound source")
            else:
                _strict_equal([mute_verdict["code"]], [ident["pool"]],
                              f"{identifier} mutant refusal code")
                _strict_equal(mute_verdict["actionAuthorization"], bundle.observation,
                              f"{identifier} refused statement differs from bound source")

            multi_pool = len(trial.negative.bundles) > 1
            if multi_pool:
                require(base_record["sibling"] is not None and mute_record["sibling"] is not None,
                        f"{identifier}: missing mixed-pool sibling authorization")
                _strict_equal(mute_record["sibling"]["ok"], [True] * len(mute_record["sibling"]["codes"]),
                              f"{identifier} mutant sibling acceptance")
                _strict_equal(base_record["sibling"]["ok"], [True] * len(base_record["sibling"]["codes"]),
                              f"{identifier} baseline sibling acceptance")
                sibling_pools = {
                    "pools": mute_record["sibling"]["pools"],
                    "codes": mute_record["sibling"]["codes"],
                    "ok": mute_record["sibling"]["ok"],
                    "baseline": base_record["sibling"],
                    "mutant": mute_record["sibling"],
                }
            else:
                require(base_record["sibling"] is None and mute_record["sibling"] is None,
                        f"{identifier}: unexpected sibling on single-pool case")
                sibling_pools = None

            base_route_hash = canonical_hash(base_record["route"])
            mute_route_hash = canonical_hash(mute_record["route"])
            rows.append({
                "id": f"omission/{operator}/{identifier.split('/', 1)[1]}",
                "families": [FAMILY],
                "kind": kind,
                "receiptLevel": tier,
                "executions": 1,
                "operator": operator,
                "omittedSlot": omitted,
                "corruptedOrdinal": corrupted,
                "pool": ident["pool"],
                "format": ident["format"],
                "height": ident["height"],
                "transactionIndex": ident["transactionIndex"],
                "multiAction": count > 1,
                "multiPool": multi_pool,
                "programSha256": {BASELINE: provider["sha256"],
                                  f"mutant-{operator}": mutant["mutantExecutable"]["sha256"]},
                "negativeBlockSha256": ident["source"]["negativeBlockSha256"],
                "submittedJobSha256": canonical_hash(trial.negative.jobs[trial.target]),
                "baselineRouteSha256": base_route_hash,
                "mutantRouteSha256": mute_route_hash,
                "baselineOutcome": {"ok": base_verdict["ok"], "code": base_verdict["code"]},
                "mutantOutcome": {"ok": mute_verdict["ok"], "code": mute_verdict["code"]},
                "mutantActionInputSha256": canonical_hash(mute_verdict["actionAuthorization"]),
                "siblingPools": sibling_pools,
                "independentSignatures": ident["independent"],
            })

    complete = rows
    _validate_matrix(complete)
    programs_flat = {BASELINE: provider["sha256"],
                     "mutant": mutants[FIRST]["mutantExecutable"]["sha256"]}
    controls = [*_misattribution_controls(complete, programs_flat), *_matrix_controls(complete)]
    weak = _weak_checker_detector(complete)
    families = {FAMILY: len(complete), CONTROLS: len(controls) + len(weak)}

    accounting = {
        "logicalCases": len(complete),
        "operators": list(OPERATORS),
        "plans": {operator: len(plans[operator]) for operator in OPERATORS},
        "programs": [BASELINE, *(f"mutant-{operator}" for operator in OPERATORS)],
        "caseWalks": {label: manifest["caseWalks"] for label, manifest in replayed_manifests.items()},
        "nativeProviderStarts": sum(manifest["providerStarts"] for manifest in replayed_manifests.values()),
        "nativeFramedRequests": sum(sum(manifest["requests"].values()) for manifest in replayed_manifests.values()),
        "nativeFramedReplies": sum(sum(manifest["replies"].values()) for manifest in replayed_manifests.values()),
        "nativeExecuteRequests": sum(manifest["requests"]["execute"] for manifest in replayed_manifests.values()),
        "nativeExecuteReplies": sum(manifest["replies"]["execute"] for manifest in replayed_manifests.values()),
        "nativeJobsSubmitted": sum(manifest["jobsSubmitted"] for manifest in replayed_manifests.values()),
        "nativeReceiptsObserved": sum(manifest["receiptsObserved"] for manifest in replayed_manifests.values()),
        "omittedSlots": sorted({row["omittedSlot"] for row in complete}),
        "tiers": {tier: sum(1 for row in complete if row["receiptLevel"] == tier) for tier in sorted(TIERS)},
        "semanticFamilyHits": sum(families.values()),
    }

    def relative_ref(artifact: dict) -> dict:
        return _relative_artifact(Path(artifact["path"]), output, artifact)

    operator_summaries = {}
    for operator in OPERATORS:
        m = mutants[operator]
        operator_summaries[operator] = {
            "declaration": m["declaration"],
            "semanticFault": m["semanticFault"],
            "operator": m["operator"],
            "resolvedDependency": m["resolvedDependency"],
            "changes": m["changes"],
            "baselineDependencySha256": m["baselineDependencySha256"],
            "mutantDependencySha256": m["mutantDependencySha256"],
            "consumedCopySha256": m["consumedCopySha256"],
            "consumedCopyPostBuildSha256": m["consumedCopyPostBuildSha256"],
            "baselineLock": m["baselineLock"],
            "privateLock": m["privateLock"],
            "patchRetained": relative_ref(m["patchRetained"]),
            "cargoOverlayRetained": relative_ref(m["cargoOverlayRetained"]),
            "privateLockRetained": relative_ref(m["privateLockRetained"]),
            "buildLog_stdout": relative_ref(m["buildLog_stdout"]),
            "buildLog_stderr": relative_ref(m["buildLog_stderr"]),
            "provenanceManifest": relative_ref(m["provenanceManifest"]),
            "buildCommand": m["buildCommand"],
            "buildCommandRecord": m["buildCommandRecord"],
            "compilerArtifacts": m["compilerArtifacts"],
            "mutantExecutable": {k: v for k, v in m["mutantExecutable"].items() if k != "path"},
        }

    session_summaries = {
        spec["label"]: {
            "manifest": {"path": f"{FAMILY}/{spec['label']}/{_MANIFEST}", **session_seals[program_name]},
            "role": spec["role"],
            "operator": spec["operator"],
            "executedProgram": replayed_manifests[spec["label"]]["executedProgram"],
            "shippingProvider": replayed_manifests[spec["label"]]["shippingProvider"],
            "providerStarts": replayed_manifests[spec["label"]]["providerStarts"],
            "caseWalks": replayed_manifests[spec["label"]]["caseWalks"],
            "requests": replayed_manifests[spec["label"]]["requests"],
            "replies": replayed_manifests[spec["label"]]["replies"],
            "jobsSubmitted": replayed_manifests[spec["label"]]["jobsSubmitted"],
            "receiptsObserved": replayed_manifests[spec["label"]]["receiptsObserved"],
            "streams": {
                key: {"path": f"{FAMILY}/{spec['label']}/{val['file']}",
                      "bytes": val["bytes"], "sha256": val["sha256"]}
                for key, val in replayed_manifests[spec["label"]]["streams"].items()
            },
        }
        for program_name, spec in session_specs.items()
    }

    raw_tc = getattr(stage, "observation", {}).get("toolchains")
    portable_tc = None
    if isinstance(raw_tc, dict):
        portable_tc = {}
        for tk, tv in raw_tc.items():
            if tk == "pin" and isinstance(tv, dict):
                portable_tc[tk] = {"path": "toolchains.lock.toml",
                                   **{k: v for k, v in tv.items() if k != "path"}}
            elif tk == "clang" and isinstance(tv, str):
                portable_tc[tk] = "\n".join(line for line in tv.splitlines()
                                            if not line.startswith("InstalledDir:"))
            else:
                portable_tc[tk] = tv

    artifact = output / f"{FAMILY}.json"
    _dump(artifact, {
        "schemaVersion": 3,
        "scope": ("prepared-adapter native omission; oracle stays Reject for invalid inputs; "
                  "mutant acceptance is killed-mutant evidence, not protocol approval"),
        "oracle": "Reject",
        "nativeSpendOmissionAcceptanceExecuted": True,
        "toolchains": portable_tc,
        "operators": operator_summaries,
        "shippingProvider": {"name": Path(provider["path"]).name, **_file_fields(provider)},
        "sessions": session_summaries,
        "unitCheckerChallenge": weak,
        "families": families,
        "executionAccounting": accounting,
        "cases": complete,
        "controls": controls,
    })
    bound = identity(artifact)
    return families, [{"id": FAMILY, "cases": complete, "receipt": bound, "executions": len(complete),
                       "executionAccounting": accounting},
                      {"id": CONTROLS, "cases": [*controls, *weak], "executions": len(controls) + len(weak)}], [bound]


class _OperatorRoutes:
    """Bundle one omission session behind failure-safe capture and manifest registration."""

    def __init__(self, program_name: str, operator: str | None, label: str, role: str, program: dict,
                 provider: dict, common_authority: dict, plan: list[_Trial], captured, root: Path,
                 output: Path, profile_path: Path, prefix: Path, authorities: dict, artifacts: list):
        from historical_native_mutation import _provider_argv

        self.program_name = program_name
        self.operator = operator
        self.label = label
        self.routes: dict[str, dict] = {}
        self.session_dir = output / FAMILY / label
        self.session_dir.mkdir(parents=True, exist_ok=True)
        argv = _provider_argv(Path(program["path"]), profile_path, prefix, None)
        launches: list[dict] = []
        operator_rule = operator or FIRST
        try:
            with _session(root, self.session_dir, label, argv, launches,
                          index=self.session_dir / f"{label}.frames.jsonl") as native:
                _hello(native, authorities["profile"]["sha256"], authorities["zebraRevision"])
                for trial in plan:
                    record = _walk(native, trial.facts, trial.original, trial.negative, trial.target,
                                   program=program_name, operator=operator_rule,
                                   action_count=len(trial.negative.bundles[trial.target].observation["actions"]))
                    self.routes[trial.id] = record
        finally:
            streams = {}
            for key, name in _session_files(label).items():
                source = self.session_dir / name
                if source.is_file():
                    artifact = _register(source, artifacts)
                    streams[key] = {"file": name, **_file_fields(artifact)}
            manifest: dict = {
                "schemaVersion": 1,
                "session": label,
                "role": role,
                "operator": operator,
                "operators": list(OPERATORS) if role == "baseline" else [operator],
                "program": Path(argv[0]).name,
                "executedProgram": {"name": Path(argv[0]).name, **_file_fields(program)},
                "shippingProvider": _file_fields(provider),
                "authority": common_authority,
                "flags": ["--primitives", "--profile", "--prefix-index"],
                "argv": [
                    Path(argv[0]).name if index == 0 else (
                        Path(arg).relative_to(root).as_posix() if arg.startswith("/") and Path(arg).is_relative_to(root)
                        else Path(arg).name if arg.startswith("/") else arg
                    )
                    for index, arg in enumerate(argv)
                ],
                "captureStatus": "closed" if launches else "incomplete",
                "streams": streams,
            }
            if launches:
                launch, = launches
                _strict_equal(launch["command"], argv, f"{label} native invocation")
                for key in ("stdin", "stdout", "stderr"):
                    _strict_equal(_file_fields(launch[key]), _file_fields(streams[key]),
                                  f"{label} {key} at capture close")
                manifest.update(
                    providerStarts=len(launches),
                    pid=launch["pid"],
                    requests=launch["calls"],
                    replies=launch["replies"],
                    jobsSubmitted=launch["jobsSubmitted"],
                    receiptsObserved=launch["receiptsObserved"],
                    caseWalks=len(self.routes),
                )
            manifest_path = self.session_dir / _MANIFEST
            _dump(manifest_path, manifest)
            manifest_artifact = _register(manifest_path, artifacts)
            self.manifest = manifest
            self.manifest_seal = _file_fields(manifest_artifact)
