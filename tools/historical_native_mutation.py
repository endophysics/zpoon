"""Isolated native operators for original-job authorization and profile admission."""
from __future__ import annotations

import hashlib
import json
import os
from dataclasses import dataclass
from pathlib import Path
import shutil
import time
from typing import Any

from historical_policy import MAINNET_FUNDING_INITIALIZATIONS, MAINNET_PROFILE, check_mainnet_funding_initialization
from historical_mutation import Edit, InvalidMutation, frozen_paths, isolated_rust, run_bounded, unchanged
from observations import identity, sha256, source_closure
from qualification import ProcessDeadline, ProcessResourceLimit
from source_identity import verify_vendor


SOURCE = "crates/offline-native/src/historical/nu5_primitives.rs"


@dataclass(frozen=True)
class Experiment:
    id: str
    profile: str
    obligation: str
    height: int
    kind: int
    tx_index: int
    failure_code: str
    scope: str
    edit: Edit


V4 = Experiment(
    "native-v4-authorization-previous-branch", "configured-regtest-nu6",
    "obligation:nu6:deployment-and-branch-context", 281, 6, 2, "sapling", "genuine-configured-nu6-v4-sapling",
    Edit(SOURCE, "    fn sapling(", "            .sighash(upgrade, HashType::ALL, previous, None)\n",
         "            .sighash(\n"
         "                if transaction.tx_version() == TxVersion::V4 && upgrade == NetworkUpgrade::Nu6 {\n"
         "                    NetworkUpgrade::Nu5\n"
         "                } else {\n"
         "                    upgrade\n"
         "                },\n"
         "                HashType::ALL, previous, None,\n"
         "            )\n"),
)

ORCHARD_FIXED = Experiment(
    "native-nu62-orchard-constant-historical-key", "configured-regtest-nu62",
    "obligation:nu62:orchard-circuit", 412, 11, 0, "orchard", "genuine-configured-nu62-orchard",
    Edit(SOURCE, "    fn verify_action_bundle(",
         "            NetworkUpgrade::Nu6_2 => item.verify_single(&zebra_consensus::halo2::VERIFYING_KEY_NU6_2),\n",
         "            NetworkUpgrade::Nu6_2 => item.verify_single(&zebra_consensus::halo2::VERIFYING_KEY_PRE_NU6_2),\n"),
)

ORCHARD_POST = Experiment(
    "native-nu63-old-key-for-v5-orchard", "configured-regtest-nu63",
    "obligation:nu63:orchard-restrictions-and-post-circuit", 422, 11, 1, "orchard", "genuine-configured-nu63-v5-orchard",
    Edit(SOURCE, "    fn verify_action_bundle(",
         "                item.verify_single(&zebra_consensus::halo2::VERIFYING_KEY_NU6_3_ONWARD)\n",
         "                if transaction.tx_version() == TxVersion::V5 {\n"
         "                    item.verify_single(&zebra_consensus::halo2::VERIFYING_KEY_NU6_2)\n"
         "                } else {\n"
         "                    item.verify_single(&zebra_consensus::halo2::VERIFYING_KEY_NU6_3_ONWARD)\n"
         "                }\n"),
)

IRONWOOD_ANCHOR = Experiment(
    "native-nu63-ironwood-uses-orchard-anchor", "configured-regtest-nu63",
    "obligation:nu63:ironwood-separate-state-and-recovery-domain", 424, 15, 1, "ironwood", "genuine-configured-nu63-ironwood-anchor",
    Edit(SOURCE, "    fn verify_action_bundle(",
         "        let item = zebra_consensus::halo2::Item::new(bundle.clone(), sighash);\n",
         """        let target = match (pool, transaction.orchard_bundle()) {
            (ActionPool::Ironwood, Some(other)) => orchard::Bundle::try_from_parts(
                bundle.actions().clone(), *bundle.flags(), *bundle.value_balance(), *other.anchor(),
                bundle.authorization().clone(), bundle.bundle_version(),
            ).map_err(|error| format!("substituting Orchard anchor: {error}"))?,
            _ => bundle.clone(),
        };
        let item = zebra_consensus::halo2::Item::new(target, sighash);
"""),
)

IRONWOOD_FLAGS = Experiment(
    "native-nu63-ironwood-reverses-cross-address-input", "configured-regtest-nu63",
    "obligation:nu63:ironwood-separate-state-and-recovery-domain", 421, 15, 1, "ironwood",
    "genuine-configured-nu63-ironwood-cross-address-input",
    Edit(SOURCE, "    fn verify_action_bundle(",
         "        let item = zebra_consensus::halo2::Item::new(bundle.clone(), sighash);\n",
         """        let target = if matches!(pool, ActionPool::Ironwood) {
            let revision = bundle.bundle_version();
            let flags = orchard::bundle::Flags::from_byte(bundle.flag_byte() ^ 4, revision)
                .ok_or("Ironwood cross-address input cannot be reversed")?;
            orchard::Bundle::try_from_parts(
                bundle.actions().clone(), flags, *bundle.value_balance(), *bundle.anchor(),
                bundle.authorization().clone(), revision,
            ).map_err(|error| format!("reversing Ironwood cross-address input: {error}"))?
        } else {
            bundle.clone()
        };
        let item = zebra_consensus::halo2::Item::new(target, sighash);
"""),
)

IRONWOOD_RECOVERY = Experiment(
    "native-nu63-ironwood-recovers-in-orchard-domain", "configured-regtest-nu63",
    "obligation:nu63:coinbase-shape-and-ironwood-recovery", 420, 17, 0, "coinbase_recovery",
    "genuine-configured-nu63-ironwood-coinbase-recovery",
    Edit(SOURCE, "    fn ironwood_coinbase_recovery(",
         "                &orchard::note_encryption::IronwoodDomain::for_action(action),\n",
         "                &orchard::note_encryption::OrchardDomain::for_action(action),\n"),
)

NATIVE_EXPERIMENTS = (V4, ORCHARD_FIXED, ORCHARD_POST, IRONWOOD_ANCHOR, IRONWOOD_FLAGS, IRONWOOD_RECOVERY)

MAINNET_FUNDING_CAP = "native-mainnet-funding-old-cap"
MAINNET_FUNDING_CAP_EDIT = Edit(
    "crates/offline-native/src/historical/profile.rs", "fn validate_rewards(",
    "        .then(|| FIRST_UNSUPPORTED_UPGRADE.activation_height(network))\n",
    "        .then(|| NetworkUpgrade::Nu6_3.activation_height(network))\n",
)


def require(condition: bool, detail: str) -> None:
    if not condition:
        raise ValueError(detail)


def _json_lines(path: Path) -> list[dict]:
    rows = []
    with path.open("rb") as stream:
        for number, line in enumerate(stream, 1):
            require(line.endswith(b"\n") and not line.endswith(b"\r\n"), f"{path}: non-canonical line {number}")
            value = json.loads(line)
            require(isinstance(value, dict), f"{path}: line {number} is not an object")
            rows.append(value)
    require(rows, f"{path}: no records")
    return rows


def _stage_bound(stage: dict, path: Path, section: str, *, executable: bool = False) -> dict:
    actual = identity(path, executable=executable)
    records = stage.get(section)
    require(isinstance(records, list) and actual in records,
            f"fresh historical stage does not bind {path} in {section}")
    return actual


def _profile_digest(profile: Path, experiment: Experiment) -> str:
    with profile.open("rb") as stream:
        document = json.load(stream)
    require(document.get("profileId") == experiment.profile, f"native mutation requires {experiment.profile}")
    return sha256(profile)


def _index(corpus: Path, experiment: Experiment) -> tuple[dict, dict, Path]:
    prefix = corpus / "prefix.index.jsonl"
    rows = _json_lines(prefix)
    height = experiment.height
    at_height = [row for row in rows if row.get("height") == height]
    previous = [row for row in rows if row.get("height") == height - 1]
    require(len(at_height) == len(previous) == 1, f"corpus lacks the H{height - 1}/H{height} prefix records")
    row, parent = at_height[0], previous[0]
    require(set(row) == {"height", "blockHash", "rawSha256", "path"}, f"H{height} prefix record shape changed")
    require(row["path"] == f"blocks/{height:010d}.raw", f"H{height} prefix record selects a different raw block")
    raw = (corpus / row["path"]).resolve(strict=True)
    corpus_root = corpus.resolve(strict=True)
    require(raw.is_relative_to(corpus_root) and raw.is_file() and not raw.is_symlink(), f"H{height} raw block escapes the corpus")
    actual = identity(raw)
    require(actual["sha256"] == row["rawSha256"], f"H{height} raw bytes do not match the prefix index")
    require(isinstance(row["blockHash"], str) and isinstance(parent.get("blockHash"), str), f"invalid H{height} block identity")
    return row, parent, raw


def _event_receipt(events: Path, row: dict, parent: dict, profile_sha256: str, experiment: Experiment) -> dict:
    matches = []
    for event in _json_lines(events):
        if event.get("kind") != "block" or event.get("lane") != "primary" or event.get("height") != experiment.height:
            continue
        observation = event.get("acceptedLedgerObservation")
        if not isinstance(observation, dict):
            continue
        for receipt in observation.get("primitiveReceipts", ()):
            job = receipt.get("job") if isinstance(receipt, dict) else None
            if isinstance(job, dict) and job.get("kind") == experiment.kind and job.get("txIndex") == experiment.tx_index:
                matches.append(receipt)
    require(len(matches) == 1, f"fresh events do not bind one accepted H{experiment.height} kind-{experiment.kind} job")
    receipt = matches[0]
    job = receipt["job"]
    require(receipt.get("ok") is True and receipt.get("code") == "ok", "prerequisite native job was not successful")
    require(job.get("height") == experiment.height and job.get("kind") == experiment.kind
            and job.get("txIndex") == experiment.tx_index and job.get("joinSplitIndex") == 0
            and job.get("blockHash") == row["blockHash"]
            and job.get("parentHash") == parent["blockHash"] and job.get("rawSha256") == row["rawSha256"]
            and job.get("profileSha256") == profile_sha256 and job.get("previousOutputs") == []
            and job.get("sproutFrontier") == "" and job.get("saplingFrontier") == "" and job.get("sproutAnchorTrees") == [],
            "genuine job does not bind the exact accepted primitive context")
    return receipt


def _request_frames(wire: Path, frames: Path, raw: Path, expected: dict) -> tuple[bytes, bytes, bytes, dict]:
    """Select byte-for-byte original project/execute/close requests and bind their capture frames."""
    raw_hex = raw.read_bytes().hex()
    lines = wire.read_bytes().splitlines(keepends=True)
    parsed = []
    offset = 0
    for number, line in enumerate(lines, 1):
        require(line.endswith(b"\n") and not line.endswith(b"\r\n"), f"wire has non-canonical line {number}")
        value = json.loads(line[:-1])
        require(isinstance(value, dict), f"wire line {number} is not an object")
        parsed.append((offset, line, value))
        offset += len(line)
    project_execute = []
    for index, (_, line, request) in enumerate(parsed[:-1]):
        if request.get("command") != "project" or request.get("rawBlock") != raw_hex:
            continue
        _, execute_line, execute = parsed[index + 1]
        jobs = execute.get("jobs") if execute.get("command") == "execute" else None
        if isinstance(jobs, list) and jobs.count(expected["job"]) == 1:
            project_execute.append((line, execute_line, jobs))
    require(len(project_execute) == 1, "actual primitive wire lacks one adjacent project/execute exchange for the selected job")
    closes = [line for _, line, request in parsed if request == {"schemaVersion": 2, "command": "close"}]
    require(len(closes) == 1, "actual primitive wire lacks one canonical close frame")
    project, execute, jobs = project_execute[0]

    captured = _json_lines(frames)
    requested = {(frame.get("offset"), frame.get("bytes"), frame.get("sha256"))
                 for frame in captured if frame.get("direction") == "request"}
    for offset, line, _ in parsed:
        if line in (project, execute, closes[0]):
            payload = line[:-1]
            require((offset, len(payload), hashlib.sha256(payload).hexdigest()) in requested,
                    "actual primitive frame capture does not bind selected wire bytes")
    return project, execute, closes[0], {"requestCount": len(jobs), "targetIndex": jobs.index(expected["job"])}


def _provider_argv(program: Path, profile: Path, prefix: Path, fhs: Path | None) -> list[str]:
    command = [str(program), "--primitives", "--profile", str(profile), "--prefix-index", str(prefix)]
    if fhs is None:
        return command
    return ["unshare", "-Urn", "--", str(fhs), "-lc", 'exec "$@"', "historical-native-fhs", *command]


def _responses(path: Path, label: str) -> list[dict]:
    try:
        rows = _json_lines(path)
    except (OSError, json.JSONDecodeError, ValueError) as error:
        raise InvalidMutation(f"{label}: malformed native provider output: {error}") from error
    return rows


def _failure_receipt(expected: dict, experiment: Experiment) -> dict:
    return {
        "anchorTrace": [], "bindingSignatures": 0, "code": experiment.failure_code, "history": None, "job": expected["job"],
        "merkleRoot": "", "mutated": False, "ok": False, "proofs": 0, "recoveredOutputs": [],
        "saplingFrontier": "", "saplingRoot": "", "sigops": 0, "spendSignatures": 0,
        "sproutFrontier": "", "sproutRoot": "",
    }


def _execute_responses(responses: list[dict], expected: dict, experiment: Experiment) -> tuple[dict, dict]:
    require(len(responses) == 3 and responses[0].get("outcome") == "ok" and responses[1].get("outcome") == "ok"
            and responses[2] == {"schemaVersion": 2, "outcome": "closed"}, "provider did not complete selected primitive wire")
    block = responses[0].get("block")
    require(isinstance(block, dict) and block.get("rawSha256") == expected["job"]["rawSha256"],
            "provider project response did not bind the selected raw block")
    transactions = block.get("transactions")
    require(isinstance(transactions, list) and len(transactions) > experiment.tx_index,
            "provider projection omitted the target transaction")
    tx = transactions[experiment.tx_index]
    if experiment == V4:
        require(tx.get("version") == 4 and tx.get("consensusBranchId") is None and tx.get("authDigest") is None,
                "selected primitive is not a projected V4 transaction")
    elif experiment == ORCHARD_FIXED:
        orchard = tx.get("orchard")
        require(tx.get("version") == 5 and tx.get("consensusBranchId") == 0x5437F330
                and isinstance(orchard, dict) and len(orchard["actions"]) == 1 and orchard["proofLength"] == 4992,
                "selected NU6.2 activation job does not bind its canonical one-action fixed-circuit witness")
    elif experiment == ORCHARD_POST:
        orchard = tx.get("orchard")
        require(tx.get("version") == 5 and tx.get("consensusBranchId") == 0x37A5165B
                and isinstance(orchard, dict) and orchard["enableSpends"] and not orchard["enableCrossAddress"],
                "selected H422 job does not bind the restricted post-NU6.3 V5 bundle")
    elif experiment == IRONWOOD_ANCHOR:
        orchard, ironwood = tx.get("orchard"), tx.get("ironwood")
        require(tx.get("version") == 6 and tx.get("consensusBranchId") == 0x37A5165B
                and isinstance(orchard, dict) and isinstance(ironwood, dict)
                and len(orchard["actions"]) == 2 and len(ironwood["actions"]) == 1
                and orchard["anchor"] != ironwood["anchor"],
                "selected H424 job does not distinguish both raw anchors and action counts")
    elif experiment in (IRONWOOD_FLAGS, IRONWOOD_RECOVERY):
        ironwood = tx.get("ironwood")
        require(tx.get("version") == 6 and tx.get("consensusBranchId") == 0x37A5165B
                and tx.get("orchard") is None and isinstance(ironwood, dict)
                and len(ironwood["actions"]) == 1 and ironwood["enableCrossAddress"] is True
                and ironwood["enableSpends"] is (experiment == IRONWOOD_FLAGS),
                "selected Ironwood job does not distinguish the raw coinbase/spend or cross-address input")
        if experiment == IRONWOOD_RECOVERY:
            require(len(expected["recoveredOutputs"]) == 1 and expected["recoveredOutputs"][0]["plaintextVersion"] == 3,
                    "selected recovery job does not bind the valid Ironwood plaintext")
    receipts = responses[1].get("receipts")
    require(isinstance(receipts, list), "primitive execute response omitted receipts")
    matches = [(index, receipt) for index, receipt in enumerate(receipts)
               if isinstance(receipt, dict) and receipt.get("job") == expected["job"]]
    require(len(matches) == 1, "primitive response did not reach exactly one target native receipt")
    target_index, target = matches[0]
    return responses[0], {"receipts": receipts, "targetIndex": target_index, "target": target}


def _build_candidate(candidate: Path, target: Path, reference: Path, output: Path, commands: list[dict]) -> Path:
    require(not any(path.is_relative_to(other) for path, other in
                    ((target, candidate), (candidate, target), (reference, target))),
            "candidate Rust source, Cargo target, and baseline executable must be separate")
    cargo = os.environ.get("ZPOON_CARGO", "cargo")
    package = candidate / "crates/offline-native"
    release = target / "release"
    # Cargo may reuse registry dependencies, including the expensive bundled
    # RocksDB archive. Copy compilations into a private target, never symlink
    # or hard-link them, and remove the selected package before recompiling.
    release.mkdir(parents=True)
    for component in (".fingerprint", "build", "deps"):
        shutil.copytree(reference.parent / component, release / component)
    cargo_target = ["env", f"CARGO_TARGET_DIR={target}", cargo]
    run_bounded(package, output, "clean-candidate-package",
                [*cargo_target, "clean", "--release", "--package", "offline-native"],
                commands, seconds=60, memory_mib=4096)
    program = release / "historical-canopy-reference"
    argv = [*cargo_target, "build", "--offline", "--locked", "--release", "--bin", program.name,
            "--message-format=json-render-diagnostics"]
    _, stdout, status = run_bounded(package, output, "build-candidate", argv, commands,
                                   seconds=900, memory_mib=4096, check=False)
    if status != 0:
        raise InvalidMutation(f"candidate native executable did not build (exit {status})")
    artifacts = [item for item in _json_lines(stdout)
                 if item.get("reason") == "compiler-artifact" and item.get("executable") == str(program)]
    if len(artifacts) != 1 or artifacts[0].get("fresh") is not False or (
            artifacts[0]["target"]["src_path"] != str(package / "src/historical/main.rs")):
        raise InvalidMutation("Cargo did not compile the selected provider from mutated source")
    return program


def run_mainnet_funding_profile(root: Path, output: Path, stage: dict) -> dict:
    """Restore only the stale NU6.3 funding-equivalence end and replay frozen initialization requests."""
    output.mkdir()
    row = {"id": MAINNET_FUNDING_CAP, "domain": "funding", "class": "profile-validation",
           "obligation": "operation:upgrades:nu7-capability",
           "observationLevel": "production-profile-initialization", "commands": [],
           "scope": "Mainnet stale NU6.3 funding equivalence with frozen profile initialization requests; no raw block or cryptographic job"}
    started = time.monotonic()
    try:
        receipt, = [item for item in stage["evidence"] if Path(item["path"]).name == "mainnet-funding-initialization.json"]
        baseline = json.loads(Path(receipt["path"]).read_bytes())
        offered = _stage_bound(stage, root / MAINNET_PROFILE, "inputs")
        reference = _stage_bound(stage, Path(baseline["executable"]["path"]), "executables", executable=True)
        wire = Path(baseline["wire"]["path"])
        require(identity(Path(receipt["path"])) == receipt and reference == baseline["executable"]
                and baseline["wire"] == _stage_bound(stage, wire, "evidence")
                and baseline["cases"].keys() == MAINNET_FUNDING_INITIALIZATIONS.keys()
                and baseline["cases"]["selected-mainnet"]["input"] == offered,
                "stage did not bind the complete Mainnet primitive initialization inventory")
        frozen = [receipt, offered, reference, baseline["wire"]]
        for case, reason in MAINNET_FUNDING_INITIALIZATIONS.items():
            observed = baseline["cases"][case]
            profile, stdout = (Path(observed[key]["path"]) for key in ("input", "stdout"))
            require(observed["input"] == _stage_bound(stage, profile, "evidence")
                    and observed["stdout"] == _stage_bound(stage, stdout, "evidence")
                    and observed["exitCode"] == 0
                    and observed["responses"] == check_mainnet_funding_initialization(stdout, observed["input"], reason),
                    f"{case}: baseline did not execute the frozen profile admission")
            frozen.extend((observed["input"], observed["stdout"]))
        pin = json.loads((root / "requirements/vendor-zebra.json").read_bytes())
        verify_vendor(root, pin["revision"])
        row.update(baseline=baseline, baselineReceipt=receipt, candidate={})
        with isolated_rust(root, output, (MAINNET_FUNDING_CAP_EDIT,), row) as (candidate, target):
            mutant = _build_candidate(candidate, target, Path(reference["path"]), output, row["commands"])
            row["mutantExecutable"] = identity(mutant, executable=True)
            require(unchanged(frozen), "profile test inputs changed before the candidate ran")
            differences = []
            for case, reason in MAINNET_FUNDING_INITIALIZATIONS.items():
                baseline_case = baseline["cases"][case]
                profile = baseline_case["input"]
                argv = [str(mutant), "--primitives", "--profile", profile["path"]]
                _, stdout, status = run_bounded(root, output, case, argv, row["commands"], seconds=30,
                                                memory_mib=4096, check=False, stdin=wire)
                require(status == 0, f"{case}: profile mutant did not return protocol frames (exit {status})")
                responses = _responses(stdout, case)
                if responses != baseline_case["responses"]:
                    require(reason is not None, "profile mutant changed admission of the selected deployment")
                    check_mainnet_funding_initialization(stdout, profile, reason=None)
                    differences.append(case)
                row["candidate"][case] = {"stdout": identity(stdout), "responses": responses}
            require(unchanged([row["mutantExecutable"], *frozen]), "profile mutation inputs changed during execution")
        stale_scope = ["shorten-at-nu63", "shorten-interior-nu63",
                       "substitute-recipient-9", "substitute-recipient-10", "substitute-recipient-11"]
        require(not differences or differences == stale_scope, f"unexpected stale-NU6.3-cap outcomes: {differences}")
        row.update(outcome="behavioral-kill" if differences else "survived", incorrectlyAdmitted=differences)
    except (ValueError, KeyError, TypeError, OSError) as error:
        row.update(outcome=_disposition(error), diagnostic=str(error))
    row["elapsedSeconds"] = round(time.monotonic() - started, 3)
    report = output / "profile-validation-mutation.json"
    report.write_text(json.dumps(row, indent=2, sort_keys=True) + "\n")
    row["report"] = identity(report)
    print(f"{MAINNET_FUNDING_CAP}: {row['outcome']}", flush=True)
    return row


def _disposition(error: Exception) -> str:
    if isinstance(error, InvalidMutation):
        return "invalid-mutation"
    if isinstance(error, (FileNotFoundError, OSError, ProcessDeadline, ProcessResourceLimit)):
        return "infrastructure-failure-or-timeout"
    return "unreached-target"


def run(root: Path, output: Path, stage: dict, *, experiment: Experiment, profile: Path, corpus: Path,
        reference: Path, wire: Path, frames: Path, events: Path, fhs: Path | None = None) -> dict:
    """Run an exact-job mutation against the supplied fresh bounded stage.

    All paths are explicit because callers must derive and identity-bind them from the current stage; this
    function rejects absent evidence rather than reconstructing it from a historical artifact.
    """
    row: dict[str, Any] = {
        "id": experiment.id,
        "domain": "transition",
        "class": "native-boundary",
        "obligation": experiment.obligation,
        "observationLevel": "genuine-native",
        "expected": {"baseline": {"ok": True, "code": "ok", "kind": experiment.kind},
                     "candidate": {"ok": False, "code": experiment.failure_code, "kind": experiment.kind}},
        "commands": [],
    }
    started = time.monotonic()
    try:
        require(not output.exists(), f"native mutation output must be fresh: {output}")
        output.mkdir(parents=True)
        root = root.resolve(strict=True)
        profile = profile.resolve(strict=True)
        corpus = corpus.resolve(strict=True)
        reference = reference.resolve(strict=True)
        wire = wire.resolve(strict=True)
        frames = frames.resolve(strict=True)
        events = events.resolve(strict=True)
        if fhs is not None:
            fhs = fhs.resolve(strict=True)
        require(stage.get("scenario") == experiment.profile and stage.get("status") == "passed"
                and stage.get("exitCode") == 0 and stage.get("failure") is None,
                f"native mutation requires a passed {experiment.profile} stage")
        require(stage.get("sourceSha256") == source_closure(root), "fresh stage source identity disagrees")
        profile_sha256 = _profile_digest(profile, experiment)
        corpus_prefix = corpus / "prefix.index.jsonl"
        runtime_prefix = events.parent / "inputs/corpus/prefix.index.jsonl"
        input_files = events.parent / "input-files.jsonl"
        require(runtime_prefix.is_file() and not runtime_prefix.is_symlink(),
                "fresh runtime lacks the copied primitive prefix index")
        require(identity(runtime_prefix)["sha256"] == identity(corpus_prefix)["sha256"],
                "runtime primitive prefix differs from the input-bound corpus prefix")
        prefix = runtime_prefix
        bound = {
            "profile": _stage_bound(stage, profile, "inputs"),
            "corpusPrefixIndex": _stage_bound(stage, corpus_prefix, "inputs"),
            "runtimePrefixIndex": _stage_bound(stage, runtime_prefix, "evidence"),
            "inputFiles": _stage_bound(stage, input_files, "evidence"),
            "reference": _stage_bound(stage, reference, "executables", executable=True),
            "wire": _stage_bound(stage, wire, "evidence"),
            "frames": _stage_bound(stage, frames, "evidence"),
            "events": _stage_bound(stage, events, "evidence"),
        }
        pin = json.loads((root / "requirements/vendor-zebra.json").read_bytes())
        verify_vendor(root, pin["revision"])
        prefix_row, parent, raw = _index(corpus, experiment)
        bound["rawBlock"] = identity(raw)
        require(any(item == {"path": f"inputs/corpus/{prefix_row['path']}", "bytes": bound["rawBlock"]["bytes"],
                            "sha256": bound["rawBlock"]["sha256"]} for item in _json_lines(input_files)),
                "fresh runtime input inventory does not bind the selected raw block")
        expected = _event_receipt(events, prefix_row, parent, profile_sha256, experiment)
        project, execute, close, selection = _request_frames(wire, frames, raw, expected)
        selected_wire = output / f"h{experiment.height}-{experiment.failure_code}-wire.jsonl"
        selected_wire.write_bytes(project + execute + close)
        row.update(inputs=bound, sourceFile=identity(root / SOURCE), selectedWire=identity(selected_wire),
                   selectedJob=expected["job"], expectedReceipt=expected, wireSelection=selection)
        frozen = frozen_paths([profile, corpus_prefix, runtime_prefix, input_files, raw, reference, wire, frames, events,
                               root / SOURCE, root / "rust-toolchain.toml", root / "requirements/vendor-zebra.json"])
        require(unchanged(frozen), "native mutation inputs changed before build")

        baseline_argv = _provider_argv(reference, profile, prefix, fhs)
        row["reproduction"] = {"baseline": baseline_argv, "stdin": row["selectedWire"]}
        _, baseline_stdout, baseline_status = run_bounded(root, output, "baseline", baseline_argv, row["commands"],
                                                           seconds=120, memory_mib=4096, check=False, stdin=selected_wire)
        require(baseline_status == 0, f"baseline primitive provider exited {baseline_status}")
        baseline_responses = _responses(baseline_stdout, "baseline")
        baseline_projection, baseline_execution = _execute_responses(baseline_responses, expected, experiment)
        require(baseline_execution["target"] == expected, "baseline did not reproduce the exact successful native receipt")
        row["baseline"] = {"executable": bound["reference"], "stdout": identity(baseline_stdout),
                           "projection": baseline_projection, "execution": baseline_execution}

        with isolated_rust(root, output, (experiment.edit,), row) as (candidate, target):
            mutant = _build_candidate(candidate, target, reference, output, row["commands"])
            row["mutantExecutable"] = identity(mutant, executable=True)
            require(unchanged(frozen), "native mutation inputs changed before candidate execution")
            mutant_argv = _provider_argv(mutant, profile, prefix, fhs)
            row["reproduction"]["candidate"] = mutant_argv
            _, mutant_stdout, mutant_status = run_bounded(root, output, "mutant", mutant_argv, row["commands"],
                                                           seconds=120, memory_mib=4096, check=False, stdin=selected_wire)
            require(mutant_status == 0, f"candidate primitive provider exited {mutant_status}")
            mutant_responses = _responses(mutant_stdout, "candidate")
            mutant_projection, mutant_execution = _execute_responses(mutant_responses, expected, experiment)
            require(mutant_projection == baseline_projection, "candidate changed projection before authorization")
            target_index = mutant_execution["targetIndex"]
            target_receipt = mutant_execution["target"]
            if target_receipt == _failure_receipt(expected, experiment):
                require(target_index == len(mutant_execution["receipts"]) - 1,
                        "candidate reached a later primitive after the expected authorization failure")
                require(mutant_execution["receipts"][:target_index] == baseline_execution["receipts"][:target_index],
                        "candidate failed before the selected native authorization primitive")
                candidate_outcome = "behavioral-kill"
            elif target_receipt == expected:
                require(mutant_responses == baseline_responses,
                        "candidate target survived but changed another primitive observation")
                candidate_outcome = "survived"
            else:
                raise ValueError("candidate reached the target but produced an unexpected primitive receipt")
            row["candidate"] = {"executable": row["mutantExecutable"], "stdout": identity(mutant_stdout),
                                "projection": mutant_projection, "execution": mutant_execution,
                                "nativeAuthorizationStage": f"primitive:{experiment.failure_code} (kind {experiment.kind})",
                                "outcome": candidate_outcome}
            require(unchanged([row["mutantExecutable"]]), "candidate executable changed while executing")
        require(unchanged(frozen), "native mutation inputs changed after execution")
        _, postflight_stdout, postflight_status = run_bounded(root, output, "baseline-postflight", baseline_argv,
                                                               row["commands"], seconds=120, memory_mib=4096,
                                                               check=False, stdin=selected_wire)
        require(postflight_status == 0, f"baseline postflight primitive provider exited {postflight_status}")
        postflight_responses = _responses(postflight_stdout, "baseline postflight")
        postflight_projection, postflight_execution = _execute_responses(postflight_responses, expected, experiment)
        require(postflight_execution["target"] == expected and postflight_responses == baseline_responses,
                "baseline changed across isolated candidate execution")
        require(unchanged(frozen), "native mutation inputs changed after baseline postflight")
        require(stage.get("sourceSha256") == source_closure(root), "source changed during native mutation")
        row["postflight"] = {"inputsUnchanged": True, "stageSourceUnchanged": True,
                             "baseline": {"stdout": identity(postflight_stdout), "projection": postflight_projection,
                                          "execution": postflight_execution}}
        row["outcome"] = candidate_outcome
    except (ValueError, KeyError, TypeError, OSError, json.JSONDecodeError) as error:
        row.update(outcome=_disposition(error), diagnostic=str(error))
    row["elapsedSeconds"] = round(time.monotonic() - started, 3)
    report = output / "native-mutation.json"
    with report.open("x", encoding="utf-8") as stream:
        json.dump(row, stream, indent=2, sort_keys=True)
        stream.write("\n")
    row["report"] = identity(report)
    print(f"{experiment.id}: {row['outcome']}", flush=True)
    return row
