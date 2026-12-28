"""Isolated native operators for original-job authorization and profile admission."""
from __future__ import annotations

import json
import os
from dataclasses import dataclass
from pathlib import Path
import shutil
import time
from typing import Any

from historical_capture import SessionCapture, records
from historical_nu63_evidence import MIXED_PROOF_CONTROL
from historical_policy import MAINNET_FUNDING_INITIALIZATIONS, MAINNET_PROFILE, check_mainnet_funding_initialization
from historical_mutation import Edit, InvalidMutation, frozen_paths, isolated_rust, run_bounded, unchanged
from observations import identity, sha256, source_closure
from qualification import ProcessInfrastructureError
from source_identity import verify_vendor


SOURCE = "crates/offline-native/src/historical/nu5_primitives.rs"
ACCEPT_TO_REJECT = "baseline-acceptance-to-mutant-rejection"
REJECT_TO_ACCEPT = "baseline-rejection-to-mutant-acceptance"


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
    direction: str = ACCEPT_TO_REJECT
    control: str | None = None
    control_target: str | None = None
    control_receipt_index: int | None = None
    consumer_edit: Edit | None = None


V4 = Experiment(
    "native-v4-authorization-previous-branch", "configured-regtest-nu6",
    "obligation:nu6:deployment-and-branch-context", 281, 6, 2, "sapling", "genuine-configured-nu6-v4-sapling",
    Edit(SOURCE, "    fn sapling(",
         "            &candidate.raw[span.clone()], transaction, bundle, upgrade, previous,\n",
         "            &candidate.raw[span.clone()], transaction, bundle,\n"
         "            if transaction.tx_version() == TxVersion::V4 && upgrade == NetworkUpgrade::Nu6 {\n"
         "                NetworkUpgrade::Nu5\n"
         "            } else {\n"
         "                upgrade\n"
         "            }, previous,\n"),
)

NU7_OLD_BRANCH_SCRIPT = Experiment(
    "native-nu7-v5-old-branch-script-authorization",
    "configured-regtest-nu7",
    "rule:transaction:nu7-v4-retirement-and-budgets",
    482,
    1,
    2,
    "script",
    "genuine-configured-nu7-v5-wrong-branch-script",
    Edit(
        SOURCE,
        "    fn scripts(",
        "        let cached = CachedFfiTransaction::new(Arc::clone(transaction), previous, upgrade)\n",
        "        let (signature_tx, signature_upgrade) = if upgrade == NetworkUpgrade::Nu7\n"
        "            && transaction.tx_version() == TxVersion::V5 {\n"
        "            // Only the signature preimage uses the previous V5 branch. The requested\n"
        "            // raw block, projected transaction, and receipt bindings remain unchanged.\n"
        "            let mut bytes = transaction.zcash_serialize_to_vec().map_err(|err| err.to_string())?;\n"
        "            bytes[8..12].copy_from_slice(&NU6_3_BRANCH.to_le_bytes());\n"
        "            let rebound = Transaction::zcash_deserialize(Cursor::new(bytes))\n"
        "                .map_err(|err| err.to_string())?;\n"
        "            (Arc::new(rebound), NetworkUpgrade::Nu6_3)\n"
        "        } else {\n"
        "            (Arc::clone(transaction), upgrade)\n"
        "        };\n"
        "        let cached = CachedFfiTransaction::new(signature_tx, previous, signature_upgrade)\n",
    ),
    direction=REJECT_TO_ACCEPT,
    control="nu7-v5-old-branch-authorization",
    control_target="transparent_ecdsa",
    control_receipt_index=4,
)

ORCHARD_FIXED = Experiment(
    "native-nu62-orchard-constant-historical-key", "configured-regtest-nu62",
    "obligation:nu62:orchard-circuit", 412, 11, 0, "orchard", "genuine-configured-nu62-orchard",
    Edit(SOURCE, "    fn verify(self) -> Value {",
         "            FixedPostNu6_2 => item.verify_single(&VERIFYING_KEY_NU6_2),\n",
         "            FixedPostNu6_2 => item.verify_single(&VERIFYING_KEY_PRE_NU6_2),\n"),
)

ORCHARD_POST = Experiment(
    "native-nu63-old-key-for-v5-orchard", "configured-regtest-nu63",
    "obligation:nu63:orchard-restrictions-and-post-circuit", 422, 11, 1, "orchard", "genuine-configured-nu63-v5-orchard",
    Edit(SOURCE, "    fn verify(self) -> Value {",
         "            PostNu6_3 => item.verify_single(&VERIFYING_KEY_NU6_3_ONWARD),\n",
         "            PostNu6_3 if self.format == 5 => item.verify_single(&VERIFYING_KEY_NU6_2),\n"
         "            PostNu6_3 => item.verify_single(&VERIFYING_KEY_NU6_3_ONWARD),\n"),
)

_ACTION_HANDOFF = (
    "        PreparedActionVerification::new(job, pool, transaction.version(), bundle, source, sighash)\n"
    "            .map(PreparedActionVerification::verify)\n"
)

# Keep the successfully checked source plan and receipt intact. Only the
# object queued by Item changes; the mutation reaches cryptographic verification.
_ACTION_VERIFY = """    fn verify(self) -> Value {
        use OrchardCircuitVersion::*;
        use zebra_consensus::halo2::*;

        let observation = self.observation();
        let actions = self.bundle.actions().len();
        // Item queues this very bundle. BatchValidator::add_bundle queues every Action
        // signature and the binding signature with the same digest, and the one aggregate
        // proof with Bundle::to_instances; no signature is conditioned on a flag or amount.
        let item = Item::new(self.bundle.clone(), self.sighash);
"""
_ACTION_WRONG_ITEM = Edit(SOURCE, "    fn verify(self) -> Value {",
    _ACTION_VERIFY,
    _ACTION_VERIFY.replace("fn verify(self)", "fn verify(self, substituted: AuthorizedActionBundle)")
                  .replace("Item::new(self.bundle.clone(),", "Item::new(substituted,"))


IRONWOOD_ANCHOR = Experiment(
    "native-nu63-ironwood-uses-orchard-anchor", "configured-regtest-nu63",
    "obligation:nu63:ironwood-separate-state-and-recovery-domain", 424, 15, 1, "ironwood", "genuine-configured-nu63-ironwood-anchor",
    Edit(SOURCE, "    fn verify_action_bundle(", _ACTION_HANDOFF,
         """        let plan = PreparedActionVerification::new(job, pool, transaction.version(), bundle, source, sighash)?;
        let target = match (pool, transaction.orchard_bundle()) {
            (ActionPool::Ironwood, Some(other)) => orchard::Bundle::try_from_parts(
                bundle.actions().clone(), *bundle.flags(), *bundle.value_balance(), *other.anchor(),
                bundle.authorization().clone(), bundle.bundle_version(),
            ).map_err(|error| format!("substituting Orchard anchor: {error}"))?,
            _ => bundle.clone(),
        };
        Ok(plan.verify(target))
"""),
    consumer_edit=_ACTION_WRONG_ITEM,
)

IRONWOOD_FLAGS = Experiment(
    "native-nu63-ironwood-reverses-cross-address-input", "configured-regtest-nu63",
    "obligation:nu63:ironwood-separate-state-and-recovery-domain", 421, 15, 1, "ironwood",
    "genuine-configured-nu63-ironwood-cross-address-input",
    Edit(SOURCE, "    fn verify_action_bundle(", _ACTION_HANDOFF,
         """        let plan = PreparedActionVerification::new(job, pool, transaction.version(), bundle, source, sighash)?;
        let target = if matches!(pool, ActionPool::Ironwood) {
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
        Ok(plan.verify(target))
"""),
    consumer_edit=_ACTION_WRONG_ITEM,
)

IRONWOOD_RECOVERY = Experiment(
    "native-nu63-ironwood-recovers-in-orchard-domain", "configured-regtest-nu63",
    "obligation:nu63:coinbase-shape-and-ironwood-recovery", 420, 17, 0, "coinbase_recovery",
    "genuine-configured-nu63-ironwood-coinbase-recovery",
    Edit(SOURCE, "    fn ironwood_coinbase_recovery(",
         "                &orchard::note_encryption::IronwoodDomain::for_action(action),\n",
         "                &orchard::note_encryption::OrchardDomain::for_action(action),\n"),
)

IRONWOOD_WHOLE_BUNDLE = Experiment(
    "native-nu63-ironwood-verifies-whole-orchard-bundle", "configured-regtest-nu63",
    "obligation:nu63:ironwood-separate-state-and-recovery-domain", 424, 15, 1, "ironwood",
    "genuine-configured-nu63-mixed-invalid-ironwood-after-valid-orchard",
    Edit(SOURCE, "    fn verify_action_bundle(", _ACTION_HANDOFF,
         """        let plan = PreparedActionVerification::new(job, pool, transaction.version(), bundle, source, sighash)?;
        let verification_bundle = match (pool, transaction.orchard_bundle()) {
            (ActionPool::Ironwood, Some(orchard)) => orchard,
            _ => bundle,
        };
        Ok(plan.verify(verification_bundle.clone()))
"""),
    direction=REJECT_TO_ACCEPT, control=MIXED_PROOF_CONTROL,
    consumer_edit=_ACTION_WRONG_ITEM,
)

NATIVE_EXPERIMENTS = (
    V4,
    NU7_OLD_BRANCH_SCRIPT,
    ORCHARD_FIXED,
    ORCHARD_POST,
    IRONWOOD_ANCHOR,
    IRONWOOD_FLAGS,
    IRONWOOD_RECOVERY,
    IRONWOOD_WHOLE_BUNDLE,
)

MAINNET_FUNDING_CAP = "native-mainnet-funding-old-cap"
MAINNET_FUNDING_CAP_EDIT = Edit(
    "crates/offline-native/src/historical/profile.rs", "fn validate_rewards(",
    "        .then(|| NetworkUpgrade::Nu7.activation_height(network))\n",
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


def _control_input(corpus: Path, parent: dict, experiment: Experiment) -> tuple[dict, Path]:
    controls = [row for row in _json_lines(corpus / "controls.index.jsonl") if row.get("name") == experiment.control]
    require(len(controls) == 1, f"corpus lacks one {experiment.control} raw control")
    control = controls[0]
    target = experiment.control_target or "ironwood_proof"
    require(control["parentHeight"] == experiment.height - 1 and control["parentHash"] == parent["blockHash"]
            and control["target"] == target and control["targetedNativeKind"] == experiment.kind,
            "reverse native control is not bound to the exact accepted parent and primitive boundary")
    source = corpus / control["path"]
    raw = source.resolve(strict=True)
    require(raw.is_relative_to(corpus.resolve(strict=True)) and raw.is_file() and not source.is_symlink()
            and sha256(raw) == control["rawSha256"], "mixed native control does not bind its original raw bytes")
    return control, raw


def _event_receipts(events: list[dict], row: dict, parent: dict, profile_sha256: str,
                    experiment: Experiment, *, control: dict | None = None) -> tuple[dict, list[dict]]:
    matching = [event for event in events if event.get("lane") == "primary" and event.get("height") == experiment.height
                and (event.get("kind") == "block" if control is None else
                     event.get("kind") == "consensus_control" and event.get("control", {}).get("name") == control["name"])]
    require(len(matching) == 1, f"fresh events do not bind one H{experiment.height} native candidate")
    event = matching[0]
    if control is None:
        require(event["candidate"]["outcome"] == "accepted" and event["rawSha256"] == row["rawSha256"]
                and event["blockHash"] == row["blockHash"], "fresh events selected a different accepted original")
        receipts = event["acceptedLedgerObservation"]["primitiveReceipts"]
        block = row["blockHash"]
    else:
        require(event["control"] == control and event["observedConsensusNegative"] is True
                and event["candidate"]["failedNativeKind"] == experiment.kind
                and event["candidate"]["response"] ==
                    {"schemaVersion": 2, "outcome": "rejected", "stage": "finalize", "reasonCode": "native_invalid"}
                and len(event["references"]) == 1 and event["references"][0]["outcome"] == "rejected",
                "mixed raw candidate was not rejected at the frozen native boundary")
        receipts = event["primitiveBoundary"]["receipts"]
        block = event["primitiveBoundary"]["blockHash"]
    selected = [receipt for receipt in receipts if
                (receipt["job"]["kind"], receipt["job"]["txIndex"]) == (experiment.kind, experiment.tx_index)]
    require(len(selected) == 1, f"fresh events do not bind one kind-{experiment.kind} job")
    receipt = selected[0]
    if control is None:
        require(all(item["ok"] is True and item["code"] == "ok" for item in receipts),
                "prerequisite native execution was not successful")
    else:
        require(receipt == receipts[-1] and receipt == _failure_receipt(receipt, experiment)
                and all(item["ok"] is True and item["code"] == "ok" for item in receipts[:-1]),
                "reverse experiment did not stop at the first bound primitive failure")
        if experiment.control_receipt_index is not None:
            require(receipts.index(receipt) == experiment.control_receipt_index,
                    "reverse experiment reached the selected primitive at a different receipt ordinal")
        if experiment == IRONWOOD_WHOLE_BUNDLE:
            require(any((item["job"]["kind"], item["job"]["txIndex"]) == (11, experiment.tx_index)
                        and item["proofs"] == 1 and item["spendSignatures"] == 2 for item in receipts[:-1]),
                    "reverse Ironwood experiment did not reach its post-Orchard boundary")
    job = receipt["job"]
    require(job["height"] == experiment.height and job["joinSplitIndex"] == 0
            and job["blockHash"] == block and job["parentHash"] == parent["blockHash"]
            and job["rawSha256"] == (row if control is None else control)["rawSha256"]
            and job["profileSha256"] == profile_sha256
            and len(job["previousOutputs"]) == int(experiment == NU7_OLD_BRANCH_SCRIPT)
            and job["sproutFrontier"] == "" and job["saplingFrontier"] == "" and job["sproutAnchorTrees"] == [],
            "genuine job does not bind the exact primitive context")
    return receipt, receipts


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
        **({"actionAuthorization": expected["actionAuthorization"]} if experiment.kind in (11, 15) else {}),
        **({"saplingFailure": "batch"} if experiment == V4 else {}),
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
        require(tx.get("version") == 4 and tx.get("overwintered") is True and tx.get("versionGroupId") == 0x892F2085
                and tx.get("consensusBranchId") is None and tx.get("authDigest") is None,
                "selected primitive is not a projected V4 transaction")
        batch = expected.get("saplingV4Authorization")
        require(isinstance(batch, dict) and batch.get("source") == "sapling-v4-batch-validator-v1"
                and batch.get("branchId") == 0xC8E71055 and batch.get("format") == 4
                and batch.get("queued") is True and batch.get("validated") is True,
                "missing successful original NU6 V4 verification batch")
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
    elif experiment in (IRONWOOD_ANCHOR, IRONWOOD_WHOLE_BUNDLE):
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
    elif experiment == NU7_OLD_BRANCH_SCRIPT:
        require(tx.get("version") == 5 and tx.get("consensusBranchId") == 0x77190AD9
                and isinstance(tx.get("inputs"), list) and len(tx["inputs"]) == 1,
                "selected NU7 primitive is not the branch-rewritten V5 transparent signature witness")
    receipts = responses[1].get("receipts")
    require(isinstance(receipts, list), "primitive execute response omitted receipts")
    matches = [(index, receipt) for index, receipt in enumerate(receipts)
               if isinstance(receipt, dict) and receipt.get("job") == expected["job"]]
    require(len(matches) == 1, "primitive response did not reach exactly one target native receipt")
    target_index, target = matches[0]
    return responses[0], {"receipts": receipts, "targetIndex": target_index, "target": target}


def _require_ordered_execution(execution: dict, jobs: list[dict]) -> None:
    receipts = execution["receipts"]
    require([receipt["job"] for receipt in receipts] == jobs[:len(receipts)]
            and all(receipt["ok"] is True and receipt["code"] == "ok" for receipt in receipts[:-1]),
            "native provider reordered jobs or did work after a failure")
    if receipts[-1]["ok"] is True:
        require(len(jobs) == len(receipts) and receipts[-1]["code"] == "ok",
                "native provider reported success without the complete frozen plan")
    else:
        require(receipts[-1]["ok"] is False, "native provider did not report a boolean result")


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
    if isinstance(error, (OSError, ProcessInfrastructureError)):
        return "infrastructure-failure-or-timeout"
    return "unreached-target"


def run(root: Path, output: Path, stage: dict, *, experiment: Experiment, profile: Path, corpus: Path,
        reference: Path, wire: Path, frames: Path, events: Path, fhs: Path | None = None) -> dict:
    """Run an exact-job mutation against the supplied fresh bounded stage.

    All paths are explicit because callers must derive and identity-bind them from the current stage; this
    function rejects absent evidence rather than reconstructing it from a historical artifact.
    """
    reverse = experiment.direction == REJECT_TO_ACCEPT
    require(experiment.direction in (ACCEPT_TO_REJECT, REJECT_TO_ACCEPT) and reverse == (experiment.control is not None),
            "native mutation direction disagrees with the selected witness")
    success = {"ok": True, "code": "ok", "kind": experiment.kind}
    failure = {"ok": False, "code": experiment.failure_code, "kind": experiment.kind}
    row: dict[str, Any] = {
        "id": experiment.id,
        "domain": "transition",
        "class": "native-boundary",
        "obligation": experiment.obligation,
        "observationLevel": "genuine-native",
        "direction": experiment.direction,
        "expected": {"baseline": failure if reverse else success, "candidate": success if reverse else failure},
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
        observed_stdout = wire.with_name(wire.name.removesuffix(".stdin.raw") + ".stdout.raw").resolve(strict=True)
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
            "stdout": _stage_bound(stage, observed_stdout, "evidence"),
            "frames": _stage_bound(stage, frames, "evidence"),
            "events": _stage_bound(stage, events, "evidence"),
        }
        pin = json.loads((root / "requirements/vendor-zebra.json").read_bytes())
        verify_vendor(root, pin["revision"])
        prefix_row, parent, original = _index(corpus, experiment)
        frozen = [profile, corpus_prefix, runtime_prefix, input_files, original, reference, wire, observed_stdout,
                  frames, events, root / SOURCE, root / "rust-toolchain.toml", root / "requirements/vendor-zebra.json"]
        raw, control = original, None
        if reverse:
            original_controls = corpus / "controls.index.jsonl"
            runtime_controls = events.parent / "inputs/corpus/controls.index.jsonl"
            bound["controlsIndex"] = _stage_bound(stage, original_controls, "inputs")
            bound["runtimeControlsIndex"] = _stage_bound(stage, runtime_controls, "evidence")
            require(bound["controlsIndex"]["sha256"] == bound["runtimeControlsIndex"]["sha256"],
                    "runtime used a different control inventory")
            control, raw = _control_input(corpus, parent, experiment)
            bound["control"] = control
            frozen.extend((original_controls, runtime_controls, raw))
        input_inventory = _json_lines(input_files)
        raw_entries = [(original, prefix_row)] if control is None else [(original, prefix_row), (raw, control)]
        for selected_path, entry in raw_entries:
            selected = identity(selected_path)
            require({"path": f"inputs/corpus/{entry['path']}", "bytes": selected["bytes"],
                     "sha256": selected["sha256"]} in input_inventory,
                    "fresh runtime input inventory does not bind the selected raw block")
        bound["rawBlock"] = identity(raw)
        captured_events = _json_lines(events)
        expected, observed_receipts = _event_receipts(captured_events, prefix_row, parent, profile_sha256, experiment,
                                                      control=control)
        if reverse:
            repaired, _ = _event_receipts(captured_events, prefix_row, parent, profile_sha256, experiment)
            if experiment == IRONWOOD_WHOLE_BUNDLE:
                require((repaired["proofs"], repaired["spendSignatures"], repaired["bindingSignatures"]) == (1, 1, 1),
                        "healthy original does not distinguish Ironwood and Orchard receipt counts")
                require(expected["actionAuthorization"]["pool"] == repaired["actionAuthorization"]["pool"] == "ironwood"
                        and expected["actionAuthorization"]["proof"] != repaired["actionAuthorization"]["proof"],
                        "negative and healthy plans did not distinguish original Ironwood proof payloads")
            if experiment == NU7_OLD_BRANCH_SCRIPT:
                require(expected["job"]["previousOutputs"] == repaired["job"]["previousOutputs"],
                        "NU7 script rejection and healthy repair did not bind the same spent output")
            mutated_expected = {**repaired, "job": expected["job"]}
            if experiment == IRONWOOD_WHOLE_BUNDLE:
                # The receipt retains preparation for the original negative. The substituted
                # Item is an isolated fault; its inputs are not the receipt's reported plan.
                mutated_expected["actionAuthorization"] = expected["actionAuthorization"]
            bound["healthyRawBlock"] = identity(original)
        else:
            mutated_expected = _failure_receipt(expected, experiment)
        selected, selected_stdout, captured = SessionCapture(wire, observed_stdout, frames).native_exchange(
            raw.read_bytes(), expected["job"])
        request_plan = records(selected)[1]["jobs"]
        selected_wire = output / f"h{experiment.height}-{experiment.failure_code}-wire.jsonl"
        selected_wire.write_bytes(selected)
        row.update(inputs=bound, sourceFile=identity(root / SOURCE), selectedWire=identity(selected_wire),
                   selectedJob=expected["job"], expectedReceipt=expected, expectedMutantReceipt=mutated_expected,
                   wireSelection={"requestCount": len(request_plan), "targetIndex": request_plan.index(expected["job"]),
                                  "frames": captured},
                   acceptedParent=parent)
        if experiment == IRONWOOD_WHOLE_BUNDLE:
            row["mutationStage"] = "post-source-plan-verifier-item"
            row["mutationObservationScope"] = "receipt Action inputs describe the checked original plan, not the substituted Item"
        frozen = frozen_paths(frozen)
        require(unchanged(frozen), "native mutation inputs changed before build")

        baseline_argv = _provider_argv(reference, profile, prefix, fhs)
        row["reproduction"] = {"baseline": baseline_argv, "stdin": row["selectedWire"]}
        _, baseline_stdout, baseline_status = run_bounded(root, output, "baseline", baseline_argv, row["commands"],
                                                           seconds=120, memory_mib=4096, check=False, stdin=selected_wire)
        require(baseline_status == 0, f"baseline primitive provider exited {baseline_status}")
        baseline_responses = _responses(baseline_stdout, "baseline")
        baseline_projection, baseline_execution = _execute_responses(baseline_responses, expected, experiment)
        _require_ordered_execution(baseline_execution, request_plan)
        require(baseline_responses == records(selected_stdout) and baseline_execution["target"] == expected
                and baseline_execution["receipts"] == observed_receipts,
                "baseline did not reproduce the exact captured authorization outcome")
        row["baseline"] = {"executable": bound["reference"], "stdout": identity(baseline_stdout),
                           "projection": baseline_projection, "execution": baseline_execution}

        edits = (experiment.edit,) if experiment.consumer_edit is None else (experiment.edit, experiment.consumer_edit)
        with isolated_rust(root, output, edits, row) as (candidate, target):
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
            _require_ordered_execution(mutant_execution, request_plan)
            target_index = mutant_execution["targetIndex"]
            target_receipt = mutant_execution["target"]
            if target_receipt == mutated_expected:
                require(target_index == baseline_execution["targetIndex"]
                        and mutant_execution["receipts"][:target_index] == baseline_execution["receipts"][:target_index],
                        "candidate changed earlier jobs instead of the selected authorization primitive")
                if reverse:
                    require(all(item["ok"] is True and item["code"] == "ok" for item in mutant_execution["receipts"]),
                            "candidate did not complete the genuine selected primitive plan")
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
