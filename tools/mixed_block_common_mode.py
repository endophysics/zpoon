"""Run the R3 whole-block V6 authorization-leaf common-mode mutation."""
from __future__ import annotations

from copy import deepcopy
import json
import os
import shutil
from pathlib import Path
from typing import Any

from mixed_block_cases import cases
from mixed_block_reference import evaluate, expected_trace
from observations import canonical_hash, identity
from qualification import require, run_process
from v5_wire_mutations import seed_overlay, substitute
from lean_artifacts import search_path

Json = dict[str, Any]

ID = "mixed-v6-authorization-leaf-whole-block-coupled"
WITNESS = Path("Tests/MixedBlockCommonMode.lean")
PROJECTION_SPEC = Path("Zcash/Validation/Historical/MixedBlockProjectionSpec.lean")
PROJECTION_PROOFS = Path("Zcash/Validation/Historical/MixedBlockProjectionProofs.lean")
PROOF_ROOTS = (
    "Zcash.Validation.Historical.MixedBlockProjectionProofs",
    "Zcash.Validation.Historical.MixedBlockCommitmentsProofs",
    "Zcash.Validation.Historical.MixedBlockCommitmentsStagedProofs",
    "Zcash.Validation.Historical.MixedBlockValidationProofs",
)
PROBE_TARGET = "mixed_block_commitments_probe"
ROUTE_MARKER = "mixed-common-mode: two-routes-agree-on-v6-txid-leaves"


def _replace_exactly(text: str, old: str, new: str, count: int) -> str:
    require(text.count(old) == count, f"unexpected common-mode mutation anchor count: {old}")
    return text.replace(old, new)


def _v6_leaves_as_txids(text: str) -> str:
    return substitute(text,
        "  | .v6 _ :: views, transaction :: transactions =>\n"
        "      transaction.authDigest.getD Hash32.zero :: authorizationLeavesOf views transactions",
        "  | .v6 _ :: views, transaction :: transactions =>\n"
        "      transaction.hash :: authorizationLeavesOf views transactions")


def _v6_source_leaf_proofs_as_txids(text: str) -> str:
    changed = substitute(text,
        "  | .v6 _ => transaction.authDigest.getD Hash32.zero",
        "  | .v6 _ => transaction.hash")
    changed = substitute(changed,
        "          have modern := congrArg (List.cons (transaction.authDigest.getD Hash32.zero))\n"
        "            (induction transactions)\n"
        "          cases view with\n"
        "          | legacy _ => exact legacy\n"
        "          | v3 _ => exact legacy\n"
        "          | v4 _ => exact legacy\n"
        "          | v5 _ => exact modern\n"
        "          | v6 _ => exact modern",
        "          have v5 := congrArg (List.cons (transaction.authDigest.getD Hash32.zero))\n"
        "            (induction transactions)\n"
        "          have v6 := congrArg (List.cons transaction.hash) (induction transactions)\n"
        "          cases view with\n"
        "          | legacy _ => exact legacy\n"
        "          | v3 _ => exact legacy\n"
        "          | v4 _ => exact legacy\n"
        "          | v5 _ => exact v5\n"
        "          | v6 _ => exact v6")
    changed = substitute(changed,
        "      projection.authorizationLeaves[ordinal]? = (match view with\n"
        "        | .v5 _ => transaction.authDigest\n"
        "        | .v6 _ => transaction.authDigest\n"
        "        | _ => some Zcash.Commitments.AuthorizationMerkle.preV5Leaf) ∧",
        "      projection.authorizationLeaves[ordinal]? = (match view with\n"
        "        | .v5 _ => transaction.authDigest\n"
        "        | .v6 _ => some transaction.hash\n"
        "        | _ => some Zcash.Commitments.AuthorizationMerkle.preV5Leaf) ∧")
    changed = _replace_exactly(changed,
        "        authorizationLeaf.trans authorizationDigest, record, transactionIdSource, authorizationSource,\n",
        "        authorizationLeaf, record, transactionIdSource, authorizationSource,\n", 1)
    return _replace_exactly(changed,
        "projection.authorizationLeaves[ordinal]? =\n"
        "        some (Zcash.Validation.Historical.V6ComputedProjection.hash32 authorization.raw) ∧",
        "projection.authorizationLeaves[ordinal]? = some transaction.hash ∧", 2)
def _prepare_project(lean: Path, project: Path, mutations: dict[Path, Any]) -> None:
    project.mkdir(parents=True)
    seed_overlay(lean, project, set(mutations))
    inherited = project / ".lake"
    if inherited.is_symlink():
        inherited.unlink()
    elif inherited.exists():
        shutil.rmtree(inherited)
    for relative, transform in mutations.items():
        original = (lean / relative).read_text()
        mutated = transform(original)
        require(mutated != original, f"{relative}: common-mode mutation made no change")
        target = project / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(mutated)


def _json(path: Path, value: Json) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def _diagnostics(path: Path) -> list[str]:
    errors = []
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        try:
            record = json.loads(line)
        except json.JSONDecodeError:
            continue
        if record.get("severity") == "error":
            errors.append(record.get("data"))
    return errors


def _case() -> Json:
    selected = [item for item in cases() if item["id"] == "mixed-legacy-v5-v6"]
    require(len(selected) == 1, "common-mode fixture is absent or ambiguous")
    return selected[0]


def _v6_rows(observation: Json) -> list[Json]:
    rows = [item for item in observation["occurrences"] if item["format"] == "v6"]
    require(len(rows) == 2 and [item["ordinal"] for item in rows] == [2, 3],
            "common-mode fixture did not retain two selected V6 occurrences")
    return rows


def _check_probe(correct: Json, original_trace: list[Json], observed: Json) -> Json:
    require(observed.get("status") == "ok" and observed.get("provider") == "lean-staged",
            "common-mode mutant did not produce a staged result")
    require(observed.get("request") == correct["request"], "mutant probe changed the frozen request")
    require(observed.get("block") == correct["block"],
            "mutant changed the V6 DTO instead of only the block authorization leaves")
    require(observed.get("transactionRoot") == correct["transactionRoot"],
            "mutant changed the transaction tree rather than only authorization leaves")
    expected_v6, actual_v6 = _v6_rows(correct), _v6_rows(observed)
    require([item["txid"] for item in actual_v6] == [item["txid"] for item in expected_v6],
            "mutant did not retain V6 TxIDs")
    require(all(actual["authorizationLeaf"] == actual["txid"]
                and actual["authorizationLeaf"] != expected["authorizationLeaf"]
                for expected, actual in zip(expected_v6, actual_v6, strict=True)),
            "mutant did not select V6 TxIDs as block authorization leaves")
    require(observed.get("authorizationRoot") != correct["authorizationRoot"],
            "mutant authorization root did not separate from the frozen source model")
    first_tree_batch = next(i for i, batch in enumerate(original_trace)
                            if batch["requests"][0]["stage"] == "blockAuthParent")
    trace = observed["trace"]
    require(len(trace) == len(original_trace) and trace[:first_tree_batch] == original_trace[:first_tree_batch]
            and trace[first_tree_batch]["requests"] != original_trace[first_tree_batch]["requests"]
            and all(request["stage"] == "blockAuthParent" for request in trace[first_tree_batch]["requests"]),
            "common-mode trace did not first diverge at the authorization tree")
    return {
        "fixture": correct["id"],
        "v6Ordinals": [item["ordinal"] for item in actual_v6],
        "correctAuthorizationLeaves": [item["authorizationLeaf"] for item in expected_v6],
        "wrongAuthorizationLeaves": [item["authorizationLeaf"] for item in actual_v6],
        "retainedTxids": [item["txid"] for item in actual_v6],
        "correctAuthorizationRoot": correct["authorizationRoot"],
        "wrongAuthorizationRoot": observed["authorizationRoot"],
        "retainedTransactionRoot": observed["transactionRoot"],
        "firstDivergentPrimitiveBatch": first_tree_batch,
    }


def _command_artifacts(commands: list[Json]) -> list[Json]:
    return [step[stream] for step in commands for stream in ("stdout", "stderr")]


def run(root: Path, output: Path, sha_backend: Path, blake_backend: Path) -> tuple[dict, list[dict]]:
    """Build and execute the isolated whole-block coupled authorization fault."""
    root, output = root.resolve(), output.resolve()
    lean = root / "lean"
    sha_backend, blake_backend = sha_backend.resolve(strict=True), blake_backend.resolve(strict=True)
    output.mkdir(parents=True, exist_ok=True)

    fixture = _case()
    correct = {"request": fixture["request"], **evaluate(fixture["request"])}
    require(correct["id"] == fixture["id"], "common-mode fixture identity drifted")
    _v6_rows(correct)
    original_trace = expected_trace(fixture["request"], correct)
    frozen = output / "frozen-original-expectation.json"
    _json(frozen, {
        "fixture": {"id": fixture["id"], "rawSha256": fixture["rawSha256"], "request": fixture["request"]},
        "originalExpectation": correct,
        "originalTrace": original_trace,
        "selection": {"v6Ordinals": [2, 3], "rule": "V6 authorization commitment leaf"},
    })
    frozen_identity = identity(frozen)

    lake = os.environ.get("ZPOON_LAKE", "lake")
    commands: list[Json] = []
    baseline = output / "baseline"
    baseline_project = baseline / "project"
    _prepare_project(lean, baseline_project, {})
    prefix, _, _ = run_process(baseline_project, baseline, "baseline-compiler",
                                [lake, "env", "lean", "--print-prefix"], commands, timeout=30)
    compiler = identity(Path(prefix.strip()) / "bin" / "lean", executable=True)
    run_process(baseline_project, baseline, "baseline-proof-closure",
                [lake, "build", *PROOF_ROOTS, "Tests.MixedBlockCommonMode"], commands, timeout=180)
    baseline_text, _, baseline_status = run_process(
        baseline_project, baseline, "baseline-two-route-witness",
        [compiler["path"], "--json", str(baseline_project / WITNESS)], commands, check=False, timeout=30,
        env=os.environ | {"LEAN_PATH": search_path(baseline_project, baseline_project / ".lake" / "build" / "lib" / "lean")})
    require(baseline_status == 0 and "mixed-common-mode: selector-is-original" in baseline_text,
            "unchanged common-mode witness did not retain the original V6 authorization meaning")

    mutations = {
        PROJECTION_SPEC: _v6_leaves_as_txids,
        PROJECTION_PROOFS: _v6_source_leaf_proofs_as_txids,
    }
    mutant = output / "mutant"
    mutant_project = mutant / "project"
    _prepare_project(lean, mutant_project, mutations)
    prefix, _, _ = run_process(mutant_project, mutant, "mutant-compiler",
                                [lake, "env", "lean", "--print-prefix"], commands, timeout=30)
    mutant_compiler = identity(Path(prefix.strip()) / "bin" / "lean", executable=True)
    require(mutant_compiler == compiler, "mutant project selected a different Lean compiler")
    run_process(mutant_project, mutant, "mutant-proof-closure",
                [lake, "build", *PROOF_ROOTS], commands, timeout=180)

    signatures = mutant_project / "CommonModeTheoremSignatures.lean"
    signatures.write_text("\n".join((
        "module", "",
        "import Zcash.Validation.Historical.MixedBlockValidationProofs",
        "#check Zcash.Validation.Historical.MixedBlockProjection.Source.v6_leaves_at",
        "#check Zcash.Validation.Historical.MixedBlockCommitments.decodeExact_sound",
        "#check Zcash.Validation.Historical.MixedBlockCommitments.Staged.decodeExactM_truthful",
        "#check Zcash.Validation.Historical.MixedBlockValidation.staged_success_source",
        "",
    )))
    run_process(mutant_project, mutant, "mutant-theorem-signatures",
                [compiler["path"], "--json", str(signatures)], commands, timeout=30,
                env=os.environ | {"LEAN_PATH": search_path(mutant_project, mutant_project / ".lake" / "build" / "lib" / "lean")})

    witness_text, witness_stdout, witness_status = run_process(
        mutant_project, mutant, "mutant-two-route-witness",
        [compiler["path"], "--json", str(mutant_project / WITNESS)], commands, check=False, timeout=30,
        env=os.environ | {"LEAN_PATH": search_path(mutant_project, mutant_project / ".lake" / "build" / "lib" / "lean")})
    expected_error = "Expression\n  originalV6AuthorizationLeaves\ndid not evaluate to `true`"
    require(witness_status == 1 and _diagnostics(Path(witness_stdout)) == [expected_error]
            and ROUTE_MARKER in witness_text,
            "common-mode witness did not separate only the frozen original authorization meaning")

    run_process(mutant_project, mutant, "mutant-probe-build", [lake, "build", PROBE_TARGET], commands, timeout=180)
    binary = mutant_project / ".lake" / "build" / "bin" / PROBE_TARGET
    probe = identity(binary, executable=True)
    request = output / "mixed-legacy-v5-v6.request.jsonl"
    request.write_text(json.dumps(fixture["request"], sort_keys=True) + "\n")
    _, probe_stdout, _ = run_process(mutant_project, output, "mutant-compiled-probe",
                                      [str(binary), str(sha_backend), str(blake_backend)], commands, timeout=100,
                                      stdin=request)
    responses = [json.loads(line) for line in Path(probe_stdout).read_text().splitlines() if line]
    require(len(responses) == 1 and isinstance(responses[0], dict), "mutant probe did not return one response")
    observed = responses[0]
    observed_path = output / "mutant-compiled-probe.response.json"
    _json(observed_path, observed)
    comparison = _check_probe(correct, original_trace, observed)

    source_changes = []
    for path in mutations:
        source_changes.append({"path": path.as_posix(), "before": identity(lean / path),
                               "mutant": identity(mutant_project / path)})
    patch = output / "common-mode-mutation.json"
    _json(patch, {
        "id": ID,
        "changes": [
            {"definition": "Projection.authorizationLeavesOf (.v6)",
             "from": "transaction.authDigest.getD Hash32.zero", "to": "transaction.hash"},
            {"definition": "Source.v6_leaves_at and Source.v6_role_payload_locality_at",
             "from": "V6 authorization commitment leaf", "to": "V6 TxID leaf"},
        ],
    })

    row = {
        "id": ID,
        "class": "coupled-source-pure-staged-whole-block",
        "outcome": "semantic-mismatch",
        "executions": 2,
        "executionLedger": ["two-route Lean witness", "compiled staged probe"],
        "fixture": {"case": fixture["id"], "request": identity(request), "rawSha256": fixture["rawSha256"],
                    "frozenExpectation": frozen_identity},
        "retainedInputs": {
            "contract": identity(root / "requirements" / "current-contract.json"),
            "fixtureSources": [identity(root / "tools" / "mixed_block_cases.py"),
                               identity(root / "tools" / "mixed_block_reference.py")],
            "witness": identity(lean / WITNESS),
        },
        "proofClosure": {
            "roots": list(PROOF_ROOTS),
            "freshProject": str(mutant_project),
            "proofBuild": next(step for step in commands if step["label"] == "mutant-proof-closure"),
            "signatureProbe": identity(signatures),
            "signatureTranscript": next(step["stdout"] for step in commands
                                        if step["label"] == "mutant-theorem-signatures"),
            "noStaleProofFiles": True,
        },
        "mutatedCorrespondence": [
            "Zcash.Validation.Historical.MixedBlockProjection.Source.v6_leaves_at",
            "Zcash.Validation.Historical.MixedBlockProjection.Source.v6_role_payload_locality_at",
            "Zcash.Validation.Historical.MixedBlockCommitments.decodeExact_sound",
            "Zcash.Validation.Historical.MixedBlockCommitments.Staged.decodeExactM_truthful",
            "Zcash.Validation.Historical.MixedBlockValidation.staged_success_source",
        ],
        "sharedRoute": {
            "selector": "Zcash.Validation.Historical.MixedBlockProjection.Projection.authorizationLeavesOf",
            "pure": "MixedBlockCommitments.fromProjection -> projection.authorizationLeaves",
            "staged": "MixedBlockCommitments.Staged.decodeExactM -> projection.authorizationLeaves",
            "witness": identity(lean / WITNESS),
            "witnessCommand": next(step for step in commands if step["label"] == "mutant-two-route-witness"),
        },
        "sourceChanges": source_changes,
        "integrityDetection": {
            "classification": "original-statement-integrity",
            "frozenGuard": "originalV6AuthorizationLeaves",
            "diagnostics": _diagnostics(Path(witness_stdout)),
            "classificationOutcome": "rejected",
        },
        "behavioralMismatch": comparison,
        "binary": probe,
        "backends": {"sha": identity(sha_backend, executable=True), "blake": identity(blake_backend, executable=True)},
        "compiledOutput": identity(observed_path),
        "compiledOutputSha256": canonical_hash(observed),
        "mutationDescription": identity(patch),
        "commands": commands,
    }
    artifacts = [frozen_identity, identity(request), identity(observed_path), identity(patch), identity(signatures),
                 probe, *_command_artifacts(commands)]
    return row, artifacts
