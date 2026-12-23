"""Compile mixed block-commitment semantic mutants against frozen literals."""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import shutil
from collections.abc import Callable
from difflib import unified_diff
from pathlib import Path

import mixed_block_cases as fixtures
import mixed_block_reference as reference
from lean_artifacts import module_files, search_path
from observations import identity
from qualification import require, run_process
from v5_wire_mutations import check_experiment, seed_overlay, substitute
from v6_wire_mutations import _omit_late_v6_from_plan

WITNESS = Path("Tests/MixedBlockMutations.lean")
SHA_WITNESS = Path("Tests/MixedBlockSha256d.lean")
V5_COMPUTED = Path("Zcash/Validation/Historical/V5ComputedProjectionExec.lean")
PROJECTION_EXEC = Path("Zcash/Validation/Historical/MixedBlockProjectionExec.lean")
PROJECTION_SPEC = Path("Zcash/Validation/Historical/MixedBlockProjectionSpec.lean")
AUTH_SPEC = Path("Zcash/Commitments/AuthorizationMerkle/Spec.lean")
AUTH_EXEC = Path("Zcash/Commitments/AuthorizationMerkle/Exec.lean")
HISTORY_AUTH_SPEC = Path("Zcash/Commitments/HistoryAuthorization/Spec.lean")
VALIDATION_EXEC = Path("Zcash/Validation/Historical/MixedBlockValidationExec.lean")
MIXED_COMMITMENTS_SPEC = Path("Zcash/Validation/Historical/MixedBlockCommitmentsSpec.lean")
MIXED_COMMITMENTS_EXEC = Path("Zcash/Validation/Historical/MixedBlockCommitmentsExec.lean")
MIXED_STAGED_SPEC = Path("Zcash/Validation/Historical/MixedBlockCommitmentsStagedSpec.lean")
MIXED_STAGED = Path("Zcash/Validation/Historical/MixedBlockCommitmentsStaged.lean")
V6_PROJECTION_SPEC = Path("Zcash/Validation/Historical/V6ProjectionSpec.lean")
V6_PROJECTION_PROOFS = Path("Zcash/Validation/Historical/V6ProjectionProofs.lean")
V6_COMPUTED_SPEC = Path("Zcash/Validation/Historical/V6ComputedProjectionSpec.lean")
V6_COMPUTED_EXEC = Path("Zcash/Validation/Historical/V6ComputedProjectionExec.lean")
V6_COMPUTED_PROOFS = Path("Zcash/Validation/Historical/V6ComputedProjectionProofs.lean")
HISTORY_EXEC = Path("Zcash/Validation/Historical/HistoryExec.lean")
MIXED_PROBE = Path("Zcash/Runtime/Historical/MixedBlockProbe.lean")

# These identifiers are part of the mixed whole-block gate's integrity contract.
MUTATION_IDS = (
    "mixed-v5-identity-replaced-with-authorization",
    "mixed-occurrence-reassociated",
    "mixed-authorization-padding",
    "mixed-combined-parent-composition",
    "mixed-pre-v5-placeholder-coupled",
    "mixed-combined-receipt-bypass",
    "mixed-fingerprint-header-representation-coupled",
    "mixed-v6-authorization-placeholder",
    "mixed-v6-single-sha-transaction-id",
    "mixed-v6-omit-late-occurrence",
    "mixed-v6-copy-next-occurrence",
    "mixed-v6-version-scope-cross-tag",
    "mixed-v6-crossed-identity-authorization",
    "mixed-v6-preflight-bypass",
    "mixed-v6-stale-refusal",
    "mixed-v6-contextual-header-bypass",
    "mixed-v6-authorization-source-exec-coupled",
    "mixed-v6-sha256d-transaction-id",
)
POSITIVE_ID = "mixed-mutation-literals-positive"
CONTEXTUAL_HEADER_ID = "mixed-v6-contextual-header-bypass"
SHA_SINGLE_ID = "mixed-v6-single-sha-transaction-id"
SHA_DOUBLE_ID = "mixed-v6-sha256d-transaction-id"
HISTORY_BYPASS_ID = "mixed-v6-history-installation-bypass"
STREAM_BYPASS_ID = "mixed-v6-history-stream-retirement-bypass"
PROBE_TARGET = "mixed_block_commitments_probe"

Mutation = dict[Path, Callable[[str], str]]
Experiment = tuple[str, str, Mutation, set[Path], tuple[str, ...]]


def _v5_identity_as_authorization(text: str) -> str:
    return substitute(text,
        "    (Zcash.Transaction.Identity.V5.digest hash view)\n"
        "    (Zcash.Transaction.AuthorizationCommitment.V5.digest hash view) ⟨rfl, rfl, rfl⟩",
        "    ⟨(Zcash.Transaction.AuthorizationCommitment.V5.digest hash view).raw⟩\n"
        "    (Zcash.Transaction.AuthorizationCommitment.V5.digest hash view) ⟨rfl, rfl, rfl⟩")


def _reassociate_head_occurrence(text: str) -> str:
    return substitute(text,
        "  | index, planned :: plans =>\n"
        "      projectTransaction sha blake index planned :: projectTransactions sha blake (index + 1) plans",
        "  | index, planned :: plans =>\n"
        "      projectTransaction sha blake index (plans.head?.getD planned) ::\n"
        "        projectTransactions sha blake (index + 1) plans")


def _wrong_authorization_padding(text: str) -> str:
    return substitute(text, "    .ok (reduceNodes hash (paddedLeaves leaves))",
                      "    .ok (reduceNodes hash (leaves ++\n"
                      "      List.replicate (paddedLength leaves - leaves.length) preV5Leaf))")


def _swap_combined_parent_and_authorization(text: str) -> str:
    return substitute(text,
        "  parent.toWireBytes ++ authorization.toWireBytes ++ Hash32.zero.toWireBytes",
        "  authorization.toWireBytes ++ parent.toWireBytes ++ Hash32.zero.toWireBytes")


def _pre_v5_source_placeholder(text: str) -> str:
    return substitute(text, "def preV5Leaf : Hash32 := BitVec.allOnes 256",
                      "def preV5Leaf : Hash32 := Hash32.zero")


def _pre_v5_executable_placeholder(text: str) -> str:
    return substitute(text,
        "      Zcash.Commitments.AuthorizationMerkle.preV5Leaf :: authorizationLeavesOf views transactions",
        "      Hash32.zero :: authorizationLeavesOf views transactions")


def _bypass_combined_receipt_comparison(text: str) -> str:
    return substitute(text,
        "  require (requiredCombined.all fun expected => completed.blockCommitment == some expected) .combinedReceipt",
        "  pure ()")


def _fingerprint_as_header_wire_value(text: str) -> str:
    return substitute(text,
        "  BitVec.ofNat 256 (rawDigestValue digest)",
        "  digestWireValue digest")


def _v6_authorization_as_placeholder(text: str) -> str:
    return substitute(text,
        "  | .v6 _ :: views, transaction :: transactions =>\n"
        "      transaction.authDigest.getD Hash32.zero :: authorizationLeavesOf views transactions",
        "  | .v6 _ :: views, _ :: transactions =>\n"
        "      Zcash.Commitments.AuthorizationMerkle.preV5Leaf :: authorizationLeavesOf views transactions")


def _v6_sha_transaction_id(text: str) -> str:
    return substitute(text,
        "  | .v6 view admission =>\n"
        "      Zcash.Validation.Historical.V6ComputedProjection.computed blake view admission",
        "  | .v6 view admission =>\n"
        "      let projected := Zcash.Validation.Historical.V6ComputedProjection.computed blake view admission\n"
        "      { projected with hash := digestWireValue (sha (view.span.extract view.bytes)) }")


def _v6_sha256d_transaction_id(text: str) -> str:
    return substitute(text,
        "  | .v6 view admission =>\n"
        "      Zcash.Validation.Historical.V6ComputedProjection.computed blake view admission",
        "  | .v6 view admission =>\n"
        "      let projected := Zcash.Validation.Historical.V6ComputedProjection.computed blake view admission\n"
        "      { projected with hash := Zcash.Transaction.Identity.PreV5.identify sha (view.span.extract view.bytes) }")


def _skip_constructed_history_comparison(text: str) -> str:
    return substitute(text,
        "  if completed.history = constructed then\n"
        "    (acceptPrepared prepared installation).mapError .rejected\n"
        "  else .error .receiptDisagreement",
        "  (acceptPrepared prepared installation).mapError .rejected")


def _skip_mixed_history_stream_retirement(text: str) -> str:
    return substitute(text,
        "  if let .error (.historyTransport error) := result then\n"
        "    backend.retireRejectedStream error\n",
        "")


def _copy_next_v6_occurrence(text: str) -> str:
    return substitute(text,
        "  | index, planned :: plans =>\n"
        "      projectTransaction sha blake index planned :: projectTransactions sha blake (index + 1) plans",
        "  | index, .v6 _ _ :: (.v6 nextView nextAdmission) :: plans =>\n"
        "      projectTransaction sha blake index (.v6 nextView nextAdmission) ::\n"
        "        projectTransactions sha blake (index + 1) (.v6 nextView nextAdmission :: plans)\n"
        "  | index, planned :: plans =>\n"
        "      projectTransaction sha blake index planned :: projectTransactions sha blake (index + 1) plans")


def _cross_tag_v6_scope(text: str) -> str:
    return substitute(text,
        "      let scope := Zcash.Transaction.Digest.V6.Staged.scope job index 0 none",
        "      let scope : Zcash.Transaction.Digest.V5.Staged.Scope :=\n"
        "        { job, occurrence := index, index := 0, signingRequest := none }")


def _cross_v6_identity_and_authorization(text: str) -> str:
    return substitute(text,
        "            pure (.ok (Zcash.Validation.Historical.V6Projection.assembleDigests\n"
        "              (Zcash.Validation.Historical.V6Projection.fields view) admission\n"
        "              (Zcash.Validation.Historical.V6ComputedProjection.hash32 transactionId)\n"
        "              (Zcash.Validation.Historical.V6ComputedProjection.hash32 authorization) :: projected))",
        "            pure (.ok (Zcash.Validation.Historical.V6Projection.assembleDigests\n"
        "              (Zcash.Validation.Historical.V6Projection.fields view) admission\n"
        "              (Zcash.Validation.Historical.V6ComputedProjection.hash32 authorization)\n"
        "              (Zcash.Validation.Historical.V6ComputedProjection.hash32 transactionId) :: projected))")


def _skip_v6_preflight(text: str) -> str:
    return substitute(text,
        "  match preflight cursor with\n"
        "  | .error error => pure (.error error)",
        "  match preflight cursor with\n"
        "  | .error error => do\n"
        "      let _ ← shaExchange [Zcash.Primitives.Sha256.Batch.request job .blockFingerprint 0 cursor.bytes]\n"
        "      pure (.error error)")


def _restore_v6_refusal(text: str) -> str:
    return substitute(text,
        "  | .v6 body =>\n"
        "      match Zcash.Validation.Historical.V6Projection.checkAdmission\n"
        "          (Zcash.Validation.Historical.V6Projection.fields body) with\n"
        "      | .ok admission => pure (.v6 body admission.down)\n"
        "      | .error error => throw (.v6Admission index error)",
        "  | .v6 _ => throw (.v6Admission index .orchardFlags)")


def _discard_checked_header_digest(text: str) -> str:
    return substitute(text,
        "              if scope.prepared.block.commitment = combined then\n"
        "                pure (.ok ⟨scope, some combined⟩)\n"
        "              else pure (.error .headerCommitment)",
        "              if scope.prepared.block.commitment = combined then\n"
        "                pure (.ok ⟨scope, some combined⟩)\n"
        "              else pure (.ok ⟨scope, none⟩)")


def _v6_authorization_as_identity_source(text: str) -> str:
    changed = substitute(text,
        "    transaction.authDigest = some (roles.authorizationDigest index\n"
        "      (raw.extract view.span.start view.span.stop))",
        "    transaction.authDigest = some (roles.transactionId index\n"
        "      (raw.extract view.span.start view.span.stop))")
    return substitute(changed,
        "  assembleDigests body admission (roles.transactionId scope.index original)\n"
        "    (roles.authorizationDigest scope.index original)",
        "  assembleDigests body admission (roles.transactionId scope.index original)\n"
        "    (roles.transactionId scope.index original)")


def _v6_authorization_as_identity_execution(text: str) -> str:
    return substitute(text,
        "    (hash32 (AuthorizationCommitment.V6.digest hash view).raw)",
        "    (hash32 (Identity.V6.digest hash view).raw)")


def _v6_authorization_record_as_identity(text: str) -> str:
    return substitute(text,
        "  authorization : ∃ auth, Zcash.Transaction.AuthorizationCommitment.V6.DigestSpec hash view auth ∧\n"
        "    tx.authDigest = some (hash32 auth.raw)",
        "  authorization : ∃ id, Zcash.Transaction.Identity.V6.DigestSpec hash view id ∧\n"
        "    tx.authDigest = some (hash32 id.raw)")


def _v6_computed_authorization_proofs_as_identity(text: str) -> str:
    return substitute(text,
        "    authorization := ⟨AuthorizationCommitment.V6.digest hash view,\n"
        "      AuthorizationCommitment.V6.digest_spec hash wire, rfl⟩",
        "    authorization := ⟨Identity.V6.digest hash view,\n"
        "      Identity.V6.digest_spec (hash := hash) localWire, rfl⟩")


def _v6_projection_authorization_proofs_as_identity(text: str) -> str:
    changed = substitute(text,
        "      (assemble roles scope body admission bound).authDigest =\n"
        "        some (roles.authorizationDigest scope.index scope.extract) :=",
        "      (assemble roles scope body admission bound).authDigest =\n"
        "        some (roles.transactionId scope.index scope.extract) :=")
    return substitute(changed,
        "              · change some (roles.authorizationDigest index\n"
        "                    (Scope.ofView index (restrictOccurrence view)).extract) =\n"
        "                    some (roles.authorizationDigest index (raw.extract view.span.start view.span.stop))",
        "              · change some (roles.transactionId index\n"
        "                    (Scope.ofView index (restrictOccurrence view)).extract) =\n"
        "                    some (roles.transactionId index (raw.extract view.span.start view.span.stop))")

def experiments() -> tuple[Experiment, ...]:
    """Return exact source perturbations and their frozen failing literals."""
    return (
        (MUTATION_IDS[0], "implementation-only", {V5_COMPUTED: _v5_identity_as_authorization},
         {V5_COMPUTED, PROJECTION_EXEC}, ("v5IdentityLiteral",)),
        (MUTATION_IDS[1], "implementation-only", {PROJECTION_EXEC: _reassociate_head_occurrence},
         {PROJECTION_EXEC}, ("occurrenceAssociationLiteral", "v6RolesLiteral", "v6StagedRolesLiteral")),
        (MUTATION_IDS[2], "implementation-only", {AUTH_EXEC: _wrong_authorization_padding},
         {AUTH_EXEC}, ("authorizationPaddingLiteral",)),
        (MUTATION_IDS[3], "implementation-only", {HISTORY_AUTH_SPEC: _swap_combined_parent_and_authorization},
         {HISTORY_AUTH_SPEC}, ("combinedCompositionLiteral",)),
        (MUTATION_IDS[4], "coupled-source-execution",
         {AUTH_SPEC: _pre_v5_source_placeholder, PROJECTION_SPEC: _pre_v5_executable_placeholder},
         {AUTH_SPEC, PROJECTION_SPEC, PROJECTION_EXEC}, ("preV5PlaceholderLiteral",)),
        (MUTATION_IDS[5], "integration-classification-bypass",
         {Path("Zcash/Validation/Historical/HistoryExec.lean"): _bypass_combined_receipt_comparison},
         {Path("Zcash/Validation/Historical/HistoryExec.lean"), VALIDATION_EXEC},
         ("combinedReceiptClassificationLiteral",)),
        (MUTATION_IDS[6], "coupled-source-execution",
         {PROJECTION_SPEC: _fingerprint_as_header_wire_value},
         {PROJECTION_SPEC, PROJECTION_EXEC}, ("recordFingerprintLiteral",)),
        (MUTATION_IDS[7], "implementation-only", {PROJECTION_SPEC: _v6_authorization_as_placeholder},
         {PROJECTION_SPEC, PROJECTION_EXEC}, ("v6RolesLiteral",)),
        (MUTATION_IDS[8], "implementation-only", {PROJECTION_EXEC: _v6_sha_transaction_id},
         {PROJECTION_EXEC}, ("v6RolesLiteral", "v6StagedRolesLiteral")),
        (MUTATION_IDS[9], "implementation-only", {PROJECTION_EXEC: _omit_late_v6_from_plan},
         {PROJECTION_EXEC}, ("v6RolesLiteral", "v6StagedRolesLiteral", "v6LateAdmissionNoExchange")),
        (MUTATION_IDS[10], "implementation-only", {PROJECTION_EXEC: _copy_next_v6_occurrence},
         {PROJECTION_EXEC}, ("v6RolesLiteral", "v6StagedRolesLiteral")),
        (MUTATION_IDS[11], "implementation-only", {MIXED_STAGED: _cross_tag_v6_scope},
         {MIXED_STAGED, VALIDATION_EXEC}, ("v6StagedRolesLiteral",)),
        (MUTATION_IDS[12], "implementation-only", {MIXED_STAGED: _cross_v6_identity_and_authorization},
         {MIXED_STAGED, VALIDATION_EXEC}, ("v6StagedRolesLiteral",)),
        (MUTATION_IDS[13], "integration-bypass", {MIXED_STAGED: _skip_v6_preflight},
         {MIXED_STAGED, VALIDATION_EXEC}, ("v6LateAdmissionNoExchange",)),
        (MUTATION_IDS[14], "implementation-only", {PROJECTION_EXEC: _restore_v6_refusal},
         {PROJECTION_EXEC}, ("v6RolesLiteral", "v6StagedRolesLiteral")),
        (MUTATION_IDS[15], "integration-bypass", {VALIDATION_EXEC: _discard_checked_header_digest},
         {VALIDATION_EXEC}, ("checkedHeaderFalseDigestRejected",)),
        (MUTATION_IDS[16], "coupled-transaction-projection-proof-preserving",
         {V6_PROJECTION_SPEC: _v6_authorization_as_identity_source,
          V6_PROJECTION_PROOFS: _v6_projection_authorization_proofs_as_identity,
          V6_COMPUTED_SPEC: _v6_authorization_record_as_identity,
          V6_COMPUTED_EXEC: _v6_authorization_as_identity_execution,
          V6_COMPUTED_PROOFS: _v6_computed_authorization_proofs_as_identity},
         {V6_PROJECTION_SPEC, V6_PROJECTION_PROOFS, V6_COMPUTED_SPEC, V6_COMPUTED_EXEC,
          V6_COMPUTED_PROOFS, PROJECTION_SPEC, PROJECTION_EXEC, MIXED_COMMITMENTS_SPEC,
          MIXED_COMMITMENTS_EXEC, MIXED_STAGED_SPEC, MIXED_STAGED, VALIDATION_EXEC},
         ("v6RolesLiteral", "v6StagedRolesLiteral")),
        (SHA_DOUBLE_ID, "implementation-only", {PROJECTION_EXEC: _v6_sha256d_transaction_id},
         {PROJECTION_EXEC}, ("v6RolesLiteral", "v6StagedRolesLiteral")),
    )


def _positive_row(witness: dict, compiler: dict, commands: list[dict]) -> dict:
    return {
        "class": "unchanged-positive",
        "id": POSITIVE_ID,
        "group": "unchanged-positive",
        "outcome": "accepted",
        "executions": 1,
        "witness": witness,
        "compiler": compiler,
        "compiledModules": 1,
        "commands": commands,
        "diagnostics": [],
    }


def _build_contextual_probe(lean: Path, case: Path, compiler: dict, mutations: Mutation) -> tuple[dict, list[dict], list[dict]]:
    """Build the contextual mutant's executable in a source-isolated Lake project."""
    project = case / "probe-project"
    project.mkdir(parents=True)
    seed_overlay(lean, project, set(mutations))
    inherited_build = project / ".lake"
    if inherited_build.is_symlink():
        inherited_build.unlink()
    elif inherited_build.exists():
        shutil.rmtree(inherited_build)
    patch = []
    for relative, transform in mutations.items():
        original = (lean / relative).read_text()
        target = project / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        candidate = transform(original)
        target.write_text(candidate)
        patch.extend(unified_diff(original.splitlines(keepends=True), candidate.splitlines(keepends=True),
                                  f"a/lean/{relative}", f"b/lean/{relative}"))
    patch_path = case / "probe-source.diff"
    patch_path.write_text("".join(patch))

    lake = os.environ.get("ZPOON_LAKE", "lake")
    commands: list[dict] = []
    prefix, _, _ = run_process(project, case, "probe-compiler",
                                [lake, "env", "lean", "--print-prefix"], commands, timeout=30)
    probe_compiler = identity(Path(prefix.strip()) / "bin/lean", executable=True)
    require(probe_compiler == compiler, "contextual probe compiler differs from literal compiler")
    run_process(project, case, "build-contextual-probe", [lake, "build", PROBE_TARGET],
                commands, timeout=120)
    probe = identity(project / ".lake" / "build" / "bin" / PROBE_TARGET, executable=True)
    artifacts = [probe, identity(patch_path), *(step[stream] for step in commands for stream in ("stdout", "stderr"))]
    return probe, commands, artifacts

def _freeze_sha_witness(directory: Path) -> tuple[Path, Path, dict]:
    request, = [case["request"] for case in fixtures.cases() if case["id"] == "mixed-count-1-v6"]
    result = reference.evaluate(request)
    occurrence, = result["occurrences"]
    require(occurrence["format"] == "v6" and occurrence["ordinal"] == 0,
            "SHA256d witness did not decode exactly one V6")
    start, stop = occurrence["span"]
    raw = bytes.fromhex(request["sourceHex"])[start:stop]
    first = hashlib.sha256(raw).digest()
    second = hashlib.sha256(first).digest()
    anchor = {"ordinal": 0, "span": [start, stop], "version": 6, "txid": occurrence["txid"],
              "authDigest": occurrence["authorizationLeaf"]}
    displayed = {"zip229": anchor["txid"], "singleSha": first[::-1].hex(), "sha256d": second[::-1].hex()}
    require(len(set(displayed.values())) == 3, "the SHA256d witness does not separate both SHA faults from ZIP 229")
    frozen = {"blockRawSha256": result["block"]["rawSha256"], "transactionRawSha256": first.hex(),
              "projection": anchor, "display": displayed}
    expectations = directory / "sha-identity-expectations.json"
    expectations.write_text(json.dumps(frozen, indent=2, sort_keys=True) + "\n")
    query = directory / "sha-identity.request.jsonl"
    replies = [reply for batch in reference.expected_trace(request, result) for reply in batch["replies"]
               if reply.get("version") == 6 and reply.get("occurrence") == 0]
    require(replies, "the SHA256d witness lacks the independently interpreted ZIP 229 messages")
    query.write_text(json.dumps({**request, "sha": [
        {"input": raw.hex(), "digest": first.hex()}, {"input": first.hex(), "digest": second.hex()}],
        "blake": replies}) + "\n")
    return query, expectations, frozen


def _require_sha_identity(observed: dict, frozen: dict, role: str) -> None:
    expected = {**frozen["projection"], "txid": frozen["display"][role]}
    require(observed == expected, f"V6 identity {role}: expected {expected}, observed {observed}")


def _observe_sha_identity(lean: Path, directory: Path, compiler: dict, oleans: Path, query: Path,
                          expectations: Path, frozen: dict, role: str, commands: list[dict]) -> dict:
    inputs = [identity(query), identity(expectations), identity(lean / SHA_WITNESS)]
    _, stdout, _ = run_process(lean, directory, f"pure-v6-identity-{role}",
                                [compiler["path"], "--run", str(SHA_WITNESS)], commands, timeout=30, stdin=query,
                                env=os.environ | {"LEAN_PATH": search_path(lean, oleans)})
    observation = json.loads(Path(stdout).read_text())
    _require_sha_identity(observation, frozen, role)
    require([identity(Path(item["path"])) for item in inputs] == inputs,
            "the original-byte SHA identity witness changed during execution")
    return {"scope": "pure mixed original-byte projection", "role": role, "fixture": inputs[0],
            "expectations": inputs[1], "witness": inputs[2], "expected": frozen, "observed": observation,
            "stdout": commands[-1]["stdout"], "compiledTarget": {
                role: identity(path) for role, path in module_files((oleans / PROJECTION_EXEC).with_suffix(".olean")).items()}}


def run(root: Path, output: Path) -> tuple[list[dict], list[dict]]:
    """Retain an intact compiled positive and isolated semantic mutant kills."""
    root = root.resolve()
    output = output.resolve()
    lean = root / "lean"
    baseline = output / "baseline"
    baseline.mkdir(parents=True)
    lake = os.environ.get("ZPOON_LAKE", "lake")
    prefix = subprocess.check_output([lake, "env", "lean", "--print-prefix"], cwd=lean, text=True).strip()
    compiler = identity(Path(prefix) / "bin/lean", executable=True)
    witness = identity(lean / WITNESS)
    commands: list[dict] = []
    run_process(lean, baseline, "unchanged-literals", [lake, "build", "Tests.MixedBlockMutations"],
                commands, timeout=120)
    build = lean / ".lake/build/lib/lean"
    run_process(lean, baseline, "unchanged-literal-evaluation",
                [compiler["path"], "--json", str(WITNESS)], commands, timeout=30,
                env=os.environ | {"LEAN_PATH": search_path(lean, build)})

    sha_query, sha_expectations, sha_frozen = _freeze_sha_witness(baseline)
    # The positive witness must run on the five files owned by its receipt,
    # not refer outside the run to a mutable Lake build. Share dependencies only.
    positive_build = baseline / "oleans"
    positive_build.mkdir()
    projection = PROJECTION_EXEC.with_suffix(".olean")
    seed_overlay(build, positive_build, {projection})
    for path in module_files(projection).values():
        shutil.copyfile(build / path, positive_build / path)
    positive = _observe_sha_identity(lean, baseline, compiler, positive_build, sha_query, sha_expectations,
                                     sha_frozen, "zip229", commands)
    rows = [{**_positive_row(witness, compiler, commands), "shaIdentityWitness": positive}]
    artifacts = [identity(sha_query), identity(sha_expectations), *positive["compiledTarget"].values(),
                 *(step[stream] for step in commands for stream in ("stdout", "stderr"))]
    for identifier, group, mutations, rebuild, checks in experiments():
        row, evidence = check_experiment(lean, output / identifier, compiler, build, WITNESS,
                                         mutations, rebuild, checks, group)
        row["group"] = group
        row["executions"] = 1
        row["independentWitnesses"] = list(checks)
        if identifier == CONTEXTUAL_HEADER_ID:
            probe, probe_commands, probe_artifacts = _build_contextual_probe(
                lean, output / identifier, compiler, mutations)
            row["probe"] = probe
            row["commands"].extend(probe_commands)
            evidence.extend(probe_artifacts)
        if identifier in {SHA_SINGLE_ID, SHA_DOUBLE_ID}:
            case = output / identifier
            observed = _observe_sha_identity(lean, case, compiler, case / "oleans", sha_query, sha_expectations,
                                             sha_frozen, "sha256d" if identifier == SHA_DOUBLE_ID else "singleSha",
                                             row["commands"])
            row["shaIdentityWitness"] = observed
            evidence.extend((*observed["compiledTarget"].values(), row["commands"][-1]["stdout"], row["commands"][-1]["stderr"]))
        rows.append(row)
        artifacts.extend(evidence)

    require(tuple(row["id"] for row in rows) == (POSITIVE_ID, *MUTATION_IDS),
            "mixed block mutation campaign omitted a required positive or semantic control")
    require(all(row["outcome"] == "semantic-mismatch" for row in rows[1:]),
            "mixed block mutation did not fail its intended literal evaluation")
    require(identity(lean / WITNESS) == witness and identity(Path(compiler["path"]), executable=True) == compiler,
            "mixed block literal witness or compiler changed during mutation campaign")
    # These are genuine compiled after-path experiments; a build alone earns no behavioral credit.
    for identifier, change in (
        (HISTORY_BYPASS_ID, {HISTORY_EXEC: _skip_constructed_history_comparison}),
        (STREAM_BYPASS_ID, {MIXED_PROBE: _skip_mixed_history_stream_retirement}),
    ):
        probe, commands, evidence = _build_contextual_probe(lean, output / identifier, compiler, change)
        patch = output / identifier / "probe-source.diff"
        rows.append({"id": identifier, "class": "integration-bypass", "outcome": "compiled",
                     "probe": probe, "patch": identity(patch), "compiler": compiler, "commands": commands,
                     "rebuildTargets": [PROBE_TARGET]})
        artifacts.extend(evidence)
    return rows, artifacts
