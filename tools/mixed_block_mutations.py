"""Compile mixed block-commitment semantic mutants against frozen literals."""
from __future__ import annotations

import os
import subprocess
import shutil
from collections.abc import Callable
from pathlib import Path

from observations import identity
from qualification import require, run_process
from v5_wire_mutations import check_experiment, seed_overlay, substitute
from v6_wire_mutations import _omit_late_v6_from_plan

WITNESS = Path("Tests/MixedBlockMutations.lean")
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
    "mixed-v6-sha-transaction-id",
    "mixed-v6-omit-late-occurrence",
    "mixed-v6-copy-next-occurrence",
    "mixed-v6-version-scope-cross-tag",
    "mixed-v6-crossed-identity-authorization",
    "mixed-v6-preflight-bypass",
    "mixed-v6-stale-refusal",
    "mixed-v6-contextual-header-bypass",
    "mixed-v6-authorization-source-exec-coupled",
)
POSITIVE_ID = "mixed-mutation-literals-positive"
CONTEXTUAL_HEADER_ID = "mixed-v6-contextual-header-bypass"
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
        (MUTATION_IDS[16], "coupled-source-execution-proof-preserving",
         {V6_PROJECTION_SPEC: _v6_authorization_as_identity_source,
          V6_PROJECTION_PROOFS: _v6_projection_authorization_proofs_as_identity,
          V6_COMPUTED_SPEC: _v6_authorization_record_as_identity,
          V6_COMPUTED_EXEC: _v6_authorization_as_identity_execution,
          V6_COMPUTED_PROOFS: _v6_computed_authorization_proofs_as_identity},
         {V6_PROJECTION_SPEC, V6_PROJECTION_PROOFS, V6_COMPUTED_SPEC, V6_COMPUTED_EXEC,
          V6_COMPUTED_PROOFS, PROJECTION_SPEC, PROJECTION_EXEC, MIXED_COMMITMENTS_SPEC,
          MIXED_COMMITMENTS_EXEC, MIXED_STAGED_SPEC, MIXED_STAGED, VALIDATION_EXEC},
         ("v6RolesLiteral", "v6StagedRolesLiteral")),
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
    project.mkdir()
    seed_overlay(lean, project, set(mutations))
    inherited_build = project / ".lake"
    if inherited_build.is_symlink():
        inherited_build.unlink()
    elif inherited_build.exists():
        shutil.rmtree(inherited_build)
    for relative, transform in mutations.items():
        original = (lean / relative).read_text()
        target = project / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(transform(original))

    lake = os.environ.get("ZPOON_LAKE", "lake")
    commands: list[dict] = []
    prefix, _, _ = run_process(project, case, "probe-compiler",
                                [lake, "env", "lean", "--print-prefix"], commands, timeout=30)
    probe_compiler = identity(Path(prefix.strip()) / "bin/lean", executable=True)
    require(probe_compiler == compiler, "contextual probe compiler differs from literal compiler")
    run_process(project, case, "build-contextual-probe", [lake, "build", PROBE_TARGET],
                commands, timeout=120)
    probe = identity(project / ".lake" / "build" / "bin" / PROBE_TARGET, executable=True)
    artifacts = [probe, *(step[stream] for step in commands for stream in ("stdout", "stderr"))]
    return probe, commands, artifacts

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
                env=os.environ | {"LEAN_PATH": str(build)})

    rows = [_positive_row(witness, compiler, commands)]
    artifacts: list[dict] = [*(step[stream] for step in commands for stream in ("stdout", "stderr"))]
    for identifier, group, mutations, rebuild, checks in experiments():
        row, evidence = check_experiment(lean, output / identifier, compiler, build, WITNESS,
                                         mutations, rebuild, checks, group)
        row["group"] = group
        row["executions"] = 1
        row["rebuildModules"] = [path.as_posix() for path in sorted(rebuild)]
        row["independentWitnesses"] = list(checks)
        if identifier == CONTEXTUAL_HEADER_ID:
            probe, probe_commands, probe_artifacts = _build_contextual_probe(
                lean, output / identifier, compiler, mutations)
            row["probe"] = probe
            row["commands"].extend(probe_commands)
            evidence.extend(probe_artifacts)
        rows.append(row)
        artifacts.extend(evidence)

    require(tuple(row["id"] for row in rows) == (POSITIVE_ID, *MUTATION_IDS),
            "mixed block mutation campaign omitted a required positive or semantic control")
    require(all(row["outcome"] == "semantic-mismatch" for row in rows[1:]),
            "mixed block mutation did not fail its intended literal evaluation")
    require(identity(lean / WITNESS) == witness and identity(Path(compiler["path"]), executable=True) == compiler,
            "mixed block literal witness or compiler changed during mutation campaign")
    return rows, artifacts
