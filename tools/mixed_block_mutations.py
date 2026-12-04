"""Compile mixed block-commitment semantic mutants against frozen literals."""
from __future__ import annotations

import os
import subprocess
from collections.abc import Callable
from pathlib import Path

from observations import identity
from qualification import require, run_process
from v5_wire_mutations import check_experiment, substitute

WITNESS = Path("Tests/MixedBlockMutations.lean")
V5_COMPUTED = Path("Zcash/Validation/Historical/V5ComputedProjectionExec.lean")
PROJECTION_EXEC = Path("Zcash/Validation/Historical/MixedBlockProjectionExec.lean")
PROJECTION_SPEC = Path("Zcash/Validation/Historical/MixedBlockProjectionSpec.lean")
AUTH_SPEC = Path("Zcash/Commitments/AuthorizationMerkle/Spec.lean")
AUTH_EXEC = Path("Zcash/Commitments/AuthorizationMerkle/Exec.lean")
HISTORY_AUTH_SPEC = Path("Zcash/Commitments/HistoryAuthorization/Spec.lean")
VALIDATION_EXEC = Path("Zcash/Validation/Historical/MixedBlockValidationExec.lean")

# These identifiers are part of the mixed whole-block gate's integrity contract.
MUTATION_IDS = (
    "mixed-v5-identity-replaced-with-authorization",
    "mixed-occurrence-reassociated",
    "mixed-authorization-padding",
    "mixed-combined-parent-composition",
    "mixed-pre-v5-placeholder-coupled",
    "mixed-combined-receipt-bypass",
    "mixed-fingerprint-header-representation-coupled",
)
POSITIVE_ID = "mixed-mutation-literals-positive"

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
    return substitute(text, "      if received = some combined then .ok () else .error .combinedReceipt",
                      "      .ok ()")


def _fingerprint_as_header_wire_value(text: str) -> str:
    return substitute(text,
        "  BitVec.ofNat 256 (rawDigestValue digest)",
        "  digestWireValue digest")


def experiments() -> tuple[Experiment, ...]:
    """Return exact source perturbations and their frozen failing literals."""
    return (
        (MUTATION_IDS[0], "implementation-only", {V5_COMPUTED: _v5_identity_as_authorization},
         {V5_COMPUTED, PROJECTION_EXEC}, ("v5IdentityLiteral",)),
        (MUTATION_IDS[1], "implementation-only", {PROJECTION_EXEC: _reassociate_head_occurrence},
         {PROJECTION_EXEC}, ("occurrenceAssociationLiteral",)),
        (MUTATION_IDS[2], "implementation-only", {AUTH_EXEC: _wrong_authorization_padding},
         {AUTH_EXEC}, ("authorizationPaddingLiteral",)),
        (MUTATION_IDS[3], "implementation-only", {HISTORY_AUTH_SPEC: _swap_combined_parent_and_authorization},
         {HISTORY_AUTH_SPEC}, ("combinedCompositionLiteral",)),
        (MUTATION_IDS[4], "coupled-source-execution",
         {AUTH_SPEC: _pre_v5_source_placeholder, PROJECTION_SPEC: _pre_v5_executable_placeholder},
         {AUTH_SPEC, PROJECTION_SPEC, PROJECTION_EXEC}, ("preV5PlaceholderLiteral",)),
        (MUTATION_IDS[5], "integration-bypass", {VALIDATION_EXEC: _bypass_combined_receipt_comparison},
         {VALIDATION_EXEC}, ("combinedReceiptLiteral",)),
        (MUTATION_IDS[6], "coupled-source-execution",
         {PROJECTION_SPEC: _fingerprint_as_header_wire_value},
         {PROJECTION_SPEC, PROJECTION_EXEC}, ("recordFingerprintLiteral",)),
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
        rows.append(row)
        artifacts.extend(evidence)

    require(tuple(row["id"] for row in rows) == (POSITIVE_ID, *MUTATION_IDS),
            "mixed block mutation campaign omitted a required positive or semantic control")
    require(all(row["outcome"] == "semantic-mismatch" for row in rows[1:]),
            "mixed block mutation did not fail its intended literal evaluation")
    require(identity(lean / WITNESS) == witness and identity(Path(compiler["path"]), executable=True) == compiler,
            "mixed block literal witness or compiler changed during mutation campaign")
    return rows, artifacts
