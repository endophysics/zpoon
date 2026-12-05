"""Compile V6 wire semantic mutants against frozen source-authored literals."""
from __future__ import annotations

import os
from collections.abc import Callable
from pathlib import Path

from observations import identity
from qualification import require, run_process
from v5_wire_mutations import check_experiment, compilation_order, substitute

WITNESS = Path("Tests/WireV6Mutations.lean")
REQUIRED_PROOF_ROOTS = ("Zcash.Validation.Historical.V6ProjectionProofs",)
BASELINE_TARGETS = (*REQUIRED_PROOF_ROOTS, "Tests.WireV6Mutations")

V5_SPEC = Path("Zcash/Transaction/V5/Spec.lean")
V5_EXEC = Path("Zcash/Transaction/V5/Exec.lean")
V6_SPEC = Path("Zcash/Transaction/V6/Spec.lean")
V6_EXEC = Path("Zcash/Transaction/V6/Exec.lean")
V6_PROOFS = Path("Zcash/Transaction/V6/Proofs.lean")
V6_LAYOUT_PROOFS = Path("Zcash/Transaction/V6/LayoutProofs.lean")
V6_VALUE_READBACK_PROOFS = Path("Zcash/Transaction/V6/ValueReadbackProofs.lean")
V6_LOCALITY_PROOFS = Path("Zcash/Transaction/V6/LocalityProofs.lean")
SUPPORTED_SPEC = Path("Zcash/Transaction/Supported/Spec.lean")
SUPPORTED_EXEC = Path("Zcash/Transaction/Supported/Exec.lean")
SUPPORTED_PROOFS = Path("Zcash/Transaction/Supported/Proofs.lean")
SUPPORTED_BLOCK_SPEC = Path("Zcash/Block/Supported/Spec.lean")
SUPPORTED_BLOCK_EXEC = Path("Zcash/Block/Supported/Exec.lean")
SUPPORTED_BLOCK_PROOFS = Path("Zcash/Block/Supported/Proofs.lean")
V6_PROJECTION = Path("Zcash/Validation/Historical/V6ProjectionSpec.lean")
V6_PROJECTION_EXEC = Path("Zcash/Validation/Historical/V6ProjectionExec.lean")
V6_PROJECTION_PROOFS = Path("Zcash/Validation/Historical/V6ProjectionProofs.lean")
MIXED_PROJECTION = Path("Zcash/Validation/Historical/MixedBlockProjectionExec.lean")

PROOF_PRESERVING_CLOSURE = {
    V6_SPEC,
    V6_EXEC,
    V6_PROOFS,
    V6_LAYOUT_PROOFS,
    V6_VALUE_READBACK_PROOFS,
    V6_LOCALITY_PROOFS,
    SUPPORTED_SPEC,
    SUPPORTED_EXEC,
    SUPPORTED_PROOFS,
    SUPPORTED_BLOCK_SPEC,
    SUPPORTED_BLOCK_EXEC,
    SUPPORTED_BLOCK_PROOFS,
    V6_PROJECTION,
    V6_PROJECTION_EXEC,
    V6_PROJECTION_PROOFS,
}

UNCHANGED_ID = "v6-unchanged-literals"
POOL_SUBSTITUTION_ID = "v6-coupled-pool-substitution"
FIELD_ORDER_ID = "v6-coupled-field-order"
MISSING_IRONWOOD_COUNT_ID = "v6-missing-ironwood-count"
CROSS_ADDRESS_ERASURE_ID = "v6-ironwood-cross-address-erasure"
LATE_CAPABILITY_ID = "v6-late-capability-widening"
CROSS_POOL_PROOF_BUDGET_ASSOCIATION_ID = "v6-coupled-cross-pool-proof-budget-association"
IRONWOOD_BUDGET_ASSOCIATION_ID = "v6-coupled-ironwood-budget-association"
SAPLING_BALANCE_ERASURE_ID = "v6-assembled-sapling-balance-erasure"
TRANSPARENT_ORDER_REVERSAL_ID = "v6-assembled-transparent-order-reversal"
POOL_PAYLOAD_SUBSTITUTION_ID = "v6-assembled-pool-payload-substitution"

MUTATION_IDS = (
    UNCHANGED_ID,
    POOL_SUBSTITUTION_ID,
    FIELD_ORDER_ID,
    MISSING_IRONWOOD_COUNT_ID,
    CROSS_ADDRESS_ERASURE_ID,
    LATE_CAPABILITY_ID,
    CROSS_POOL_PROOF_BUDGET_ASSOCIATION_ID,
    IRONWOOD_BUDGET_ASSOCIATION_ID,
    SAPLING_BALANCE_ERASURE_ID,
    TRANSPARENT_ORDER_REVERSAL_ID,
    POOL_PAYLOAD_SUBSTITUTION_ID,
)

POOL_WITNESS = "v6SeparatePools"
WORD_WITNESS = "v6WordOrder"
COUNT_WITNESS = "v6MandatoryIronwoodCount"
CROSS_ADDRESS_WITNESS = "v6IronwoodCrossAddress"
CAPABILITY_WITNESS = "v6LateCapability"
CROSS_POOL_PROOF_BUDGET_ASSOCIATION_WITNESS = "v6CrossPoolProofBudgetAssociation"
IRONWOOD_BUDGET_ASSOCIATION_WITNESS = "v6IronwoodBudgetAssociation"
SAPLING_BALANCE_WITNESS = "v6AssembledSaplingBalance"
TRANSPARENT_ORDER_WITNESS = "v6AssembledTransparentOrder"
POOL_PAYLOAD_WITNESS = "v6AssembledPoolPayloads"
INDEPENDENT_WITNESSES = (
    POOL_WITNESS,
    WORD_WITNESS,
    COUNT_WITNESS,
    CROSS_ADDRESS_WITNESS,
    CAPABILITY_WITNESS,
    CROSS_POOL_PROOF_BUDGET_ASSOCIATION_WITNESS,
    IRONWOOD_BUDGET_ASSOCIATION_WITNESS,
    SAPLING_BALANCE_WITNESS,
    TRANSPARENT_ORDER_WITNESS,
    POOL_PAYLOAD_WITNESS,
)

Mutation = dict[Path, Callable[[str], str]]
Experiment = tuple[str, str, Mutation, set[Path], tuple[str, ...]]


def _swap_pool_relation(text: str) -> str:
    return substitute(text,
        "  ∃ middle, V5.FrontWireSpec cursor view.common middle ∧\n"
        "    SelectsV6 view.version view.groupId ∧\n"
        "      Orchard.WireV5.ViewWireSpec middle view.ironwood next ∧ view.stop = next.position",
        "  ∃ middle, V5.FrontWireSpec cursor { view.common with orchard := view.ironwood } middle ∧\n"
        "    SelectsV6 view.version view.groupId ∧\n"
        "      Orchard.WireV5.ViewWireSpec middle view.common.orchard next ∧ view.stop = next.position")


def _swap_pool_reader(text: str) -> str:
    return substitute(text,
        "  let view : View := { common, ironwood, stop := next.position }",
        "  let view : View :=\n"
        "    { common := { common with orchard := ironwood }\n"
        "      ironwood := common.orchard\n"
        "      stop := next.position }")


def _swap_common_word_spec(text: str) -> str:
    return substitute(text,
        "    UInt32WireSpec cursor view.branchId afterBranch ∧\n"
        "    UInt32WireSpec afterBranch view.lockTime afterLock ∧",
        "    UInt32WireSpec cursor view.lockTime afterBranch ∧\n"
        "    UInt32WireSpec afterBranch view.branchId afterLock ∧")


def _swap_common_word_execution(text: str) -> str:
    text = substitute(text,
        "  let (branchId, afterBranch) ← Words.readUInt32 cursor\n"
        "  let (lockTime, afterLock) ← Words.readUInt32 afterBranch",
        "  let (lockTime, afterBranch) ← Words.readUInt32 cursor\n"
        "  let (branchId, afterLock) ← Words.readUInt32 afterBranch")
    return substitute(text,
        "  let out := Words.appendUInt32 out value.branchId\n"
        "  let out := Words.appendUInt32 out value.lockTime",
        "  let out := Words.appendUInt32 out value.lockTime\n"
        "  let out := Words.appendUInt32 out value.branchId")


def _skip_terminal_ironwood_count(text: str) -> str:
    return substitute(text,
        "  let (ironwood, next) ← Orchard.WireV5.read budget.ironwoodActions budget.ironwoodProofBytes afterOrchard\n"
        "  let view : View :=",
        "  let (ironwood, next) ←\n"
        "    if afterOrchard.position = afterOrchard.limit then\n"
        "      pure\n"
        "        ({ span := { start := afterOrchard.position, stop := afterOrchard.position }\n"
        "           actions := []\n"
        "           tail := none }, afterOrchard)\n"
        "    else Orchard.WireV5.read budget.ironwoodActions budget.ironwoodProofBytes afterOrchard\n"
        "  let view : View :=")


def _erase_ironwood_cross_address(text: str) -> str:
    return substitute(text,
        "def ironwoodBundle (body : Body) : Option Zcash.Pools.Orchard.Historical.Bundle :=\n"
        "  componentBundle body.ironwood",
        "def ironwoodBundle (body : Body) : Option Zcash.Pools.Orchard.Historical.Bundle :=\n"
        "  (componentBundle body.ironwood).map fun bundle =>\n"
        "    { bundle with enableCrossAddress := false }")


def _omit_late_v6_from_plan(text: str) -> str:
    return substitute(text,
        "  | index, view :: views => do\n"
        "      let planned ← planTransaction index view\n"
        "      let rest ← planTransactions (index + 1) views\n"
        "      pure (planned :: rest)",
        "  | index, .v6 _ :: views => planTransactions (index + 1) views\n"
        "  | index, view :: views => do\n"
        "      let planned ← planTransaction index view\n"
        "      let rest ← planTransactions (index + 1) views\n"
        "      pure (planned :: rest)")

def _transpose_cross_pool_proof_budget_relation(text: str) -> str:
    text = substitute(text,
        "  ⟨budget.inputs, budget.outputs, budget.spends, budget.saplingOutputs,\n"
        "    budget.actions, budget.orchardProofBytes⟩",
        "  ⟨budget.inputs, budget.outputs, budget.spends, budget.saplingOutputs,\n"
        "    budget.actions, budget.ironwoodProofBytes⟩")
    text = substitute(text,
        "    view.ironwood.actions.length ≤ budget.ironwoodActions ∧\n"
        "      view.ironwood.proofLength ≤ budget.ironwoodProofBytes",
        "    view.ironwood.actions.length ≤ budget.ironwoodActions ∧\n"
        "      view.ironwood.proofLength ≤ budget.orchardProofBytes")
    return substitute(text,
        "    Nat.le_trans so saplingOutputs, Nat.le_trans a actions, Nat.le_trans p orchardProofBytes⟩,\n"
        "    Nat.le_trans ironwoodActions' ironwoodActions,\n"
        "    Nat.le_trans ironwoodProofBytes' ironwoodProofBytes⟩",
        "    Nat.le_trans so saplingOutputs, Nat.le_trans a actions, Nat.le_trans p ironwoodProofBytes⟩,\n"
        "    Nat.le_trans ironwoodActions' ironwoodActions,\n"
        "    Nat.le_trans ironwoodProofBytes' orchardProofBytes⟩")


def _transpose_cross_pool_proof_budget_execution(text: str) -> str:
    return substitute(text,
        "  let (ironwood, next) ← Orchard.WireV5.read budget.ironwoodActions budget.ironwoodProofBytes afterOrchard",
        "  let (ironwood, next) ← Orchard.WireV5.read budget.ironwoodActions budget.orchardProofBytes afterOrchard")


def _transpose_cross_pool_proof_budget_proofs(text: str) -> str:
    return substitute(text,
        "    have readIronwood : Orchard.WireV5.read budget.ironwoodActions budget.ironwoodProofBytes middle =",
        "    have readIronwood : Orchard.WireV5.read budget.ironwoodActions budget.orchardProofBytes middle =")

def _transpose_ironwood_budget_relation(text: str) -> str:
    text = substitute(text,
        "  ironwoodActions := cursor.remaining / 820\n"
        "  ironwoodProofBytes := cursor.remaining",
        "  ironwoodActions := cursor.remaining\n"
        "  ironwoodProofBytes := cursor.remaining / 820")
    text = substitute(text,
        "    view.ironwood.actions.length ≤ budget.ironwoodActions ∧\n"
        "      view.ironwood.proofLength ≤ budget.ironwoodProofBytes",
        "    view.ironwood.actions.length ≤ budget.ironwoodProofBytes ∧\n"
        "      view.ironwood.proofLength ≤ budget.ironwoodActions")
    return substitute(text,
        "    Nat.le_trans ironwoodActions' ironwoodActions,\n"
        "    Nat.le_trans ironwoodProofBytes' ironwoodProofBytes⟩",
        "    Nat.le_trans ironwoodActions' ironwoodProofBytes,\n"
        "    Nat.le_trans ironwoodProofBytes' ironwoodActions⟩")


def _transpose_ironwood_budget_execution(text: str) -> str:
    return substitute(text,
        "  let (ironwood, next) ← Orchard.WireV5.read budget.ironwoodActions budget.ironwoodProofBytes afterOrchard",
        "  let (ironwood, next) ← Orchard.WireV5.read budget.ironwoodProofBytes budget.ironwoodActions afterOrchard")


def _transpose_ironwood_budget_proofs(text: str) -> str:
    return substitute(text,
        "    have readIronwood : Orchard.WireV5.read budget.ironwoodActions budget.ironwoodProofBytes middle =",
        "    have readIronwood : Orchard.WireV5.read budget.ironwoodProofBytes budget.ironwoodActions middle =")


def _erase_assembled_sapling_balance(text: str) -> str:
    return substitute(text,
        "    saplingBalance := body.saplingBalance",
        "    saplingBalance := 0")


def _reverse_assembled_transparent_outputs(text: str) -> str:
    return substitute(text,
        "    outputs := body.transparentOutputs",
        "    outputs := body.transparentOutputs.reverse")


def _substitute_assembled_pool_payload(text: str) -> str:
    return substitute(text,
        "    ironwood := body.ironwoodBundle }",
        "    ironwood := body.orchardBundle }")


def _module_rows(lean: Path, case: Path, rebuild: set[Path]) -> list[dict]:
    return [
        {
            "module": relative.as_posix(),
            "source": identity(case / "source" / relative),
            "olean": identity((case / "oleans" / relative).with_suffix(".olean")),
        }
        for relative in compilation_order(lean, rebuild)
    ]


def experiments() -> tuple[Experiment, ...]:
    """Production perturbations and their frozen independent rejecting literals."""
    return (
        (POOL_SUBSTITUTION_ID, "coupled-source-execution-nonproof-preserving",
         {V6_SPEC: _swap_pool_relation, V6_EXEC: _swap_pool_reader},
         {V6_SPEC, V6_EXEC}, (POOL_WITNESS,)),
        (FIELD_ORDER_ID, "coupled-source-execution-nonproof-preserving",
         {V5_SPEC: _swap_common_word_spec, V5_EXEC: _swap_common_word_execution},
         {V5_SPEC, V5_EXEC, V6_SPEC, V6_EXEC}, (WORD_WITNESS,)),
        (MISSING_IRONWOOD_COUNT_ID, "implementation-only", {V6_EXEC: _skip_terminal_ironwood_count},
         {V6_EXEC}, (COUNT_WITNESS,)),
        (CROSS_ADDRESS_ERASURE_ID, "implementation-only", {V6_PROJECTION: _erase_ironwood_cross_address},
         {V6_PROJECTION}, (CROSS_ADDRESS_WITNESS,)),
        (LATE_CAPABILITY_ID, "implementation-only", {MIXED_PROJECTION: _omit_late_v6_from_plan},
         {MIXED_PROJECTION}, (CAPABILITY_WITNESS,)),
        (CROSS_POOL_PROOF_BUDGET_ASSOCIATION_ID, "coupled-source-execution-proof-preserving",
         {V6_SPEC: _transpose_cross_pool_proof_budget_relation,
          V6_EXEC: _transpose_cross_pool_proof_budget_execution,
          V6_PROOFS: _transpose_cross_pool_proof_budget_proofs},
         PROOF_PRESERVING_CLOSURE, (CROSS_POOL_PROOF_BUDGET_ASSOCIATION_WITNESS,)),
        (IRONWOOD_BUDGET_ASSOCIATION_ID, "coupled-source-execution-proof-preserving",
         {V6_SPEC: _transpose_ironwood_budget_relation, V6_EXEC: _transpose_ironwood_budget_execution,
          V6_PROOFS: _transpose_ironwood_budget_proofs},
         PROOF_PRESERVING_CLOSURE, (IRONWOOD_BUDGET_ASSOCIATION_WITNESS,)),
        (SAPLING_BALANCE_ERASURE_ID, "implementation-only",
         {V6_PROJECTION: _erase_assembled_sapling_balance},
         {V6_PROJECTION}, (SAPLING_BALANCE_WITNESS,)),
        (TRANSPARENT_ORDER_REVERSAL_ID, "implementation-only",
         {V6_PROJECTION: _reverse_assembled_transparent_outputs},
         {V6_PROJECTION}, (TRANSPARENT_ORDER_WITNESS,)),
        (POOL_PAYLOAD_SUBSTITUTION_ID, "implementation-only",
         {V6_PROJECTION: _substitute_assembled_pool_payload},
         {V6_PROJECTION}, (POOL_PAYLOAD_WITNESS,)),
    )


def _positive_row(witness: dict, compiler: dict, commands: list[dict]) -> dict:
    return {
        "id": MUTATION_IDS[0],
        "class": "unchanged-positive",
        "outcome": "accepted",
        "executions": 1,
        "independentWitnesses": list(INDEPENDENT_WITNESSES),
        "witness": witness,
        "compiler": compiler,
        "compiledModules": len(BASELINE_TARGETS),
        "commands": commands,
        "diagnostics": [],
    }


def run(root: Path, output: Path, *, lake: str, compiler: dict) -> tuple[list[dict], list[dict]]:
    """Build the intact literal witness, then require each semantic kill."""
    root = root.resolve()
    output = output.resolve()
    lean = root / "lean"
    baseline = output / "baseline"
    baseline.mkdir(parents=True)
    require(identity(Path(compiler["path"]), executable=True) == compiler,
            "V6 mutation compiler differs from the caller-supplied context")
    witness = identity(lean / WITNESS)
    commands: list[dict] = []
    run_process(lean, baseline, "unchanged-literals", [lake, "build", *BASELINE_TARGETS],
                commands, timeout=120)
    build = lean / ".lake/build/lib/lean"
    run_process(lean, baseline, "unchanged-literal-evaluation",
                [compiler["path"], "--json", str(WITNESS)], commands, timeout=30,
                env=os.environ | {"LEAN_PATH": str(build)})

    rows = [_positive_row(witness, compiler, commands)]
    # The witness is a selected source input, not a file produced under output.
    artifacts = [step[stream] for step in commands for stream in ("stdout", "stderr")]
    for identifier, category, mutations, rebuild, checks in experiments():
        row, evidence = check_experiment(lean, output / identifier, compiler, build, WITNESS,
                                         mutations, rebuild, checks, category, json_build_diagnostics=True)
        row["executions"] = 1
        row["independentWitnesses"] = list(checks)
        row["rebuildModules"] = [path.as_posix() for path in sorted(rebuild)]
        row["modules"] = _module_rows(lean, output / identifier, rebuild)
        rows.append(row)
        artifacts.extend(evidence)
        artifacts.extend(artifact for module in row["modules"]
                         for artifact in (module["source"], module["olean"]))

    require(tuple(row["id"] for row in rows) == MUTATION_IDS,
            "V6 mutation campaign omitted a required positive or semantic control")
    require(all(row["outcome"] == "semantic-mismatch" for row in rows[1:]),
            "V6 mutation did not fail its intended literal evaluation")
    require(identity(lean / WITNESS) == witness and
            identity(Path(compiler["path"]), executable=True) == compiler,
            "V6 mutation compiler or frozen literal witness changed during execution")
    return rows, artifacts
