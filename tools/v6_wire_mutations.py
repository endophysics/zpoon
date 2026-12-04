"""Compile V6 wire semantic mutants against frozen source-authored literals."""
from __future__ import annotations

import os
from collections.abc import Callable
from pathlib import Path
import subprocess

from observations import identity
from qualification import require, run_process
from v5_wire_mutations import check_experiment, substitute

WITNESS = Path("Tests/WireV6Mutations.lean")
V5_SPEC = Path("Zcash/Transaction/V5/Spec.lean")
V5_EXEC = Path("Zcash/Transaction/V5/Exec.lean")
V6_SPEC = Path("Zcash/Transaction/V6/Spec.lean")
V6_EXEC = Path("Zcash/Transaction/V6/Exec.lean")
V6_PROJECTION = Path("Zcash/Validation/Historical/V6ProjectionSpec.lean")
MIXED_PROJECTION = Path("Zcash/Validation/Historical/MixedBlockProjectionExec.lean")

MUTATION_IDS = (
    "v6-unchanged-literals",
    "v6-coupled-pool-substitution",
    "v6-coupled-field-order",
    "v6-missing-ironwood-count",
    "v6-ironwood-cross-address-erasure",
    "v6-late-capability-widening",
)

POOL_WITNESS = "v6SeparatePools"
WORD_WITNESS = "v6WordOrder"
COUNT_WITNESS = "v6MandatoryIronwoodCount"
CROSS_ADDRESS_WITNESS = "v6IronwoodCrossAddress"
CAPABILITY_WITNESS = "v6LateCapability"
INDEPENDENT_WITNESSES = (
    POOL_WITNESS,
    WORD_WITNESS,
    COUNT_WITNESS,
    CROSS_ADDRESS_WITNESS,
    CAPABILITY_WITNESS,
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


def experiments() -> tuple[Experiment, ...]:
    """Production perturbations and their frozen independent rejecting literals."""
    return (
        (MUTATION_IDS[1], "coupled-source-execution",
         {V6_SPEC: _swap_pool_relation, V6_EXEC: _swap_pool_reader},
         {V6_SPEC, V6_EXEC}, (POOL_WITNESS,)),
        (MUTATION_IDS[2], "coupled-source-execution",
         {V5_SPEC: _swap_common_word_spec, V5_EXEC: _swap_common_word_execution},
         {V5_SPEC, V5_EXEC, V6_SPEC, V6_EXEC}, (WORD_WITNESS,)),
        (MUTATION_IDS[3], "implementation-only", {V6_EXEC: _skip_terminal_ironwood_count},
         {V6_EXEC}, (COUNT_WITNESS,)),
        (MUTATION_IDS[4], "implementation-only", {V6_PROJECTION: _erase_ironwood_cross_address},
         {V6_PROJECTION}, (CROSS_ADDRESS_WITNESS,)),
        (MUTATION_IDS[5], "implementation-only", {MIXED_PROJECTION: _omit_late_v6_from_plan},
         {MIXED_PROJECTION}, (CAPABILITY_WITNESS,)),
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
        "compiledModules": 1,
        "commands": commands,
        "diagnostics": [],
    }


def run(root: Path, output: Path) -> tuple[list[dict], list[dict]]:
    """Build the intact literal witness, then require each semantic kill."""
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
    run_process(lean, baseline, "unchanged-literals", [lake, "build", "Tests.WireV6Mutations"],
                commands, timeout=120)
    build = lean / ".lake/build/lib/lean"
    run_process(lean, baseline, "unchanged-literal-evaluation",
                [compiler["path"], "--json", str(WITNESS)], commands, timeout=30,
                env=os.environ | {"LEAN_PATH": str(build)})

    rows = [_positive_row(witness, compiler, commands)]
    artifacts: list[dict] = [*(step[stream] for step in commands for stream in ("stdout", "stderr"))]
    for identifier, category, mutations, rebuild, checks in experiments():
        row, evidence = check_experiment(lean, output / identifier, compiler, build, WITNESS,
                                         mutations, rebuild, checks, category)
        row["executions"] = 1
        row["independentWitnesses"] = list(checks)
        row["rebuildModules"] = [path.as_posix() for path in sorted(rebuild)]
        rows.append(row)
        artifacts.extend(evidence)

    require(tuple(row["id"] for row in rows) == MUTATION_IDS,
            "V6 mutation campaign omitted a required positive or semantic control")
    require(all(row["outcome"] == "semantic-mismatch" for row in rows[1:]),
            "V6 mutation did not fail its intended literal evaluation")
    require(identity(lean / WITNESS) == witness and
            identity(Path(compiler["path"]), executable=True) == compiler,
            "V6 mutation compiler or frozen literal witness changed during execution")
    return rows, artifacts
