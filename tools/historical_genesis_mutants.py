"""Independent source-genesis omission operators and their proof controls."""
from __future__ import annotations

import json
import os
from pathlib import Path

from historical_mutation import Edit, InvalidMutation, run_bounded, unchanged
from historical_mutants import Operator, ProofRejection
from lean_header import private_imports
from observations import identity, sha256
from qualification import require


SOURCE = "Zcash/Validation/Historical/Spec.lean"
CONTROLS = "Tests.HistoricalGenesisMutationControls"
KERNEL = "Tests.HistoricalGenesisWitnessAudit"
FIXTURES = "Tests.HistoricalGenesisFixtures"
POSITIVE = "source_genesis_positive"
COUNTERMODEL = "genesis_countermodel"
AUDIT_PREFIX = "genesis-witness: "


def _omit(name: str, witness: str, state: str, before: str, line: int,
          diagnostic: str = "unsolved goals") -> tuple[Operator, str]:
    operator = Operator(
        name,
        "source-genesis",
        "source-only",
        "source",
        witness,
        (Edit(SOURCE, "def SourceGenesisState (", before, "True ∧"),),
        proof=CONTROLS,
        proof_rejection=ProofRejection(
            f"{witness} no longer follows from SourceGenesisState",
            f"Tests/HistoricalGenesisMutationControls.lean:{line}:",
            diagnostic,
        ),
        proof_only=True,
        source_obligation="rule:validation:historical-nu63-composition",
    )
    return operator, state


GENESIS_OMISSIONS = {operator.name: (operator, state) for operator, state in (
    _omit(
        "source-genesis-omit-transparent-balance",
        "transparent_balance_is_rejected",
        "transparentNonzero",
        "state.transparentValueBalance = 0 ∧",
        17,
    ),
    _omit(
        "source-genesis-omit-sprout-balance",
        "sprout_balance_is_rejected",
        "sproutNonzero",
        "state.sprout.valueBalance = 0 ∧",
        22,
    ),
    _omit(
        "source-genesis-omit-sapling-balance",
        "sapling_balance_is_rejected",
        "saplingNonzero",
        "state.sapling.valueBalance = 0 ∧",
        27,
    ),
    _omit(
        "source-genesis-omit-sprout-anchor",
        "sprout_anchor_is_rejected",
        "sproutAnchorExtra",
        "state.sprout.anchors = (∅ : Std.TreeMap Hash32 TreeState).insert sprout.root sprout ∧",
        35,
        "Tactic `introN` failed",
    ),
    _omit(
        "source-genesis-omit-sapling-anchor",
        "sapling_anchor_is_rejected",
        "saplingAnchorExtra",
        "state.sapling.anchors = (∅ : HashSet).insert sapling.root sapling.root ∧",
        43,
        "Tactic `introN` failed",
    ),
)}
GENESIS_OPERATORS = tuple(operator for operator, _ in GENESIS_OMISSIONS.values())


def _label(mutated: bool) -> str:
    return "genesis-countermodel" if mutated else "genesis-baseline"


def _declarations(operator: Operator, mutated: bool) -> list[str]:
    return [f"{FIXTURES}.{POSITIVE}",
            f"{FIXTURES}.{COUNTERMODEL}" if mutated else f"{CONTROLS}.{operator.witness}"]


def _kernel_reports(transcript: str) -> list[dict]:
    return [json.loads(line.split(AUDIT_PREFIX, 1)[1]) for line in transcript.splitlines() if AUDIT_PREFIX in line]


def compile_witnesses(lean: Path, directory: Path, operator: Operator, commands: list[dict], *,
                      mutated: bool, seconds: int, memory_mib: int) -> dict:
    _, state = GENESIS_OMISSIONS[operator.name]
    legitimate = "SourceGenesisState controlProfile controlBlock controlState"
    proposition = f"SourceGenesisState controlProfile controlBlock {state}"
    positive, target = _declarations(operator, mutated)
    script = directory / f"{_label(mutated)}.lean"
    with script.open("x", encoding="utf-8") as stream:
        imports = private_imports(lean, [KERNEL] if mutated else [KERNEL, CONTROLS])
        stream.write(f"module\n\npublic import {KERNEL}\n" + "\n".join(imports) + "\n")
        stream.write(f"\nnamespace {FIXTURES}\nopen Zcash.Validation.Historical\n\n")
        if mutated:
            stream.write(f"public theorem {COUNTERMODEL} : {proposition} := by\n  unfold {state}\n  prove_source_genesis\n\n")
        stream.write(f"#audit_genesis_witness {positive} : {legitimate}\n")
        stream.write(f"#audit_genesis_witness {target} : {proposition if mutated else '¬ ' + proposition}\n")
        stream.write(f"\nend {FIXTURES}\n")
    selected = identity(script)
    transcript, _, status = run_bounded(lean, directory, _label(mutated),
                                        [os.environ.get("ZPOON_LAKE", "lake"), "env", "lean", selected["path"]],
                                        commands, seconds=seconds, memory_mib=memory_mib, check=False)
    if mutated and status != 0:
        raise InvalidMutation(f"genesis countermodel did not compile with its kernel audit (exit {status})")
    require(status == 0, f"{operator.name}: baseline genesis audit failed (exit {status})")
    require(unchanged([selected]), f"{operator.name}: audited genesis propositions changed during compilation")
    reports = _kernel_reports(transcript)
    require([report["declaration"] for report in reports] == [positive, target],
            f"{operator.name}: {_label(mutated)} did not audit both exact witness declarations")
    return {"legitimate": reports[0], "target": reports[1], "script": selected, "compilation": commands[-1],
            "specSha256": sha256(lean / SOURCE)}


def require_genesis_comparison(row: dict) -> None:
    name = row["id"]
    operator, _ = GENESIS_OMISSIONS[name]
    require(row.get("formal", {}).get("outcome") == "unchanged-claim-rejected",
            f"{name}: missing unchanged genesis claim rejection")
    comparison = row.get("genesis", {})
    changes = row.get("changes", [])
    require(len(changes) == 1 and changes[0]["path"] == f"lean/{SOURCE}"
            and changes[0]["before"] != changes[0]["after"], f"{name}: wrong isolated genesis edit")
    for role, mutated, revision in (("baseline", False, "before"), ("mutant", True, "after")):
        observed = comparison.get(role, {})
        compilation = observed.get("compilation", {})
        script = observed.get("script", {})
        witnesses = [observed.get("legitimate", {}), observed.get("target", {})]
        require(compilation in row["commands"] and compilation.get("label") == _label(mutated)
                and compilation.get("exitCode") == 0 and compilation.get("timedOut") is False
                and [item.get("declaration") for item in witnesses] == _declarations(operator, mutated),
                f"{name}: missing compiled {role} genesis witness")
        require(observed.get("specSha256") == changes[0][revision]
                and compilation["command"][-2:] == ["lean", script.get("path")]
                and unchanged([script, compilation["stdout"], compilation["stderr"]])
                and _kernel_reports(Path(compilation["stdout"]["path"]).read_text(encoding="utf-8")) == witnesses,
                f"{name}: {role} genesis witnesses differ from the bound compiler output or source edit")
