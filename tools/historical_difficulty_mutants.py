"""Independent compiled witnesses for historical difficulty division-order mutants."""
from __future__ import annotations

from dataclasses import dataclass
import json
import os
from pathlib import Path

from historical_mutation import Edit, InvalidMutation, run_bounded, unchanged
from historical_mutants import Operator, ProofRejection
from observations import identity, sha256
from qualification import require


SOURCE = "Zcash/Header/Historical/Spec.lean"
EXEC = "Zcash/Header/Historical/Exec.lean"
CONTROLS = "Tests.HistoricalDifficultyMutationControls"
KERNEL = "Tests.HistoricalDifficultyMutationWitnessAudit"
FIXTURES = "Tests.HistoricalDifficultyMutationFixtures"
PROOFS = "Zcash.Header.Historical.Proofs"
AUDIT_PREFIX = "difficulty-witness: "
CORRECT_BITS = 0x0222D600
MUTANT_BITS = 0x02270800


@dataclass(frozen=True)
class WitnessPlan:
    source_bits: int
    execution_bits: int
    changed_paths: tuple[str, ...]


_EXEC_DIVISION = Edit(
    EXEC,
    "def adjustedTargetBits (",
    "((total / window) / Int.toNat span * Int.toNat bounded)",
    "((total / window) * Int.toNat bounded / Int.toNat span)",
)
_SOURCE_DIVISION = Edit(
    SOURCE,
    "def SourceAdjustedTarget (",
    "((total / window) / ideal.toNat * bounded.toNat)",
    "((total / window) * bounded.toNat / ideal.toNat)",
)


def _operator(name: str, kind: str, edits: tuple[Edit, ...], rejection: ProofRejection | None) -> Operator:
    return Operator(
        name,
        "header-difficulty",
        kind,
        "difficulty",
        "legacy-division-order-17x75",
        edits,
        proof=CONTROLS if rejection is not None else PROOFS,
        proof_rejection=rejection,
        proof_only=True,
        source_obligation="rule:header:nu7-spacing-and-difficulty",
        wrong={"sourceBits": MUTANT_BITS, "executionBits": MUTANT_BITS},
    )


DIFFICULTY_OMISSIONS = {
    operator.name: (operator, plan)
    for operator, plan in (
        (
            _operator(
                "difficulty-exec-final-division-order",
                "implementation-only",
                (_EXEC_DIVISION,),
                ProofRejection(
                    "the executable exact division-order anchor",
                    "Tests/HistoricalDifficultyMutationControls.lean:22:",
                    "Tactic `decide` proved that the proposition",
                    ("\nis false\n",),
                ),
            ),
            WitnessPlan(CORRECT_BITS, MUTANT_BITS, (EXEC,)),
        ),
        (
            _operator(
                "difficulty-source-final-division-order",
                "source-only",
                (_SOURCE_DIVISION,),
                ProofRejection(
                    "the independently constructed source retarget anchor",
                    "Tests/HistoricalDifficultyMutationControls.lean:18:",
                    "Tactic `decide` proved that the proposition",
                    ("\nis false\n",),
                ),
            ),
            WitnessPlan(MUTANT_BITS, CORRECT_BITS, (SOURCE,)),
        ),
        (
            _operator(
                "difficulty-coupled-final-division-order",
                "coupled-source-execution",
                (_EXEC_DIVISION, _SOURCE_DIVISION),
                None,
            ),
            WitnessPlan(MUTANT_BITS, MUTANT_BITS, (EXEC, SOURCE)),
        ),
    )
}
DIFFICULTY_OPERATORS = tuple(operator for operator, _ in DIFFICULTY_OMISSIONS.values())


def _label(mutated: bool) -> str:
    return "difficulty-countermodel" if mutated else "difficulty-baseline"


def _reports(transcript: str) -> list[dict]:
    return [json.loads(line.split(AUDIT_PREFIX, 1)[1]) for line in transcript.splitlines() if AUDIT_PREFIX in line]


def _source_witness(bits: int) -> str:
    return f"""theorem source_difficulty_witness :
    SourceDifficulty difficultyConsensus difficultyContext (some {bits:#x}) := by
  apply source_difficulty_from_adjusted
  unfold SourceAdjustedTarget
  dsimp [difficultyPow]
  refine ⟨-1, damping_minus_one, ?_⟩
  exact Or.inr ⟨by decide, by decide, by decide⟩
"""


def _declarations() -> tuple[str, str]:
    return (f"{FIXTURES}.source_difficulty_witness", f"{FIXTURES}.execution_target_witness")


def compile_witnesses(lean: Path, directory: Path, operator: Operator, commands: list[dict], *,
                      mutated: bool, seconds: int, memory_mib: int) -> dict:
    _, plan = DIFFICULTY_OMISSIONS[operator.name]
    source_bits, execution_bits = ((plan.source_bits, plan.execution_bits) if mutated
                                   else (CORRECT_BITS, CORRECT_BITS))
    script = directory / f"{_label(mutated)}.lean"
    with script.open("x", encoding="utf-8") as stream:
        stream.write(f"import {KERNEL}\n")
        stream.write("import Zcash.Header.Historical.Exec\n\n")
        stream.write(f"namespace {FIXTURES}\n\nopen Zcash.Header.Historical\n\n")
        stream.write(_source_witness(source_bits))
        stream.write(
            f"\ntheorem execution_target_witness :\n"
            f"    expectedBitsAt difficultyConsensus 27 difficultyHeaders 2_272 = some {execution_bits:#x} := by\n"
            "  decide +kernel\n\n"
        )
        source, execution = _declarations()
        stream.write(
            f"#audit_difficulty_source_witness source_difficulty_witness : "
            f"SourceDifficulty difficultyConsensus difficultyContext (some {source_bits:#x})\n"
            f"#audit_difficulty_execution_witness execution_target_witness : "
            f"expectedBitsAt difficultyConsensus 27 difficultyHeaders 2_272 = some {execution_bits:#x}\n\n"
        )
        stream.write(f"end {FIXTURES}\n")
    selected = identity(script)
    transcript, _, status = run_bounded(
        lean,
        directory,
        _label(mutated),
        [os.environ.get("ZPOON_LAKE", "lake"), "env", "lean", selected["path"]],
        commands,
        seconds=seconds,
        memory_mib=memory_mib,
        check=False,
    )
    if status != 0:
        role = "mutant" if mutated else "baseline"
        raise InvalidMutation(f"{operator.name}: {role} difficulty witnesses did not compile (exit {status})")
    require(unchanged([selected]), f"{operator.name}: audited difficulty propositions changed during compilation")
    reports = _reports(transcript)
    declarations = _declarations()
    require([report.get("declaration") for report in reports] == list(declarations)
            and [report.get("kind") for report in reports] == ["source", "execution"],
            f"{operator.name}: {_label(mutated)} did not audit both exact difficulty witnesses")
    require(reports[0].get("sourceIndependent") is True and reports[1].get("sourceIndependent") is False,
            f"{operator.name}: difficulty witness audit assigned the wrong implementation boundary")
    return {
        "source": {"outputBits": source_bits, "witness": reports[0]},
        "execution": {"outputBits": execution_bits, "witness": reports[1]},
        "script": selected,
        "compilation": commands[-1],
        "sourceSha256": sha256(lean / SOURCE),
        "execSha256": sha256(lean / EXEC),
    }


def require_difficulty_comparison(row: dict) -> None:
    name = row["id"]
    operator, plan = DIFFICULTY_OMISSIONS[name]
    changes = {change["path"]: change for change in row.get("changes", [])}
    expected_paths = {f"lean/{path}" for path in plan.changed_paths}
    require(set(changes) == expected_paths and all(change["before"] != change["after"] for change in changes.values()),
            f"{name}: wrong isolated difficulty edit")
    if operator.proof_rejection is None:
        require(row.get("checkedChangedClaims") == PROOFS,
                f"{name}: coupled refinement theorem was not compiled unchanged")
    else:
        require(row.get("formal", {}).get("outcome") == "unchanged-claim-rejected",
                f"{name}: missing unchanged difficulty anchor rejection")
    comparison = row.get("difficultyCountermodel", {})
    expected = {
        "baseline": (CORRECT_BITS, CORRECT_BITS, "before"),
        "mutant": (plan.source_bits, plan.execution_bits, "after"),
    }
    for role, (source_bits, execution_bits, revision) in expected.items():
        observed = comparison.get(role, {})
        for field in ("source", "execution", "script", "compilation", "sourceSha256", "execSha256"):
            require(field in observed, f"{name}: missing compiled {role} difficulty {field}")
        source, execution = observed["source"], observed["execution"]
        require("outputBits" in source and "witness" in source,
                f"{name}: missing {role} difficulty source result")
        require("outputBits" in execution and "witness" in execution,
                f"{name}: missing {role} difficulty execution result")
        compilation, script = observed["compilation"], observed["script"]
        witnesses = [source["witness"], execution["witness"]]
        require(compilation in row["commands"] and compilation.get("label") == _label(role == "mutant")
                and compilation.get("exitCode") == 0 and compilation.get("timedOut") is False
                and source["outputBits"] == source_bits and execution["outputBits"] == execution_bits
                and [item.get("declaration") for item in witnesses] == list(_declarations())
                and [item.get("kind") for item in witnesses] == ["source", "execution"],
                f"{name}: missing compiled {role} difficulty witness")
        require(observed["sourceSha256"] == changes.get(f"lean/{SOURCE}", {}).get(revision, observed["sourceSha256"])
                and observed["execSha256"] == changes.get(f"lean/{EXEC}", {}).get(revision, observed["execSha256"])
                and compilation["command"][-2:] == ["lean", script.get("path")]
                and unchanged([script, compilation["stdout"], compilation["stderr"]])
                and _reports(Path(compilation["stdout"]["path"]).read_text(encoding="utf-8")) == witnesses,
                f"{name}: {role} difficulty witnesses differ from the bound compiler output or source edit")
    mutant = comparison["mutant"]
    require((mutant["source"]["outputBits"], mutant["execution"]["outputBits"]) ==
            (plan.source_bits, plan.execution_bits), f"{name}: wrong scoped difficulty mutant outputs")
    require(any(bits == MUTANT_BITS for bits in (plan.source_bits, plan.execution_bits)),
            f"{name}: difficulty mutant has no independent wrong anchor")
