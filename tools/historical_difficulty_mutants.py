"""Independent compiled witnesses for historical difficulty mutants."""
from __future__ import annotations

from dataclasses import dataclass
import json
import os
from pathlib import Path

from historical_mutation import Edit, InvalidMutation, run_bounded, unchanged
from historical_mutants import Operator, ProofRejection
from lean_header import private_imports
from observations import identity, sha256
from qualification import require


SOURCE = "Zcash/Header/Historical/Spec.lean"
EXEC = "Zcash/Header/Historical/Exec.lean"
ARITHMETIC = "Zcash/Header/Historical/Arithmetic.lean"
HISTORICAL = "Zcash/Header/Historical.lean"
CONTROLS = "Tests.HistoricalDifficultyMutationControls"
MEDIAN_CONTROLS = "Tests.HistoricalDifficultyMedianMutationControls"
CARRY_CONTROLS = "Tests.HistoricalDifficultyMeanCarryMutationControls"
KERNEL = "Tests.HistoricalDifficultyMutationWitnessAudit"
# The retained negative script is compiled outside the package root. Lean 4.35
# assigns its two deliberately private counterexamples to the `_stdin` module.
INDEPENDENCE_CONTROLS = "_private._stdin.0.Tests.HistoricalDifficultyWitnessAuditControls"
INDEPENDENCE_CONTROL_SOURCE = "Tests/HistoricalDifficultyWitnessAuditControls.lean"
INDEPENDENCE_REJECTIONS = (
    {"declaration": f"{INDEPENDENCE_CONTROLS}.median_source_routed_witness",
     "dependency": "Zcash.Header.Historical.median_source"},
    {"declaration": f"{INDEPENDENCE_CONTROLS}.expectedBitsAt_sound_routed_witness",
     "dependency": "Zcash.Header.Historical.expectedBitsAt_sound"},
)
FIXTURES = "Tests.HistoricalDifficultyMutationFixtures"
PROOFS = "Zcash.Header.Historical.Proofs"
AUDIT_PREFIX = "difficulty-witness: "
REJECTION_PREFIX = "difficulty-witness-rejection: "


@dataclass(frozen=True)
class SourceCase:
    name: str
    consensus: str
    context: str
    headers: str
    candidate_time: str
    parent_height: str
    older: str
    sample: str
    total: int
    parent_median: int
    older_median: int
    not_limit: str
    partition: str
    target_sum: str
    parent_ordered: str
    older_ordered: str
    quotient: int
    remainder: int


@dataclass(frozen=True)
class WitnessPlan:
    case: SourceCase
    baseline_source_bits: int
    baseline_execution_bits: int
    mutant_source_bits: int
    mutant_execution_bits: int
    changed_paths: tuple[str, ...]
    source_uses_even_lower_median: bool = False


_LEGACY = SourceCase(
    "legacy-division-order",
    "difficultyConsensus",
    "difficultyContext",
    "difficultyHeaders",
    "2_272",
    "27",
    "olderHeaders",
    "targetHeaders",
    170_000,
    2_271,
    1_000,
    "difficulty_not_limit",
    "difficulty_partition",
    "difficulty_target_sum",
    "List.replicate 11 2_271",
    "List.replicate 11 1_000",
    -1,
    0,
)

_EVEN = SourceCase(
    "even-shortened-older-median",
    "(nu7DifficultyConsensus 102)",
    "evenContext",
    "evenHeaders",
    "3_601",
    "103",
    "evenOlder",
    "evenTargets",
    13_369_344,
    3_550,
    2_000,
    "even_not_limit",
    "even_partition",
    "even_target_sum",
    "[3_500, 3_510, 3_520, 3_530, 3_540, 3_550, 3_560, 3_570, 3_580, 3_590, 3_600]",
    "[1_000, 2_000]",
    -250,
    0,
)

_MEAN_CARRY = SourceCase(
    "mean-remainder-carry",
    "(nu7DifficultyConsensus 1_000)",
    "meanCarryContext",
    "meanCarryHeaders",
    "6_000",
    "999",
    "meanCarryOlder",
    "meanCarryTargets",
    26_010_000,
    5_000,
    2_450,
    "meanCarry_not_limit",
    "meanCarry_partition",
    "meanCarry_target_sum",
    "[4_965, 4_972, 4_979, 4_986, 4_993, 5_000, 5_007, 5_014, 5_021, 5_028, 5_035]",
    "[2_415, 2_422, 2_429, 2_436, 2_443, 2_450, 2_457, 2_464, 2_471, 2_478, 2_485]",
    0,
    0,
)

_MEAN_UPWARD = SourceCase(
    "mean-upward-rounding",
    "(nu7DifficultyConsensus 1_000)",
    "meanUpwardContext",
    "meanUpwardHeaders",
    "6_000",
    "999",
    "meanUpwardOlder",
    "meanUpwardTargets",
    26_009_999,
    5_000,
    2_450,
    "meanUpward_not_limit",
    "meanUpward_partition",
    "meanUpward_target_sum",
    _MEAN_CARRY.parent_ordered,
    _MEAN_CARRY.older_ordered,
    0,
    0,
)

_CAP = SourceCase(
    "pow-limit-final-cap",
    "(nu7DifficultyConsensus 1_000)",
    "capContext",
    "capHeaders",
    "6_000",
    "999",
    "capOlder",
    "capTargets",
    26_738_688,
    15_100,
    100,
    "cap_not_limit",
    "cap_partition",
    "cap_target_sum",
    "[15_065, 15_072, 15_079, 15_086, 15_093, 15_100, 15_107, 15_114, 15_121, 15_128, 15_135]",
    "[65, 72, 79, 86, 93, 100, 107, 114, 121, 128, 135]",
    3_112,
    2,
)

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
_SOURCE_EVEN_MEDIAN = Edit(
    ARITHMETIC,
    "def SourceMedian (",
    "value = ordered.getD (values.length / 2) 0",
    "value = ordered.getD (if values.length % 2 = 0 then values.length / 2 - 1 else values.length / 2) 0",
)
_EXEC_EVEN_MEDIAN = (
    Edit(
        HISTORICAL,
        "def median (",
        "(sortNat values).getD (values.length / 2) 0",
        "(sortNat values).getD (if values.length % 2 = 0 then values.length / 2 - 1 else values.length / 2) 0",
    ),
    Edit(
        HISTORICAL,
        "theorem median_has_sorted_permutation (",
        "median values = ordered.getD (values.length / 2) 0",
        "median values = ordered.getD (if values.length % 2 = 0 then values.length / 2 - 1 else values.length / 2) 0",
    ),
)
_EXEC_MEAN_CARRY = Edit(
    EXEC,
    "def retargetBits (",
    "adjustedTargetBits pow window spacing.seconds values.sum (medianTimePast headers) (medianAt headers firstIndex)",
    "adjustedTargetBits pow window spacing.seconds ((values.map (fun target => target / window)).sum * window) "
    "(medianTimePast headers) (medianAt headers firstIndex)",
)
_EXEC_MEAN_UPWARD = Edit(
    EXEC,
    "def adjustedTargetBits (",
    "((total / window) / Int.toNat span * Int.toNat bounded)",
    "(((total + window - 1) / window) / Int.toNat span * Int.toNat bounded)",
)
_SOURCE_MEAN_UPWARD = Edit(
    SOURCE,
    "def SourceAdjustedTarget (",
    "((total / window) / ideal.toNat * bounded.toNat)",
    "(((total + window - 1) / window) / ideal.toNat * bounded.toNat)",
)
_EXEC_CAP = Edit(
    EXEC,
    "def adjustedTargetBits (",
    "min pow.powLimit ((total / window) / Int.toNat span * Int.toNat bounded)",
    "((total / window) / Int.toNat span * Int.toNat bounded)",
)
_SOURCE_CAP = Edit(
    SOURCE,
    "def SourceAdjustedTarget (",
    "min pow.powLimit ((total / window) / ideal.toNat * bounded.toNat)",
    "((total / window) / ideal.toNat * bounded.toNat)",
)


def _operator(name: str, kind: str, plan: WitnessPlan, edits: tuple[Edit, ...],
              rejection: ProofRejection | None, proof: str) -> Operator:
    return Operator(
        name,
        "header-difficulty",
        kind,
        "difficulty",
        plan.case.name,
        edits,
        proof=proof if rejection is not None else PROOFS,
        proof_rejection=rejection,
        proof_only=True,
        source_obligation="rule:header:nu7-spacing-and-difficulty",
        wrong={"sourceBits": plan.mutant_source_bits, "executionBits": plan.mutant_execution_bits},
    )


def _rejection(claim: str, target: str, line: int) -> ProofRejection:
    return ProofRejection(
        claim,
        f"{target.replace('.', '/')}.lean:{line}:",
        "Tactic `decide` proved that the proposition",
        ("\nis false\n",),
    )


def _entry(name: str, kind: str, case: SourceCase, baseline_source_bits: int, baseline_execution_bits: int,
           mutant_source_bits: int, mutant_execution_bits: int, changed_paths: tuple[str, ...],
           edits: tuple[Edit, ...], rejection: ProofRejection | None, *, even_lower: bool = False,
           proof: str = CONTROLS) -> tuple[Operator, WitnessPlan]:
    plan = WitnessPlan(case, baseline_source_bits, baseline_execution_bits, mutant_source_bits,
                       mutant_execution_bits, changed_paths, even_lower)
    return _operator(name, kind, plan, edits, rejection, proof), plan




DIFFICULTY_OMISSIONS = {
    operator.name: (operator, plan)
    for operator, plan in (
        _entry(
            "difficulty-exec-final-division-order",
            "implementation-only",
            _LEGACY,
            0x0222D600,
            0x0222D600,
            0x0222D600,
            0x02270800,
            (EXEC,),
            (_EXEC_DIVISION,),
            _rejection("the executable exact division-order anchor", CONTROLS, 50),
        ),
        _entry(
            "difficulty-source-final-division-order",
            "source-only",
            _LEGACY,
            0x0222D600,
            0x0222D600,
            0x02270800,
            0x0222D600,
            (SOURCE,),
            (_SOURCE_DIVISION,),
            _rejection("the independently constructed source retarget anchor", CONTROLS, 46),
        ),
        _entry(
            "difficulty-coupled-final-division-order",
            "coupled-source-execution",
            _LEGACY,
            0x0222D600,
            0x0222D600,
            0x02270800,
            0x02270800,
            (EXEC, SOURCE),
            (_EXEC_DIVISION, _SOURCE_DIVISION),
            None,
        ),
        _entry(
            "difficulty-source-even-upper-median",
            "source-only",
            _EVEN,
            0x0301CA34,
            0x0301CA34,
            0x0301FC02,
            0x0301CA34,
            (ARITHMETIC,),
            (_SOURCE_EVEN_MEDIAN,),
            _rejection("the independently constructed upper median for a shortened even endpoint", MEDIAN_CONTROLS, 28),
            even_lower=True,
            proof=MEDIAN_CONTROLS,
        ),
        _entry(
            "difficulty-exec-even-upper-median",
            "implementation-only",
            _EVEN,
            0x0301CA34,
            0x0301CA34,
            0x0301CA34,
            0x0301FC02,
            (HISTORICAL,),
            _EXEC_EVEN_MEDIAN,
            _rejection("the executable upper median for a shortened even endpoint", MEDIAN_CONTROLS, 42),
            proof=MEDIAN_CONTROLS,
        ),
        _entry(
            "difficulty-coupled-even-upper-median",
            "coupled-source-execution",
            _EVEN,
            0x0301CA34,
            0x0301CA34,
            0x0301FC02,
            0x0301FC02,
            (ARITHMETIC, HISTORICAL),
            (_SOURCE_EVEN_MEDIAN, *_EXEC_EVEN_MEDIAN),
            None,
            even_lower=True,
        ),
        _entry(
            "difficulty-exec-mean-remainder-carry",
            "implementation-only",
            _MEAN_CARRY,
            0x0303E418,
            0x0303E418,
            0x0303E418,
            0x0303DA22,
            (EXEC,),
            (_EXEC_MEAN_CARRY,),
            _rejection("the executable target mean preserves all remainder carry", CARRY_CONTROLS, 17),
            proof=CARRY_CONTROLS,
        ),
        _entry(
            "difficulty-coupled-mean-upward-rounding",
            "coupled-source-execution",
            _MEAN_UPWARD,
            0x0303DA22,
            0x0303DA22,
            0x0303E418,
            0x0303E418,
            (EXEC, SOURCE),
            (_EXEC_MEAN_UPWARD, _SOURCE_MEAN_UPWARD),
            None,
        ),
        _entry(
            "difficulty-coupled-final-pow-limit-cap",
            "coupled-source-execution",
            _CAP,
            0x03040000,
            0x03040000,
            0x03053D24,
            0x03053D24,
            (EXEC, SOURCE),
            (_EXEC_CAP, _SOURCE_CAP),
            None,
        ),
    )
}
DIFFICULTY_OPERATORS = tuple(operator for operator, _ in DIFFICULTY_OMISSIONS.values())


def _label(mutated: bool) -> str:
    return "difficulty-countermodel" if mutated else "difficulty-baseline"


def _reports(transcript: str) -> list[dict]:
    return [json.loads(line.split(AUDIT_PREFIX, 1)[1]) for line in transcript.splitlines() if AUDIT_PREFIX in line]


def _source_witness(plan: WitnessPlan, bits: int, *, mutated: bool) -> str:
    case = plan.case
    older_median = 1_000 if mutated and plan.source_uses_even_lower_median else case.older_median
    quotient = 0 if mutated and plan.source_uses_even_lower_median else case.quotient
    return f"""public theorem source_difficulty_witness :
    SourceDifficulty {case.consensus} {case.context} (some {bits:#x}) := by
  apply source_difficulty_from_components
    (older := {case.older}) (sample := {case.sample})
    (total := {case.total:_}) (parentMedian := {case.parent_median:_}) (olderMedian := {older_median:_})
  · exact {case.not_limit}
  · simpa [sourceAveragingWindow, sourceNu7ActiveAt, nu7DifficultyConsensus, difficultyConsensus,
      difficultyPow, {case.context}, postNu7AveragingWindow] using
      {case.partition}
  · exact {case.target_sum}
  · unfold SourceMedianTime SourceMedian
    refine ⟨{case.parent_ordered}, ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold SourceMedianTime SourceMedian
    refine ⟨{case.older_ordered}, ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold SourceAdjustedTarget
    dsimp [sourceAveragingWindow, sourceTargetSpacing, sourceNu7ActiveAt, nu7DifficultyConsensus,
      difficultyConsensus, difficultyPow, {case.context}, postNu7AveragingWindow, postNu7TargetSpacing]
    refine ⟨{quotient}, ?_, ?_⟩
    · refine ⟨by decide, {case.remainder}, by decide, ?_, ?_⟩
      · intro _
        omega
      · intro _
        omega
    · exact Or.inr ⟨by decide, by decide, by decide⟩
"""


def _declarations() -> tuple[str, str]:
    return (f"{FIXTURES}.source_difficulty_witness", f"{FIXTURES}.execution_target_witness")


def compile_witnesses(lean: Path, directory: Path, operator: Operator, commands: list[dict], *,
                      mutated: bool, seconds: int, memory_mib: int) -> dict:
    _, plan = DIFFICULTY_OMISSIONS[operator.name]
    source_bits, execution_bits = (
        (plan.mutant_source_bits, plan.mutant_execution_bits) if mutated
        else (plan.baseline_source_bits, plan.baseline_execution_bits)
    )
    case = plan.case
    script = directory / f"{_label(mutated)}.lean"
    with script.open("x", encoding="utf-8") as stream:
        imports = private_imports(lean, [KERNEL, "Zcash.Header.Historical.Exec"])
        stream.write(f"module\n\npublic import {KERNEL}\n" + "\n".join(imports) + "\n\n")
        stream.write(f"namespace {FIXTURES}\n\nopen Zcash.Header.Historical\n\n")
        stream.write(_source_witness(plan, source_bits, mutated=mutated))
        stream.write(
            f"\npublic theorem execution_target_witness :\n"
            f"    expectedBitsAt {case.consensus} {case.parent_height} {case.headers} {case.candidate_time} = "
            f"some {execution_bits:#x} := by\n"
            "  decide +kernel\n\n"
        )
        source, execution = _declarations()
        stream.write(
            f"#audit_difficulty_source_witness source_difficulty_witness : "
            f"SourceDifficulty {case.consensus} {case.context} (some {source_bits:#x})\n"
            f"#audit_difficulty_execution_witness execution_target_witness : "
            f"expectedBitsAt {case.consensus} {case.parent_height} {case.headers} {case.candidate_time} = "
            f"some {execution_bits:#x}\n\n"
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
    expected_declarations = [[edit.path, edit.declaration] for edit in operator.edits]
    return {
        "source": {"outputBits": source_bits, "witness": reports[0]},
        "execution": {"outputBits": execution_bits, "witness": reports[1]},
        "script": selected,
        "compilation": commands[-1],
        "sourceSha256": sha256(lean / SOURCE),
        "execSha256": sha256(lean / EXEC),
        "editedSourceSha256": {path: sha256(lean / path) for path in plan.changed_paths},
        "editedDeclarations": expected_declarations,
        "sourceCase": case.name,
    }


def _source_audit_is_closed(witness: dict) -> bool:
    expected_fields = {
        "kind", "declaration", "proposition", "axioms", "transitiveModules", "sourceClosure",
        "sourceDependencies", "sourceIndependent",
    }
    modules = witness.get("sourceClosure")
    dependencies = witness.get("sourceDependencies")
    return (set(witness) == expected_fields
            and witness.get("sourceIndependent") is True
            and modules == witness.get("transitiveModules")
            and isinstance(modules, list)
            and isinstance(dependencies, list)
            and dependencies == []
            and all(module not in {"Zcash.Header.Historical.Exec", "Zcash.Header.Historical.Proofs"}
                    for module in modules))


def _execution_audit_is_exact(witness: dict) -> bool:
    return (set(witness) == {
        "kind", "declaration", "proposition", "axioms", "transitiveModules", "sourceClosure",
        "sourceDependencies", "sourceIndependent",
    }
            and witness.get("sourceIndependent") is False
            and witness.get("sourceClosure") == witness.get("transitiveModules")
            and isinstance(witness.get("sourceClosure"), list)
            and isinstance(witness.get("sourceDependencies"), list))


def require_difficulty_comparison(row: dict) -> None:
    name = row["id"]
    operator, plan = DIFFICULTY_OMISSIONS[name]
    changes = {change["path"]: change for change in row.get("changes", [])}
    expected_paths = {f"lean/{path}" for path in plan.changed_paths}
    require(set(changes) == expected_paths and all(change["before"] != change["after"] for change in changes.values()),
            f"{name}: wrong isolated difficulty edit")
    require(row.get("obligation") == operator.source_obligation
            and row.get("fileAndDeclaration") == [[edit.path, edit.declaration] for edit in operator.edits],
            f"{name}: difficulty contract or edited declaration changed")
    if operator.proof_rejection is None:
        require(row.get("checkedChangedClaims") == PROOFS,
                f"{name}: coupled refinement theorem was not compiled unchanged")
    else:
        require(row.get("formal", {}).get("outcome") == "unchanged-claim-rejected",
                f"{name}: missing unchanged difficulty anchor rejection")
    comparison = row.get("difficultyCountermodel", {})
    expected = {
        "baseline": (plan.baseline_source_bits, plan.baseline_execution_bits, "before"),
        "mutant": (plan.mutant_source_bits, plan.mutant_execution_bits, "after"),
    }
    required_observed_fields = (
        "source", "execution", "script", "compilation", "sourceSha256", "execSha256",
        "editedSourceSha256", "editedDeclarations", "sourceCase",
    )
    for role, (source_bits, execution_bits, revision) in expected.items():
        observed = comparison.get(role, {})
        for field in required_observed_fields:
            require(field in observed, f"{name}: missing compiled {role} difficulty {field}")
        require(set(observed) == set(required_observed_fields),
                f"{name}: unknown compiled {role} difficulty field")
        source, execution = observed["source"], observed["execution"]
        for field, data in (("source", source), ("execution", execution)):
            require(isinstance(data, dict) and "outputBits" in data and "witness" in data,
                    f"{name}: missing {role} difficulty {field} result")
        require(set(source) == {"outputBits", "witness"} and set(execution) == {"outputBits", "witness"},
                f"{name}: missing {role} difficulty source or executable result")
        compilation, script = observed["compilation"], observed["script"]
        witnesses = [source["witness"], execution["witness"]]
        expected_hashes = {path: changes[f"lean/{path}"][revision] for path in plan.changed_paths}
        require(compilation in row["commands"] and compilation.get("label") == _label(role == "mutant")
                and compilation.get("exitCode") == 0 and compilation.get("timedOut") is False
                and source["outputBits"] == source_bits and execution["outputBits"] == execution_bits
                and [item.get("declaration") for item in witnesses] == list(_declarations())
                and [item.get("kind") for item in witnesses] == ["source", "execution"]
                and _source_audit_is_closed(source["witness"])
                and _execution_audit_is_exact(execution["witness"]),
                f"{name}: missing compiled {role} difficulty witness")
        require(observed["sourceSha256"] == changes.get(f"lean/{SOURCE}", {}).get(revision, observed["sourceSha256"])
                and observed["execSha256"] == changes.get(f"lean/{EXEC}", {}).get(revision, observed["execSha256"])
                and observed["editedSourceSha256"] == expected_hashes
                and observed["editedDeclarations"] == [[edit.path, edit.declaration] for edit in operator.edits]
                and observed["sourceCase"] == plan.case.name
                and compilation["command"][-2:] == ["lean", script.get("path")]
                and unchanged([script, compilation["stdout"], compilation["stderr"]])
                and _reports(Path(compilation["stdout"]["path"]).read_text(encoding="utf-8")) == witnesses,
                f"{name}: {role} difficulty witnesses differ from the bound compiler output or source edit")
    baseline = comparison["baseline"]
    mutant = comparison["mutant"]
    require((mutant["source"]["outputBits"], mutant["execution"]["outputBits"]) ==
            (plan.mutant_source_bits, plan.mutant_execution_bits)
            and (baseline["source"]["outputBits"], baseline["execution"]["outputBits"]) !=
            (mutant["source"]["outputBits"], mutant["execution"]["outputBits"]),
            f"{name}: wrong scoped difficulty mutant outputs")
