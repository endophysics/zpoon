"""Bounded byte, tree, cache and association checks; no admission claim."""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import sys

GATE = "history-mmr-component"
TARGET = "historical_history_component"
COMPONENTS = frozenset({
    "history_mmr_constructed_v1", "history_mmr_constructed_v2", "history_mmr_constructed_v3",
    "history_mmr_cache_rejections", "history_mmr_capacity", "history_mmr_bag_shape",
    "history_mmr_shared_backend_scope",
})
REFERENCE_TESTS = {
    "history-independent-reference": "history_reference_controls.py",
    "history-stage-evidence-controls": "history_stage_runtime_controls.py",
    "history-raw-evidence-controls": "historical_history_evidence_controls.py",
    "history-review-evidence-controls": "history_review_evidence_controls.py",
}
LEAN_CONTROLS = {
    "history-stage-reply-controls": "HistoryStagedRuntime",
    "history-raw-source-binding": "HistorySourceControls",
    "history-numeric-boundaries": "HistoryNumericControls",
}
FAMILIES = COMPONENTS | REFERENCE_TESTS.keys() | LEAN_CONTROLS.keys() | {
    "history-coupled-timestamps", "history-raw-work-mutation", "history-case-omission-controls",
}


def _coupled_timestamp(root, output, arguments):
    from historical_mutation import Edit, build_lean, isolated_lean, run_bounded
    from observations import identity
    from qualification import require
    from history_review_evidence import load_json, validate_timestamp_mutant

    edits = (
        Edit("Zcash/Commitments/History/NodeSpec.lean", "def sourceParent (",
             "firstTime := left.firstTime", "firstTime := min left.firstTime right.firstTime"),
        Edit("Zcash/Commitments/History/NodeProofs.lean", "theorem sourceParent_boundaries (",
             "parent.firstTime = left.firstTime", "parent.firstTime = min left.firstTime right.firstTime"),
    )
    work = output / "coupled-timestamps"
    work.mkdir()
    evidence, commands = {}, []
    with isolated_lean(root, work, edits, evidence) as mutant:
        # Rebuild the correspondence as well as the executable. A failed
        # proof or process exit cannot earn a behavioral mutation kill.
        for target in ("Zcash.Commitments.History.FrontierProofs", TARGET):
            build_lean(mutant, work, target, commands, seconds=100, memory_mib=4096)
        binary = work / TARGET
        shutil.copy2(mutant / ".lake/build/bin" / TARGET, binary)
        executable = identity(binary, executable=True)
        _, stdout, _ = run_bounded(mutant, work, "minimum-timestamp", [
            str(binary), str(arguments.blake_backend.resolve(strict=True)),
        ], commands, seconds=20, memory_mib=4096)
        witness = validate_timestamp_mutant(root, load_json(stdout.read_text(encoding="utf-8")))
        require(identity(binary, executable=True) == executable, "coupled timestamp executable changed")
    return {"id": "history-coupled-timestamps", "outcome": "behavioral-kill", "executions": 1,
            "mutantExecutable": executable, "commands": commands, **witness, **evidence}


def _validate_lanes(stdout_by_family, expected):
    from history_review_evidence import validate_cases
    from qualification import require

    require(stdout_by_family.keys() == expected.keys(), "missing or extra History Lean control family")
    return {family: validate_cases(stdout_by_family[family], rows) for family, rows in expected.items()}


def _omission_controls(root, output, lake, stdout_by_family, expected, cases):
    """Actual weakened Lean modules still execute successfully; neither can earn credit."""
    from history_review_evidence import CASE_PREFIX
    from observations import identity
    from qualification import require, run_process

    edits = (
        ("drop-stage-case", "history-stage-reply-controls", 'checkFailure "wrong-role"', ("wrong-role",)),
        ("substitute-stage-case", "history-stage-reply-controls", 'checkFailure "wrong-role"', ()),
        ("drop-raw-case", "history-raw-source-binding", 'rawCase "v4-moved-activity"', ("v4-moved-activity",)),
        ("drop-v5-case", "history-raw-source-binding", 'rawCase "v5-structural"', ("v5-structural",)),
        ("drop-v6-case", "history-raw-source-binding", 'rawCase "v6-structural"', ("v6-structural",)),
        ("drop-compact-boundary", "history-numeric-boundaries", "for value in [252, 253,",
         ("v1-compact-253", "v2-compact-253", "v3-compact-253")),
    )
    artifacts = []
    for label, family, victim, missing_ids in edits:
        original = (root / "lean/Tests" / f"{LEAN_CONTROLS[family]}.lean").read_text(encoding="utf-8")

        def invocation(anchor):
            line, = [line for line in original.splitlines(keepends=True) if anchor in line]
            return line

        mutant = output / (label.title().replace("-", "") + ".lean")
        original_line = invocation(victim)
        if not missing_ids:
            replacement = invocation('checkFailure "wrong-phase"')
        elif label == "drop-compact-boundary":
            replacement = original_line.replace("252, 253,", "252,", 1)
        else:
            replacement = ""
        mutant.write_text(original.replace(original_line, replacement, 1), encoding="utf-8")
        source = identity(mutant)
        _, stdout, _ = run_process(root / "lean", output, label, [
            lake, "env", "lean", f"--root={output}", str(mutant),
        ], cases, timeout=20)
        shortened = Path(stdout).read_text(encoding="utf-8")
        prior_count = sum(line.startswith(CASE_PREFIX) for line in stdout_by_family[family].splitlines())
        actual_count = sum(line.startswith(CASE_PREFIX) for line in shortened.splitlines())
        require(actual_count == prior_count - len(missing_ids) and identity(mutant) == source,
                f"{label}: did not produce the intended case inventory change")
        diagnostic = ("missing History cases: " + ", ".join(missing_ids) if missing_ids
                      else "duplicate History case: wrong-phase")
        try:
            _validate_lanes({**stdout_by_family, family: shortened}, expected)
        except ValueError as error:
            require(str(error) == diagnostic, f"{label}: unintended failure: {error}")
        else:
            raise ValueError(f"{label}: omitted/substituted case earned qualification")
        cases[-1].update(executions=1, family=family, omitted=missing_ids or ("wrong-role",),
                         diagnostic=diagnostic, editedSource=source)
        artifacts.append(source)
    for family in expected:
        missing = {name: text for name, text in stdout_by_family.items() if name != family}
        try:
            _validate_lanes(missing, expected)
        except ValueError as error:
            require(str(error) == "missing or extra History Lean control family", f"{family}: unintended failure: {error}")
        else:
            raise ValueError(f"{family}: omitted family earned qualification")
        cases.append({"id": "omit-" + family, "family": family, "outcome": "missing-family", "executions": 1})
    return len(edits) + len(expected), artifacts


def run(root, output, arguments):
    from history_numeric_expectations import NUMERIC_CASES, raw_work_mutation
    from history_review_evidence import STAGE_CASES
    from history_source_expectations import SOURCE_CASES
    from qualification import require, run_process, run_unittest_controls

    cases = []
    _, stdout, _ = run_process(root, output, "mmr-construction", [
        sys.executable, "-B", str(root / "tests/history_mmr_component.py"),
        "--worker", str(arguments.history_component), "--backend", str(arguments.blake_backend),
    ], cases, timeout=30)
    observed = json.loads(Path(stdout).read_text(encoding="utf-8"))
    verdicts = observed["verdicts"]
    require(isinstance(verdicts, list) and len(verdicts) == len(COMPONENTS) and set(verdicts) == COMPONENTS,
            "history component omitted, duplicated, or substituted a required observation")
    cases[-1].update(verdicts=verdicts, executions=len(verdicts), scope="typed component; not block admission")
    families = {case: 1 for case in verdicts}
    for family, test in REFERENCE_TESTS.items():
        hits, rows, _ = run_unittest_controls(root, output, gate=GATE, tests=(test,), family=family)
        families.update(hits)
        cases.extend(rows)
    expected = {"history-stage-reply-controls": STAGE_CASES, "history-raw-source-binding": SOURCE_CASES,
                "history-numeric-boundaries": NUMERIC_CASES}
    transcripts, launches = {}, {}
    for family, module in LEAN_CONTROLS.items():
        _, stdout, _ = run_process(root / "lean", output, family, [
            arguments.lake, "env", "lean", f"Tests/{module}.lean",
        ], cases, timeout=20)
        transcripts[family] = Path(stdout).read_text(encoding="utf-8")
        launches[family] = cases[-1]
    for family, observed_cases in _validate_lanes(transcripts, expected).items():
        launches[family].update(executions=len(observed_cases), observations=observed_cases)
        families[family] = len(observed_cases)
    count, artifacts = _omission_controls(root, output, arguments.lake, transcripts, expected, cases)
    families["history-case-omission-controls"] = count
    coupled = _coupled_timestamp(root, output, arguments)
    cases.append(coupled)
    families["history-coupled-timestamps"] = 1
    numeric = raw_work_mutation(root, output, arguments)
    cases.append(numeric)
    families["history-raw-work-mutation"] = 1
    return families, cases, [*artifacts, coupled["patch"], coupled["mutantExecutable"], numeric["patch"]]
