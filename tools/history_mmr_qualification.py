"""Bounded byte, tree, cache and association checks; no admission claim."""
from __future__ import annotations

import json
from pathlib import Path
import runpy
import shutil
import sys

GATE = "history-mmr-component"
TARGET = "historical_history_component"
COMPONENTS = frozenset({
    "history_mmr_constructed_v1", "history_mmr_constructed_v2", "history_mmr_constructed_v3",
    "history_mmr_cache_rejections", "history_mmr_capacity", "history_mmr_bag_shape",
    "history_mmr_shared_backend_scope",
})
FAMILIES = COMPONENTS | {"history-independent-reference", "history-stage-evidence-controls",
                         "history-raw-evidence-controls", "history-stage-reply-controls",
                         "history-coupled-timestamps", "history-raw-source-binding"}


def _coupled_timestamp(root, output, arguments):
    from historical_mutation import Edit, build_lean, isolated_lean, run_bounded
    from observations import identity
    from qualification import require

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
        epochs = json.loads(stdout.read_text(encoding="utf-8"))
        row, = [r for r in epochs[0]["snapshots"] if r["leafCount"] == 11]
        require([p["index"] for p in row["peaks"]] == [14, 17, 18],
                "coupled timestamp control did not reach the 11-leaf shape")
        # The 8-leaf peak's firstTime is after tag, links and commitment.
        # Its chronological times are 100…93, so the mutant must encode 93.
        value = int.from_bytes(bytes.fromhex(row["peaks"][0]["entry"])[41:45], "little")
        frozen = runpy.run_path(str(root / "tests/history_reference_controls.py"))["ANSWERS"][1][0][0]
        if not isinstance(frozen, str):
            raise TypeError("expected the independently frozen root literal")
        require(value == 93 and row["root"] != frozen,
                "buildable coupled timestamp change was not distinguished by the unchanged reference")
        require(identity(binary, executable=True) == executable, "coupled timestamp executable changed")
    return {"id": "history-coupled-timestamps", "outcome": "behavioral-kill", "executions": 1,
            "expectedFirstTime": 100, "observedFirstTime": value, "expectedRoot": frozen,
            "observedRoot": row["root"], "mutantExecutable": executable, "commands": commands, **evidence}


def run(root, output, arguments):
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
    for test, family in (("history_reference_controls.py", "history-independent-reference"),
                         ("history_stage_runtime_controls.py", "history-stage-evidence-controls"),
                         ("historical_history_evidence_controls.py", "history-raw-evidence-controls")):
        hits, rows, _ = run_unittest_controls(root, output, gate=GATE, tests=(test,), family=family)
        families.update(hits)
        cases.extend(rows)
    for family, module in (("history-stage-reply-controls", "HistoryStagedRuntime"),
                           ("history-raw-source-binding", "HistorySourceControls")):
        run_process(root / "lean", output, family, [
            arguments.lake, "env", "lean", f"Tests/{module}.lean",
        ], cases, timeout=20)
        cases[-1]["executions"] = 1
        families[family] = 1
    coupled = _coupled_timestamp(root, output, arguments)
    cases.append(coupled)
    families["history-coupled-timestamps"] = 1
    return families, cases, [coupled["patch"], coupled["mutantExecutable"]]
