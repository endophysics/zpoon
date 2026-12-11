"""Bounded mutation of the checked mixed installation at the active NU5 H30 reset."""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import sys

from historical_capture import records, require
from historical_mutation import Edit, build_lean, isolated_lean, run_bounded
from observations import identity
from utxo_provenance_evidence import Corpus, check_snapshot, expected_state, require_exact

FAMILY = "utxo-active-reset-behavioral-kill"
CASE_ID = "nu5-active-reset-erases-installed-inventory"
HEIGHT = 30
EDIT = Edit("Zcash/Validation/Historical/MixedBlockValidationExec.lean", "def finishM ",
    "    pure (⟨checked, receipts, completed, after⟩ : Accepted)",
    """    let before := scope.prepared.before
    let changed := before.history.isSome && before.history.map (·.branchId) != after.history.map (·.branchId)
    let after := if changed then { after with utxos := ∅ } else after
    pure (⟨checked, receipts, completed, after⟩ : Accepted)""")


def run_reset(root: Path, output: Path, probe: Path, provider: Path, corpus: Corpus, steps: list, *,
              note_tree_backend: Path) -> tuple[dict, list]:
    """A kill must reach the same installed H30, and change only its live inventory."""
    work = output / CASE_ID
    work.mkdir()
    before, after = (expected_state(corpus, h) for h in (HEIGHT - 1, HEIGHT))
    require(before["epoch"] is not None and after["epoch"] is not None
            and before["epoch"]["branchId"] != after["epoch"]["branchId"] and after["epoch"]["leafCount"] == 1,
            CASE_ID + ": H30 is not the selected active-to-active epoch reset")
    prior_keys = {(r["hash"], r["index"]) for r in before["inventory"]}
    retained = sum((r["hash"], r["index"]) in prior_keys for r in after["inventory"])
    require(retained > 0, CASE_ID + ": reset has no earlier live creator")
    expect_path, request = (work / name for name in ("source-expectation.json", "original-requests.jsonl"))
    expect_path.write_text(json.dumps({"before": before, "after": after}, sort_keys=True) + "\n")
    prefix = [step for step in steps if step.height <= HEIGHT]
    require_exact([step.height for step in prefix], list(range(HEIGHT + 1)), CASE_ID + "/no competing occurrences")
    with request.open("x") as stream:
        for step in prefix:
            stream.write(json.dumps(step.request | {"snapshot": step.height in (HEIGHT - 1, HEIGHT)}, sort_keys=True) + "\n")
    receipt, commands = {"id": CASE_ID, "sourceExpectation": identity(expect_path), "requests": identity(request),
                         "baselineExecutable": identity(probe, executable=True),
                         "noteTreeBackend": identity(note_tree_backend, executable=True)}, []
    backend = [sys.executable, str(provider), "--note-tree", str(note_tree_backend.resolve(strict=True))]
    _, good, _ = run_bounded(root / "lean", work, "healthy", [str(probe), *backend], commands,
                             seconds=15, memory_mib=4096, stdin=request)
    baseline = records(good.read_bytes())
    require(len(baseline) == len(prefix), CASE_ID + ": incomplete original execution")
    for number, (step, frame) in enumerate(zip(prefix, baseline, strict=True)):
        require_exact(frame["outcome"], "initialized" if not number else "accepted", CASE_ID + f"/H{number}")
        require_exact([frame["after"]["height"], frame["after"]["tip"], frame["projection"]["block"]["rawSha256"]],
                      [number, step.block.block_hash, step.block.raw_sha256], CASE_ID + "/original execution")
    for height in (HEIGHT - 1, HEIGHT):
        check_snapshot(baseline[height]["snapshot"], corpus, height, keyed=True)
    require(baseline[-1]["historyTrace"], CASE_ID + ": no checked reset rounds")
    with isolated_lean(root, work, (EDIT,), receipt) as mutant_root:
        build_lean(mutant_root, work, probe.name, commands, seconds=160, memory_mib=4096)
        mutant = work / probe.name
        shutil.copy2(mutant_root / ".lake/build/bin" / probe.name, mutant)
        receipt["mutantExecutable"] = identity(mutant, executable=True)
        _, bad, _ = run_bounded(mutant_root, work, "mutant", [str(mutant), *backend], commands,
                                seconds=15, memory_mib=4096, stdin=request)
        changed = records(bad.read_bytes())
        require_exact(changed[:-1], baseline[:-1], CASE_ID + "/unchanged observed parent")
        require_exact({k: v for k, v in changed[-1].items() if k != "snapshot"},
                      {k: v for k, v in baseline[-1].items() if k != "snapshot"}, CASE_ID + "/same checked installation")
        expected_frames = [row for row in baseline[-1]["snapshot"] if row.get("component") != "utxos"]
        expected_frames[-1] = expected_frames[-1] | {"counts": expected_frames[-1]["counts"] | {"utxos": 0}}
        require_exact(changed[-1]["snapshot"], expected_frames, CASE_ID + "/only live inventory erased")
        mismatch = f"{corpus.profile_id}/H{HEIGHT}/candidate-inventory/UTXO count: expected {len(after['inventory'])}, got 0"
        try:
            check_snapshot(changed[-1]["snapshot"], corpus, HEIGHT, keyed=True)
        except ValueError as error:
            require_exact(str(error), mismatch, CASE_ID + "/comparator diagnostic")
            receipt["mismatch"] = str(error)
        else:
            raise ValueError(CASE_ID + ": mutant satisfied the unchanged installed inventory")
    require(identity(request) == receipt["requests"] and identity(expect_path) == receipt["sourceExpectation"]
            and identity(note_tree_backend, executable=True) == receipt["noteTreeBackend"],
            CASE_ID + ": frozen request, expectation or note-tree backend changed")
    receipt.update(executions=1, outcome="behavioral-kill", installedHeight=HEIGHT, expectedLive=len(after["inventory"]),
                   actualLive=0, retainedAcrossReset=retained, commands=commands)
    path = work / "receipt.json"
    path.write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    identities = [receipt[key] for key in ("sourceExpectation", "requests", "mutantExecutable", "patch")]
    for command in commands:
        identities.extend(command[key] for key in ("stdout", "stderr"))
    return receipt, [*identities, identity(path)]
