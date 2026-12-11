"""Source-only history countermodels and isolated consumer-premise mutations."""
from __future__ import annotations

import os
import shutil
from pathlib import Path

from historical_mutation import Edit, build_lean, isolated_lean, run_bounded
from qualification import require

FAMILY = "mixed-block-shielded-history-adequacy"
SOURCE = "shielded-history-source-countermodels"
PARENT = "shielded-history-arbitrary-parent-premise"
APPEND = "shielded-history-opaque-append-premise"
IDS = (SOURCE, PARENT, APPEND)
TARGET = "Tests.ShieldedHistoryAdequacy"
FILE = "Zcash/Chain/Historical/ShieldedCheckedTreeProofs.lean"
HEADER = ("theorem FixedNoteHistory.acceptedCut {sha hash sinsemilla blocks state}\n"
          "    (history : FixedNoteHistory sha hash sinsemilla blocks state)\n"
          "    (initial : InitialRootAgreement sinsemilla) :")
DIAGNOSTIC = "shielded-history forbidden consumer premise"


def run(root: Path, output: Path) -> tuple[dict, list, list]:
    """Return family counts, exact case rows and identity-bound logs/patches.

    This is a Lean source/contract experiment, not a consensus execution.
    Mutants add a premise to the exported acceptedCut theorem, retaining its
    proof and the test consumer unchanged. Production must elaborate first;
    only the dedicated expanded-type diagnostic credits the subsequent kill.
    """
    root, output = root.resolve(), output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    cases, artifacts = [], []
    commands = []
    _, _, status = build_lean(root / "lean", output, TARGET, commands, seconds=120, memory_mib=4096)
    require(status == 0, "history adequacy baseline did not elaborate")
    cases.append({"id": SOURCE, "status": "passed", "executions": 1,
                  "outcome": "elaborated-source-countermodels", "commands": commands,
                  "scope": "Lean finite tables and unchanged exact inventory; no native execution"})
    artifacts.extend((commands[0]["stdout"], commands[0]["stderr"]))
    variants = (
        (PARENT, HEADER[:-2] + "\n    (parentPool : ActionAuthorization.Pool) (parentState : State)"
         " (parentLeaves : List Node)\n    (parent : TreeRepresents sinsemilla parentLeaves"
         " (poolState parentPool parentState).current) :"),
        (APPEND, HEADER[:-2] + "\n    (primitives : HistoricalPrimitives) (context : NativeBlockContext)"
         " (job : Job) (receipt : Receipt)\n    (wholeAppend : job.kind = .orchardAppend ∧"
         " SourceNativeJob primitives context job receipt) :"),
    )
    for identifier, replacement in variants:
        work = output / identifier
        work.mkdir()
        receipt, commands = {}, []
        edits = (Edit(FILE, "theorem FixedNoteHistory.acceptedCut ", HEADER, replacement),)
        with isolated_lean(root, work, edits, receipt) as mutant:
            compiled = mutant / ".lake/build/lib/lean"
            shutil.copytree(root / "lean/.lake/build/lib/lean", compiled)
            target = compiled / FILE.replace(".lean", ".olean")
            lean_path = str(compiled)
            lean = os.environ.get("ZPOON_LEAN", "lean")
            command = ["env", f"LEAN_PATH={lean_path}", lean]
            run_bounded(mutant, work, "mutant-endpoint",
                        [*command, FILE, "-o", str(target)], commands, seconds=30, memory_mib=4096)
            transcript, _, status = run_bounded(mutant, work, "unchanged-consumer",
                [*command, "Tests/ShieldedHistoryAdequacy.lean"], commands, seconds=30,
                memory_mib=4096, check=False)
            require(status != 0 and DIAGNOSTIC in transcript,
                    f"{identifier}: missing specific expanded-premise rejection")
        cases.append(dict(receipt, id=identifier, status="passed", executions=1,
                          outcome="consumer-contract-weakening-detected", commands=commands,
                          scope="isolated exported Lean theorem premise; not an executable safety violation"))
        artifacts.append(receipt["patch"])
        artifacts.extend(item[key] for item in commands for key in ("stdout", "stderr"))
    return {FAMILY: len(cases)}, cases, artifacts
