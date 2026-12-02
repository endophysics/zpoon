"""Compile prepared-endpoint mutants against the closed historical witness."""
from __future__ import annotations

import os
from collections.abc import Callable
from pathlib import Path
import subprocess

from observations import identity
from qualification import require, run_process
from v5_wire_mutations import check_experiment, substitute


HISTORICAL_EXEC = Path("Zcash/Validation/Historical/Exec.lean")
PREPARED_EXEC = Path("Zcash/Validation/Historical/V5SignatureDigestExec.lean")
WITNESS = Path("Tests/Zip244History.lean")

# These labels name successful public-path obligations, not helper-only checks.
SUCCESS_FIXTURES = (
    "zip244-prepared-same-block-transparent-input-1",
    "zip244-prepared-ordinary-shielded-sapling-orchard",
    "zip244-prepared-coinbase-sapling-binding",
)
CONTEXT_FIXTURES = ("zip244-prepared-prefix-fidelity-refusals", "zip244-mixed-legacy-prefix")
MUTATION_IDS = (
    "prepared-transparent-reject-all",
    "prepared-shielded-reject-all",
    "prepared-wrong-context-ordinal",
    "prepared-context-reversal-omitted",
    "prepared-sibling-vector-substitution",
)

Mutation = dict[Path, Callable[[str], str]]



def _wrong_transparent_ordinal(text: str) -> str:
    old = """  let (selected, prepared, resolved) ← preparedContextAtRaw sha hash raw state block receivedAt transactionIndex
  transparentDigest hash selected prepared request resolved"""
    new = """  let (selected, prepared, resolved) ← preparedContextAtRaw sha hash raw state block receivedAt (transactionIndex - 1)
  transparentDigest hash selected prepared request resolved"""
    return substitute(text, old, new)


def experiments() -> tuple[tuple[str, Mutation, set[Path]], ...]:
    """Each experiment must reach one unchanged positive ``#guard`` only."""
    return (
        (
            MUTATION_IDS[0],
            {PREPARED_EXEC: lambda text: substitute(text,
                """  let (selected, prepared, resolved) ← preparedContextAtRaw sha hash raw state block receivedAt transactionIndex
  transparentDigest hash selected prepared request resolved""",
                "  throw .missingContext")},
            {PREPARED_EXEC},
        ),
        (
            MUTATION_IDS[1],
            {PREPARED_EXEC: lambda text: substitute(text,
                """  let (selected, prepared, resolved) ← preparedContextAtRaw sha hash raw state block receivedAt transactionIndex
  shieldedUseDigest hash selected prepared use resolved""",
                "  throw .missingContext")},
            {PREPARED_EXEC},
        ),
        (MUTATION_IDS[2], {PREPARED_EXEC: _wrong_transparent_ordinal}, {PREPARED_EXEC}),
        (
            MUTATION_IDS[3],
            {HISTORICAL_EXEC: lambda text: substitute(text,
                "let contexts := folded.contextsRev.reverse", "let contexts := folded.contextsRev")},
            {HISTORICAL_EXEC, PREPARED_EXEC},
        ),
        (
            MUTATION_IDS[4],
            {PREPARED_EXEC: lambda text: substitute(text,
                "prepared.scriptContexts[transactionIndex]?", "prepared.scriptContexts[transactionIndex - 1]?")},
            {PREPARED_EXEC},
        ),
    )


def run(root: Path, output: Path) -> tuple[dict, list[dict], list[dict]]:
    """Build the closed witness, then retain only isolated semantic kills."""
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
    run_process(lean, baseline, "prepared-witness-build",
                [lake, "build", "Zcash.Validation.Historical.V5SignatureDigestExec", "Tests.Zip244History"],
                commands, timeout=90)
    commands[-1].update(executions=1, observationLevel="build")
    build = lean / ".lake/build/lib/lean"
    run_process(lean, baseline, "prepared-witness",
                [compiler["path"], "--json", str(WITNESS)], commands, timeout=30,
                env=os.environ | {"LEAN_PATH": str(build)})
    commands[-1].update(executions=len(SUCCESS_FIXTURES) + len(CONTEXT_FIXTURES),
                        fixtureIds=[*SUCCESS_FIXTURES, *CONTEXT_FIXTURES], observationLevel="component")

    rows: list[dict] = []
    artifacts: list[dict] = [step[stream] for step in commands for stream in ("stdout", "stderr")]
    for identifier, mutations, rebuild in experiments():
        row, evidence = check_experiment(lean, output / identifier, compiler, build, WITNESS,
                                         mutations, rebuild, ("preparedPathControls",),
                                         "prepared-public-path")
        rows.append(row)
        artifacts.extend(evidence)

    require(tuple(row["id"] for row in rows) == MUTATION_IDS,
            "prepared ZIP 244 mutation campaign did not execute every named control")
    require(identity(Path(compiler["path"]), executable=True) == compiler and identity(lean / WITNESS) == witness,
            "prepared ZIP 244 compiler or fixed witness changed during execution")
    return {"successes": SUCCESS_FIXTURES, "contextChecks": CONTEXT_FIXTURES, "mutations": rows, "witness": witness}, commands, artifacts
