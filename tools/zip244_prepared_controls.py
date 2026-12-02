"""Compile prepared-endpoint mutants against the closed historical witness."""
from __future__ import annotations

import os
import json
from collections.abc import Callable
from pathlib import Path
import subprocess

from observations import identity
from qualification import require, run_process
from v5_wire_mutations import check_experiment, substitute


HISTORICAL_EXEC = Path("Zcash/Validation/Historical/Exec.lean")
PREPARED_EXEC = Path("Zcash/Validation/Historical/V5SignatureDigestExec.lean")
WITNESS = Path("Tests/Zip244History.lean")

# These labels name existing aggregate public-path obligations. Their receipt
# rows are emitted by the Lean witness, rather than copied into the report.
SUCCESS_FIXTURES = (
    "zip244-prepared-same-block-transparent-input-1",
    "zip244-prepared-ordinary-shielded-sapling-orchard",
    "zip244-prepared-coinbase-sapling-binding",
)
CONTEXT_FIXTURES = ("zip244-prepared-prefix-fidelity-refusals", "zip244-mixed-legacy-prefix")

PREPARED_USE_GUARDS = (
    "zip244-prepared-sapling-spend-index-1",
    "zip244-prepared-sapling-binding-output-only",
    "zip244-prepared-orchard-action-index-1",
    "zip244-prepared-orchard-binding",
    "zip244-prepared-coinbase-sapling-binding",
)
PREPARED_USE_NEGATIVE_GUARDS = (
    "zip244-prepared-sapling-spend-index-2-missing-authorization",
    "zip244-prepared-sapling-binding-absent-missing-authorization",
    "zip244-prepared-orchard-action-index-2-missing-authorization",
    "zip244-prepared-orchard-binding-absent-missing-authorization",
)
PREPARED_USE_MUTATION_IDS = (
    "prepared-sapling-spend-reject-all",
    "prepared-sapling-binding-reject-all",
    "prepared-orchard-action-reject-all",
    "prepared-orchard-binding-reject-all",
    "prepared-sapling-spend-wrong-index",
    "prepared-orchard-action-wrong-index",
)
MUTATION_IDS = (
    "prepared-transparent-reject-all",
    "prepared-shielded-reject-all",
    "prepared-wrong-context-ordinal",
    "prepared-context-reversal-omitted",
    "prepared-sibling-vector-substitution",
    *PREPARED_USE_MUTATION_IDS,
)
USE_GUARD_SYMBOLS = (
    "preparedSaplingSpendUse",
    "preparedSaplingBindingUse",
    "preparedOrchardActionUse",
    "preparedOrchardBindingUse",
    "preparedCoinbaseSaplingBindingUse",
)
USE_NEGATIVE_GUARD_SYMBOLS = (
    "preparedSaplingSpendMissingAuthorization",
    "preparedSaplingBindingMissingAuthorization",
    "preparedOrchardActionMissingAuthorization",
    "preparedOrchardBindingMissingAuthorization",
)
ALL_PUBLIC_GUARD_SYMBOLS = ("preparedPathControls", *USE_GUARD_SYMBOLS, *USE_NEGATIVE_GUARD_SYMBOLS)
GUARD_REPORT_PREFIX = "ZIP244_PREPARED_USE_GUARDS "
GUARD_REPORT_FIELDS = frozenset({"id", "expected", "outcome", "passed"})

Mutation = dict[Path, Callable[[str], str]]



def _wrong_transparent_ordinal(text: str) -> str:
    old = """  let (selected, prepared, resolved) ← preparedContextAtRaw sha hash raw state block receivedAt transactionIndex
  transparentDigest hash selected prepared request resolved"""
    new = """  let (selected, prepared, resolved) ← preparedContextAtRaw sha hash raw state block receivedAt (transactionIndex - 1)
  transparentDigest hash selected prepared request resolved"""
    return substitute(text, old, new)

def _sapling_spend_reject_all(text: str) -> str:
    old = """  | .saplingSpend index =>
      match view.sapling.spends[index]?, view.sapling.spendAuthSigs[index]? with
      | some _, some signature => pure signature
      | _, _ => .error .missingAuthorization"""
    return substitute(text, old, "  | .saplingSpend _ => .error .missingAuthorization")

def _sapling_binding_reject_all(text: str) -> str:
    old = """  | .saplingBinding =>
      match view.sapling.spends, view.sapling.outputs, view.sapling.bindingSig with
      | [], [], _ => .error .missingAuthorization
      | _, _, none => .error .missingAuthorization
      | _, _, some signature => pure signature"""
    return substitute(text, old, "  | .saplingBinding => .error .missingAuthorization")


def _orchard_action_reject_all(text: str) -> str:
    old = """  | .orchardAction index =>
      match view.orchard.actions[index]?, view.orchard.tail with
      | some _, some tail =>
          match tail.actionSigs[index]? with
          | some signature => pure signature
          | none => .error .missingAuthorization
      | _, _ => .error .missingAuthorization"""
    return substitute(text, old, "  | .orchardAction _ => .error .missingAuthorization")

def _orchard_binding_reject_all(text: str) -> str:
    old = """  | .orchardBinding =>
      match view.orchard.tail with
      | some tail => pure tail.bindingSig
      | none => .error .missingAuthorization"""
    return substitute(text, old, "  | .orchardBinding => .error .missingAuthorization")


def _sapling_spend_wrong_index(text: str) -> str:
    old = "match view.sapling.spends[index]?, view.sapling.spendAuthSigs[index]? with"
    return substitute(text, old, "match view.sapling.spends[0]?, view.sapling.spendAuthSigs[0]? with")


def _orchard_action_wrong_index(text: str) -> str:
    old = """match view.orchard.actions[index]?, view.orchard.tail with
      | some _, some tail =>
          match tail.actionSigs[index]? with"""
    new = """match view.orchard.actions[0]?, view.orchard.tail with
      | some _, some tail =>
          match tail.actionSigs[0]? with"""
    return substitute(text, old, new)


def _guard_rows(stdout: str, key: str, identifiers: tuple[str, ...], outcome: str) -> list[dict]:
    reports = []
    for line in Path(stdout).read_text().splitlines():
        try:
            emitted = json.loads(line)
        except json.JSONDecodeError:
            emitted = line
        data = emitted.get("data", "") if isinstance(emitted, dict) else emitted
        if isinstance(data, str) and data.startswith(GUARD_REPORT_PREFIX):
            reports.append(data.removeprefix(GUARD_REPORT_PREFIX))
    require(len(reports) == 1, "prepared witness did not emit one structured guard report")
    try:
        report = json.loads(reports[0])
    except json.JSONDecodeError as error:
        raise ValueError(f"prepared witness emitted malformed guard report: {error}") from error
    rows = report.get(key)
    require(set(report) == {"aggregate", "uses", "refusals"} and isinstance(rows, list),
            "prepared witness guard report changed its closed shape")
    require(tuple(row.get("id") for row in rows) == identifiers,
            f"prepared witness {key} guard IDs do not match the closed control set")
    require(all(set(row) == GUARD_REPORT_FIELDS and row["expected"] == outcome and row["outcome"] == outcome
                and row["passed"] is True for row in rows),
            f"prepared witness {key} guard result did not reach its expected checked outcome")
    return rows


def experiments() -> tuple[tuple[str, Mutation, set[Path], tuple[str, ...]], ...]:
    """Each mutation has an exact set of unchanged failing witness guards."""
    return (
        (
            MUTATION_IDS[0],
            {PREPARED_EXEC: lambda text: substitute(text,
                """  let (selected, prepared, resolved) ← preparedContextAtRaw sha hash raw state block receivedAt transactionIndex
  transparentDigest hash selected prepared request resolved""",
                "  throw .missingContext")},
            {PREPARED_EXEC},
            ("preparedPathControls",),
        ),
        (
            MUTATION_IDS[1],
            {PREPARED_EXEC: lambda text: substitute(text,
                """  let (selected, prepared, resolved) ← preparedContextAtRaw sha hash raw state block receivedAt transactionIndex
  shieldedUseDigest hash selected prepared use resolved""",
                "  throw .missingContext")},
            {PREPARED_EXEC},
            ALL_PUBLIC_GUARD_SYMBOLS,
        ),
        (MUTATION_IDS[2], {PREPARED_EXEC: _wrong_transparent_ordinal}, {PREPARED_EXEC},
         ("preparedPathControls",)),
        (
            MUTATION_IDS[3],
            {HISTORICAL_EXEC: lambda text: substitute(text,
                "let contexts := folded.contextsRev.reverse", "let contexts := folded.contextsRev")},
            {HISTORICAL_EXEC, PREPARED_EXEC},
            ALL_PUBLIC_GUARD_SYMBOLS,
        ),
        (
            MUTATION_IDS[4],
            {PREPARED_EXEC: lambda text: substitute(text,
                "prepared.scriptContexts[transactionIndex]?", "prepared.scriptContexts[transactionIndex - 1]?")},
            {PREPARED_EXEC},
            ("preparedPathControls", "preparedSaplingBindingUse", "preparedSaplingSpendUse",
             "preparedOrchardActionUse", "preparedOrchardBindingUse", *USE_NEGATIVE_GUARD_SYMBOLS),
        ),
        (MUTATION_IDS[5], {PREPARED_EXEC: _sapling_spend_reject_all}, {PREPARED_EXEC},
         ("preparedSaplingSpendUse",)),
        (MUTATION_IDS[6], {PREPARED_EXEC: _sapling_binding_reject_all}, {PREPARED_EXEC},
         ("preparedPathControls", "preparedSaplingBindingUse", "preparedCoinbaseSaplingBindingUse",
          "realShieldedUses")),
        (MUTATION_IDS[7], {PREPARED_EXEC: _orchard_action_reject_all}, {PREPARED_EXEC},
         ("preparedPathControls", "preparedOrchardActionUse", "realShieldedUses")),
        (MUTATION_IDS[8], {PREPARED_EXEC: _orchard_binding_reject_all}, {PREPARED_EXEC},
         ("preparedOrchardBindingUse",)),
        (MUTATION_IDS[9], {PREPARED_EXEC: _sapling_spend_wrong_index}, {PREPARED_EXEC},
         ("preparedSaplingSpendUse", "preparedSaplingSpendMissingAuthorization")),
        (MUTATION_IDS[10], {PREPARED_EXEC: _orchard_action_wrong_index}, {PREPARED_EXEC},
         ("preparedOrchardActionUse", "preparedOrchardActionMissingAuthorization")),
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
    _, witness_stdout, _ = run_process(lean, baseline, "prepared-witness",
                                       [compiler["path"], "--json", str(WITNESS)], commands, timeout=30,
                                       env=os.environ | {"LEAN_PATH": str(build)})
    aggregate_guards = _guard_rows(witness_stdout, "aggregate", SUCCESS_FIXTURES, "accepted")
    use_guards = _guard_rows(witness_stdout, "uses", PREPARED_USE_GUARDS, "accepted")
    negative_guards = _guard_rows(witness_stdout, "refusals", PREPARED_USE_NEGATIVE_GUARDS,
                                  "missing-authorization")
    commands[-1].update(executions=len(aggregate_guards) + len(use_guards) + len(negative_guards) +
                        len(CONTEXT_FIXTURES),
                        fixtureIds=[*(row["id"] for row in aggregate_guards),
                                    *(row["id"] for row in use_guards),
                                    *(row["id"] for row in negative_guards), *CONTEXT_FIXTURES],
                        observationLevel="component")

    rows: list[dict] = []
    artifacts: list[dict] = [step[stream] for step in commands for stream in ("stdout", "stderr")]
    for identifier, mutations, rebuild, checks in experiments():
        row, evidence = check_experiment(lean, output / identifier, compiler, build, WITNESS,
                                         mutations, rebuild, checks, "prepared-public-path")
        row["checks"] = checks
        rows.append(row)
        artifacts.extend(evidence)

    require(tuple(row["id"] for row in rows) == MUTATION_IDS,
            "prepared ZIP 244 mutation campaign did not execute every named control")
    require(identity(Path(compiler["path"]), executable=True) == compiler and identity(lean / WITNESS) == witness,
            "prepared ZIP 244 compiler or fixed witness changed during execution")
    aggregate_ids = {row["id"] for row in aggregate_guards}
    use_mutations = [row for row in rows if row["id"] in PREPARED_USE_MUTATION_IDS]
    return {"successes": aggregate_guards, "contextChecks": CONTEXT_FIXTURES, "useGuards": use_guards,
            "useNegativeGuards": negative_guards, "useMutations": use_mutations,
            "aggregateUseOverlap": [row["id"] for row in use_guards if row["id"] in aggregate_ids],
            "mutations": rows, "witness": witness}, commands, artifacts
