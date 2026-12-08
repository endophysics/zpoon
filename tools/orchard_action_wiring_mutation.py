"""Bound pure Action source mutations to actual replay and kernel separators."""
from __future__ import annotations

from difflib import unified_diff
import json
import os
from pathlib import Path

from mixed_block_common_mode import _command_artifacts, _prepare_project
from observations import identity
from qualification import require, run_process
from v5_wire_mutations import substitute

SPEC = Path("Zcash/Pools/Orchard/Statement/Spec.lean")
MODEL = Path("Tests/OrchardActionStatement.lean")
CLAUSE_ID = "orchard-action-disabled-spend-clause-mutation"
_DOMAIN = ('p.groupHash "z.cash:Orchard" "K"', 'p.groupHash "z.cash:Orchard-mutation" "K"')
_CLAUSE = ("enableSpendCondition : w.oldValue = 0 ∨ i.enableSpends = true",
           "enableSpendCondition : (w.oldValue = 0 ∨ i.enableSpends = false) ∨ i.enableSpends = true")
_DISABLED_LEMMA = """theorem oldValue_of_disabled (flag : i.enableSpends = false) : w.oldValue = 0 :=
  h.enableSpendCondition.resolve_right (by simp [flag])

"""
_DISABLED_REFUSAL = """theorem enableSpendSeparates :
    ¬ ActionRelation modelGroup (modelPrimitives) .postNu63
      { modelInputs with enableSpends := false } modelWitness :=
  fun h => (by decide : ¬ _) h.enableSpendCondition"""
_DISABLED_ADMISSION = """theorem weakenedSpendConditionAdmitsNonzero :
    ActionRelation modelGroup (modelPrimitives) .postNu63
      { modelInputs with enableSpends := false } modelWitness ∧ modelWitness.oldValue = 3 :=
  ⟨{ modelPostNu63 with enableSpendCondition := Or.inl (Or.inr rfl) }, rfl⟩"""


def _admitted_model(text: str) -> str:
    text = substitute(text, _DISABLED_REFUSAL, _DISABLED_ADMISSION)
    return substitute(text, "dummyEnabledSpend with enableSpendCondition := Or.inl rfl",
                      "dummyEnabledSpend with enableSpendCondition := Or.inl (Or.inl rfl)")


def _patch(original: Path, changed: Path, relative: Path, output: Path, name: str) -> dict:
    path = output / name
    with path.open("x", encoding="utf-8") as stream:
        stream.writelines(unified_diff(original.read_text().splitlines(keepends=True),
                                       changed.read_text().splitlines(keepends=True),
                                       f"a/lean/{relative}", f"b/lean/{relative}"))
    return identity(path)


def _project(root: Path, output: Path, edit: tuple[str, str]):
    project = output / "candidate/lean"
    _prepare_project(root / "lean", project, {SPEC: lambda text: substitute(text, *edit)})
    original, changed = root / "lean" / SPEC, project / SPEC
    return project, {"file": str(Path("lean") / SPEC), "source": identity(original),
                     "candidate": identity(changed), "patch": _patch(original, changed, SPEC, output, "mutation.diff")}


def prepare_domain(root: Path, output: Path) -> tuple[Path, dict, list[dict]]:
    """The unchanged insensitive model must pass before the authentic replay kills this mutant."""
    project, edit = _project(root, output, _DOMAIN)
    lake = os.environ.get("ZPOON_LAKE", "lake")
    model = identity(root / "lean" / MODEL)
    require(identity(project / MODEL)["sha256"] == model["sha256"], "Action model separator changed")
    commands = []
    run_process(project, output, "build-replay-dependencies",
                [lake, "build", "Zcash.Pools.Orchard.Statement.Balance", "Zcash.Runtime.LegacyIdentity.Sha256"],
                commands, timeout=120)
    run_process(project, output, "unchanged-insensitive-model", [lake, "env", "lean", str(MODEL)], commands, timeout=30)
    return project.parent, {**edit, "declaration": "Zcash.Pools.Orchard.Statement.Primitives.deriveNullifier",
                            "unchangedModel": model, "modelOutcome": "accepted", "commands": commands}, [
        edit["patch"], *_command_artifacts(commands)]


def _clause_failure(transcript: str, status: int, failure_line: int) -> dict:
    errors = []
    for line in transcript.splitlines():
        if line.startswith("{"):
            record = json.loads(line)
            if record.get("severity") == "error":
                errors.append(record)
    require(status == 1 and len(errors) == 1, "disabled-spend mutation did not reach its sole theorem diagnostic")
    [error] = errors
    require(Path(error["fileName"]).name == SPEC.name and error["pos"]["line"] == failure_line
            and "Or.resolve_right h.enableSpendCondition" in error["data"]
            and "w.oldValue = 0 ∨ i.enableSpends = false" in error["data"]
            and error["data"].endswith("is expected to have type\n  w.oldValue = 0"),
            "disabled-spend mutation did not fail the original oldValue_of_disabled proof")
    return error


def run_clause(root: Path, output: Path) -> tuple[dict, list[dict]]:
    """Distinguish a refused old proof from the admitted finite relation countermodel."""
    project, edit = _project(root, output, _CLAUSE)
    lake = os.environ.get("ZPOON_LAKE", "lake")
    commands = []
    run_process(root / "lean", output, "disabled-spend-baseline-model", [lake, "env", "lean", str(MODEL)],
                commands, timeout=30)
    run_process(project, output, "build-original-circuit-domain", [lake, "build", "Zcash.Pools.Orchard.Historical"],
                commands, timeout=90)
    line, = [index for index, row in enumerate((project / SPEC).read_text().splitlines(), 1)
             if "h.enableSpendCondition.resolve_right" in row]
    _, stdout, status = run_process(project, output, "weakened-spend-condition-proof",
                                    [lake, "env", "lean", "--json", str(SPEC)], commands, check=False, timeout=30)
    diagnostic = _clause_failure(Path(stdout).read_text(), status, line)
    # The intentionally false old corollary cannot ship with the weaker
    # relation. Omit only that lemma in this second isolated check; the
    # actual weakened relation and its other consequences stay in force.
    model_project = output / "model/lean"
    _prepare_project(root / "lean", model_project, {
        SPEC: lambda text: substitute(substitute(text, *_CLAUSE), _DISABLED_LEMMA, ""),
        MODEL: _admitted_model,
    })
    model_patches = [_patch(root / "lean" / file, model_project / file, file, output, name)
                     for file, name in ((SPEC, "model-statement.diff"), (MODEL, "model-separator.diff"))]
    run_process(model_project, output, "build-weakened-relation",
                [lake, "build", "Zcash.Pools.Orchard.Statement.Balance"], commands, timeout=120)
    run_process(model_project, output, "admit-disabled-spend-nonzero-model",
                [lake, "env", "lean", str(MODEL)], commands, timeout=30)
    return {"id": CLAUSE_ID, **edit, "executions": len(commands), "commands": commands,
            "declaration": "Zcash.Pools.Orchard.Statement.ActionRelation.enableSpendCondition",
            "baseline": "Tests.OrchardActionStatement.enableSpendSeparates",
            "separator": "Tests.OrchardActionStatement.weakenedSpendConditionAdmitsNonzero",
            "expectedTier": "relation-model-separation", "observedTier": "relation-model-separation",
            "outcome": "nonzero-disabled-spend-admitted-in-model", "modelPatches": model_patches,
            "kernelControl": {"theorem": "Zcash.Pools.Orchard.Statement.ActionRelation.oldValue_of_disabled",
                              "expectedTier": "kernel-premise", "observedTier": "kernel-premise",
                              "diagnostic": diagnostic}}, [edit["patch"], *model_patches, *_command_artifacts(commands)]
