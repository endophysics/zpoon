"""Distinguish a coupled Action row permutation from source/execution agreement."""
from __future__ import annotations

from difflib import unified_diff
import json
import os
from pathlib import Path

from integrity import _declaration_local_digest, _export_declarations, read_contract
from mixed_block_common_mode import _command_artifacts, _prepare_project
from observations import identity
from qualification import require, run_process
from v5_wire_mutations import substitute

ID = "orchard-action-instance-order-coupled"
WITNESS = Path("Tests/OrchardActionStatement.lean")
CORRESPONDENCE = "Zcash.Validation.Historical.ActionAuthorizationProofs"
_CHANGES = {
    Path("Zcash/Pools/Orchard/Statement/Spec.lean"): "  [",
    Path("Zcash/Validation/Historical/ActionAuthorizationSpec.lean"): "  let common := [",
}
_ORIGINAL = "i.anchor, i.cv.coordinates.1, i.cv.coordinates.2, i.nullifier,"
_EXCHANGED = "i.nullifier, i.cv.coordinates.1, i.cv.coordinates.2, i.anchor,"
_DEFINITIONS = {
    "Zcash.Pools.Orchard.Statement.PublicInputs.instanceValues",
    "Zcash.Validation.Historical.ActionAuthorization.SourceInstance",
}


def _definition_digests(project: Path, directory: Path, label: str, lake: str, commands: list) -> dict[str, str]:
    module = "Zcash.Validation.Historical.ActionAuthorizationSpec"
    _, stdout, _ = run_process(project, directory, f"{label}-action-contract-export",
        [lake, "env", "lean", "--run", "Zcash/Meta/IntegrityExport.lean", "--", "--module", module,
         "--owned-prefix", "Zcash.Pools.Orchard.Statement", "--owned-prefix", module], commands, timeout=60)
    declarations = _export_declarations(json.loads(Path(stdout).read_text()))
    require(_DEFINITIONS <= declarations.keys(), "Action contract export omitted a coupled definition")
    return {name: _declaration_local_digest(declarations[name]) for name in sorted(_DEFINITIONS)}


def require_separation(path: Path, status: int, start: int, stop: int) -> dict:
    errors = []
    for line in path.read_text().splitlines():
        if line.startswith("{"):
            record = json.loads(line)
            if record.get("severity") == "error":
                errors.append(record)
    require(status == 1 and len(errors) == 1,
            "coupled Action test must fail with exactly one instanceOrderAndArity diagnostic")
    error, = errors
    message = error.get("data", "")
    require(Path(error["fileName"]).name == WITNESS.name and start <= error["pos"]["line"] < stop
            and "Tactic `decide` proved that the proposition" in message and "is false" in message
            and "instanceValues" in message,
            "coupled Action test did not fail at the fixed instanceOrderAndArity expectation")
    return error


def run(root: Path, output: Path) -> tuple[dict, list[dict]]:
    lean = root / "lean"
    frozen_paths = [lean / WITNESS, lean / (CORRESPONDENCE.replace(".", "/") + ".lean")]
    frozen = [identity(path) for path in frozen_paths]
    lines = frozen_paths[0].read_text().splitlines()
    start, = [index for index, line in enumerate(lines, 1) if line == "theorem instanceOrderAndArity :"]
    stop = next(index for index, line in enumerate(lines, 1) if index > start and line.startswith("theorem "))
    lake = os.environ.get("ZPOON_LAKE", "lake")
    commands = []
    transforms = {path: lambda text, prefix=prefix: substitute(text, prefix + _ORIGINAL, prefix + _EXCHANGED)
                  for path, prefix in _CHANGES.items()}
    patch = output / "mutation.diff"
    diagnostic = None
    contract = read_contract(root / "requirements/current-contract.json")
    selected = {row["name"]: row["local_digest"] for row in contract["definitions"] if row["name"] in _DEFINITIONS}
    require(selected.keys() == _DEFINITIONS, "selected contract omits the Action row definitions")
    digests = {}
    for label, mutations in (("baseline", {}), ("mutant", transforms)):
        directory = output / label
        project = directory / "project"
        _prepare_project(lean, project, mutations)
        require(all(identity(project / path.relative_to(lean))["sha256"] == entry["sha256"]
                    for path, entry in zip(frozen_paths, frozen, strict=True)),
                "coupled Action mutation changed the fixed witness or the correspondence proof")
        if mutations:
            patch.write_text("".join(line for path in mutations for line in unified_diff(
                (lean / path).read_text().splitlines(keepends=True),
                (project / path).read_text().splitlines(keepends=True), f"a/lean/{path}", f"b/lean/{path}")))
        run_process(project, directory, f"{label}-action-correspondence", [lake, "build", CORRESPONDENCE, "Zcash.Meta.CompilerLowering"],
                    commands, timeout=180)
        _, stdout, status = run_process(project, directory, f"{label}-instanceOrderAndArity",
                                       [lake, "env", "lean", "--json", str(WITNESS)], commands,
                                       check=False, timeout=30)
        if mutations:
            diagnostic = require_separation(Path(stdout), status, start, stop)
        else:
            require(status == 0, "baseline did not compile the fixed instanceOrderAndArity expectation")
        digests[label] = _definition_digests(project, directory, label, lake, commands)
    require(digests["baseline"] == selected, "unchanged Action definitions do not match the selected contract")
    changed = [name for name in selected if digests["mutant"][name] != selected[name]]
    require(set(changed) == _DEFINITIONS, "Action coordinate substitution did not change both elaborated bodies")
    require([identity(path) for path in frozen_paths] == frozen,
            "original Action witness or correspondence changed while qualifying the overlay")
    fault = identity(patch)
    return {"id": ID, "class": "coupled-source-execution", "outcome": "semantic-mismatch",
            "theorem": "Tests.OrchardActionStatement.instanceOrderAndArity", "diagnostic": diagnostic,
            "correspondence": CORRESPONDENCE, "exchanged": ["anchor", "nullifier"],
            "integrity": {"outcome": "integrity-detection", "kind": "definition-local-drift",
                          "contractSha256": contract["digest"], "changed": changed, "digests": digests},
            "patch": fault, "frozen": frozen, "commands": commands, "executions": len(commands)}, [
                fault, *_command_artifacts(commands)]
