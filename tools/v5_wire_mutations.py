"""Elaborate coupled mutations against a frozen, independently authored byte witness."""
from __future__ import annotations

import difflib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from collections.abc import Callable

from lean_artifacts import dependency_selected, module_files, search_path
from lean_header import read_header
from observations import identity
from qualification import require, run_process

V5 = Path("Zcash/Transaction/V5")
SAPLING = Path("Zcash/Pools/Sapling/WireV5")
WITNESS = Path("Tests/WireV5Coupled.lean")
IDENTITY_WITNESS = Path("Tests/WirePreV5IdentityDomain.lean")
ORCHARD = Path("Zcash/Pools/Orchard/WireV5")
STAGED = Path("Zcash/Block/Supported/Identity/Batches.lean")
PROJECTION = Path("Zcash/Validation/Historical/V5ProjectionSpec.lean")
EXPERIMENTS = {
    "branch-lock-fields-swapped": (V5, "branchId", "lockTime", ("originalWordOrdering", "rawUnknownBranch")),
    "sapling-spend-output-proofs-associated-backwards": (
        SAPLING, "spendProofs", "outputProofs", ("indexedSaplingOrder",)),
}
IMPLEMENTATION_EXPERIMENTS = {
    "normalize-embedded-branch": (
        V5 / "Exec.lean", "branchId := branchId", "branchId := 0xc2d6d0b4", ("rawUnknownBranch",)),
    "interleave-sapling-spend-authorization": (
        SAPLING / "Exec.lean", "  let (rk, next) ← readHash32 afterNullifier",
        "  let (rk, next) ← readHash32 afterNullifier\n  let next ← consume 256 next", ("indexedSaplingOrder",)),
    "spurious-sapling-authorization-count": (
        SAPLING / "Exec.lean", "      let (spendProofs, afterSpendProofs) ←",
        "      let afterAnchor ← if spends.isEmpty then pure afterAnchor else\n"
        "        Prod.snd <$> readCompactSize64 afterAnchor\n      let (spendProofs, afterSpendProofs) ←",
        ("indexedSaplingOrder",)),
    "repeat-physical-shared-anchor": (
        SAPLING / "Exec.lean", "let (anchor, afterAnchor) ← readHash32 afterBalance",
        "let (anchor, afterAnchor) ← readHash32 afterBalance\n"
        "            let afterAnchor ← if 1 < spends.length then consume 32 afterAnchor else pure afterAnchor",
        ("indexedSaplingOrder",)),
    "reverse-same-width-spend-proofs": (
        SAPLING / "Exec.lean", "spendProofs := spendProofs,",
        "spendProofs := spendProofs.reverse,", ("indexedSaplingOrder",)),
    "drop-sapling-output-only-tail": (
        SAPLING / "Exec.lean", "  match spends, outputs with\n  | [], [] =>",
        "  match spends, outputs with\n  | [], _ =>", ("outputOnlyTail",)),
    "hide-present-zero-sapling-balance": (
        SAPLING / "Exec.lean", "balance := some (balance, balanceSpan),",
        "balance := (if balance = 0 then none else some (balance, balanceSpan)),",
        ("indexedSaplingOrder", "outputOnlyTail")),
    "replace-orchard-proof-prefix-with-formula": (
        ORCHARD / "Exec.lean", "  let (proofLength, afterProofLength) ← readCompactSize64 afterAnchor",
        "  let (_, afterProofLength) ← readCompactSize64 afterAnchor\n"
        "  let proofLength := 2720 + 2272 * actionCount",
        ("proofExtentAndFlags", "disabledOrchardActionsRemain", "v5ReservedBitIsNotCrossAddress")),
    "normalize-orchard-reserved-flags": (
        ORCHARD / "Exec.lean", "flags := UInt8.ofNat rawFlags",
        "flags := UInt8.ofNat (rawFlags % 4)", ("proofExtentAndFlags", "v5ReservedBitIsNotCrossAddress")),
    "project-different-anchor-at-later-spend": (
        SAPLING / "Spec.lean", "if index < view.spends.length then view.anchor else none",
        "if index == 0 then view.anchor else some (Zcash.Types.Hash32.zero, view.span)", ("indexedSaplingOrder",)),
    "omit-disabled-orchard-actions": (
        PROJECTION, "actions := body.orchard.actions.map fun action =>",
        "actions := (if tail.flags.toNat == 0 then [] else body.orchard.actions).map fun action =>",
        ("disabledOrchardActionsRemain",)),
    "grant-v6-cross-address-to-v5-reserved-bit": (
        PROJECTION, "enableCrossAddress := false", "enableCrossAddress := (tail.flags.toNat / 4) % 2 == 1",
        ("v5ReservedBitIsNotCrossAddress",)),
    "consume-following-transaction-as-conditional-tail": (
        V5 / "Exec.lean", "  let view : View :=",
        "  let next ← if sapling.outputs.isEmpty then pure next else consume (min 10 next.remaining) next\n"
        "  let view : View :=", ("outputOnlyTail",)),
    "issue-sha-requests-before-identity-domain-check": (
        STAGED, "if _ : IdentityDomain view.transactions then", "if true then",
        ("stagedV5WithoutRequests",)),
}


def compilation_order(lean: Path, modules: set[Path]) -> list[Path]:
    seen: set[Path] = set()
    visiting: set[Path] = set()
    order: list[Path] = []

    def visit(path: Path) -> None:
        if path in seen:
            return
        require(path not in visiting, f"cyclic V5 mutation closure at {path}")
        visiting.add(path)
        for imported in read_header((lean / path).read_text()).imports:
            dependency = Path(imported.module.replace(".", "/") + ".lean")
            if dependency in modules:
                visit(dependency)
        visiting.remove(path)
        seen.add(path)
        order.append(path)

    for module in sorted(modules):
        visit(module)
    return order


def mutation_closure(lean: Path, changed: set[Path], roots: set[Path]) -> set[Path]:
    """Rebuild affected dependencies of the selected experiment roots, not unrelated modules."""
    graph: dict[Path, set[Path]] = {}
    dependency = {}
    if dependency_selected(lean):
        from ethlib_dependency import modules
        dependency = modules(lean)
    if any(path.parts and path.parts[0] == 'ethlib' for path in changed):
        raise ValueError('dependency mutations require the cross-package Closure overlay')

    def visit(path: Path) -> None:
        if path in graph:
            return
        graph[path] = set()
        for imported in read_header((lean / path).read_text()).imports:
            prefix = imported.module.partition('.')[0]
            if prefix in ('Init', 'Lean', 'Std'):
                continue
            if prefix == 'EthLib':
                if imported.module not in dependency:
                    raise ValueError('missing pinned dependency module: ' + imported.module)
                target = Path(dependency[imported.module]).relative_to(lean)
            elif prefix in ('Zcash', 'Tests'):
                target = Path(imported.module.replace(".", "/") + ".lean")
            else:
                raise ValueError('unapproved import root: ' + imported.module)
            if not (lean / target).is_file() or (lean / target).resolve() != (lean / target).absolute():
                raise ValueError('missing or indirect module: ' + imported.module)
            graph[path].add(target)
            visit(target)

    for path in roots | changed:
        visit(path)
    affected = set(changed)
    while True:
        expanded = affected | {path for path, imports in graph.items() if imports & affected}
        if expanded == affected:
            return affected
        affected = expanded


def seed_overlay(base: Path, overlay: Path, replaced: set[Path]) -> None:
    """Keep immutable dependencies visible without hard-linking a mutable output."""
    workspace = dependency_selected(base)
    if workspace:
        from ethlib_dependency import verify
        verify(base)
    for path in base.iterdir():
        target = overlay / path.name
        below = {Path(*item.parts[1:]) for item in replaced if len(item.parts) > 1 and item.parts[0] == path.name}
        if workspace and path.name == 'ethlib':
            if below:
                raise ValueError('dependency mutations require the cross-package Closure overlay')
            shutil.copytree(path, target, ignore=shutil.ignore_patterns('.lake'))
        elif workspace and path.name in ('lakefile.toml', 'lake-manifest.json'):
            shutil.copyfile(path, target)
        elif below:
            target.mkdir()
            seed_overlay(path, target, below)
        elif not any(len(item.parts) == 1 and (
                path.name == item.name or path.name.startswith(item.name + ".") or
                (item.suffix == ".olean" and path.name.startswith(item.stem + ".")))
                     for item in replaced):
            target.symlink_to(path)


def check_experiment(lean: Path, case: Path, compiler: dict, build: Path, witness_path: Path,
                     mutated: dict[Path, Callable[[str], str]], rebuild: set[Path],
                     checks: tuple[str, ...], group: str, *, json_build_diagnostics: bool = False
                     ) -> tuple[dict, list[dict]]:
    source = case / "source"
    overlay = case / "oleans"
    source.mkdir(parents=True)
    overlay.mkdir()
    require(set(mutated) <= rebuild, f"{case.name}: mutated source omitted from rebuild")
    rebuild = mutation_closure(lean, rebuild, rebuild | {witness_path}) - {witness_path}
    seed_overlay(build, overlay, {path.with_suffix(".olean") for path in rebuild | {witness_path}})
    witness = identity(lean / witness_path)
    order = compilation_order(lean, rebuild)
    frozen = {path: identity(lean / path) for path in order}
    diff = []
    commands: list[dict] = []
    for relative in order:
        original = (lean / relative).read_text()
        candidate = mutated[relative](original) if relative in mutated else original
        if relative in mutated:
            require(candidate != original, f"{case.name}: mutation did not change {relative}")
            diff.extend(difflib.unified_diff(original.splitlines(keepends=True), candidate.splitlines(keepends=True),
                                            f"a/lean/{relative}", f"b/lean/{relative}"))
        target = source / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(candidate)
    patch = case / "mutation.diff"
    patch.write_text("".join(diff))
    env = os.environ | {"LEAN_PATH": search_path(lean, overlay)}
    build_command = [compiler["path"], "--json"] if json_build_diagnostics else [compiler["path"]]
    for relative in order:
        dest = (overlay / relative).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        run_process(lean, case, "build-" + relative.with_suffix("").as_posix().replace("/", "-"),
                    [*build_command, "--root=" + str(source), "-o", str(dest), str(source / relative)],
                    commands, timeout=35, env=env)
    _, stdout, code = run_process(lean, case, "literal-witness", [compiler["path"], "--json", str(witness_path)],
                                  commands, check=False, timeout=20, env=env)
    diagnostics = [row["data"] for line in Path(stdout).read_text().splitlines() if (row := json.loads(line))
                   and row.get("severity") == "error"]
    expected = [f"Expression\n  {check}\ndid not evaluate to `true`" for check in checks]
    require(code == 1 and sorted(diagnostics) == sorted(expected),
            f"{case.name}: expected only semantic failure of {checks}; got exit {code}, {diagnostics}")
    require(identity(lean / witness_path) == witness and all(identity(lean / p) == before for p, before in frozen.items()),
            f"{case.name}: frozen source or fixed literal changed")
    modules = []
    for relative in order:
        olean = (overlay / relative).with_suffix(".olean")
        require(not olean.is_symlink(), f"{case.name}: compiled output is symlinked: {relative}")
        companions = {}
        if read_header((source / relative).read_text()).is_module:
            for suffix, path in module_files(olean).items():
                if suffix != ".olean":
                    require(not path.is_symlink() and path.is_file(),
                            f"{case.name}: missing or symlinked {suffix}: {relative}")
                    companions[suffix] = identity(path)
        modules.append({"module": relative.as_posix(), "source": identity(source / relative),
                        "olean": identity(olean), "companions": companions})
    row = {"id": case.name, "class": group, "outcome": "semantic-mismatch", "witness": witness,
           "patch": identity(patch), "compiler": compiler, "compiledModules": len(rebuild),
           "rebuildModules": [path.as_posix() for path in sorted(rebuild)], "modules": modules,
           "commands": commands, "diagnostics": diagnostics}
    return row, [row["patch"], *(step[stream] for step in commands for stream in ("stdout", "stderr")),
                 *(artifact for module in modules
                   for artifact in (module["source"], module["olean"], *module["companions"].values()))]


def substitute(text: str, old: str, new: str) -> str:
    require(text.count(old) == 1, f"nonunique V5 mutation anchor: {old}")
    return text.replace(old, new, 1)


def run(root: Path, output: Path) -> tuple[list[dict], list[dict]]:
    """Verify connecting elaboration and the fixed literals before running mutants."""
    lean = root / "lean"
    baseline = output / "baseline"
    baseline.mkdir(parents=True)
    lake = os.environ.get("ZPOON_LAKE", "lake")
    prefix = subprocess.check_output([lake, "env", "lean", "--print-prefix"], cwd=lean, text=True).strip()
    compiler = identity(Path(prefix) / "bin/lean", executable=True)
    witnesses = {path: identity(lean / path) for path in (WITNESS, IDENTITY_WITNESS)}
    baseline_commands: list[dict] = []
    run_process(lean, baseline, "proof-build", [lake, "build", "Zcash.Transaction.V5.LayoutProofs",
                "Zcash.Transaction.V5.LocalityProofs", "Tests.WireV5Coupled",
                "Tests.WirePreV5IdentityDomain"], baseline_commands, timeout=90)
    build = lean / ".lake/build/lib/lean"
    env = os.environ | {"LEAN_PATH": search_path(lean, build)}
    for witness in witnesses:
        run_process(lean, baseline, witness.stem, [compiler["path"], "--json", str(witness)],
                    baseline_commands, timeout=20, env=env)
    results = []
    artifacts = [step[stream] for step in baseline_commands for stream in ("stdout", "stderr")]
    for name, (directory, first, second, checks) in EXPERIMENTS.items():
        scope = {path.relative_to(lean) for path in (lean / directory).glob("*.lean")}
        rebuild = scope | {path.relative_to(lean) for path in (lean / V5).glob("*.lean")}
        pattern = re.compile(r"\b(" + re.escape(first) + "|" + re.escape(second) + r")\b")

        def swap(text: str) -> str:
            return pattern.sub(lambda match: second if match[0] == first else first, text)

        changes = {relative: swap for relative in scope if pattern.search((lean / relative).read_text())}
        refinement = "RefinementProofs.lean" if directory == SAPLING else "Proofs.lean"
        required = {directory / file for file in ("Spec.lean", "Exec.lean", refinement, "ValueReadbackProofs.lean")}
        require(required <= changes.keys(),
                f"{name}: change did not reach source, executable, and connecting proofs")
        result, evidence = check_experiment(lean, output / name, compiler, build, WITNESS, changes,
                                            rebuild, checks, "coupled-source-execution")
        results.append(result)
        artifacts.extend(evidence)
    for name, (path, old, new, checks) in IMPLEMENTATION_EXPERIMENTS.items():
        witness = IDENTITY_WITNESS if path == STAGED else WITNESS
        rebuild = {path}
        if path in {SAPLING / "Exec.lean", SAPLING / "Spec.lean", ORCHARD / "Exec.lean"}:
            rebuild.add(V5 / "Exec.lean")
        if path == SAPLING / "Spec.lean":
            rebuild.add(SAPLING / "Exec.lean")
        result, evidence = check_experiment(lean, output / name, compiler, build, witness,
                                            {path: lambda text: substitute(text, old, new)}, rebuild,
                                            checks, "implementation-only")
        results.append(result)
        artifacts.extend(evidence)
    # Executable and literal identities are inputs recorded in each mutation,
    # not retained outputs belonging to the enclosing component receipt.
    require(identity(Path(compiler["path"]), executable=True) == compiler
            and all(identity(lean / path) == binding for path, binding in witnesses.items()),
            "V5 mutation compiler or fixed literal changed during execution")
    return results, artifacts
