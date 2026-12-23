"""Isolate Lean experiments from production and freeze all non-mutated inputs."""
from __future__ import annotations

from contextlib import contextmanager
from dataclasses import dataclass
import difflib
import os
from pathlib import Path
import re
import shutil
import tempfile

from observations import canonical_hash, identity, sha256
from qualification import ProcessInfrastructureError, require, run_process


class InvalidMutation(ValueError):
    pass


@dataclass(frozen=True)
class Edit:
    path: str
    declaration: str
    before: str
    after: str


DECLARATION = re.compile(
    r"^(?:@\[[^\n]*?\] *)*(?:(?:public|private|protected|partial|unsafe|noncomputable|meta) +)*"
    r"(?:def|theorem|abbrev|structure|inductive|instance|opaque|axiom|example|class|macro|syntax|elab|section|namespace|end)\b",
    re.MULTILINE,
)

RUST_DECLARATION = re.compile(r"^[ \t]*(?:pub(?:\([^)]*\))? )?(?:async )?fn ", re.MULTILINE)


def apply_rust_edit(text: str, edit: Edit) -> str:
    """Apply a unique anchored edit wholly within one Rust declaration."""
    if (not edit.declaration or not edit.before or edit.before == edit.after
            or text.count(edit.declaration) != 1):
        raise InvalidMutation(f"non-unique or unchanged edit: {edit.path}: {edit.declaration}")
    owner = text.index(edit.declaration)
    following = RUST_DECLARATION.search(text, owner + len(edit.declaration))
    end = following.start() if following else len(text)
    opening = text.find("{", owner, end)
    # A complete declaration anchor may also replace the function header.
    start = owner if edit.before.startswith(edit.declaration) else opening + 1
    scope = text[start:end] if opening >= 0 else ""
    if scope.count(edit.before) != 1:
        raise InvalidMutation(f"non-unique or escaped Rust edit anchor: {edit.path}: {edit.declaration}")
    start += scope.index(edit.before)
    return text[:start] + edit.after + text[start + len(edit.before):]


RUST_SOURCE_ROOTS = (
    Path(".cargo/config.toml"),
    Path("Cargo.toml"),
    Path("Cargo.lock"),
    Path("rust-toolchain.toml"),
    Path("crates"),
    Path("xtask"),
    Path("profiles"),
    Path("vendor/zebra"),
    Path("requirements/vendor-zebra.json"),
    Path("fixtures/golden/sapling-recovery-model.json"),
)
RUST_IGNORED_NAMES = {".git", "target", "__pycache__", ".DS_Store"}
RUST_IGNORES = shutil.ignore_patterns(*RUST_IGNORED_NAMES)


def rust_inventory(root: Path, source_roots: tuple[Path, ...] = RUST_SOURCE_ROOTS) -> dict[str, str]:
    """Hash the exact standalone Cargo closure used by the native experiment."""
    result = {}
    for relative in source_roots:
        path = root / relative
        if path.is_symlink() or not path.exists():
            raise InvalidMutation(f"native source root is missing or symlinked: {path}")
        if path.is_file():
            result[relative.as_posix()] = sha256(path)
            continue
        for base, directories, files in os.walk(path, followlinks=False):
            directories[:] = sorted(set(directories) - RUST_IGNORED_NAMES)
            for name in directories[:]:
                child = Path(base) / name
                if child.is_symlink():
                    result[child.relative_to(root).as_posix()] = "symlink:" + os.readlink(child)
                    directories.remove(name)
            for name in sorted(set(files) - RUST_IGNORED_NAMES):
                child = Path(base) / name
                key = child.relative_to(root).as_posix()
                if child.is_symlink():
                    result[key] = "symlink:" + os.readlink(child)
                elif child.is_file():
                    result[key] = sha256(child)
                else:
                    raise InvalidMutation(f"native source contains an unsupported input: {child}")
    return result


@contextmanager
def isolated_rust(root: Path, output: Path, edits: tuple[Edit, ...], receipt: dict,
                  source_roots: tuple[Path, ...] = RUST_SOURCE_ROOTS):
    """Yield an independent native source and Cargo target tree, never hard-linked."""
    original = rust_inventory(root, source_roots)
    candidate = output / "candidate-source"
    target = output / "candidate-target"
    if candidate.exists() or target.exists():
        raise InvalidMutation("native mutation output already contains a candidate source or target")
    for relative in source_roots:
        source = root / relative
        destination = candidate / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        if source.is_dir():
            shutil.copytree(source, destination, symlinks=True, ignore=RUST_IGNORES)
        else:
            shutil.copy2(source, destination)
    if rust_inventory(candidate, source_roots) != original:
        raise InvalidMutation("candidate Cargo closure differs before editing")
    selected = {}
    for edit in edits:
        if edit.path not in original:
            raise InvalidMutation(f"mutation path is not a native Cargo input: {edit.path}")
        path = candidate / edit.path
        before, current = selected.get(edit.path, (None, None))
        if before is None:
            before = current = path.read_text()
        selected[edit.path] = before, apply_rust_edit(current, edit)
    for path, (_, text) in selected.items():
        (candidate / path).write_text(text)
    changed = rust_inventory(candidate, source_roots)
    if {path for path in changed if changed[path] != original[path]} != set(selected):
        raise InvalidMutation("declared mutation paths did not all change")
    patch = output / "mutation.diff"
    patch.write_text("".join(
        line for path, (before, after) in selected.items()
        for line in difflib.unified_diff(before.splitlines(keepends=True), after.splitlines(keepends=True),
                                         f"a/{path}", f"b/{path}")
    ))
    receipt.update(baselineRustSha256=canonical_hash(original), mutantRustSha256=canonical_hash(changed),
                   patch=identity(patch), changes=[{"path": path, "before": original[path], "after": changed[path]}
                                                    for path in sorted(selected)])
    try:
        yield candidate, target
    finally:
        if rust_inventory(root, source_roots) != original or rust_inventory(candidate, source_roots) != changed:
            raise InvalidMutation("baseline or mutant native source changed after sealing the edit")


def _cargo_inventory(source: Path) -> dict[str, str]:
    """Hash one vendored dependency folder; registry metadata never participates."""
    if source.is_symlink() or not source.is_dir():
        raise InvalidMutation(f"dependency source is missing or symlinked: {source}")
    inventory: dict[str, str] = {}
    for base, directories, files in os.walk(source, followlinks=False):
        directories[:] = sorted(set(directories) - RUST_IGNORED_NAMES)
        for name in sorted(files):
            path = Path(base) / name
            key = path.relative_to(source).as_posix()
            if path.is_symlink():
                raise InvalidMutation(f"dependency source may not contain a symlink: {path}")
            if path.is_file():
                inventory[key] = sha256(path)
            else:
                raise InvalidMutation(f"dependency source contains an unsupported input: {path}")
    require(inventory, f"dependency source is empty: {source}")
    return inventory


@contextmanager
def isolated_dependency(output: Path, registry: Path, crate: str, version: str, edits: tuple[Edit, ...],
                        receipt: dict):
    """Copy the pinned, resolved dependency source once and patch only that copy."""
    layout = registry / "src" / "*" / f"{crate}-{version}"
    matches = sorted(registry.glob(layout.relative_to(registry).as_posix()))
    if len(matches) != 1:
        raise InvalidMutation(f"dependency source is unresolved or ambiguous: {layout} ({len(matches)} matches)")
    output.mkdir(parents=True, exist_ok=True)
    candidate = output / "dependency-source"
    if candidate.exists():
        raise InvalidMutation("dependency mutation output already contains a candidate source")
    shutil.copytree(matches[0], candidate, symlinks=False, ignore=RUST_IGNORES)
    original = _cargo_inventory(candidate)
    selected = {}
    for edit in edits:
        path = candidate / edit.path
        if not path.is_file():
            raise InvalidMutation(f"mutation path is not a dependency file: {edit.path}")
        before, current = selected.get(edit.path, (None, None))
        if before is None:
            before = current = path.read_text()
        selected[edit.path] = before, apply_rust_edit(current, edit)
    for path, (_, text) in selected.items():
        (candidate / path).write_text(text)
    changed = _cargo_inventory(candidate)
    if {path for path in changed if changed[path] != original[path]} != set(selected):
        raise InvalidMutation("declared dependency paths did not all change")
    patch = output / "dependency.patch"
    patch.write_text("".join(
        line for path, (before, after) in selected.items()
        for line in difflib.unified_diff(before.splitlines(keepends=True), after.splitlines(True),
                                         f"a/[registry:{crate}-{version}]/{path}", f"b/[registry:{crate}-{version}]/{path}")
    ))
    checkout = matches[0].relative_to(registry).as_posix()
    receipt.update(baselineDependencySha256=canonical_hash(original), mutantDependencySha256=canonical_hash(changed),
                   patch=identity(patch), resolvedDependency=checkout,
                   changes=[{"path": path, "before": original[path], "after": changed[path]} for path in sorted(selected)])
    try:
        yield candidate
    finally:
        if _cargo_inventory(matches[0]) != original or _cargo_inventory(candidate) != changed:
            raise InvalidMutation("dependency source changed during the isolated experiment")
        shutil.rmtree(candidate)


def lean_inventory(root: Path, *, verify_dependency: bool = True) -> dict[str, str]:
    from lean_artifacts import dependency_selected
    if verify_dependency and dependency_selected(root):
        from ethlib_dependency import verify
        verify(root)
    result = {}
    for base, directories, files in os.walk(root):
        directories[:] = sorted(set(directories) - {".lake", ".git"})
        for name in directories:
            if (Path(base) / name).is_symlink():
                raise InvalidMutation(f"experimental Lean directories may not be symlinked: {Path(base) / name}")
        for name in sorted(files):
            path = Path(base) / name
            relative = path.relative_to(root)
            if (path.suffix in {".lean", ".toml", ".json"} or name == "lean-toolchain"
                    or relative.parts[0] == "ethlib"):
                if path.is_symlink() or not path.is_file():
                    raise InvalidMutation(f"experimental Lean sources may not be indirect: {path}")
                result[relative.as_posix()] = sha256(path)
    return result


def apply_edit(text: str, edit: Edit) -> str:
    if (not edit.declaration or not edit.before or edit.before == edit.after
            or text.count(edit.declaration) != 1 or text.count(edit.before) != 1):
        raise InvalidMutation(f"non-unique or unchanged edit: {edit.path}: {edit.declaration}")
    owner = text.index(edit.declaration)
    end_of_header = text.find("\n", owner)
    following = DECLARATION.search(text, end_of_header + 1) if end_of_header >= 0 else None
    start = text.index(edit.before)
    if start < owner or (following and start + len(edit.before) > following.start()):
        raise InvalidMutation(f"edit anchor escaped its declaration: {edit.path}: {edit.declaration}")
    return text[:start] + edit.after + text[start + len(edit.before):]


def frozen_paths(paths: list[Path]) -> list[dict]:
    return [identity(path) for path in paths]


def unchanged(records: list[dict]) -> bool:
    return all(identity(Path(item["path"])) == item for item in records)


@contextmanager
def isolated_lean(root: Path, output: Path, edits: tuple[Edit, ...], receipt: dict):
    """Yield an independent source and Lake build tree. No hard-linked caches."""
    live = root / "lean"
    original = lean_inventory(live)
    with tempfile.TemporaryDirectory(prefix="zpoon-semantic-") as directory:
        candidate = Path(directory) / "lean"
        shutil.copytree(live, candidate, ignore=shutil.ignore_patterns(".git", ".lake"))
        if lean_inventory(candidate) != original:
            raise InvalidMutation("candidate import closure differs before editing")
        selected = {}
        for edit in edits:
            if edit.path not in original:
                raise InvalidMutation(f"mutation path is not a first-party Lean input: {edit.path}")
            path = candidate / edit.path
            before, current = selected.get(edit.path, (None, None))
            if before is None:
                before = current = path.read_text()
            selected[edit.path] = before, apply_edit(current, edit)
        for path, (_, text) in selected.items():
            (candidate / path).write_text(text)
        changed = lean_inventory(candidate, verify_dependency=False)
        if {path for path in changed if changed[path] != original[path]} != set(selected):
            raise InvalidMutation("declared mutation paths did not all change")
        patch = output / "mutation.diff"
        patch.write_text("".join(
            line for path, (before, after) in selected.items()
            for line in difflib.unified_diff(before.splitlines(keepends=True), after.splitlines(keepends=True),
                                            f"a/lean/{path}", f"b/lean/{path}")
        ))
        receipt.update(baselineLeanSha256=canonical_hash(original), mutantLeanSha256=canonical_hash(changed),
                       patch=identity(patch), changes=[{"path": f"lean/{path}", "before": original[path],
                                                        "after": changed[path]} for path in sorted(selected)])
        try:
            yield candidate
        finally:
            if lean_inventory(live) != original or lean_inventory(candidate, verify_dependency=False) != changed:
                raise InvalidMutation("baseline or mutant source changed after sealing the edit")


def run_bounded(root: Path, output: Path, label: str, argv: list[str], commands: list[dict], *, seconds: int,
                memory_mib: int, check: bool = True, stdin: Path | None = None) -> tuple[str, Path, int]:
    env = {**os.environ, "LEAN_NUM_THREADS": "2", "LEAN_STACK_SIZE_KB": "65536", "CARGO_BUILD_JOBS": "2",
           "RAYON_NUM_THREADS": "2", "OMP_NUM_THREADS": "2"}
    if stdin is not None:
        stdin = stdin.resolve(strict=True)
    transcript, stdout, status = run_process(root, output, label, argv, commands, timeout=seconds,
                                               check=check, env=env, resource_limit=(memory_mib * 1024**2, 48),
                                               stdin=stdin)
    return transcript, Path(stdout), status


def build_lean(root: Path, output: Path, target: str, commands: list[dict], *, seconds: int,
               memory_mib: int, check: bool = True) -> tuple[str, Path, int]:
    lake = os.environ.get("ZPOON_LAKE", "lake")
    return run_bounded(root, output, "build-" + target,
                       [lake, "--no-cache", "--fail-fast", "--no-ansi", "build", target], commands,
                       seconds=seconds, memory_mib=memory_mib, check=check)


def classify_error(error: Exception) -> str:
    if isinstance(error, InvalidMutation):
        return "invalid-mutation"
    if isinstance(error, (ProcessInfrastructureError, OSError)):
        return "infrastructure-failure-or-timeout"
    return "unreached-target"
