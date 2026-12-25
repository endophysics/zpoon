#!/usr/bin/env python3
"""Inventory the checked worker's selected runtime imports under `lake env`.

This records the Pallas implementation source and its selected import edges,
not the theorem's transitive axiom or native-substitution audit. Compiled
artifacts are identified, not copied into portable evidence.
"""

import argparse
import json
from pathlib import Path
import shutil
import subprocess

from history_cases import identity, require, wire
from lean_artifacts import checked_lean_toolchain, module_files, require_package
from lean_header import read_header

WORKER = "Zcash/Runtime/Historical/Pallas/Main.lean"
COMMAND = ("lake", "env", "lean", "--run", WORKER)
LOCKS = ("toolchains.lock.toml", "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json")
BUILD = "lean/.lake/build/lib/lean"
SCOPE = ("Every selected Pallas primitive, historical integration, worker and port source recursively, "
         "with direct edges to other project, Lake dependency and toolchain modules.")


def project_file(module: str) -> str:
    top = module.split(".", 1)[0]
    directory = "lean/vendor" if top in ("CompElliptic", "CompPoly") else "lean"
    return f"{directory}/{module.replace('.', '/')}.lean"


def pallas_source(file: str) -> bool:
    return file in ("lean/Zcash/Primitives/Pallas.lean", "lean/Zcash/Validation/Historical/Pallas.lean") or (
        file.startswith(("lean/Zcash/Primitives/Pallas/", "lean/Zcash/Validation/Historical/Pallas/",
                         "lean/Zcash/Runtime/Historical/Pallas/", "lean/vendor/CompElliptic/",
                         "lean/vendor/CompPoly/"))
    )


def resolved_edges(source: Path, git_packages: dict) -> list[str]:
    """Independently derive ordered distinct import identities for --deps."""
    header = read_header(source.read_text())
    packages = {name.casefold(): name for name in git_packages}
    paths = {}
    modules = [edge.module for edge in header.imports]
    if not header.prelude:
        modules.insert(0, "Init")
    for module in modules:
        top = module.split(".", 1)[0]
        relative = module.replace(".", "/") + ".olean"
        if top in ("Zcash", "CompElliptic", "CompPoly"):
            key = f"source:{BUILD}/{relative}"
        elif top in ("Init", "Lean", "Std", "Lake"):
            key = f"lean-toolchain:lib/lean/{relative}"
        else:
            require(top.casefold() in packages, f"unselected import: {source}: {module}")
            key = f"lake:{packages[top.casefold()]}:.lake/build/lib/lean/{relative}"
        paths[key] = None
    return list(paths)


def inspect(package: Path) -> dict:
    package = package.resolve()
    root = package.parent
    built = root / BUILD
    require_package(package)
    lean = shutil.which("lean")
    if lean is None:
        raise ValueError("run this inventory under the checked worker's lake env")

    def lean_out(*args):
        return subprocess.check_output([lean, *map(str, args)], cwd=package, text=True).splitlines()

    prefix = Path(lean_out("--print-prefix")[0]).resolve()
    version = lean_out("--version")[0]
    checked_lean_toolchain(root, version)
    manifest = json.loads((package / "lake-manifest.json").read_bytes())
    git_packages = {entry["name"]: entry["rev"] for entry in manifest["packages"] if entry["type"] == "git"}
    package_roots = [((package / manifest["packagesDir"] / name).resolve(), f"lake:{name}")
                     for name in git_packages]
    anchors = [*package_roots, (root, "source"), (prefix, "lean-toolchain")]

    def location(path: Path) -> tuple[str, str]:
        for anchor, role in anchors:
            if path.is_relative_to(anchor):
                return role, path.relative_to(anchor).as_posix()
        raise ValueError(f"selected Lean input outside the recorded roots: {path}")

    def describe(path: Path) -> dict:
        path = path.resolve(strict=True)
        role, relative = location(path)
        return {"root": role, "file": relative, **identity(path)}

    pending = {package / WORKER}
    modules = {}
    artifacts = {}
    while pending:
        current = min(pending)
        pending.remove(current)
        module = current.relative_to(root).as_posix()
        imports = []
        for line in dict.fromkeys(lean_out("--deps", current.relative_to(package))):
            artifact = (package / line).resolve(strict=True)
            role, relative = location(artifact)
            key = f"{role}:{relative}"
            imports.append(key)
            if key not in artifacts:
                artifacts[key] = [describe(part) for part in module_files(artifact).values()]
            if artifact.is_relative_to(built):
                name = ".".join(artifact.relative_to(built).with_suffix("").parts)
                source = project_file(name)
                if pallas_source(source) and source not in modules:
                    pending.add(root / source)
        require(imports == resolved_edges(current, git_packages), "historical resolved imports: " + module)
        modules[module] = {"source": describe(current), "selectedImports": imports}
    return {"schemaVersion": 1, "command": list(COMMAND),
            "compiler": {"version": version, **describe(prefix / "bin/lean")},
            "lockfiles": [describe(root / name) for name in LOCKS],
            "gitPackages": git_packages,
            "scope": SCOPE,
            "modules": modules, "compiledArtifactGroups": artifacts}


def verify_runtime(root: Path, runtime: dict, selected: dict, audit: dict) -> dict:
    """Reconcile the recorded --deps graph, not the contents of excluded oleans."""
    worker = selected["runtimeWorker"]
    entry = "lean/" + WORKER
    require(runtime["schemaVersion"] == 1 and worker["command"] == runtime["command"] == list(COMMAND),
            "historical launcher command")
    require(worker["source"] == {"file": WORKER, **identity(root / entry)},
            "historical worker source")
    require(runtime["compiler"] == {"root": "lean-toolchain", "file": "bin/lean", **selected["compiler"]}
            and audit["compiler"] == selected["compiler"], "historical compiler identity")

    def source(name):
        return {"root": "source", "file": name, **identity(root / name)}

    require(runtime["scope"] == SCOPE, "historical runtime scope")
    require(runtime["lockfiles"] == [source(name) for name in LOCKS], "historical runtime lockfiles")
    require_package(root / "lean")
    manifest = json.loads((root / "lean/lake-manifest.json").read_bytes())
    git = {p["name"]: p["rev"] for p in manifest["packages"] if p["type"] == "git"}
    require(runtime["gitPackages"] == git, "historical runtime package revisions")

    # Project group names and the source path for each selected import come
    # from the independent private-body audit, not the worker's own file list.
    owned = {f"source:{BUILD}/{name.replace('.', '/')}.olean": (name, row)
             for name, row in audit["modules"].items()}
    modules = runtime["modules"]
    pending, visited, edges = {entry}, set(), set()
    while pending:
        path = pending.pop()
        visited.add(path)
        require(path in modules and modules[path]["source"] == source(path), "historical runtime source: " + path)
        imports = modules[path]["selectedImports"]
        require(imports == resolved_edges(root / path, git), "historical runtime imports: " + path)
        edges.update(imports)
        for key in imports:
            if key.startswith("source:"):
                require(key in owned, "historical import outside audit: " + key)
                name, row = owned[key]
                owner = row["source"]
                require(owner == project_file(name), "historical audited import owner: " + key)
                if pallas_source(owner) and owner not in visited:
                    pending.add(owner)
    groups = runtime["compiledArtifactGroups"]
    require(visited == set(modules) and edges == set(groups), "historical runtime closure")
    for key, group in groups.items():
        anchor, stem = key.rsplit(":", 1)
        require(stem.endswith(".olean") and (anchor in ("source", "lean-toolchain") or
                (anchor.startswith("lake:") and anchor[5:] in git)), "historical artifact root: " + key)
        suffixes = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")
        require(len(group) == len(suffixes), "historical compiled group: " + key)
        for suffix, artifact in zip(suffixes, group, strict=True):
            require(artifact["root"] == anchor and artifact["file"] == stem[:-6] + suffix,
                    "historical artifact path: " + key)
            if anchor == "source":
                require({k: artifact[k] for k in ("bytes", "sha256")} == owned[key][1]["compiled"][suffix],
                        "historical compiled identity: " + key + suffix)
    return {"sources": len(visited), "groups": len(groups), "groupsJoinedToAudit": len(edges & owned.keys())}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_bytes(wire(inspect(Path(__file__).resolve().parents[2] / "lean")))


if __name__ == "__main__":
    main()
