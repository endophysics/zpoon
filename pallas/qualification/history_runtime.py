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
import tomllib

from history_cases import identity, require, wire
from lean_artifacts import checked_lean_toolchain, module_files


def inspect(package: Path) -> dict:
    package = package.resolve()
    root = package.parent
    built = package / ".lake/build/lib/lean"
    lean = shutil.which("lean")
    if lean is None:
        raise ValueError("run this inventory under the checked worker's lake env")

    def lean_out(*args):
        return subprocess.check_output([lean, *map(str, args)], cwd=package, text=True).splitlines()

    prefix = Path(lean_out("--print-prefix")[0]).resolve()
    version = lean_out("--version")[0]
    checked_lean_toolchain(root, version)
    config_path = package / "lakefile.toml"
    config = tomllib.loads(config_path.read_text())
    source_dirs = {lib["name"]: package / lib.get("srcDir", ".") for lib in config["lean_lib"]}
    manifest_path = package / "lake-manifest.json"
    manifest = json.loads(manifest_path.read_bytes())
    git_packages = {entry["name"]: entry["rev"] for entry in manifest["packages"] if entry["type"] == "git"}
    package_roots = [((package / manifest["packagesDir"] / name).resolve(), f"lake:{name}")
                     for name in git_packages]
    anchors = [*package_roots, (root, "source"), (prefix, "lean-toolchain")]

    def describe(path: Path) -> dict:
        path = path.resolve(strict=True)
        for anchor, role in anchors:
            if path.is_relative_to(anchor):
                return {"root": role, "file": path.relative_to(anchor).as_posix(), **identity(path)}
        raise ValueError("selected Lean input outside the recorded repository, manifest, and toolchain roots")

    pending = {package / "HistoricalWorker.lean"}
    modules = {}
    artifacts = {}
    while pending:
        current = min(pending)
        pending.remove(current)
        module = current.relative_to(root).as_posix()
        imports = []
        for line in dict.fromkeys(lean_out("--deps", current.relative_to(package))):
            artifact = Path(line).resolve(strict=True)
            row = describe(artifact)
            key = row["root"] + ":" + row["file"]
            imports.append(key)
            local = artifact.is_relative_to(built)
            if key not in artifacts:
                group = module_files(artifact)
                artifacts[key] = [row, *(describe(part) for suffix, part in group.items()
                                          if suffix != ".olean" and (local or part.is_file()))]
            if local:
                relative = artifact.relative_to(built).with_suffix(".lean")
                source = source_dirs[relative.parts[0]] / relative
                if source.relative_to(root).as_posix() not in modules:
                    pending.add(source)
        modules[module] = {"source": describe(current), "selectedImports": imports}
    return {"schemaVersion": 1, "command": ["lake", "env", "lean", "--run", "HistoricalWorker.lean"],
            "compiler": {"version": version, **describe(prefix / "bin/lean")},
            "lockfiles": [describe(path) for path in (root / "toolchains.lock.toml", package / "lean-toolchain",
                                                      config_path, manifest_path, root / "lean/lake-manifest.json")],
            "gitPackages": git_packages,
            "scope": "Every selected optional-package import recursively (including vendored modules), with direct external edges; "
                     "not a recursive audit of pre-existing or separately built Lean libraries.",
            "modules": modules, "compiledArtifactGroups": artifacts}


def verify_runtime(root: Path, runtime: dict, selected: dict, audit: dict) -> dict:
    """Reconcile the recorded --deps graph, not the contents of excluded oleans."""
    worker = selected["runtimeWorker"]
    entry = "pallas/HistoricalWorker.lean"
    command = ["lake", "env", "lean", "--run", "HistoricalWorker.lean"]
    require(runtime["schemaVersion"] == 1 and worker["command"] == runtime["command"] == command,
            "historical launcher command")
    require(worker["source"] == {"file": "HistoricalWorker.lean", **identity(root / entry)},
            "historical worker source")
    require(runtime["compiler"] == {"root": "lean-toolchain", "file": "bin/lean", **selected["compiler"]}
            and audit["compiler"] == selected["compiler"], "historical compiler identity")

    def source(name):
        return {"root": "source", "file": name, **identity(root / name)}

    locks = ("toolchains.lock.toml", "pallas/lean-toolchain", "pallas/lakefile.toml",
             "pallas/lake-manifest.json", "lean/lake-manifest.json")
    require(runtime["lockfiles"] == [source(name) for name in locks], "historical runtime lockfiles")
    manifest = json.loads((root / "pallas/lake-manifest.json").read_bytes())
    git = {p["name"]: p["rev"] for p in manifest["packages"] if p["type"] == "git"}
    require(runtime["gitPackages"] == git, "historical runtime package revisions")

    # Project group names and the source path for each selected import come
    # from the independent private-body audit, not the worker's own file list.
    owned = {}
    for name, row in audit["modules"].items():
        package = row["source"].split("/")[0]
        key = f"source:{package}/.lake/build/lib/lean/{name.replace('.', '/')}.olean"
        owned[key] = row
    modules = runtime["modules"]
    pending, visited, edges = {entry}, set(), set()
    while pending:
        path = pending.pop()
        visited.add(path)
        require(path in modules and modules[path]["source"] == source(path), "historical runtime source: " + path)
        imports = modules[path]["selectedImports"]
        require(imports and len(set(imports)) == len(imports), "historical runtime imports: " + path)
        edges.update(imports)
        for key in imports:
            if key.startswith("source:"):
                require(key in owned, "historical import outside audit: " + key)
                owner = owned[key]["source"]
                if owner.startswith("pallas/") and owner not in visited:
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
                require({k: artifact[k] for k in ("bytes", "sha256")} == owned[key]["compiled"][suffix],
                        "historical compiled identity: " + key + suffix)
    return {"sources": len(visited), "groups": len(groups), "groupsJoinedToAudit": len(edges & owned.keys())}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_bytes(wire(inspect(Path(__file__).absolute().parents[1])))


if __name__ == "__main__":
    main()
