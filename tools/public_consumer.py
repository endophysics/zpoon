"""Dependency-only public consumer and ordinary-import visibility checks.

This is not the privileged integrity audit or a native conformance test.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import socket
import subprocess
import sys
import tempfile

from lean_header import read_header
from review_transport import unique

ROOT = Path(__file__).resolve().parents[1]
LAKE = os.environ.get("ZPOON_LAKE", "lake")
TOOLCHAIN = "leanprover/lean4:v4.37.1"


def _sandbox(args: list[str]) -> list[str]:
    if not shutil.which("sandbox-exec"):
        raise RuntimeError("network isolation requires sandbox-exec; refusing an unisolated offline claim")
    # The disposable client and its dependency are outside the repository parent.
    denied = json.dumps(str(ROOT.parent))
    return ["sandbox-exec", "-p",
            f"(version 1)(allow default)(deny network*)(deny file-read* (subpath {denied}))",
            *args]


def _verify_network_isolation(cwd: Path) -> None:
    # A listening local endpoint distinguishes sandbox denial from an absent
    # network service or an unrelated connection failure.
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen()
        port = listener.getsockname()[1]
        code = ("import errno,socket,sys\n"
                "s=socket.socket()\n"
                "try: s.connect(('127.0.0.1',int(sys.argv[1])))\n"
                "except OSError as e: sys.exit(0 if e.errno in (errno.EPERM,errno.EACCES) else 2)\n"
                "sys.exit(1)\n")
        subprocess.run(_sandbox([sys.executable, "-c", code, str(port)]), cwd=cwd, check=True)
    file_check = ("import sys\n"
                  "try: open(sys.argv[1], 'rb').read(1)\n"
                  "except PermissionError: sys.exit(0)\n"
                  "sys.exit(1)\n")
    subprocess.run(_sandbox([sys.executable, "-c", file_check, str(ROOT / "lean/Zcash.lean")]),
                   cwd=cwd, check=True)


def _run(args: list[str], cwd: Path, *, offline: bool = False) -> subprocess.CompletedProcess:
    if offline:
        args = _sandbox(args)
    env = {**os.environ, "ELAN_TOOLCHAIN": TOOLCHAIN, "LEAN_NUM_THREADS": "2"}
    return subprocess.run(args, cwd=cwd, env=env, text=True, check=True)


def _hash(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def _bound_path(base: Path, value: str, expected: Path) -> bool:
    # Normalize lexical ".." components but do not resolve a symlink supplied
    # by the manifest into an otherwise correct package.
    candidate = base.resolve() / value
    target = expected.resolve(strict=True)
    return Path(os.path.abspath(candidate)) == target and candidate.resolve() == target


def local_dependency(client: Path, package: Path, *, git_url: str | None = None,
                     revision: str | None = None) -> str:
    """Validate the complete provisioned package graph, not just its direct root."""
    path = client / "lake-manifest.json"
    if path.is_symlink():
        raise ValueError(f"indirect client manifest: {path}")
    data = path.read_bytes()
    manifest = json.loads(data, object_pairs_hook=unique)
    entries = manifest.get("packages")
    if (not isinstance(entries, list) or len(entries) != 2 or
            manifest.get("lakeDir") != ".lake" or manifest.get("packagesDir") != ".lake/packages"):
        raise ValueError(f"unexpected client dependency inventory: {path}")
    by_name = {entry.get("name"): entry for entry in entries}
    if set(by_name) != {"zcashLean", "EthLib"}:
        raise ValueError(f"unexpected client dependency names: {path}")
    entry = by_name["zcashLean"]
    if git_url:
        valid = (entry.get("type") == "git" and entry.get("url") == git_url and
                 entry.get("rev") == revision and entry.get("subDir") == "lean")
    else:
        valid = (entry.get("type") == "path" and entry.get("copy") is False and
                 isinstance(entry.get("dir"), str) and
                 _bound_path(client, entry["dir"], package))
    if (not valid or entry.get("configFile") != "lakefile.toml" or
            entry.get("manifestFile") != "lake-manifest.json" or entry.get("inherited") is not False):
        raise ValueError(f"foreign client dependency: {path}")
    eth = by_name["EthLib"]
    if (eth.get("type") != "path" or eth.get("inherited") is not True or
            eth.get("copy") is not False or eth.get("configFile") != "lakefile.toml" or
            eth.get("manifestFile") != "lake-manifest.json" or
            not isinstance(eth.get("dir"), str) or
            not _bound_path(client, eth["dir"], package / "ethlib")):
        raise ValueError(f"foreign EthLib dependency: {path}")
    return hashlib.sha256(data).hexdigest()


def check_git_checkout(package: Path, revision: str) -> None:
    """Bind the installed sources to the requested commit, not just manifest text."""
    checkout = package.parent
    def git(*args: str) -> str:
        return subprocess.run(["git", "-C", str(checkout), *args], check=True,
                              capture_output=True, text=True).stdout.strip()
    if git("rev-parse", "HEAD") != revision or git("status", "--porcelain", "--untracked-files=all"):
        raise ValueError("installed Git checkout differs from the requested commit")


def _project(name: str) -> bool:
    return name == "Zcash" or name.startswith("Zcash.")


def _ethlib(name: str) -> bool:
    return name == "EthLib" or name.startswith("EthLib.")


def _scan(source: Path, package: Path) -> dict:
    """Read the installed dependency sources, retaining every import phase and edge."""
    package = package.resolve()
    pending = [("PublicClient", source.resolve())]
    nodes = {}
    while pending:
        name, path = pending.pop()
        if name in nodes:
            continue
        if name != "PublicClient" and (not path.is_relative_to(package) or not path.is_file()):
            raise ValueError(f"missing or escaping source for consumer dependency {name}: {path}")
        data = path.read_bytes()
        try:
            header = read_header(data.decode("utf-8"))
        except (UnicodeError, ValueError) as error:
            raise ValueError(f"unsupported header in {name}: {error}") from error
        edges = []
        if not header.prelude:
            edges.extend({"module": "Init", "phase": phase, "exported": True,
                          "import_all": False, "implicit": True}
                         for phase in ("ordinary", "meta"))
        for edge in header.imports:
            dependency = edge.module
            if any(dependency == prefix or dependency.startswith(prefix + ".")
                   for prefix in ("Tests", "Zcash.Runtime", "Zcash.Meta")):
                raise ValueError(f"non-public dependency in consumer closure: {dependency}")
            edges.append({"module": dependency, "phase": "meta" if edge.meta else "ordinary",
                          "exported": edge.exported, "import_all": edge.import_all,
                          "implicit": False})
            if _project(dependency) or _ethlib(dependency):
                root = package / "ethlib" if _ethlib(dependency) else package
                target = root.joinpath(*dependency.split('.')).with_suffix('.lean')
                if target.resolve() != target or not target.is_file():
                    raise ValueError(f"missing source for consumer dependency {dependency}")
                pending.append((dependency, target))
        nodes[name] = {"source": str(path), "source_sha256": hashlib.sha256(data).hexdigest(),
                       "module_header": header.is_module, "prelude": header.prelude, "imports": edges}
    if len(nodes) == 1:
        raise ValueError("empty consumer dependency closure")
    return nodes


def _closure(source: Path, package: Path) -> list[str]:
    """Return the pure project module identities in a source-only check."""
    return sorted(name for name in _scan(source, package) if name != "PublicClient")


def check_resolved_imports(consumer: Path, package: Path, nodes: dict, *, offline: bool) -> list[dict]:
    """Bind every source edge, including both implicit Init phases, to Lean's resolver.

    --deps prints one artifact per header import in order; it is not itself a
    transitive closure. Query each project source rather than just the client.
    """
    consumer, package = consumer.resolve(), package.resolve()
    for importer, node in nodes.items():
        if _hash(Path(node["source"])) != node["source_sha256"]:
            raise ValueError(f"source changed during consumer build: {importer}")
    # Lake computes its environment only once. The subprocess remains inside
    # the same sandbox for the external consumer and all Lean invocations.
    script = ("import json,subprocess,sys\n"
              "def lean(*args):\n"
              " return subprocess.run(['lean',*args],check=True,text=True,capture_output=True).stdout\n"
              "paths=json.loads(sys.argv[1])\n"
              "print(json.dumps({'prefix':lean('--print-prefix').strip(),"
              "'deps':{name:lean('--deps',path).splitlines() for name,path in paths.items()}}))\n")
    sources = {name: node["source"] for name, node in nodes.items()}
    args = [LAKE, "env", sys.executable, "-c", script, json.dumps(sources)]
    if offline:
        args = _sandbox(args)
    env = {**os.environ, "ELAN_TOOLCHAIN": TOOLCHAIN}
    result = subprocess.run(args, cwd=consumer, env=env, text=True, capture_output=True, check=True)
    resolution = json.loads(result.stdout)
    if not resolution["prefix"]:
        raise ValueError("Lean returned an empty toolchain prefix")
    toolchain = Path(resolution["prefix"]).resolve()
    bindings = []
    hashes = {}

    def artifact_hash(path):
        if path not in hashes:
            hashes[path] = _hash(path)
        return hashes[path]
    for importer, node in sorted(nodes.items()):
        source = Path(node["source"])
        if _hash(source) != node["source_sha256"]:
            raise ValueError(f"source changed during consumer resolution: {importer}")
        paths = [Path(line).resolve() for line in resolution["deps"][importer] if line.strip()]
        if len(paths) != len(node["imports"]):
            raise ValueError(f"Lean dependency count disagrees with parsed header for {importer}")
        for edge, path in zip(node["imports"], paths):
            dependency = edge["module"]
            root = package / "ethlib" if _ethlib(dependency) else package if _project(dependency) else toolchain
            suffix = Path(*dependency.split('.')).with_suffix('.olean')
            expected = (root / ".lake/build/lib/lean" if root != toolchain else toolchain / "lib/lean") / suffix
            if path != expected or not path.is_file():
                raise ValueError(f"unexpected resolved artifact for {importer} -> {dependency}: {path}")
            # --deps names the base olean, not the additional regions Lean can
            # load for private/meta phases. Record all present adjacent regions
            # without claiming that --deps reports which ones were selected.
            regions = []
            for candidate in (Path(str(path) + ".server"), Path(str(path) + ".private"),
                              path.with_suffix(".ir"), path.with_suffix(".ir.sig")):
                if candidate.exists():
                    resolved = candidate.resolve()
                    if not resolved.is_file() or resolved != candidate:
                        raise ValueError(f"unexpected artifact region for {dependency}: {candidate}")
                    regions.append({"path": str(resolved), "sha256": artifact_hash(resolved)})
            bindings.append({"importer": importer, **edge, "artifact": str(path),
                             "artifact_sha256": artifact_hash(path), "available_regions": regions,
                             "artifact_root": ("package" if root == package else
                                               "EthLib" if root == package / "ethlib" else "toolchain")})
    return bindings


def run_leaf_client(root: Path, package: Path, name: str, *, ethlib: bool,
                    selected_modules: dict[str, Path]) -> None:
    """Run a separate relocated client with only its direct leaf dependency."""
    client = root / name
    client.mkdir()
    example = ROOT / "examples/public" / f"{name}.lean"
    source = client / "PublicClient.lean"
    shutil.copy2(example, source)
    (client / "lean-toolchain").write_text(TOOLCHAIN + "\n")
    dependency = package / "ethlib" if ethlib else package
    requirement = "EthLib" if ethlib else "zcashLean"
    (client / "lakefile.toml").write_text(
        f'name = "{name}"\ndefaultTargets = ["leaf_client"]\n'
        f'[[require]]\nname = "{requirement}"\npath = {json.dumps(str(dependency))}\n'
        '[[lean_exe]]\nname = "leaf_client"\nroot = "PublicClient"\n')
    _run([LAKE, "update"], client)
    manifest_path = client / "lake-manifest.json"
    if ethlib:
        manifest = json.loads(manifest_path.read_text(), object_pairs_hook=unique)
        entries = manifest.get("packages")
        if (not isinstance(entries, list) or len(entries) != 1 or
                manifest.get("lakeDir") != ".lake" or manifest.get("packagesDir") != ".lake/packages"):
            raise ValueError("unexpected standalone EthLib dependency graph")
        entry = entries[0]
        if (entry.get("name") != "EthLib" or entry.get("type") != "path" or
                entry.get("inherited") is not False or entry.get("copy") is not False or
                entry.get("configFile") != "lakefile.toml" or
                entry.get("manifestFile") != "lake-manifest.json" or
                not isinstance(entry.get("dir"), str) or
                not _bound_path(client, entry["dir"], dependency)):
            raise ValueError("foreign standalone EthLib dependency")
        provisioned = _hash(manifest_path)
    else:
        provisioned = local_dependency(client, package)
    nodes = _scan(source, package)
    for module, node in nodes.items():
        if _ethlib(module) and (module not in selected_modules or
                                Path(node["source"]) != selected_modules[module]):
            raise ValueError(f"unlocked EthLib source: {module}")
        if ethlib and _project(module):
            raise ValueError(f"standalone EthLib client imported Zcash: {module}")
        if not ethlib and _project(module) and not module.startswith("Zcash.Primitives."):
            raise ValueError(f"standalone BLAKE2s client imported consensus: {module}")
    _verify_network_isolation(client)
    _run([LAKE, "build", "leaf_client"], client, offline=True)
    bindings = check_resolved_imports(client, package, nodes, offline=True)
    if _hash(manifest_path) != provisioned:
        raise ValueError("leaf dependency changed after provisioning")
    print("public-leaf-observation " + json.dumps(
        {"client": name, "manifest": json.loads(manifest_path.read_text()),
         "sources": nodes, "bindings": bindings,
         "executable_sha256": _hash(client / ".lake/build/bin/leaf_client")}, sort_keys=True), flush=True)
    _run([LAKE, "env", "lean", "--run", "PublicClient.lean"], client, offline=True)
    _run([str(client / ".lake/build/bin/leaf_client")], client, offline=True)
    for module, node in nodes.items():
        if _hash(Path(node["source"])) != node["source_sha256"]:
            raise ValueError(f"source changed during leaf execution: {module}")


def check_visibility(consumer: Path, *, experimental: bool = False, offline: bool = False) -> None:
    """Check a positive ordinary import, then isolated unknown-identifier diagnostics.

    Privileged auditing of the actual private bodies remains a separate obligation.
    """
    forbidden = ["Zcash.Types.Hash32.nibble", "Zcash.Runtime.Binary.maxFileBytes"]
    if experimental:
        forbidden.append("Zcash.Transaction.V7.Envelope.Header")
    probe = consumer / "PublicBoundary.lean"
    prefix = "module\nimport Zcash\n#check Zcash.Types.Hash32\n"
    probe.write_text(prefix)
    try:
        _run([LAKE, "env", "lean", probe.name], consumer, offline=offline)
        for name in forbidden:
            probe.write_text(prefix + f"#check {name}\n")
            args = [LAKE, "env", "lean", "--json", probe.name]
            if offline:
                args = _sandbox(args)
            result = subprocess.run(args, cwd=consumer, text=True, capture_output=True,
                                    env={**os.environ, "ELAN_TOOLCHAIN": TOOLCHAIN})
            rows = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
            errors = [row for row in rows if row.get("severity") == "error"]
            if (result.returncode != 1 or len(errors) != 1 or
                errors[0].get("kind") != "lean.unknownIdentifier._namedError" or
                errors[0].get("pos", {}).get("line") != 4 or
                errors[0].get("pos", {}).get("column") != 7):
                raise ValueError(f"visibility probe for {name} failed unexpectedly: {result.stdout} {result.stderr}")
    finally:
        probe.unlink(missing_ok=True)
    print(f"public visibility: {len(forbidden)} isolated negative references, positive import: ok")


def run_consumer(*, git_url: str | None = None, revision: str | None = None,
                 visibility: bool = False) -> None:
    """Provision local source or a pinned Git subdir, then execute offline.

    The local dependency is a fresh source-only copy, not a sibling checkout or
    an existing build. A Git run requires the caller's full immutable revision.
    """
    if bool(git_url) != bool(revision):
        raise ValueError("git_url and revision must be supplied together")
    if revision and not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("revision must be a full lowercase 40-hex commit")
    with tempfile.TemporaryDirectory(prefix="zpoon-external-") as temporary:
        # macOS commonly supplies /var/... as TMPDIR, while /var is a
        # symlink to /private/var. Generate canonical paths so the strict
        # manifest check can reject aliases without rejecting our own client.
        root = Path(temporary).resolve()
        consumer = root / "client"
        consumer.mkdir()
        example = ROOT / "examples/public"
        shutil.copy2(example / "PublicClient.lean", consumer)
        shutil.copy2(example / "lean-toolchain", consumer)
        if git_url:
            requirement = f'git = {json.dumps(git_url)}\nrev = {json.dumps(revision)}\nsubDir = "lean"'
        else:
            from ethlib_dependency import verify
            verify(ROOT / "lean")
            package = root / "dependency"
            package.mkdir()
            shutil.copytree(ROOT / "lean/Zcash", package / "Zcash", ignore=shutil.ignore_patterns("._*"))
            shutil.copy2(ROOT / "lean/Zcash.lean", package)
            shutil.copytree(ROOT / "lean/ethlib", package / "ethlib",
                            ignore=shutil.ignore_patterns(".lake", "._*"))
            shutil.copy2(ROOT / "lean/lakefile.toml", package)
            shutil.copy2(ROOT / "lean/lake-manifest.json", package)
            (package / "lean-toolchain").write_text(TOOLCHAIN + "\n")
            requirement = f'path = {json.dumps(str(package))}'
        (consumer / "lakefile.toml").write_text(
            'name = "zpoonPublicClient"\ndefaultTargets = ["public_client"]\n'
            f'[[require]]\nname = "zcashLean"\n{requirement}\n'
            '[[lean_exe]]\nname = "public_client"\nroot = "PublicClient"\n')
        _run([LAKE, "update"], consumer)
        if git_url:
            package = consumer / ".lake/packages/zcashLean/lean"
            check_git_checkout(package, revision)
        from ethlib_dependency import verify, modules
        lock = verify(package)
        selected_modules = {name: path.resolve(strict=True) for name, path in modules(package).items()}
        provisioned = local_dependency(consumer, package, git_url=git_url, revision=revision)
        nodes = _scan(consumer / "PublicClient.lean", package)
        for name, node in nodes.items():
            if _ethlib(name) and (name not in selected_modules or
                                  Path(node["source"]) != selected_modules[name]):
                raise ValueError(f"unlocked EthLib source: {name}")
        if nodes["PublicClient"]["source_sha256"] != _hash(example / "PublicClient.lean"):
            raise ValueError("installed client source differs from selected example")
        closure = sorted(name for name in nodes if name != "PublicClient")
        print(f"public source import closure: {len(closure)} modules: {', '.join(closure)}", flush=True)
        # Provisioning ends here. Verify network denial before using it, and
        # also deny reads of the original checkout and its sibling worktrees.
        _verify_network_isolation(consumer)
        print("network sandbox: verified; original checkout and sibling reads denied", flush=True)
        targets = ["public_client"]
        if visibility:
            targets.append("Zcash")
        _run([LAKE, "build", *targets], consumer, offline=True)
        bindings = check_resolved_imports(consumer, package, nodes, offline=True)
        if _hash(consumer / "lake-manifest.json") != provisioned:
            raise ValueError("consumer dependency changed after provisioning")
        if (verify(package) != lock or
                {name: path.resolve(strict=True) for name, path in modules(package).items()} != selected_modules):
            raise ValueError("EthLib dependency changed after provisioning")
        observation = {"schema": "zpoon.public-consumer.closure.v2", "toolchain": TOOLCHAIN,
                       "ethlib_lock": lock,
                       "package": str(package.resolve()), "sources": nodes, "bindings": bindings,
                       "manifest": json.loads((consumer / "lake-manifest.json").read_text()),
                       "package_inputs": {name: _hash(package / name) for name in
                                          ("lakefile.toml", "lakefile.lean", "lean-toolchain", "lake-manifest.json")
                                          if (package / name).is_file()},
                       "inputs": {name: _hash(consumer / name) for name in
                                  ("PublicClient.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json")},
                       "executable_sha256": _hash(consumer / ".lake/build/bin/public_client")}
        print("public-consumer-observation " + json.dumps(observation, sort_keys=True), flush=True)
        _run([LAKE, "env", "lean", "--run", "PublicClient.lean"], consumer, offline=True)
        _run([str(consumer / ".lake/build/bin/public_client")], consumer, offline=True)
        if visibility:
            check_visibility(consumer, experimental=(package / "Zcash/Experimental/NU8.lean").is_file(), offline=True)
        run_leaf_client(root, package, "EthLibClient", ethlib=True, selected_modules=selected_modules)
        run_leaf_client(root, package, "Blake2sClient", ethlib=False, selected_modules=selected_modules)
        if (verify(package) != lock or
                {name: path.resolve(strict=True) for name, path in modules(package).items()} != selected_modules):
            raise ValueError("EthLib dependency changed during leaf clients")
        if git_url:
            check_git_checkout(package, revision)
        for name, node in nodes.items():
            if _hash(Path(node["source"])) != node["source_sha256"]:
                raise ValueError(f"source changed during consumer execution: {name}")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--git-url")
    parser.add_argument("--revision")
    parser.add_argument("--visibility", action="store_true",
                        help="also build the stable umbrella and check its ordinary import boundary")
    options = parser.parse_args()
    run_consumer(git_url=options.git_url, revision=options.revision, visibility=options.visibility)
