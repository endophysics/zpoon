"""Dependency-only public consumer and ordinary-import visibility checks.

This is not the privileged integrity audit or a native conformance test.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import socket
import subprocess
import sys
import tempfile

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
    env = {**os.environ, "ELAN_TOOLCHAIN": TOOLCHAIN}
    return subprocess.run(args, cwd=cwd, env=env, text=True, check=True)


def _closure(source: Path, package: Path) -> list[str]:
    """Follow explicit project imports, rejecting test, runtime and meta modules."""
    pending = [source]
    seen: set[Path] = set()
    modules: set[str] = set()
    pattern = re.compile(
        r"^[ \t]*(?:(?:public|meta)[ \t]+)?import[ \t]+(?:all[ \t]+)?"
        r"([A-Za-z0-9_.]+(?:[ \t]+[A-Za-z0-9_.]+)*)", re.M)
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        for name in (name for row in pattern.findall(path.read_text()) for name in row.split()):
            if name.startswith(("Tests", "Zcash.Runtime", "Zcash.Meta")):
                raise ValueError(f"non-public dependency in consumer closure: {name}")
            if not (name == "Zcash" or name.startswith("Zcash.")):
                continue
            if name in modules:
                continue
            modules.add(name)
            target = package.joinpath(*name.split(".")).with_suffix(".lean")
            if not target.is_file():
                raise ValueError(f"missing source for consumer dependency {name}")
            pending.append(target)
    if not modules:
        raise ValueError("empty consumer dependency closure")
    return sorted(modules)


def _check_resolved_imports(consumer: Path, package: Path) -> None:
    env = {**os.environ, "ELAN_TOOLCHAIN": TOOLCHAIN}
    prefix = subprocess.run(_sandbox([LAKE, "env", "lean", "--print-prefix"]),
                            cwd=consumer, env=env, text=True, capture_output=True, check=True).stdout.strip()
    deps = subprocess.run(_sandbox([LAKE, "env", "lean", "--deps", "PublicClient.lean"]),
                          cwd=consumer, env=env, text=True, capture_output=True, check=True).stdout.splitlines()
    roots = (package.resolve(), Path(prefix).resolve())
    resolved = [Path(line).resolve() for line in deps if line.strip()]
    if not resolved or not any(p.is_relative_to(roots[0]) for p in resolved):
        raise ValueError("no resolved project imports")
    for path in resolved:
        if not path.is_file() or not any(path.is_relative_to(root) for root in roots):
            raise ValueError(f"consumer resolved an external or missing artifact: {path}")
    print(f"resolved direct import artifacts: {len(resolved)}; dependency and Lean toolchain only", flush=True)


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
        root = Path(temporary)
        consumer = root / "client"
        consumer.mkdir()
        example = ROOT / "examples/public"
        shutil.copy2(example / "PublicClient.lean", consumer)
        shutil.copy2(example / "lean-toolchain", consumer)
        if git_url:
            requirement = f'git = {json.dumps(git_url)}\nrev = {json.dumps(revision)}\nsubDir = "lean"'
        else:
            package = root / "dependency"
            package.mkdir()
            shutil.copytree(ROOT / "lean/Zcash", package / "Zcash", ignore=shutil.ignore_patterns("._*"))
            shutil.copy2(ROOT / "lean/Zcash.lean", package)
            (package / "lakefile.toml").write_text('name = "zcashLean"\n[[lean_lib]]\nname = "Zcash"\n')
            (package / "lean-toolchain").write_text(TOOLCHAIN + "\n")
            requirement = f'path = {json.dumps(str(package))}'
        (consumer / "lakefile.toml").write_text(
            'name = "zpoonPublicClient"\ndefaultTargets = ["public_client"]\n'
            f'[[require]]\nname = "zcashLean"\n{requirement}\n'
            '[[lean_exe]]\nname = "public_client"\nroot = "PublicClient"\n')
        _run([LAKE, "update"], consumer)
        if git_url:
            manifest = json.loads((consumer / "lake-manifest.json").read_text())
            entries = [p for p in manifest["packages"] if p["name"] == "zcashLean"]
            if len(entries) != 1 or entries[0]["rev"] != revision or entries[0]["subDir"] != "lean":
                raise ValueError("resolved Git dependency does not match pinned revision and subdirectory")
            package = consumer / ".lake/packages/zcashLean/lean"
        closure = _closure(consumer / "PublicClient.lean", package)
        print(f"public source import closure: {len(closure)} modules: {', '.join(closure)}", flush=True)
        # Provisioning ends here. Verify network denial before using it, and
        # also deny reads of the original checkout and its sibling worktrees.
        _verify_network_isolation(consumer)
        print("network sandbox: verified; original checkout and sibling reads denied", flush=True)
        targets = ["public_client"]
        if visibility:
            targets.append("Zcash")
        _run([LAKE, "build", *targets], consumer, offline=True)
        _check_resolved_imports(consumer, package)
        _run([LAKE, "env", "lean", "--run", "PublicClient.lean"], consumer, offline=True)
        _run([str(consumer / ".lake/build/bin/public_client")], consumer, offline=True)
        if visibility:
            check_visibility(consumer, experimental=(package / "Zcash/Experimental/NU8.lean").is_file(), offline=True)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--git-url")
    parser.add_argument("--revision")
    parser.add_argument("--visibility", action="store_true",
                        help="also build the stable umbrella and check its ordinary import boundary")
    options = parser.parse_args()
    run_consumer(git_url=options.git_url, revision=options.revision, visibility=options.visibility)
