"""Dependency-only public consumer and ordinary-import visibility checks.

This is not the privileged integrity audit or a native conformance test.
"""
from __future__ import annotations

import hashlib
import json
import os
import platform
from pathlib import Path
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import tomllib

if __package__:
    from .lean_artifacts import (
        PACKAGE_MODULES, PROJECT_MODULES, RETIRED_MODULES, checked_lean_toolchain, expected_git_packages,
        git_checkout_command, package_artifact_roots, package_source_root, pinned_git_checkout,
        provision_dependencies, require_package,
    )
    from .lean_header import read_header
    from .lean_owners import LEGACY_PROOF_CLIENTS, check_legacy_proof_client
    from .review_transport import unique
else:
    from lean_artifacts import (
        PACKAGE_MODULES, PROJECT_MODULES, RETIRED_MODULES, checked_lean_toolchain, expected_git_packages,
        git_checkout_command, package_artifact_roots, package_source_root, pinned_git_checkout,
        provision_dependencies, require_package,
    )
    from lean_header import read_header
    from lean_owners import LEGACY_PROOF_CLIENTS, check_legacy_proof_client
    from review_transport import unique

ROOT = Path(__file__).resolve().parents[1]
LAKE = os.environ.get("ZPOON_LAKE", "lake")
TOOLCHAIN = "leanprover/lean4:v4.37.1"
CLOSURE_SCHEMA = "zpoon.public-consumer.closure.v3"
_CONFIG_INPUTS = ("lakefile.toml", "lean-toolchain", "lake-manifest.json")

VENDOR_ROOTS = {name for name, source in PROJECT_MODULES.items() if source == "vendor"}


def _outside_checkout(path: Path) -> Path:
    resolved = path.resolve(strict=True)
    if resolved.is_relative_to(ROOT.parent):
        raise ValueError(f"consumer workspace must be outside {ROOT.parent}: {resolved}")
    return resolved


def _sandbox_tool() -> str:
    tool = {"darwin": "sandbox-exec", "linux": "bwrap"}.get(sys.platform)
    if tool is None or not shutil.which(tool):
        raise RuntimeError(f"offline consumer isolation requires {tool or 'Darwin or Linux'}")
    return tool


def _sandbox(args: list[str], cwd: Path) -> list[str]:
    tool = _sandbox_tool()
    if tool == "sandbox-exec":
        denied = json.dumps(str(ROOT.parent))
        return [tool, "-p",
                f"(version 1)(allow default)(deny network*)(deny file-read* (subpath {denied}))",
                *args]
    # The sibling dependency of a path-based client must also be writable.
    # A private /proc prevents accesses through the host's process roots.
    workspace = str(_outside_checkout(cwd.parent))
    return [tool, "--unshare-net", "--unshare-pid", "--die-with-parent",
            "--ro-bind", "/", "/", "--proc", "/proc", "--dev", "/dev",
            "--tmpfs", str(ROOT.parent), "--bind", workspace, workspace,
            "--setenv", "TMPDIR", str(cwd), "--", *args]


def _verify_network_isolation(cwd: Path) -> str:
    tool = _sandbox_tool()
    netns = os.readlink("/proc/self/ns/net") if tool == "bwrap" else ""
    # A listening host endpoint distinguishes sandbox denial from an absent
    # service. Linux must also observe a different network namespace.
    probe = """\
import errno, os, socket, sys
port, host_netns, original, staged = sys.argv[1:]
if host_netns and os.readlink("/proc/self/ns/net") == host_netns:
    sys.exit("sandbox joined the host network namespace")
with socket.socket() as sock:
    sock.settimeout(2)
    try:
        sock.connect(("127.0.0.1", int(port)))
    except OSError as exc:
        denied = {errno.EPERM, errno.EACCES}
        if host_netns:
            denied.update((errno.ECONNREFUSED, errno.ENETUNREACH))
        if exc.errno not in denied:
            raise
    else:
        sys.exit("sandbox reached a host network listener")
with open(staged, "rb") as stream:
    if not stream.read(1):
        sys.exit("sandbox cannot read staged client inputs")
try:
    with open(original, "rb"):
        sys.exit("sandbox reached the original checkout")
except PermissionError:
    pass
except FileNotFoundError:
    if not host_netns:
        raise
"""
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen()
        args = [sys.executable, "-c", probe, str(listener.getsockname()[1]), netns,
                str(ROOT / "lean/Zcash.lean"), str(cwd / "lean-toolchain")]
        subprocess.run(_sandbox(args, cwd), cwd=cwd, env=_lean_env(), check=True, timeout=10)
    return tool


def _native_executable(binary: Path) -> str:
    description = subprocess.check_output(["file", "-b", binary], text=True).strip()
    machine = platform.machine()
    if sys.platform == "linux":
        architecture = {"x86_64": "x86-64", "aarch64": "ARM aarch64"}.get(machine)
        native = description.startswith("ELF ") and architecture in description.split(", ")
    else:
        native = description.startswith("Mach-O ") and machine in description.split()
    if not native:
        raise ValueError(f"non-native client executable for {sys.platform}/{machine}: {description}")
    return description


def _lean_env() -> dict[str, str]:
    env = {name: value for name, value in os.environ.items() if not name.startswith("GIT_")}
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_GITHASH", "LEAN_SYSROOT",
                 "LAKE_OVERRIDE_LEAN", "LAKE_PKG_URL_MAP"):
        env.pop(name, None)
    return env | {"ELAN_TOOLCHAIN": TOOLCHAIN, "LEAN_NUM_THREADS": "2",
                  "MATHLIB_NO_CACHE_ON_UPDATE": "1", "LAKE_NO_CACHE": "1",
                  "LAKE_ARTIFACT_CACHE": "false", "LAKE_CACHE_DIR": "", "LAKE_CONFIG": ""}


def _run(args: list[str], cwd: Path, *, offline: bool = False, timeout: int | None = None,
         capture_stdout: bool = False) -> subprocess.CompletedProcess:
    if offline:
        args = _sandbox(args, cwd)
    return subprocess.run(args, cwd=cwd, env=_lean_env(), text=True, check=True, timeout=timeout,
                          stdout=subprocess.PIPE if capture_stdout else None)


def _elapsed_ms(start: float) -> int:
    return round((time.monotonic() - start) * 1000)


def _hash(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def _bound_path(base: Path, value: str, expected: Path) -> bool:
    # Normalize lexical ".." components but do not resolve a symlink supplied
    # by the manifest into an otherwise correct package.
    candidate = base.resolve() / value
    target = expected.resolve(strict=True)
    return Path(os.path.abspath(candidate)) == target and candidate.resolve() == target


def _validate_git_pin(git_url: str | None, revision: str | None) -> None:
    if bool(git_url) != bool(revision):
        raise ValueError("git_url and revision must be supplied together")
    if revision and not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("revision must be a full lowercase 40-hex commit")


def dependency_directory(manifest: object, *, git_url: str | None = None,
                         revision: str | None = None) -> str:
    """Check all Lake package selections and return the root path to bind separately."""
    _validate_git_pin(git_url, revision)
    entries = manifest.get("packages") if isinstance(manifest, dict) else None
    if (not isinstance(entries, list) or any(
            not isinstance(entry, dict) or not isinstance(entry.get("name"), str)
            for entry in entries) or manifest.get("version") != "1.3.0" or
            manifest.get("lakeDir") != ".lake" or manifest.get("packagesDir") != ".lake/packages" or
            manifest.get("fixedToolchain") is not False or
            not isinstance(manifest.get("name"), str) or not manifest["name"]):
        raise ValueError("unexpected client dependency inventory")
    by_name = {entry["name"]: entry for entry in entries}
    if len(by_name) != len(entries):
        raise ValueError("duplicate client dependency inventory")
    inherited = expected_git_packages(inherited=True)
    if by_name.keys() != inherited.keys() | {"zcashLean"}:
        raise ValueError("unexpected client dependency names")
    entry = by_name.pop("zcashLean")
    expected = {"name": "zcashLean", "scope": "", "configFile": "lakefile.toml",
                "manifestFile": "lake-manifest.json", "inherited": False}
    if git_url:
        directory = ".lake/packages/zcashLean/lean"
        expected |= {"type": "git", "url": git_url, "rev": revision, "inputRev": revision,
                     "subDir": "lean"}
    else:
        directory = entry.get("dir")
        if not isinstance(directory, str) or not directory or "\0" in directory:
            raise ValueError("foreign client dependency")
        expected |= {"type": "path", "dir": directory, "copy": False}
    if (entry != expected or entry["inherited"] is not False or
            (not git_url and entry["copy"] is not False)):
        raise ValueError("foreign client dependency")
    if by_name != inherited or any(row["inherited"] is not True for row in by_name.values()):
        raise ValueError("unexpected inherited client dependency inventory")
    return directory


def local_dependency(client: Path, package: Path, *, git_url: str | None = None,
                     revision: str | None = None) -> str:
    """Validate the complete provisioned package graph, not just its direct root."""
    path = client / "lake-manifest.json"
    if path.is_symlink():
        raise ValueError(f"indirect client manifest: {path}")
    overrides = client / ".lake/package-overrides.json"
    if overrides.exists() or overrides.is_symlink():
        raise ValueError(f"alternate client dependencies: {overrides}")
    require_package(package)
    data = path.read_bytes()
    try:
        directory = dependency_directory(json.loads(data, object_pairs_hook=unique),
                                         git_url=git_url, revision=revision)
        if not _bound_path(client, directory, package):
            raise ValueError("foreign client dependency")
    except ValueError as error:
        raise ValueError(f"{error}: {path}") from error
    return hashlib.sha256(data).hexdigest()


def check_git_checkout(package: Path, revision: str) -> None:
    """Bind the installed Zcash sources to the requested commit, not just manifest text."""
    pinned_git_checkout(package.parent, revision, untracked=True)


def _project(name: str) -> bool:
    return name == "Zcash" or name.startswith("Zcash.")


def _runtime(name: str) -> bool:
    return name == "Zcash.Runtime" or name.startswith("Zcash.Runtime.")


_RuntimeEdge = tuple[str, str, bool, bool, bool]  # importer, dependency, meta, exported, import_all


def _scan(source: Path, package: Path, *, client_module: str = "PublicClient",
          runtime_entries: frozenset[_RuntimeEdge] = frozenset()) -> dict:
    """Read project and vendored sources, retaining every import phase and edge."""
    package = package.resolve()
    pending = [(client_module, source.resolve())]
    nodes = {}
    while pending:
        name, path = pending.pop()
        if name in nodes:
            continue
        if name != client_module and (not path.is_relative_to(package) or not path.is_file()):
            raise ValueError(f"missing or escaping source for consumer dependency {name}: {path}")
        data = path.read_bytes()
        try:
            header = read_header(data.decode("utf-8"))
        except (UnicodeError, ValueError) as error:
            raise ValueError(f"unsupported header in {name}: {error}") from error
        if name == client_module and name in LEGACY_PROOF_CLIENTS:
            check_legacy_proof_client(name, header)
        edges = []
        if not header.prelude:
            edges.extend({"module": "Init", "phase": phase, "exported": True,
                          "import_all": False, "implicit": True}
                         for phase in ("ordinary", "meta"))
        within_runtime = name != client_module and name.startswith("Zcash.Runtime.")
        for edge in header.imports:
            dependency = edge.module
            namespace = dependency.partition(".")[0]
            if namespace in RETIRED_MODULES:
                raise ValueError(f"retired dependency in consumer closure: {dependency}")
            if (any(dependency == prefix or dependency.startswith(prefix + ".")
                    for prefix in ("Tests", "Zcash.Meta")) or
                    (_runtime(dependency) and not within_runtime and
                     (name, dependency, edge.meta, edge.exported, edge.import_all) not in runtime_entries)):
                raise ValueError(f"non-public dependency in consumer closure: {dependency} (from {name})")
            edges.append({"module": dependency, "phase": "meta" if edge.meta else "ordinary",
                          "exported": edge.exported, "import_all": edge.import_all,
                          "implicit": False})
            if _project(dependency) or namespace in VENDOR_ROOTS:
                root = package / "vendor" if namespace in VENDOR_ROOTS else package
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
    # Lean takes one input per --deps. Overlap independent starts, preserving
    # source order and propagating any resolver failure before using the result.
    script = """\
import json, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

def lean(*args):
    return subprocess.run(['lean', *args], check=True, text=True, capture_output=True).stdout

def dependencies(path):
    return lean('--deps', path).splitlines()

paths = json.load(sys.stdin)
prefix = lean('--print-prefix').strip()
with ThreadPoolExecutor(max_workers=4) as pool:
    deps = dict(zip(paths, pool.map(dependencies, paths.values()), strict=True))
print(json.dumps({'prefix': prefix, 'deps': deps}))
"""
    sources = {name: node["source"] for name, node in nodes.items()}
    args = [LAKE, "env", sys.executable, "-c", script]
    if offline:
        args = _sandbox(args, consumer)
    result = subprocess.run(args, cwd=consumer, env=_lean_env(), text=True, capture_output=True,
                            input=json.dumps(sources), check=True)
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
        paths = [Path(os.path.abspath(consumer / line)) for line in resolution["deps"][importer] if line.strip()]
        if len(paths) != len(node["imports"]):
            raise ValueError(f"Lean dependency count disagrees with parsed header for {importer}")
        for edge, path in zip(node["imports"], paths):
            dependency = edge["module"]
            namespace = dependency.partition(".")[0]
            inherited = PACKAGE_MODULES.get(namespace)
            if _project(dependency) or namespace in VENDOR_ROOTS:
                root, artifact_root = package / ".lake/build/lib/lean", "package"
            elif inherited:
                root = package_source_root(consumer, inherited) / ".lake/build/lib/lean"
                artifact_root = inherited
            else:
                root, artifact_root = toolchain / "lib/lean", "toolchain"
            expected = root.joinpath(*dependency.split('.')).with_suffix('.olean')
            if path != expected or path.resolve() != expected or not path.is_file():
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
                             "artifact_root": artifact_root})
    return bindings


def _check_focused(nodes: dict, allowed: tuple[str, ...]) -> None:
    for node in nodes.values():
        for edge in node["imports"]:
            name = edge["module"]
            namespace = name.partition(".")[0]
            if ((_project(name) and (name.startswith(_FOCUSED_EXCLUSIONS) or
                                     not name.startswith(allowed))) or
                    namespace in VENDOR_ROOTS or namespace in PACKAGE_MODULES):
                raise ValueError(f"focused client imported outside its boundary: {name}")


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
                args = _sandbox(args, consumer)
            result = subprocess.run(args, cwd=consumer, text=True, capture_output=True,
                                    env=_lean_env())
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


# Build the focused targets before building anything with Pallas in a clean workspace.
_LEAF_BOUNDARY = ("Zcash.Primitives.", "Zcash.Accounting.", "Zcash.Encoding.",
                  "Zcash.Pools.", "Zcash.Transaction.", "Zcash.Types")
_FOCUSED_EXCLUSIONS = ("Zcash.Primitives.Pallas", "Zcash.Primitives.Ironwood",
                       "Zcash.Pools.Orchard.Statement.Ironwood")
_IRONWOOD_TARGET = "ironwood_client"
_EQUIHASH_TARGET = "equihash_client"
_SAPLING_PROOF_TARGET = "sapling_proof_client"
_SAPLING_CERT_TARGET = "sapling_setup_certificate_client"
_SAPLING_CERT_NATIVE_TARGET = "sapling_setup_certificate_accelerated"
_SAPLING_CERT_TARGETS = {_SAPLING_CERT_TARGET, _SAPLING_CERT_NATIVE_TARGET}
_CERTIFICATE_LINK_FILES = ("setup_pairing.o", "libsapling_setup.a")
_SAPLING_CERT_IMPORT = "Zcash.Pools.Sapling.Circuit.HistoricalSetupOffline"
_CERTIFICATE_FILES = ("spend.r1cs", "sapling-spend.params", "phase1radix2m17",
                      "output.r1cs", "sapling-output.params", "phase1radix2m13", "phase1radix2m1")
_NU8_LOCAL_SAPLING_TARGET = "nu8_local_sapling_client"
_SAPLING_PROOF_IMPORTS = (
    "Zcash.Block.Supported.Exec",
    "Zcash.Primitives.Groth16.Verifier",
    "Zcash.Validation.Historical.RedJubjub.Route",
)
_NU8_LOCAL_SAPLING_IMPORTS = (
    "Zcash.Experimental.NU8.Acceptance.SaplingLocal",
    "Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Local",
)
_PUBLIC_LEGACY_PROOFS = {
    "IronwoodLocalAcceptanceClient": "Zcash.Chain.Historical.Ironwood.LocalAcceptance",
    "IronwoodLocalPublication": "Zcash.Runtime.Historical.LocalPublication",
    "OrchardHistoricalAuthorization": "Zcash.Runtime.Historical.LocalPublication",
}
_DOWNSTREAM_IMPORTS = {
    "Sha512": (
        ("Zcash.Primitives.Sha512", "ordinary", True),
        ("Zcash.Primitives.EthLib.Base.Hex", "ordinary", False),
        ("Zcash.Primitives.Sha512", "meta", False),
        ("Zcash.Primitives.EthLib.Base.Hex", "meta", False),
    ),
    "SaplingLifecycle": (
        ("Zcash.Chain.Historical.SaplingLifecycle", "ordinary", True),
        ("Zcash.Chain.Historical.SaplingLifecycle.Path", "meta", False),
    ),
    "SproutTree": (
        ("Zcash.Chain.Historical.SproutProofs", "ordinary", True),
        ("Zcash.Pools.Sprout.Groth16Wire.Exec", "ordinary", True),
        ("Zcash.Pools.Sprout.Groth16Wire.Exec", "meta", False),
        ("Zcash.Validation.Historical.SproutConstruction", "meta", False),
    ),
}
_HISTORICAL_PROOFS = {
    "ScriptAuthority": "Zcash.Chain.Historical.ScriptAuthority",
    "DifficultyExec": "Zcash.Chain.Historical.DifficultyAuthority",
    "SourceAuthority": "Zcash.Chain.Historical.SourceAuthority",
    "Branch": ("Zcash.Chain.Historical.BranchSourceProofs", "Zcash.Runtime.Historical.WorkerServed",
               "Zcash.Chain.Historical.Monetary"),
    "HistoricalPhgr": ("Zcash.Primitives.PHGR.VerifierLaws", "Zcash.Runtime.Historical.WorkerPhgr",
                       "Zcash.Runtime.Historical.RedJubjub.CoveredExecution"),
    "CrossPoolComposition": ("Zcash.Proofs", "Zcash.Chain.Historical.Monetary"),
    "SaplingCircuit": "Zcash.Chain.Historical.SaplingSelectedCircuit",
    "SaplingConstruction": "Zcash.Pools.Sapling.Circuit.WitnessConstruction",
    "V4SaplingInputs": "Zcash.Validation.Historical.SaplingV4Meaning",
    "V4SaplingLifecycle": "Zcash.Chain.Historical.SaplingLifecycle",
    "SproutJoinSplit": "Zcash.Chain.Historical.SproutLocalJoinSplit",
    "SproutCircuit": "Zcash.Pools.Sprout.Circuit.WitnessConstruction",
    "SproutSetup": "Zcash.Validation.Historical.JoinSplitPlan.CertifiedCircuitLoader",
    "SproutAssurance": "Zcash.Chain.Historical.SproutSelectedCircuit",
    "SproutLifecycle": "Zcash.Chain.Historical.SproutLifecycle",
    "SproutInterstitial": "Zcash.Chain.Historical.SproutLifecycle",
}
_EXPLICIT_TARGETS = {_IRONWOOD_TARGET, _EQUIHASH_TARGET, _SAPLING_PROOF_TARGET, *_SAPLING_CERT_TARGETS,
                     _NU8_LOCAL_SAPLING_TARGET, *_PUBLIC_LEGACY_PROOFS, *LEGACY_PROOF_CLIENTS,
                     *_DOWNSTREAM_IMPORTS, *_HISTORICAL_PROOFS}
_LINKED_STARTUP_TIMEOUT = 30
_IRONWOOD_CHECK_TIMEOUT = 600
_SAPLING_PROOF_TIMEOUT = 600
_SAPLING_CERT_TIMEOUT = 3600
_PUBLIC_TARGETS = {
    "focused_client": ("FocusedClient", _LEAF_BOUNDARY),
    "blake2b_client": ("Blake2bClient", ("Zcash.Primitives.",)),
    "blake2s_client": ("Blake2sClient", ("Zcash.Primitives.",)),
    "sha256_client": ("Sha256Client", _LEAF_BOUNDARY),
    "public_client": ("PublicClient", ()),
    "witness_client": ("WitnessClient", ()),
    "lifecycle_client": ("LifecycleClient", ()),
    "pallas_client": ("PallasClient", ()),
    "redpallas_client": ("RedPallasClient", ()),
    "redjubjub_client": ("RedJubjubClient", ()),
    "redjubjub_balance": ("RedJubjubBalance", ()),
    "grouphash_client": ("GroupHashClient", ()),
    "sapling_grouphash_client": ("SaplingGroupHashClient", ()),
    "pedersen_client": ("PedersenClient", ()),
    "sapling_prf_client": ("SaplingPrfClient", ()),
    "sapling_authority_client": ("SaplingAuthorityClient", ()),
    "recovery_keys_client": ("RecoveryKeysClient", ()),
    "recovery_keys_installed": ("RecoveryKeysInstalled", ()),
    "chacha20poly1305_client": ("ChaCha20Poly1305Client", ()),
    "recovery_commitment_client": ("RecoveryCommitmentClient", ()),
    "recovery_local_installed": ("RecoveryLocalInstalled", ()),
    "script_hashes_client": ("ScriptHashesClient", ()),
    "script_local_installed": ("ScriptLocalInstalled", ()),
    _EQUIHASH_TARGET: ("EquihashClient", ()),
    "sinsemilla_client": ("SinsemillaClient", ()),
    "poseidon_client": ("PoseidonClient", ()),
    _IRONWOOD_TARGET: ("IronwoodClient", ()),
    _SAPLING_PROOF_TARGET: ("SaplingProofClient", ()),
    _SAPLING_CERT_TARGET: ("SaplingSetupCertificateClient", ()),
    _SAPLING_CERT_NATIVE_TARGET: ("SaplingSetupCertificateAccelerated", ()),
    _NU8_LOCAL_SAPLING_TARGET: ("NU8LocalSaplingClient", ()),
    **{target: (target, ()) for target in _DOWNSTREAM_IMPORTS},
}
_COMPOSITION_TARGETS = ("PallasComposition", "NU8PallasComposition", *_HISTORICAL_PROOFS)


def local_targets(client: Path) -> tuple[str, ...]:
    """The local aggregate must select precisely the ordinary executable clients."""
    targets = tuple(name for name in _PUBLIC_TARGETS if name not in _EXPLICIT_TARGETS)
    config = tomllib.loads((client / "lakefile.toml").read_text())
    defaults = config.get("defaultTargets", [])
    executables = config.get("lean_exe", [])
    examples = (*targets, _EQUIHASH_TARGET, _SAPLING_PROOF_TARGET, _SAPLING_CERT_TARGET)
    if (client / "NU8LocalSaplingClient.lean").is_file():
        examples += (_NU8_LOCAL_SAPLING_TARGET,)
    roots = {target: _PUBLIC_TARGETS[target][0] for target in examples}
    if (len(defaults) != len(targets) or set(defaults) != set(targets) or
            len(executables) != len(roots) or
            {entry["name"]: entry["root"] for entry in executables} != roots):
        raise ValueError("local public client Lake targets differ from the supported inventory")
    return targets


def _facade_entries(importer: str, *public: str, private_all: tuple[str, ...] = ()) -> frozenset[_RuntimeEdge]:
    return frozenset(
        (importer, f"Zcash.Runtime.{dependency}", False, not private, private)
        for dependencies, private in ((public, False), (private_all, True))
        for dependency in dependencies
    )


# Pin crossings into Runtime, not Runtime's own implementation imports. A
# registered facade may enter Runtime only through the edges its root needs.
_VALIDATOR = "Zcash.Validator.Historical"
_VALIDATOR_ENTRIES = (
    _facade_entries(_VALIDATOR, "Historical.TypedSelection")
    | _facade_entries(f"{_VALIDATOR}.Types", "Historical.ExecutionConfig")
    | _facade_entries(f"{_VALIDATOR}.FacadeOutput", "Historical.WorkerServed", private_all=(
        "Historical.BranchProbe", "Historical.SelectionProbe", "Historical.WorkerActor", "ReportRefinement"))
    | _facade_entries(f"{_VALIDATOR}.FacadeSession", "Historical.LocalHistoryReadback",
                      "Historical.LocalSource", "Historical.LocalSourceStartupOpening", "Historical.TypedSelectionProofs")
    | _facade_entries(f"{_VALIDATOR}.Physical", "Historical.WorkerWorld", "Report", private_all=("Report",))
    | _facade_entries(f"{_VALIDATOR}.Proofs", "Historical.LocalHistoryAssurance", "Historical.LocalHistoryGenesis",
                      "Historical.LocalHistoryRetained", "Historical.RedJubjub.LocalCompleteness",
                      "Historical.WorkerExperimentalReservation", "Historical.BranchBudget")
    | _facade_entries(f"{_VALIDATOR}.PublicationOutcomes", "Historical.WorkerActor")
)
_OUTCOME_ENTRIES = (
    _VALIDATOR_ENTRIES
    | _facade_entries(f"{_VALIDATOR}.Outcomes", "Historical.LocalHeaderRefusal", "Historical.LocalSourceChecked",
                      "Historical.LocalSourceFailure", "Historical.LocalSourceLateFailure",
                      "Historical.LocalEmptyAdmission")
    | _facade_entries(f"{_VALIDATOR}.Interrupted", "Historical.LocalHistoryInterrupted")
    | _facade_entries("Zcash.Validation.Historical.ActionFailureOrder", "Historical.WorkerCompletionLocalAuthorizationSource",
                      private_all=("Historical.WorkerCompletionLocalAuthorizationSource",))
    | _facade_entries("Zcash.Validation.Historical.LocalOriginalFailuresState", "Historical.LocalOriginalRows")
)
_DECISION_ENTRIES = _OUTCOME_ENTRIES | _facade_entries(
    f"{_VALIDATOR}.DecisionDomain", "Historical.LocalDecisionDomain", "Historical.LocalDecisionDomainSigops")
_CORRESPONDENCE_ENTRIES = (
    _DECISION_ENTRIES
    | _facade_entries(f"{_VALIDATOR}.Correspondence", "Historical.LocalAuthorizedRead", "Historical.LocalRepresentedRead")
    | _facade_entries(f"{_VALIDATOR}.ReachableHistory", "Historical.LocalReachableHistory")
    | _facade_entries(f"{_VALIDATOR}.ReachableTrees", "Historical.LocalReachableTrees")
)
_DISPATCH_ENTRIES = (
    _CORRESPONDENCE_ENTRIES
    | _facade_entries(f"{_VALIDATOR}.DecisionDomainReadback", "Historical.LocalLateDispatch")
    | _facade_entries(f"{_VALIDATOR}.PreparedSaplingProofs", "Historical.LocalOriginalFailuresSapling",
                      "Historical.LocalOriginalGatesSapling", private_all=(
                          "Historical.WorkerCompletionLocalAuthorizationSource", "Historical.LocalOriginalGatesSapling"))
)
_CANONICAL_ENTRIES = _DISPATCH_ENTRIES | _facade_entries(f"{_VALIDATOR}.Canonical", "Historical.CanonicalKeys")
_PROOF_FACADE_ENTRIES = {
    f"{_VALIDATOR}.Outcomes": _OUTCOME_ENTRIES,
    f"{_VALIDATOR}.Canonical": _CANONICAL_ENTRIES,
    f"{_VALIDATOR}.OriginalOutcomes": (
        _CANONICAL_ENTRIES
        | _facade_entries(f"{_VALIDATOR}.OriginalDecision", "Historical.LocalOriginalDecision")
        | _facade_entries(f"{_VALIDATOR}.OriginalDecisionSemantic", "Historical.LocalOriginalDecisionSprout")
        | _facade_entries(f"{_VALIDATOR}.OriginalResidual", "Historical.LocalJoinSplitDecisionDomain",
                          "Historical.LocalOriginalResidual")
        | _facade_entries(f"{_VALIDATOR}.SaplingDecisionDomain", "Historical.LocalSaplingDecisionSource")
        | _facade_entries(f"{_VALIDATOR}.StateDecisionDomain", "Historical.LocalStateDecisionSource")
        | _facade_entries(f"{_VALIDATOR}.CompletionDecisionDomain", "Historical.LocalCompletionDecisionSource")
        | _facade_entries(f"{_VALIDATOR}.OriginalRejection", "Historical.LocalPreparationBlock",
                          "Historical.LocalIndexedRejectionSapling",
                          "Historical.LocalIndexedRejectionCompletion", "Historical.LocalIndexedRejectionState",
                          "Historical.LocalIndexedRejectionInspect", "Historical.LocalIndexedRejectionStages")
    ),
    f"{_VALIDATOR}.Correspondence": _CORRESPONDENCE_ENTRIES,
    f"{_VALIDATOR}.DecisionDomainReadback": _DISPATCH_ENTRIES,
    f"{_VALIDATOR}.CertifiedMonetary": _VALIDATOR_ENTRIES | _facade_entries(
        f"{_VALIDATOR}.MonetaryPublication", "Historical.ReturnedOpeningFamily"),
}


# The integrity check examines every compiled facade, including proof leaves
# which are not themselves a downstream executable target. Individual clients
# still get only their own narrower entry set in scan_target.
FACADE_RUNTIME_ENTRIES = frozenset().union(*_PROOF_FACADE_ENTRIES.values()) | _facade_entries(
    f"{_VALIDATOR}.HeaderOutcomes", "Historical.LocalHeaderRefusal")


def scan_target(source: Path, package: Path, target: str) -> dict:
    module, boundary = _PUBLIC_TARGETS.get(target, (target, ()))
    proof = _HISTORICAL_PROOFS.get(target, ())
    roots = (proof,) if isinstance(proof, str) else proof
    legacy = _PUBLIC_LEGACY_PROOFS.get(target, LEGACY_PROOF_CLIENTS.get(target))
    runtime_entries = _PROOF_FACADE_ENTRIES.get(legacy, frozenset()) | frozenset(
        (module, name, False, True, False) for name in (*roots, legacy) if name and _runtime(name)
    )
    nodes = _scan(source, package, client_module=module, runtime_entries=runtime_entries)
    if boundary:
        _check_focused(nodes, boundary)
    if target in _DOWNSTREAM_IMPORTS or target in _HISTORICAL_PROOFS:
        client = nodes[module]
        imports = [(edge["module"], edge["phase"], edge["exported"], edge["import_all"])
                   for edge in client["imports"] if not edge["implicit"]]
        if target in _HISTORICAL_PROOFS:
            expected = [(root, "ordinary", True, False) for root in roots]
        else:
            expected = [(*edge, False) for edge in _DOWNSTREAM_IMPORTS[target]]
        if not client["module_header"] or client["prelude"] or imports != expected:
            raise ValueError(f"{module} must use its ordinary public API and narrow stable interpreter leaves")
    if target == _IRONWOOD_TARGET and nodes[module]["module_header"]:
        raise ValueError(f"{module} requires a legacy header for the Ironwood proofs")
    if target in _PUBLIC_LEGACY_PROOFS:
        _check_ordinary_client(nodes[module], module, (_PUBLIC_LEGACY_PROOFS[target],), module_header=False)
    if target == _SAPLING_PROOF_TARGET:
        _check_ordinary_client(nodes[module], module, _SAPLING_PROOF_IMPORTS)
    if target == _SAPLING_CERT_TARGET:
        _check_ordinary_client(nodes[module], module, (_SAPLING_CERT_IMPORT,))
    if target == _SAPLING_CERT_NATIVE_TARGET:
        # Only the linked CLI assembles and labels an accelerated observation.
        # Neither the success printers nor its job dispatcher are public APIs.
        client = nodes[module]
        imports = [(edge["module"], edge["phase"], edge["exported"], edge["import_all"])
                   for edge in client["imports"] if not edge["implicit"]]
        expected = [(_SAPLING_CERT_IMPORT, "ordinary", False, True),
                    ("Zcash.Pools.Sapling.Circuit.BellmanSetupOffline", "ordinary", False, True)]
        if not client["module_header"] or client["prelude"] or imports != expected:
            raise ValueError(f"{module} requires exactly the private Sapling setup runner imports")
    if target == _NU8_LOCAL_SAPLING_TARGET:
        _check_ordinary_client(nodes[module], module, _NU8_LOCAL_SAPLING_IMPORTS)
        for parent, node in nodes.items():
            if parent == module or parent.startswith("Zcash.Experimental."):
                continue
            if any(edge["module"].startswith("Zcash.Experimental.") for edge in node["imports"]):
                raise ValueError(f"{module}: stable dependency enters the experimental graph: {parent}")
    elif (target in _PUBLIC_TARGETS or target in _PUBLIC_LEGACY_PROOFS or target in LEGACY_PROOF_CLIENTS
          or target in _HISTORICAL_PROOFS) and any(
            name.startswith("Zcash.Experimental.") for name in nodes):
        raise ValueError(f"stable client imported experimental modules: {target}")
    if target in ("pallas_client", "redpallas_client", "redjubjub_client", "grouphash_client",
                  "sapling_grouphash_client", "sapling_prf_client", "recovery_keys_client",
                  "chacha20poly1305_client", "recovery_commitment_client", _EQUIHASH_TARGET,
                  "poseidon_client", "Sha512") and any(
            name.startswith(("Zcash.Validation.", "Zcash.Chain.")) for name in nodes):
        raise ValueError(f"primitive client imported validation orchestration: {target}")
    return nodes


def _check_ordinary_umbrella(package: Path) -> None:
    setup = ("Zcash.Pools.Sapling.Circuit.HistoricalSetup", "Zcash.Pools.Sapling.Circuit.BellmanSetup",
             "Zcash.Pools.Sprout.Circuit.")
    heavy = ("Zcash.Primitives.Ironwood", "Zcash.Validation.Historical.Ironwood",
             "Zcash.Chain.Historical.Ironwood", "Zcash.Experimental", "Ironwood", "Clean")
    # Typed wire inputs and the residual scheduler are ordinary module leaves.
    leaves = {"Zcash.Primitives.Ironwood.Input", "Zcash.Validation.Historical.Ironwood.Input",
              "Zcash.Validation.Historical.Ironwood.LocalAuthorization", "Zcash.Validation.Historical.Ironwood.LocalFinish"}
    for module in _scan(package / "Zcash.lean", package, client_module="Zcash"):
        if module.startswith(setup) or (module not in leaves and any(
                module == root or module.startswith(root + ".") for root in heavy)):
            raise ValueError(f"ordinary import Zcash reaches an opt-in verifier or certificate: {module}")


def _check_ordinary_client(node: dict, module: str, expected: tuple[str, ...], *, module_header: bool = True) -> None:
    imports = [edge for edge in node["imports"] if not edge["implicit"]]
    if (node["module_header"] != module_header or node["prelude"] or
            sorted(edge["module"] for edge in imports) != sorted(expected) or
            any(edge["phase"] != "ordinary" or edge["import_all"] for edge in imports)):
        raise ValueError(f"{module} must use its declared ordinary public imports")


def _client_source(target: str) -> Path:
    module, _ = _PUBLIC_TARGETS.get(target, (target, ()))
    in_public = target in _PUBLIC_LEGACY_PROOFS or (target in _PUBLIC_TARGETS and target not in _DOWNSTREAM_IMPORTS)
    return ROOT / "examples" / ("public" if in_public else "downstream") / f"{module}.lean"


def _available_targets() -> tuple[str, ...]:
    return (*(name for name in _PUBLIC_TARGETS
              if name != _NU8_LOCAL_SAPLING_TARGET or _client_source(name).is_file()),
            *(name for name in (*_PUBLIC_LEGACY_PROOFS, *_COMPOSITION_TARGETS, *LEGACY_PROOF_CLIENTS)
              if _client_source(name).is_file()))


def _select_targets(targets: tuple[str, ...], *, git_url: str | None,
                    ironwood_job: Path | None, equihash_headers: tuple[Path, ...] = (),
                    ironwood_local: bool = False, sapling_proof_block: Path | None = None,
                    sapling_cert_files: tuple[Path, ...] = (), sapling_cert_timeout: int | None = None,
                    sapling_cert_link: tuple[Path, ...] = ()) -> list[str]:
    available = _available_targets()
    if set(targets) - set(available):
        raise ValueError("unknown public or composition client target")
    if _IRONWOOD_TARGET in targets:
        if not git_url or ironwood_job is None:
            raise ValueError("ironwood_client requires --git-url, --revision and --ironwood-job")
        if not ironwood_job.is_file():
            raise ValueError(f"missing Ironwood job: {ironwood_job}")
    elif ironwood_job is not None or ironwood_local:
        option = "--ironwood-job" if ironwood_job is not None else "--ironwood-local"
        raise ValueError(f"{option} requires explicit --target ironwood_client")
    if (_SAPLING_PROOF_TARGET in targets) != (sapling_proof_block is not None):
        raise ValueError("sapling_proof_client requires --target sapling_proof_client and --sapling-proof-block")
    if sapling_proof_block is not None and not sapling_proof_block.is_file():
        raise ValueError(f"missing original Sapling proof block: {sapling_proof_block}")
    if bool(_SAPLING_CERT_TARGETS.intersection(targets)) != bool(sapling_cert_files):
        raise ValueError("--sapling-cert-files is required for an explicit Sapling certificate target")
    if (_SAPLING_CERT_NATIVE_TARGET in targets) != bool(sapling_cert_link):
        raise ValueError("--sapling-cert-link is required only for the accelerated Sapling certificate target")
    if sapling_cert_link and (len(sapling_cert_link) != len(_CERTIFICATE_LINK_FILES) or
                              not all(path.is_file() for path in sapling_cert_link)):
        raise ValueError("the accelerated certificate requires a native pairing object and archive")
    if sapling_cert_files and (len(sapling_cert_files) != len(_CERTIFICATE_FILES) or
                               not all(path.is_file() for path in sapling_cert_files)):
        raise ValueError("expected both original matrix/parameter/basis triples and the original phase1 m1")
    if sapling_cert_timeout is not None and (not sapling_cert_files or sapling_cert_timeout <= 0):
        raise ValueError("--sapling-cert-timeout requires an explicit certificate run and a positive timeout")
    if (_EQUIHASH_TARGET in targets) != bool(equihash_headers):
        raise ValueError("equihash_client requires --target equihash_client and --equihash-headers")
    if equihash_headers and (len(equihash_headers) != 2 or not all(p.is_file() for p in equihash_headers)):
        raise ValueError("expected original (200,9) and (48,5) header files")
    return [target for target in available if target in targets or
            (not targets and target not in _EXPLICIT_TARGETS)]


def _run_expected(binary: Path, consumer: Path, label: str, expected: str, timeout: int, *args: str) -> dict:
    start = time.monotonic()
    result = _run([str(binary), *args], consumer, offline=True, timeout=timeout, capture_stdout=True)
    elapsed = _elapsed_ms(start)
    actual = result.stdout.strip()
    if actual != expected:
        raise ValueError(f"unexpected linked {label} response: {result.stdout!r}")
    return {"elapsed_ms": elapsed, "timeout_seconds": timeout, "output": actual}


def _run_ironwood(binary: Path, job: Path, consumer: Path, *, local: bool = False) -> dict:
    startup = _run_expected(binary, consumer, "Ironwood startup", "ok: linked Pallas/Ironwood startup",
                            _LINKED_STARTUP_TIMEOUT, "--startup")
    label, verdict, args = (("Ironwood local check", "localAccept", ("--local", str(job))) if local
                            else ("Ironwood check", "formalAccept", (str(job),)))
    return {"startup": startup, "check": _run_expected(binary, consumer, label, verdict,
                                                        _IRONWOOD_CHECK_TIMEOUT, *args)}


def _stage_input(source: Path, destination: Path) -> dict:
    shutil.copyfile(source, destination)
    return {"path": str(destination), "sha256": _hash(destination), "bytes": destination.stat().st_size}


def _sapling_execution_boundary(native: bool) -> dict:
    return {"mode": "ffi-accelerated" if native else "lean-reference",
            "evidence": "compiled-execution-observation",
            "ffi_contracts": ["sapling-packed-pairing-equals-lean"] if native else []}


def _check_sapling_setup_output(output: str, role: str, files: tuple[str, ...],
                                inputs: dict, boundary: dict) -> None:
    matrix, params, radix, radix_one = files
    def described(path):
        return {"path": path, "sha256": inputs[path]["sha256"]}
    expected = {"schema": "zpoon-offline-setup-observation-v1", "check": "selected-association",
                **boundary, "role": role, "outcome": "passed",
                "inputs": {"matrix": described(matrix), "parameters": described(params),
                           "phase1_radix": described(radix) | {"exponent": {"spend": 17, "output": 13}[role]},
                           "phase1_radix_one": described(radix_one) | {"exponent": 1}}}
    actual = json.loads(output, object_pairs_hook=unique)
    if actual != expected or any(type(actual["inputs"][key]["exponent"]) is not int
                                 for key in ("phase1_radix", "phase1_radix_one")):
        raise ValueError(f"Sapling setup {role}: observation disagrees with mode, contract or original inputs")


def _run_sapling_certificate(binary: Path, consumer: Path, timeout: int, inputs: dict, boundary: dict) -> dict:
    observations = {}
    for role, offset in (("spend", 0), ("output", 3)):
        print(f"linked Sapling setup {boundary['mode']}: {role}", flush=True)
        args = _CERTIFICATE_FILES[offset:offset + 3] + (_CERTIFICATE_FILES[-1],)
        start = time.monotonic()
        result = _run([str(binary), role, *args], consumer, offline=True, timeout=timeout, capture_stdout=True)
        elapsed = _elapsed_ms(start)
        output = result.stdout.strip()
        _check_sapling_setup_output(output, role, args, inputs, boundary)
        observations[role] = {"elapsed_ms": elapsed, "timeout_seconds": timeout, "output": output}
        print(output, flush=True)
    return observations


def _copy_sources(package: Path) -> None:
    original = ROOT / "lean"
    require_package(original)
    package.mkdir()
    for name in ("Zcash", "vendor"):
        shutil.copytree(original / name, package / name, symlinks=True,
                        ignore=shutil.ignore_patterns("._*"))
    for name in ("Zcash.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copy2(original / name, package)


def _input_hashes(directory: Path) -> dict[str, str]:
    return {name: _hash(directory / name) for name in _CONFIG_INPUTS}


def _consumer_inputs(consumer: Path, package: Path) -> tuple[dict, dict]:
    return _input_hashes(consumer), _input_hashes(package)


def _path_requirement(package: str) -> str:
    return f'path = {json.dumps(package)}'


def _client_config(requirement: str, targets: list[str], *, certificate_link: tuple[str, ...] = ()) -> str:
    config = ['name = "zpoonPublicClient"',
              f'[[require]]\nname = "zcashLean"\n{requirement}']
    for target in targets:
        if target in _PUBLIC_TARGETS:
            module, _ = _PUBLIC_TARGETS[target]
            declaration = f'[[lean_exe]]\nname = "{target}"\nroot = "{module}"'
            if target == _SAPLING_CERT_NATIVE_TARGET:
                declaration += f"\nmoreLinkArgs = {json.dumps(certificate_link)}"
            config.append(declaration)
        else:
            legacy = target in LEGACY_PROOF_CLIENTS or target in _PUBLIC_LEGACY_PROOFS
            legacy = "\nallowNonModules = true" if legacy else ""
            config.append(f'[[lean_lib]]\nname = "{target}"{legacy}')
    return "\n\n".join(config) + "\n"


def run_consumer(*, git_url: str | None = None, revision: str | None = None,
                 visibility: bool = False, targets: tuple[str, ...] = (),
                 ironwood_job: Path | None = None, equihash_headers: tuple[Path, ...] = (),
                 ironwood_local: bool = False, sapling_proof_block: Path | None = None,
                 sapling_cert_files: tuple[Path, ...] = (), sapling_cert_timeout: int | None = None,
                 sapling_cert_link: tuple[Path, ...] = (),
                 workspace_dir: Path | None = None, dependency_cache: Path | None = None,
                 report: Path | None = None) -> None:
    """Build fresh Zcash sources and run dependency-only checks in an offline sandbox."""
    _validate_git_pin(git_url, revision)
    selected = _select_targets(targets, git_url=git_url, ironwood_job=ironwood_job,
                               equihash_headers=equihash_headers, ironwood_local=ironwood_local,
                               sapling_proof_block=sapling_proof_block, sapling_cert_files=sapling_cert_files,
                               sapling_cert_timeout=sapling_cert_timeout, sapling_cert_link=sapling_cert_link)
    workspace_dir = _outside_checkout(workspace_dir if workspace_dir is not None
                                      else Path(tempfile.gettempdir()))
    _sandbox_tool()
    with tempfile.TemporaryDirectory(prefix="zpoon-external-", dir=workspace_dir) as temporary:
        root = Path(temporary)
        consumer = root / "client"
        consumer.mkdir()
        if ironwood_job is not None:
            job = consumer / "ironwood-job.json"
            shutil.copyfile(ironwood_job, job)
            job_identity = {"path": str(job), "sha256": _hash(job)}
        if sapling_proof_block is not None:
            proof_block = consumer / "sapling-proof-block.raw"
            proof_block_identity = _stage_input(sapling_proof_block, proof_block)
        certificate_inputs = {name: _stage_input(source, consumer / name)
                              for name, source in zip(_CERTIFICATE_FILES, sapling_cert_files)}
        certificate_link = {name: _stage_input(source, consumer / name)
                            for name, source in zip(_CERTIFICATE_LINK_FILES, sapling_cert_link)}
        certificate_link_args = ()
        if certificate_link:
            shim, archive = (consumer / name for name in _CERTIFICATE_LINK_FILES)
            certificate_link[shim.name]["file_type"] = _native_executable(shim)
            certificate_link[archive.name]["file_type"] = subprocess.check_output(
                ["file", "-b", archive], text=True).strip()
            if sys.platform == "darwin":
                # Lake uses Lean's own sysroot. Rust also needs the SDK's iconv
                # and the libc/libm re-exports, not just Lean's libSystem stub.
                sdk = subprocess.check_output(["xcrun", "--show-sdk-path"], text=True).strip()
                rust_system_libs = (f"-L{sdk}/usr/lib", "-liconv", "-lSystem", "-lc", "-lm")
            else:
                rust_system_libs = ("-lgcc_s", "-lutil", "-lrt", "-lpthread", "-lm", "-ldl", "-lc")
            certificate_link_args = (str(shim), str(archive), *rust_system_libs)
        headers = []
        for n, source in zip((200, 48), equihash_headers):
            header = consumer / f"equihash-{n}.raw"
            shutil.copyfile(source, header)
            headers.append((header.name, _hash(header)))
        if git_url:
            checkout = consumer / ".lake/packages/zcashLean"
            checkout.mkdir(parents=True)
            git_checkout_command(checkout, "init", "-q")
            git_checkout_command(checkout, "remote", "add", "--", "origin", git_url)
            git_checkout_command(checkout, "fetch", "--depth=1", "origin", revision)
            git_checkout_command(checkout, "checkout", "--detach", revision)
            package = checkout / "lean"
            check_git_checkout(package, revision)
            requirement = f'git = {json.dumps(git_url)}\nrev = {json.dumps(revision)}\nsubDir = "lean"'
        else:
            package = root / "dependency"
            _copy_sources(package)
            requirement = _path_requirement(str(package))
        require_package(package)
        if (package / ".lake").exists() or (package / ".lake").is_symlink():
            raise ValueError(f"unexpected project build state in external dependency: {package}")
        # Only the locked upstream caches are staged. Compile the selected
        # project checkout in its own empty workspace.
        start = time.monotonic()
        provision_dependencies(ROOT / "lean", consumer, packages_dir=dependency_cache)
        dependency_stage_ms = _elapsed_ms(start)

        example = ROOT / "examples/public"
        shutil.copy2(example / "lean-toolchain", consumer)
        sources = {}
        for target in selected:
            source = _client_source(target)
            module = source.stem
            shutil.copy2(source, consumer)
            nodes = scan_target(consumer / source.name, package, target)
            if nodes[module]["source_sha256"] != _hash(source):
                raise ValueError(f"installed client source differs from selected example: {module}")
            sources[target] = (module, nodes)
        (consumer / "lakefile.toml").write_text(
            _client_config(requirement, selected, certificate_link=certificate_link_args))

        # Use the actual Lake provisioning route with the pinned Git objects
        # already present. The sandbox denies the original checkout and network.
        sandbox = _verify_network_isolation(consumer)
        host = {"system": platform.system(), "machine": platform.machine(), "sandbox": sandbox}
        print(f"network sandbox ({sandbox}): verified; original checkout and sibling reads denied", flush=True)
        start = time.monotonic()
        _run([LAKE, "update"], consumer, offline=True)
        lake_update_ms = _elapsed_ms(start)
        provisioned = local_dependency(consumer, package, git_url=git_url, revision=revision)
        toolchain_version = _run([LAKE, "env", "lean", "--version"], consumer, offline=True,
                                 capture_stdout=True).stdout.strip()
        checked_lean_toolchain(ROOT, toolchain_version)
        inputs, package_inputs = _consumer_inputs(consumer, package)
        manifest = json.loads((consumer / "lake-manifest.json").read_text())

        observations = []
        for target, (module, nodes) in sources.items():
            start = time.monotonic()
            _run([LAKE, "--offline", "--no-ansi", "--fail-fast", "build", target], consumer, offline=True)
            build_ms = _elapsed_ms(start)
            bindings = check_resolved_imports(consumer, package, nodes, offline=True)
            if _consumer_inputs(consumer, package) != (inputs, package_inputs):
                raise ValueError("consumer or dependency inputs changed during build")
            observation = {"schema": CLOSURE_SCHEMA, "toolchain": TOOLCHAIN,
                           "target": target, "client": module, "package": str(package),
                           "sources": nodes, "bindings": bindings, "manifest": manifest,
                           "package_inputs": package_inputs, "inputs": inputs,
                           "toolchain_version": toolchain_version, "host": host, "build_ms": build_ms,
                           "dependency_stage_ms": dependency_stage_ms, "lake_update_ms": lake_update_ms}
            if target in _PUBLIC_TARGETS:
                binary = consumer / ".lake/build/bin" / target
                if binary.resolve() != binary:
                    raise ValueError(f"indirect external executable: {binary}")
                observation["executable"] = str(binary)
                observation["executable_sha256"] = _hash(binary)
                observation["executable_architecture"] = _native_executable(binary)
                observation["executable_bytes"] = binary.stat().st_size
                if target == _IRONWOOD_TARGET:
                    compiled = consumer / ".lake/build/lib/lean" / f"{module}.olean"
                    if compiled.resolve() != compiled:
                        raise ValueError(f"indirect compiled external client: {compiled}")
                    observation["olean"] = str(compiled)
                    observation["olean_sha256"] = _hash(compiled)
                    observation["job"] = job_identity
                    observation["linked"] = _run_ironwood(binary, job, consumer, local=ironwood_local)
                    if _hash(job) != job_identity["sha256"]:
                        raise ValueError("Ironwood job changed during consumer execution")
                elif target == _SAPLING_PROOF_TARGET:
                    observation["linked"] = _run_expected(
                        binary, consumer, "Sapling proof check",
                        "V6 transaction 1: selected Sapling Spend 0 and Output 0 verified; changed Output instance rejected",
                        _SAPLING_PROOF_TIMEOUT, proof_block.name)
                    if _hash(proof_block) != proof_block_identity["sha256"]:
                        raise ValueError("original Sapling proof block changed during consumer execution")
                    observation["proof_block"] = proof_block_identity
                elif target in _SAPLING_CERT_TARGETS:
                    native = target == _SAPLING_CERT_NATIVE_TARGET
                    boundary = _sapling_execution_boundary(native)
                    observation["certificate_execution"] = boundary
                    observation["linked"] = _run_sapling_certificate(
                        binary, consumer, sapling_cert_timeout or _SAPLING_CERT_TIMEOUT, certificate_inputs, boundary)
                    observation["certificate_inputs"] = certificate_inputs
                    observed_inputs = certificate_inputs
                    if native:
                        observation["certificate_native_link"] = certificate_link
                        observation["certificate_native_link_args"] = certificate_link_args
                        observed_inputs = certificate_inputs | certificate_link
                    for name, identity in observed_inputs.items():
                        if _hash(consumer / name) != identity["sha256"]:
                            raise ValueError(f"certificate input changed during build or execution: {name}")
                elif target == _NU8_LOCAL_SAPLING_TARGET:
                    observation["linked"] = _run_expected(
                        binary, consumer, "NU8 local Sapling", "NU8 local Sapling consumer OK", _LINKED_STARTUP_TIMEOUT)
                else:
                    args = [name for name, _ in headers] if target == _EQUIHASH_TARGET else []
                    interpreted = _run([LAKE, "env", "lean", "--run", f"{module}.lean", *args],
                                       consumer, offline=True, capture_stdout=True).stdout
                    start = time.monotonic()
                    linked = _run([str(binary), *args], consumer, offline=True, timeout=_LINKED_STARTUP_TIMEOUT,
                                  capture_stdout=True).stdout
                    observation["interpreted"] = {"output": interpreted}
                    observation["linked"] = {"output": linked, "elapsed_ms": _elapsed_ms(start),
                                             "timeout_seconds": _LINKED_STARTUP_TIMEOUT}
                    if target in {"redjubjub_client", "redjubjub_balance", "sapling_grouphash_client",
                                  "pedersen_client", "sapling_prf_client", "recovery_keys_client",
                                  "chacha20poly1305_client", "recovery_commitment_client",
                                  "recovery_local_installed", "script_hashes_client",
                                  "script_local_installed", _EQUIHASH_TARGET, *_DOWNSTREAM_IMPORTS} and (
                            not interpreted.strip() or interpreted != linked):
                        raise ValueError(f"{target}: interpreted and linked outputs disagree")
                    if target == _EQUIHASH_TARGET:
                        if any(_hash(consumer / name) != digest for name, digest in headers):
                            raise ValueError("Equihash original headers changed during execution")
                        observation["headers"] = dict(headers)
                    print(linked, end="", flush=True)
                if _hash(binary) != observation["executable_sha256"]:
                    raise ValueError(f"client executable changed during execution: {target}")
            else:
                compiled = consumer / ".lake/build/lib/lean" / f"{module}.olean"
                observation["olean_sha256"] = _hash(compiled)
            observations.append(observation)

        if visibility:
            _check_ordinary_umbrella(package)
            _run([LAKE, "--offline", "--no-ansi", "--fail-fast", "build", "Zcash"], consumer, offline=True)
            check_visibility(consumer, experimental=(package / "Zcash/Experimental/NU8.lean").is_file(),
                             offline=True)
            for observation in observations:
                observation["visibility_checked"] = True
        if (local_dependency(consumer, package, git_url=git_url, revision=revision) != provisioned or
                _consumer_inputs(consumer, package) != (inputs, package_inputs)):
            raise ValueError("consumer or dependency inputs changed during execution")
        if git_url:
            check_git_checkout(package, revision)
        for name, entry in expected_git_packages().items():
            pinned_git_checkout(package_source_root(consumer, name), entry["rev"], untracked=True)
        for observation in observations:
            for name, node in observation["sources"].items():
                if _hash(Path(node["source"])) != node["source_sha256"]:
                    raise ValueError(f"source changed during consumer execution: {name}")
        if report is None:
            for observation in observations:
                print("public-consumer-observation " + json.dumps(observation, sort_keys=True), flush=True)
        else:
            with report.open("x") as stream:
                json.dump(observations, stream, sort_keys=True)
                stream.write("\n")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--git-url")
    parser.add_argument("--revision")
    parser.add_argument("--visibility", action="store_true",
                        help="also build the stable umbrella and check its ordinary import boundary")
    parser.add_argument("--target", action="append", choices=_available_targets(),
                        help="build only the selected target(s); can be repeated")
    parser.add_argument("--ironwood-job", type=Path,
                        help="retained positive source/boundary JSON for explicit ironwood_client")
    parser.add_argument("--ironwood-local", action="store_true",
                        help="check the selected deployment without a native boundary observation")
    parser.add_argument("--sapling-proof-block", type=Path,
                        help="original V6 block with selected Spend and Output at transaction 1")
    parser.add_argument("--sapling-cert-files", nargs=7, type=Path,
                        metavar=("SPEND_MATRIX", "SPEND_PARAMS", "PHASE1_M17",
                                 "OUTPUT_MATRIX", "OUTPUT_PARAMS", "PHASE1_M13", "PHASE1_M1"),
                        help="original Spend and Output certificate inputs, then the common phase1 m1")
    parser.add_argument("--sapling-cert-link", nargs=2, type=Path, metavar=("SHIM_OBJECT", "RUST_ARCHIVE"),
                        help="native pairing bridge artifacts for the accelerated certificate target")
    parser.add_argument("--sapling-cert-timeout", type=int,
                        help=f"linked execution timeout per certificate role in seconds (default: {_SAPLING_CERT_TIMEOUT})")
    parser.add_argument("--equihash-headers", nargs=2, type=Path, metavar=("HEADER_200", "HEADER_48"),
                        help="original headers for explicit equihash_client")
    parser.add_argument("--workspace-dir", type=Path,
                        help="existing parent for the disposable build, outside the checkout's parent")
    parser.add_argument("--dependency-cache", type=Path,
                        help="pinned upstream packages directory (defaults to lean/.lake/packages)")
    parser.add_argument("--report", type=Path, help="write observations to a new JSON file instead of stdout")
    options = parser.parse_args()
    run_consumer(git_url=options.git_url, revision=options.revision, visibility=options.visibility,
                 targets=tuple(options.target or ()), ironwood_job=options.ironwood_job,
                 equihash_headers=tuple(options.equihash_headers or ()), ironwood_local=options.ironwood_local,
                 sapling_proof_block=options.sapling_proof_block, sapling_cert_files=tuple(options.sapling_cert_files or ()),
                 sapling_cert_timeout=options.sapling_cert_timeout, sapling_cert_link=tuple(options.sapling_cert_link or ()),
                 workspace_dir=options.workspace_dir, dependency_cache=options.dependency_cache, report=options.report)
