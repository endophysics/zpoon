#!/usr/bin/env python3
"""Check the reviewed opt-in consumer inventory before building NU8Consumer."""

from importlib import import_module
from pathlib import Path
import sys
import tomllib
import types
import uuid

# Identities, not a count: substitutions require an intentional review here.
REVIEWED = frozenset({
    "V7Envelope", "V7Shielded", "V7Transparent", "V7Digests", "TypedCoins",
    "V7Legacy", "V7PQ", "V7Block", "NU8Policy", "NU8Acceptance", "V7State",
    "Zip219", "FeesNsm", "NU8DeploymentSelection", "NU8PallasComposition",
    "NU8RedPallasComposition", "NU8ProtocolSinsemilla", "NU8ProtocolPedersen", "NU8PedersenRuntime",
    "V4SaplingInputs", "V4SaplingLifecycle", "SproutJoinSplit", "NU8SaplingInputs", "NU8SaplingLifecycle",
    "NU8QuantifiedBatch", "NU8BatchPublication",
})
OPT_IN_EXECUTABLES = frozenset({"NU8ScriptLocal"})


def _review_tools():
    # A private package makes both the parser and its relative dependencies come
    # from this checkout, regardless of cwd, PYTHONPATH, or loaded modules.
    tools = Path(__file__).resolve().parents[2] / "tools"
    package = "_nu8_inventory_" + uuid.uuid4().hex
    module = types.ModuleType(package)
    module.__path__ = [str(tools)]
    sys.modules[package] = module
    try:
        return import_module(".lean_header", package), import_module(".lean_owners", package)
    finally:
        for name in tuple(sys.modules):
            if name == package or name.startswith(package + "."):
                del sys.modules[name]


lean_header, lean_owners = _review_tools()


def check(directory: Path) -> None:
    config = tomllib.loads((directory / "lakefile.toml").read_text())
    if config.get("srcDir", ".") != ".":
        raise ValueError("unexpected Lake source directory")
    libraries = config.get("lean_lib", [])
    legacy = lean_owners.LEGACY_PROOF_CLIENTS
    opt_in = REVIEWED | {"NU8Consumer", "NU8EquihashRuntime", "NU8WorkerPublication", *legacy}
    for name in opt_in:
        matches = [entry for entry in libraries if entry.get("name") == name]
        if len(matches) != 1:
            raise ValueError(f"expected exactly one Lake library: {name}")
        # Default Lake roots/globs bind the library to its namesake source.
        expected = {"name": name, "allowNonModules": True} if name in legacy else {"name": name}
        if matches[0] != expected:
            raise ValueError(f"unexpected Lake library configuration: {name}")
        source = directory / f"{name}.lean"
        if source.is_symlink() or not source.is_file():
            raise ValueError(f"missing consumer source: {name}")
    for name in OPT_IN_EXECUTABLES:
        matches = [entry for entry in config.get("lean_exe", []) if entry.get("name") == name]
        if matches != [{"name": name, "root": name}] or any(entry.get("name") == name for entry in libraries):
            raise ValueError(f"unexpected opt-in Lake executable configuration: {name}")
        source = directory / f"{name}.lean"
        if source.is_symlink() or not source.is_file():
            raise ValueError(f"missing consumer source: {name}")
    defaults = set(config.get("defaultTargets", []))
    if defaults & (opt_in | OPT_IN_EXECUTABLES):
        raise ValueError("experimental and legacy consumers must remain opt-in")
    for name in legacy:
        header = lean_header.read_header((directory / f"{name}.lean").read_text())
        lean_owners.check_legacy_proof_client(name, header)
    source = (directory / "NU8Consumer.lean").read_text()
    header = lean_header.read_header(source)
    # Header.end is the end of the last import, before trailing trivia.
    if not header.is_module or header.prelude or lean_header._space(source, header.end) != len(source):
        raise ValueError("aggregate must contain only a module header and imports")
    imports = [edge.module for edge in header.imports]
    # In a `module`, unmodified imports are non-exported. Preserve that
    # inventory rather than silently accepting a changed public interface.
    if any(edge.exported or edge.meta or edge.import_all for edge in header.imports):
        raise ValueError("experimental consumer imports must be unmodified ordinary imports")
    if len(imports) != len(REVIEWED) or set(imports) != REVIEWED:
        raise ValueError(f"experimental consumer imports differ: missing={sorted(REVIEWED - set(imports))}, extra={sorted(set(imports) - REVIEWED)}")


def main() -> None:
    directory = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent
    check(directory)
    print(f"NU8 consumer inventory: {len(REVIEWED)} reviewed examples")


if __name__ == "__main__":
    main()
