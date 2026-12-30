"""Inventory and provenance lint for historical native primitive assumptions.

This module deliberately has no command-line entry point.  The catalog owns when
these checks run; it imports ``load`` for source-data checks and calls
``verify_elaborated`` only after the relevant Lean artifacts exist.
"""
from __future__ import annotations

import json
import re
import shlex
import subprocess
from pathlib import Path
from typing import Any, Iterable


INVENTORY_PATH = Path("requirements/historical-primitives.json")
SCHEMA = "zpoon.historical-primitives.v1"
LEAN_EXPORT_SCHEMA = "zpoon.historical-primitive-export.v1"
ID = re.compile(r"^[a-z][a-z0-9-]*(?::[a-z][a-z0-9-]*)+$")


class NativeSemanticsError(ValueError):
    """Raised when the historical primitive inventory cannot be trusted."""


def _fail(message: str) -> None:
    raise NativeSemanticsError(message)


def _object(value: Any, where: str) -> dict[str, Any]:
    if not isinstance(value, dict):
        _fail(f"{where} must be an object")
    return value


def _array(value: Any, where: str, *, nonempty: bool = False) -> list[Any]:
    if not isinstance(value, list):
        _fail(f"{where} must be an array")
    if nonempty and not value:
        _fail(f"{where} must not be empty")
    return value


def _string(value: Any, where: str) -> str:
    if not isinstance(value, str) or not value:
        _fail(f"{where} must be a non-empty string")
    return value


def _strings(value: Any, where: str, *, nonempty: bool = False) -> list[str]:
    result = _array(value, where, nonempty=nonempty)
    strings = [_string(item, f"{where}[{index}]") for index, item in enumerate(result)]
    if len(strings) != len(set(strings)):
        _fail(f"{where} has duplicate values")
    return strings


def _id(value: Any, where: str) -> str:
    result = _string(value, where)
    if ID.fullmatch(result) is None:
        _fail(f"{where} is not a stable namespaced identifier: {result!r}")
    return result


def _unique_rows(rows: Iterable[Any], where: str) -> dict[str, dict[str, Any]]:
    result: dict[str, dict[str, Any]] = {}
    for index, value in enumerate(rows):
        row = _object(value, f"{where}[{index}]")
        identifier = _id(row.get("id"), f"{where}[{index}].id")
        if identifier in result:
            _fail(f"duplicate {where} id: {identifier}")
        result[identifier] = row
    return result


_TOKEN = re.compile(
    r'''(?P<raw>r(?P<hashes>\#*)"[\s\S]*?"(?P=hashes)|R"(?P<delimiter>[^ ()\\\t\r\n]{0,16})\([\s\S]*?\)(?P=delimiter)")'''
    r'''|"(?:\\[\s\S]|[^"\\])*"|'(?:\\.|[^'\\\n])'|[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[^\s]'''
)


def _source_tokens(text: str, *, toml: bool) -> list[str]:
    """Token-level locator, not a parser, dependency check, or execution evidence.

    Keep quoted literals atomic and discard comments (including nested block
    comments). TOML uses # comments; Rust uses # for attributes instead.
    """
    tokens: list[str] = []
    pos = 0
    while pos < len(text):
        if text[pos].isspace():
            pos += 1
        elif (not toml and text.startswith("//", pos)) or (toml and text[pos] == "#"):
            end = text.find("\n", pos)
            pos = len(text) if end < 0 else end + 1
        elif not toml and text.startswith("/*", pos):
            pos += 2
            depth = 1
            while pos < len(text) and depth:
                if text.startswith("/*", pos):
                    depth += 1
                    pos += 2
                elif text.startswith("*/", pos):
                    depth -= 1
                    pos += 2
                else:
                    pos += 1
            if depth:
                _fail("unterminated block comment in source inventory")
        else:
            match = _TOKEN.match(text, pos)
            if match is None:
                _fail("invalid token in source inventory")
            tokens.append(match.group())
            pos = match.end()
    return tokens


def _contains_tokens(source: list[str], marker: list[str]) -> bool:
    return bool(marker) and any(
        source[i] == marker[0] and all(source[i + j] == marker[j] for j in range(1, len(marker)))
        for i in range(len(source) - len(marker) + 1)
    )


def _relative_file(root: Path, value: Any, where: str) -> Path:
    text = _string(value, where)
    candidate = Path(text)
    if candidate.is_absolute() or ".." in candidate.parts:
        _fail(f"{where} must be a repository-relative path")
    path = root / candidate
    if not path.is_file():
        _fail(f"{where} does not exist: {text}")
    return path


def _validate_source_markers(root: Path, value: Any, where: str) -> None:
    rows = _array(value, where, nonempty=True)
    seen_paths: set[str] = set()
    for index, raw in enumerate(rows):
        row = _object(raw, f"{where}[{index}]")
        path_text = _string(row.get("path"), f"{where}[{index}].path")
        if path_text in seen_paths:
            _fail(f"{where} repeats source path: {path_text}")
        seen_paths.add(path_text)
        path = _relative_file(root, path_text, f"{where}[{index}].path")
        markers = _strings(row.get("contains"), f"{where}[{index}].contains", nonempty=True)
        try:
            source = path.read_text(encoding="utf-8")
        except UnicodeDecodeError as error:
            raise NativeSemanticsError(f"{where}[{index}].path is not UTF-8: {path_text}") from error
        toml = path.suffix in {".toml", ".lock"}
        source_tokens = _source_tokens(source, toml=toml)
        for marker in markers:
            # The argument is a private local, not the identity of the
            # reviewed projection adapter. Input binding requires a compiled
            # projection/receipt observation; this lint cannot establish it.
            locator = "ProjectBlock(" if marker == "ProjectBlock(current)" else marker
            # This inventory row names the executable in a diagnostic literal,
            # rather than a declaration or invocation.
            diagnostic = marker == "historical-canopy-reference" and any(
                token.startswith('"historical-canopy-reference:') for token in source_tokens)
            if not diagnostic and not _contains_tokens(source_tokens, _source_tokens(locator, toml=toml)):
                _fail(f"{where}[{index}] route marker is absent from {path_text}: {marker!r}")


def _validate_inventory(root: Path, inventory: dict[str, Any]) -> None:
    if inventory.get("schema") != SCHEMA:
        _fail(f"historical primitive inventory schema must be {SCHEMA}")

    lean = _object(inventory.get("lean"), "lean")
    export_module = _relative_file(root / "lean", lean.get("export_module"), "lean.export_module")
    if export_module.suffix != ".lean":
        _fail("lean.export_module must name a Lean source module")
    structure = _string(lean.get("structure"), "lean.structure")
    job_kind = _string(lean.get("job_kind"), "lean.job_kind")
    meaning_symbols = _strings(lean.get("meaning_symbols"), "lean.meaning_symbols", nonempty=True)
    required_meanings = {
        "Zcash.Primitives.Historical.FaithfulBlockProjection",
        "Zcash.Primitives.Historical.SourceHeaderPrimitive",
        "Zcash.Primitives.Historical.SourceNativeJobBinding",
        "Zcash.Primitives.Historical.SourceOrchardVerification",
        "Zcash.Primitives.Historical.SourceIronwoodVerification",
        "Zcash.Primitives.Historical.SourceOrchardSignatures",
        "Zcash.Primitives.Historical.SourceIronwoodSignatures",
        "Zcash.Primitives.Historical.SourceNativeJob",
    }
    if set(meaning_symbols) != required_meanings:
        _fail("lean.meaning_symbols must exactly list the historical native meaning declarations")

    shared = _object(inventory.get("shared"), "shared")
    assumptions = _unique_rows(_array(shared.get("assumptions"), "shared.assumptions", nonempty=True), "shared.assumptions")
    for identifier, row in assumptions.items():
        _string(row.get("kind"), f"shared.assumptions[{identifier}].kind")
        if row.get("status") != "unproved":
            _fail(f"shared.assumptions[{identifier}].status must be unproved")
        _string(row.get("statement"), f"shared.assumptions[{identifier}].statement")
    default_assumptions = _strings(shared.get("default_assumption_refs"), "shared.default_assumption_refs", nonempty=True)
    if set(default_assumptions) != set(assumptions):
        _fail("shared.default_assumption_refs must exactly enumerate shared.assumptions")

    primitive_rows = _unique_rows(_array(inventory.get("primitives"), "primitives", nonempty=True), "primitives")
    fields: dict[str, dict[str, Any]] = {}
    field_to_primitive: dict[str, str] = {}
    for identifier, row in primitive_rows.items():
        field = _string(row.get("field"), f"primitives[{identifier}].field")
        if field in field_to_primitive:
            _fail(f"duplicate HistoricalPrimitives field inventory: {field}")
        field_to_primitive[field] = identifier
        fields[identifier] = row
        if row.get("semantic_definition") != "abstract-native-contract":
            _fail(f"primitives[{identifier}] must label its Lean meaning as an abstract native contract")
        _string(row.get("intended_interpretation"), f"primitives[{identifier}].intended_interpretation")
        meaning = _object(row.get("meaning"), f"primitives[{identifier}].meaning")
        relation = _string(meaning.get("relation"), f"primitives[{identifier}].meaning.relation")
        if relation not in {"FaithfulBlockProjection", "SourceNativeJob"}:
            _fail(f"primitives[{identifier}] has unsupported source meaning relation: {relation}")
        _string(meaning.get("clause"), f"primitives[{identifier}].meaning.clause")
        job_refs = _strings(meaning.get("job_refs", []), f"primitives[{identifier}].meaning.job_refs")
        if relation == "FaithfulBlockProjection" and job_refs:
            _fail(f"primitives[{identifier}] projection meaning cannot cite primitive jobs")
        if relation == "SourceNativeJob" and not job_refs:
            _fail(f"primitives[{identifier}] SourceNativeJob meaning must cite its jobs")
        if row.get("determinism_totality") not in {
            "function-shape-only", "option-result-only", "predicate-interpretation-only",
        }:
            _fail(f"primitives[{identifier}] must state its limited determinism/totality scope")
        if row.get("realizability") != "unproved":
            _fail(f"primitives[{identifier}].realizability must remain unproved")
        if row.get("operational_outcome") != "operational-not-invalidity":
            _fail(f"primitives[{identifier}] must separate operational failure from invalidity")
        _strings(row.get("route_refs"), f"primitives[{identifier}].route_refs", nonempty=True)

    jobs = _unique_rows(_array(inventory.get("jobs"), "jobs", nonempty=True), "jobs")
    constructor_to_job: dict[str, str] = {}
    job_fields: set[str] = set()
    for identifier, row in jobs.items():
        constructor = _string(row.get("constructor"), f"jobs[{identifier}].constructor")
        if constructor in constructor_to_job:
            _fail(f"duplicate JobKind constructor inventory: {constructor}")
        constructor_to_job[constructor] = identifier
        if row.get("source_meaning") != "SourceNativeJob":
            _fail(f"jobs[{identifier}].source_meaning must be SourceNativeJob")
        refs = _strings(row.get("field_refs"), f"jobs[{identifier}].field_refs", nonempty=True)
        for reference in refs:
            if reference not in fields:
                _fail(f"jobs[{identifier}] references unknown primitive: {reference}")
            if reference in job_fields:
                _fail(f"primitive {reference} is assigned to more than one SourceNativeJob constructor")
            job_fields.add(reference)
        _string(row.get("source_clause"), f"jobs[{identifier}].source_clause")

    projection_fields = {identifier for identifier, row in fields.items()
                         if row["meaning"]["relation"] == "FaithfulBlockProjection"}
    source_native_fields = set(fields) - projection_fields
    if job_fields != source_native_fields:
        missing = sorted(source_native_fields - job_fields)
        extra = sorted(job_fields - source_native_fields)
        _fail(f"SourceNativeJob field coverage mismatch; missing={missing}, extra={extra}")
    for identifier, row in fields.items():
        job_refs = row["meaning"].get("job_refs", [])
        if row["meaning"]["relation"] == "SourceNativeJob":
            assigned = {job_id for job_id, job in jobs.items() if identifier in job["field_refs"]}
            if set(job_refs) != assigned:
                _fail(f"primitives[{identifier}].meaning.job_refs does not match its SourceNativeJob mapping")

    providers = _unique_rows(_array(inventory.get("providers"), "providers", nonempty=True), "providers")
    routes: dict[str, dict[str, Any]] = {}
    for provider_id, provider in providers.items():
        _string(provider.get("implementation"), f"providers[{provider_id}].implementation")
        _string(provider.get("availability"), f"providers[{provider_id}].availability")
        _string(provider.get("entry_point"), f"providers[{provider_id}].entry_point")
        _strings(provider.get("dependencies"), f"providers[{provider_id}].dependencies", nonempty=True)
        _string(provider.get("shared_dependency_note"), f"providers[{provider_id}].shared_dependency_note")
        provider_routes = _array(provider.get("routes"), f"providers[{provider_id}].routes", nonempty=True)
        for index, raw in enumerate(provider_routes):
            route = _object(raw, f"providers[{provider_id}].routes[{index}]")
            route_id = _id(route.get("id"), f"providers[{provider_id}].routes[{index}].id")
            if route_id in routes:
                _fail(f"duplicate provider route id: {route_id}")
            routes[route_id] = route
            _string(route.get("entry_point"), f"providers[{provider_id}].routes[{route_id}].entry_point")
            for field in ("selection", "shared_dependency_note"):
                if field in route:
                    _string(route[field], f"providers[{provider_id}].routes[{route_id}].{field}")
            route_fields = _strings(route.get("field_refs"), f"providers[{provider_id}].routes[{route_id}].field_refs")
            route_jobs = _strings(route.get("job_refs"), f"providers[{provider_id}].routes[{route_id}].job_refs")
            if not route_fields:
                _fail(f"providers[{provider_id}].routes[{route_id}] must cover a projection field or job field")
            for reference in route_fields:
                if reference not in fields:
                    _fail(f"providers[{provider_id}].routes[{route_id}] references unknown primitive: {reference}")
            for reference in route_jobs:
                if reference not in jobs:
                    _fail(f"providers[{provider_id}].routes[{route_id}] references unknown job: {reference}")
            if route_jobs:
                expected_fields = {field for job_id in route_jobs for field in jobs[job_id]["field_refs"]}
                if set(route_fields) != expected_fields:
                    _fail(f"providers[{provider_id}].routes[{route_id}] field_refs must exactly cover its listed job meanings")
            _validate_source_markers(root, route.get("source_markers"), f"providers[{provider_id}].routes[{route_id}].source_markers")

    for identifier, row in fields.items():
        references = row["route_refs"]
        for route_id in references:
            if route_id not in routes:
                _fail(f"primitives[{identifier}] references unknown provider route: {route_id}")
            if identifier not in routes[route_id]["field_refs"]:
                _fail(f"primitives[{identifier}] is not covered by provider route {route_id}")
    for route_id, route in routes.items():
        for identifier in route["field_refs"]:
            if route_id not in fields[identifier]["route_refs"]:
                _fail(f"provider route {route_id} is not claimed by primitive {identifier}")

    runner_routes = _unique_rows(_array(inventory.get("runner_routes"), "runner_routes", nonempty=True), "runner_routes")
    for identifier, route in runner_routes.items():
        _string(route.get("entry_point"), f"runner_routes[{identifier}].entry_point")
        _string(route.get("selection"), f"runner_routes[{identifier}].selection")
        _validate_source_markers(root, route.get("source_markers"), f"runner_routes[{identifier}].source_markers")

    if structure != "Zcash.Primitives.Historical.HistoricalPrimitives":
        _fail("lean.structure must name HistoricalPrimitives")
    if job_kind != "Zcash.Primitives.Historical.JobKind":
        _fail("lean.job_kind must name JobKind")


def load(root: Path) -> dict:
    """Load and validate the source-only historical primitive inventory.

    This performs JSON, identifier, route, and source-locator lint. Locators
    do not establish calls, input binding, or execution coverage. Compiled
    receipt and input-trace observations remain separate native gates. Use
    :func:`verify_elaborated` for the Lean inventory after the normal build.
    """
    root = Path(root)
    path = _relative_file(root, INVENTORY_PATH.as_posix(), "historical primitive inventory")
    try:
        value = json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as error:
        raise NativeSemanticsError(f"invalid JSON in {INVENTORY_PATH}: {error}") from error
    inventory = _object(value, "historical primitive inventory")
    _validate_inventory(root, inventory)
    return inventory


def _leaf_names(values: Any, expected_prefix: str, where: str) -> set[str]:
    names = _strings(values, where, nonempty=True)
    prefix = expected_prefix + "."
    leaves: set[str] = set()
    for name in names:
        # StructureInfo.fieldNames stores direct field names, while inductive
        # constructor metadata stores declaration names.
        leaf = name if "." not in name else name.removeprefix(prefix)
        if not leaf or "." in leaf or (name != leaf and not name.startswith(prefix)):
            _fail(f"{where} declaration is not a direct field or constructor of {expected_prefix}: {name}")
        leaves.add(leaf)
    if len(leaves) != len(names):
        _fail(f"{where} has duplicate declaration names")
    return leaves


def verify_elaborated(root: Path, inventory: dict, *, lake: str) -> None:
    """Check inventory coverage against compiled Lean environment metadata.

    ``lake`` is a shell-style command prefix, for example
    ``"elan run leanprover/lean4:v4.37.1 lake"``. The function only runs the
    read-only Lean exporter; it never regenerates catalog data or modifies source.
    """
    root = Path(root)
    if not isinstance(inventory, dict):
        _fail("inventory must be the object returned by load")
    _validate_inventory(root, inventory)
    command = shlex.split(lake)
    if not command:
        _fail("lake command must not be empty")
    module = inventory["lean"]["export_module"]
    command.extend(["env", "lean", "--run", module, "--"])
    try:
        result = subprocess.run(
            command,
            cwd=root / "lean",
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=False,
        )
    except OSError as error:
        raise NativeSemanticsError(f"unable to execute Lean inventory exporter: {error}") from error
    if result.returncode != 0:
        detail = result.stderr.strip() or result.stdout.strip()
        raise NativeSemanticsError(f"Lean historical primitive export failed: {detail}")
    try:
        exported = json.loads(result.stdout)
    except json.JSONDecodeError as error:
        raise NativeSemanticsError(f"Lean historical primitive export did not emit one JSON object: {error}") from error
    exported = _object(exported, "Lean historical primitive export")
    if exported.get("schema") != LEAN_EXPORT_SCHEMA:
        _fail(f"Lean historical primitive export schema must be {LEAN_EXPORT_SCHEMA}")

    structure = _object(exported.get("historical_primitives"), "Lean historical primitive export.historical_primitives")
    if structure.get("name") != inventory["lean"]["structure"]:
        _fail("Lean historical primitive export named a different structure")
    actual_fields = _leaf_names(structure.get("fields"), inventory["lean"]["structure"], "Lean historical primitive fields")
    expected_fields = {row["field"] for row in inventory["primitives"]}
    if actual_fields != expected_fields:
        _fail(f"HistoricalPrimitives field coverage mismatch; missing={sorted(actual_fields - expected_fields)}, extra={sorted(expected_fields - actual_fields)}")

    job_kind = _object(exported.get("job_kind"), "Lean historical primitive export.job_kind")
    if job_kind.get("name") != inventory["lean"]["job_kind"]:
        _fail("Lean historical primitive export named a different JobKind")
    actual_jobs = _leaf_names(job_kind.get("constructors"), inventory["lean"]["job_kind"], "Lean JobKind constructors")
    expected_jobs = {row["constructor"] for row in inventory["jobs"]}
    if actual_jobs != expected_jobs:
        _fail(f"JobKind coverage mismatch; missing={sorted(actual_jobs - expected_jobs)}, extra={sorted(expected_jobs - actual_jobs)}")

    actual_meanings = set(_strings(exported.get("meaning_symbols"), "Lean historical primitive export.meaning_symbols", nonempty=True))
    if actual_meanings != set(inventory["lean"]["meaning_symbols"]):
        _fail("Lean historical primitive meaning declaration coverage mismatch")
