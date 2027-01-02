#!/usr/bin/env python3
"""Current requirements catalog: source enumeration, validation, and derived views."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections import defaultdict, deque
from itertools import islice
from pathlib import Path
from typing import Any, Iterable

if __package__:
    from . import native_semantics, semantic_inventory, upgrade_identities, zip_source
    from .source_identity import verify_vendor
    from .utxo_provenance_requirements import SCENARIO as UTXO_SCENARIO, inventory as utxo_inventory
else:
    import native_semantics
    import semantic_inventory
    import upgrade_identities
    import zip_source
    from source_identity import verify_vendor
    from utxo_provenance_requirements import SCENARIO as UTXO_SCENARIO, inventory as utxo_inventory


MODEL_PATH = Path("requirements/model.json")
ADVERSARIAL_SCENARIO = "scenario:historical-adversarial"
NEUTRAL_DOMAINS = ("monetary", "funding", "upgrade", "transparent", "transition")
CASE_SLUG = re.compile(r"[a-z0-9][a-z0-9-]*")
CASE_ROLES = {"positive", "negative", "capability", "model-only"}
CLASSIFICATIONS = {
    "consensus_obligation",
    "non_consensus_material",
    "superseded",
    "excluded_scope",
    "unresolved",
}
SOURCE_STATUSES = {"classified", "incomplete", "excluded"}
DEPENDENCY_KINDS = {"semantic", "composition", "refinement", "primitive"}
DEPENDENCY_STATUSES = {"resolved", "unresolved"}
CLAIM_KINDS = {"soundness", "completeness", "equivalence", "projection-fidelity",
               "executable-refinement", "schedule-refinement", "property"}
THEOREM_ROLE_DIRECTIONS = {
    "executable_to_source": "forward",
    "source_to_executable": "converse",
    "source_property": "none",
    "executable_property": "none",
    "representation_property": "none",
    "schedule_selection_property": "none",
}
OBLIGATION_SUPPORT = {"implemented", "partial", "unknown", "excluded"}
OPERATION_SUPPORT = {"implemented", "partial", "unknown"}
DISCREPANCY_SECTIONS = {
    "unresolved": "Open discrepancies",
    "resolved": "Resolved discrepancies",
    "locally-resolved": "Local authority decisions",
    "out-of-scope": "Unselected deployment decisions",
}
EXECUTOR_KINDS = {"lean", "native"}
ASSURANCE_EXPECTED_ORIGINS = {
    "reviewed_requirement", "independent_model", "fixed_vector", "actual_oracle_observation",
    "resolved_discrepancy", "shared_expectation",
}
ASSURANCE_DEPENDENCY_KINDS = {
    "parser", "amount_helper", "crypto_or_tree", "generator", "build_artifact", "profile",
    "native_adapter", "state_model",
}
ASSURANCE_EVIDENCE_KINDS = {
    "pure_property", "component_execution", "worker_trace", "original_byte_validation",
    "accepted_history", "public_parameters",
}
ASSURANCE_FIELDS = {
    "critical", "owner", "applicability", "formal_surface",
    "operational_comparison", "expected_result_origin", "common_dependencies", "evidence",
    "acceptance_witnesses", "remaining_assumptions", "mutation_coverage", "selector_audit",
}
OPERATION_FIELDS = {
    "id", "rule", "subject", "revision", "upgrades", "definition_scope", "application_conditions", "definition",
    "executors", "claims", "support", "unknown_gaps", "provisions", "assurance", "transaction_formats",
    "exclusion", "application_only", "remaining_assumptions", "discrepancies", "scenario_families",
}
PROTOCOL_HEADING = re.compile(
    r"^\\l(?P<kind>part|section|subsection|subsubsection)\{.*\}\{(?P<label>[^{}]+)\}\s*$"
)
ZIP_FILE = re.compile(r"^zip-\d{4}\.(?:rst|md)$")
DRAFT_FILE = re.compile(r"^draft-.+\.(?:rst|md)$")
IDENTIFIER = re.compile(r"^[A-Za-z][A-Za-z0-9:_-]*$")


class CatalogError(ValueError):
    """A structural error in the current requirements model."""


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path: Path) -> str:
    return _sha256_bytes(path.read_bytes())


def _read_json(path: Path) -> Any:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError as error:
        raise CatalogError(f"required catalog input is missing: {path}") from error
    except json.JSONDecodeError as error:
        raise CatalogError(f"invalid JSON in {path}: {error}") from error


def _require(condition: bool, message: str, errors: list[str]) -> None:
    if not condition:
        errors.append(message)


def is_external_issue(target: str) -> bool:
    return re.fullmatch(r"https?://[^/?#\s()<>]+(?:[/?#][^\s()<>]*)?", target) is not None


def _relative_path(root: Path, value: Any, label: str, errors: list[str]) -> Path | None:
    _require(isinstance(value, str) and value, f"{label} must be a non-empty repository-relative path", errors)
    if not isinstance(value, str) or not value:
        return None
    path = Path(value)
    _require(not path.is_absolute(), f"{label} must be repository-relative: {value}", errors)
    _require(".." not in path.parts, f"{label} must not escape the repository: {value}", errors)
    if path.is_absolute() or ".." in path.parts:
        return None
    candidate = root / path
    _require(candidate.is_file(), f"{label} is missing: {value}", errors)
    return candidate if candidate.is_file() else None


def _unique_ids(rows: Iterable[dict[str, Any]], kind: str, errors: list[str]) -> dict[str, dict[str, Any]]:
    result: dict[str, dict[str, Any]] = {}
    for row in rows:
        row_id = row.get("id")
        _require(isinstance(row_id, str) and row_id, f"{kind} row has no stable id", errors)
        if not isinstance(row_id, str) or not row_id:
            continue
        _require(bool(IDENTIFIER.fullmatch(row_id)), f"{kind} id is not stable lowercase syntax: {row_id}", errors)
        _require(row_id not in result, f"duplicate {kind} id: {row_id}", errors)
        result[row_id] = row
    return result


def _validate_fact_shape(model: dict[str, Any], errors: list[str]) -> None:
    _require(model.get("schema_version") == 1, "requirements model schema_version must be 1", errors)
    for field in ("sources", "rules", "obligations", "reviewed_obligations", "operations", "scenarios",
                  "discrepancies", "theorem_roles"):
        _require(isinstance(model.get(field), list), f"requirements model {field} must be an array", errors)
    for field in ("sources", "rules", "obligations", "operations", "scenarios", "discrepancies"):
        if isinstance(model.get(field), list):
            _unique_ids(model[field], field[:-1], errors)




def _source_row(
    *,
    row_id: str,
    kind: str,
    owner: str,
    locator: str,
    digest: str,
    title: str,
    disposition: dict[str, Any],
    origin: str,
    extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    row = {
        "id": row_id,
        "kind": kind,
        "owner": owner,
        "locator": locator,
        "digest": digest,
        "title": title,
        "classification": disposition["classification"],
        "status": disposition["status"],
        "rationale": disposition["rationale"],
        "origin": origin,
    }
    if extra:
        row.update(extra)
    return row


def _validate_disposition(value: Any, where: str, errors: list[str]) -> dict[str, str] | None:
    _require(isinstance(value, dict), f"{where} disposition must be an object", errors)
    if not isinstance(value, dict):
        return None
    classification = value.get("classification")
    status = value.get("status")
    rationale = value.get("rationale")
    _require(classification in CLASSIFICATIONS, f"{where} has invalid classification: {classification}", errors)
    _require(status in SOURCE_STATUSES, f"{where} has invalid status: {status}", errors)
    _require(isinstance(rationale, str) and rationale.strip(), f"{where} needs a rationale", errors)
    if classification == "unresolved":
        _require(status == "incomplete", f"{where} unresolved classification must remain incomplete", errors)
    if classification in {"excluded_scope", "non_consensus_material", "superseded"}:
        _require(status in {"excluded", "classified"}, f"{where} exclusion must be classified or excluded", errors)
    if not isinstance(classification, str) or not isinstance(status, str) or not isinstance(rationale, str):
        return None
    return {"classification": classification, "status": status, "rationale": rationale}


def _protocol_units(root: Path, config: dict[str, Any], errors: list[str]) -> list[dict[str, Any]]:
    path = _relative_path(root, config.get("path", ""), "protocol source", errors)
    default = _validate_disposition(config.get("default"), "protocol default", errors)
    overrides = config.get("overrides")
    _require(isinstance(overrides, dict), "protocol overrides must be an object", errors)
    if path is None or default is None or not isinstance(overrides, dict):
        return []
    _require(config.get("lock") == "atlas/source/source.lock.json" and
             config.get("manifest") == "atlas/source/source-manifest.json" and
             config.get("path") == "atlas/source/zcash-zips-source/protocol/protocol.tex",
             "protocol source configuration must select the verified source package", errors)
    lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
    headings: list[tuple[int, int, str, str, str]] = []
    level = {"part": 0, "section": 1, "subsection": 2, "subsubsection": 3}
    for number, line in enumerate(lines, start=1):
        heading = line.rstrip("\n")
        if heading.startswith(r"\extralabel{"):
            heading = heading.partition("}{")[2].removesuffix("}")
        match = PROTOCOL_HEADING.match(heading)
        if match:
            kind = match["kind"]
            headings.append((number, level[kind], kind, match["label"], line.strip()))
    _require(len(headings) == config.get("expected_navigation_count"),
             f"protocol navigation container count changed: expected {config.get('expected_navigation_count')}, got {len(headings)}",
             errors)
    labels = [heading[3] for heading in headings]
    _require(len(labels) == len(set(labels)), "protocol source has duplicate section labels", errors)
    for label, disposition in overrides.items():
        _require(label in labels, f"protocol override points to missing label: {label}", errors)
        _validate_disposition(disposition, f"protocol override {label}", errors)
    rows: list[dict[str, Any]] = []
    for index, (start, _current_level, kind, label, heading) in enumerate(headings):
        end = headings[index + 1][0] - 1 if index + 1 < len(headings) else len(lines)
        segment = "".join(lines[start - 1 : end]).encode("utf-8")
        disposition = _validate_disposition(overrides.get(label, default), f"protocol {label}", errors)
        if disposition is None:
            continue
        rows.append(
            _source_row(
                row_id=f"source:protocol:{label}",
                kind=f"protocol_{kind}",
                owner=config["owner"],
                locator=f"{config['path']}#{label}",
                digest=_sha256_bytes(segment),
                title=heading,
                disposition=disposition,
                origin=config["id"],
                extra={"line_start": start, "line_end": end},
            )
        )
    return rows


def _zip_metadata(path: Path) -> dict[str, str]:
    """Read the ZIP header, keeping upstream status distinct from disposition."""
    result: dict[str, str] = {}
    with path.open(encoding="utf-8") as source:
        for line in islice(source, 50):
            match = re.match(r"^\s*(Title|Status|Revision):\s*(.*?)\s*$", line)
            if match and match.group(2):
                result[match.group(1).lower()] = match.group(2)
            elif result and (not line.strip() or line.strip() == "```"):
                break
    return result


def _zip_units(root: Path, config: dict[str, Any], errors: list[str], manifest: dict[str, dict[str, Any]]) -> list[dict[str, Any]]:
    directory_value = config.get("path")
    _require(isinstance(directory_value, str) and directory_value, "ZIP directory must be a non-empty path", errors)
    if not isinstance(directory_value, str) or not directory_value:
        return []
    directory_path = Path(directory_value)
    _require(not directory_path.is_absolute() and ".." not in directory_path.parts, "ZIP directory must be repository-relative", errors)
    directory = root / directory_path
    _require(directory.is_dir(), f"ZIP directory is missing: {directory_path}", errors)
    default = _validate_disposition(config.get("default"), "ZIP default", errors)
    overrides = config.get("overrides")
    _require(isinstance(overrides, dict), "ZIP overrides must be an object", errors)
    if not directory.is_dir() or default is None or not isinstance(overrides, dict):
        return []
    if config.get("manifest") != "atlas/source/source-manifest.json" or directory_value != "atlas/source/zcash-zips-source/zips":
        errors.append("ZIP source configuration must select the verified source package")
        return []
    files = sorted(path for path in directory.iterdir() if path.is_file() and (ZIP_FILE.fullmatch(path.name) or DRAFT_FILE.fullmatch(path.name)))
    numbered = [path for path in files if ZIP_FILE.fullmatch(path.name)]
    drafts = [path for path in files if DRAFT_FILE.fullmatch(path.name)]
    _require(len(numbered) == config.get("expected_numbered"), f"numbered ZIP count changed: expected {config.get('expected_numbered')}, got {len(numbered)}", errors)
    _require(len(drafts) == config.get("expected_drafts"), f"draft ZIP count changed: expected {config.get('expected_drafts')}, got {len(drafts)}", errors)
    file_names = {path.name for path in files}
    for name, disposition in overrides.items():
        _require(name in file_names, f"ZIP override points to missing document: {name}", errors)
        _validate_disposition(disposition, f"ZIP override {name}", errors)
    rows: list[dict[str, Any]] = []
    for path in files:
        metadata = _zip_metadata(path)
        disposition = _validate_disposition(overrides.get(path.name, default), f"ZIP {path.name}", errors)
        if disposition is None:
            continue
        category = "zip_numbered" if ZIP_FILE.fullmatch(path.name) else "zip_draft"
        rows.append(
            _source_row(
                row_id=f"source:zip:{path.name.replace('.', '-')}",
                kind=category,
                owner=config["owner"],
                locator=f"{config['path']}/{path.name}",
                digest=manifest[path.relative_to(root / "atlas/source/zcash-zips-source").as_posix()]["sha256"],
                title=metadata.get("title", path.name),
                disposition=disposition,
                origin=config["id"],
                extra={f"upstream_{key}": value for key, value in metadata.items()},
            )
        )
    return rows


def _vendor_identity(root: Path, expected_revision: Any, errors: list[str]) -> dict[str, Any] | None:
    _require(isinstance(expected_revision, str), "inherited-rule inventory has no expected vendor revision", errors)
    if not isinstance(expected_revision, str):
        return None
    try:
        identity = verify_vendor(root, expected_revision)
    except (OSError, ValueError) as error:
        errors.append(f"cannot verify pinned Zebra source content: {error}")
        return None
    _require(isinstance(identity, dict), "pinned Zebra source identity is malformed", errors)
    if not isinstance(identity, dict):
        return None
    digest = identity.get("contentSha256")
    _require(isinstance(digest, str) and len(digest) == 64,
             "pinned Zebra source identity lacks content digest", errors)
    return identity


def _inherited_units(root: Path, config: dict[str, Any], errors: list[str]) -> list[dict[str, Any]]:
    path = _relative_path(root, config.get("path", ""), "inherited-rule inventory", errors)
    if path is None:
        return []
    inventory = _read_json(path)
    _require(isinstance(inventory, dict) and isinstance(inventory.get("items"), list), "inherited-rule inventory must contain items", errors)
    if not isinstance(inventory, dict) or not isinstance(inventory.get("items"), list):
        return []
    items = inventory["items"]
    _require(len(items) == config.get("expected_items"), f"inherited-rule item count changed: expected {config.get('expected_items')}, got {len(items)}", errors)
    _require(inventory.get("schema_version") == 1, "inherited-rule inventory schema_version must be 1", errors)
    _require(isinstance(inventory.get("inventory_id"), str) and inventory["inventory_id"], "inherited-rule inventory lacks inventory_id", errors)
    expected_revision = config.get("expected_vendor_revision")
    _require(inventory.get("implementation_pin") == expected_revision, "inherited-rule inventory pin differs from catalog pin", errors)
    vendor_identity = _vendor_identity(root, expected_revision, errors)
    content_digest = vendor_identity.get("contentSha256") if vendor_identity is not None else None
    item_ids: set[str] = set()
    rows: list[dict[str, Any]] = []
    for item in items:
        _require(isinstance(item, dict), "inherited-rule item must be an object", errors)
        if not isinstance(item, dict):
            continue
        item_id = item.get("item_id")
        _require(isinstance(item_id, str) and item_id, "inherited-rule item lacks item_id", errors)
        if not isinstance(item_id, str) or not item_id:
            continue
        _require(item_id not in item_ids, f"duplicate inherited-rule item: {item_id}", errors)
        item_ids.add(item_id)
        locations = item.get("code_locations")
        _require(isinstance(locations, list) and locations, f"inherited rule {item_id} has no code locations", errors)
        if not isinstance(locations, list):
            continue
        disposition_name = item.get("disposition")
        _require(disposition_name in {"adopted", "modified", "unresolved", "not_applicable"}, f"inherited rule {item_id} has invalid disposition: {disposition_name}", errors)
        _require(isinstance(item.get("consensus_scope"), str) and item["consensus_scope"], f"inherited rule {item_id} lacks consensus_scope", errors)
        if disposition_name == "not_applicable":
            disposition = {
                "classification": "excluded_scope",
                "status": "excluded",
                "rationale": str(item.get("consensus_scope", "Explicit non-consensus exclusion.")),
            }
        elif disposition_name == "unresolved":
            disposition = {
                "classification": "unresolved",
                "status": "incomplete",
                "rationale": str(item.get("consensus_scope", "Inherited rule remains unresolved.")),
            }
        else:
            disposition = {
                "classification": "consensus_obligation",
                "status": "incomplete",
                "rationale": str(item.get("consensus_scope", "Inherited implementation-rule obligation.")),
            }
        for index, location in enumerate(locations):
            _require(isinstance(location, dict), f"inherited rule {item_id} has malformed code location", errors)
            if not isinstance(location, dict):
                continue
            location_path = location.get("path")
            symbol = location.get("symbol")
            _require(isinstance(location_path, str) and location_path, f"inherited rule {item_id} location path is missing", errors)
            _require(isinstance(symbol, str) and symbol, f"inherited rule {item_id} location symbol is missing", errors)
            if not isinstance(location_path, str) or not isinstance(symbol, str):
                continue
            target = _relative_path(root, location_path, f"inherited rule {item_id} code location", errors)
            if target is None:
                continue
            _require(symbol in target.read_text(encoding="utf-8"), f"inherited rule {item_id} code anchor is missing: {location_path}#{symbol}", errors)
            rows.append(
                _source_row(
                    row_id=f"source:inherited:{item_id.lower()}:{index}",
                    kind="inherited_bitcoin_implementation_unit",
                    owner=config["owner"],
                    locator=f"{location_path}#{symbol}",
                    digest=_sha256_file(target),
                    title=str(item.get("family", item_id)),
                    disposition=disposition,
                    origin=config["id"],
                    extra={
                        "family": item_id,
                        "implementation_pin": expected_revision,
                        "implementation_content_sha256": content_digest,
                        "code_path": location_path,
                        "symbol": symbol,
                    },
                )
            )
    return rows


def _enumerate_sources(root: Path, source_configs: list[dict[str, Any]], errors: list[str]) -> tuple[list[dict[str, Any]], dict[str, str]]:
    rows: list[dict[str, Any]] = []
    try:
        package = root / "atlas/source"
        manifest = zip_source.check(package)
        snapshot = {name: _sha256_file(package / name) for name in zip_source.METADATA}
    except (OSError, ValueError) as error:
        errors.append(f"source package validation failed: {error}")
        return [], {}
    seen_kinds: set[str] = set()
    seen_config_ids: set[str] = set()
    for config in source_configs:
        _require(isinstance(config, dict), "source configuration must be an object", errors)
        if not isinstance(config, dict):
            continue
        config_id = config.get("id")
        owner = config.get("owner")
        kind = config.get("kind")
        _require(isinstance(config_id, str) and config_id, "source configuration has no stable id", errors)
        _require(isinstance(owner, str) and owner, f"source configuration {config_id} has no owner", errors)
        _require(isinstance(kind, str) and kind in {"protocol_sections", "zip_documents", "inherited_bitcoin_locations"}, f"unknown source configuration kind: {kind}", errors)
        if not isinstance(config_id, str) or not config_id or not isinstance(owner, str) or not owner or not isinstance(kind, str) or kind not in {"protocol_sections", "zip_documents", "inherited_bitcoin_locations"}:
            continue
        _require(config_id not in seen_config_ids, f"duplicate source configuration id: {config_id}", errors)
        if config_id in seen_config_ids:
            continue
        seen_config_ids.add(config_id)
        _require(kind not in seen_kinds, f"duplicate source configuration kind: {kind}", errors)
        if kind in seen_kinds:
            continue
        seen_kinds.add(kind)
        if kind == "protocol_sections":
            rows.extend(_protocol_units(root, config, errors))
        elif kind == "zip_documents":
            rows.extend(_zip_units(root, config, errors, manifest))
        else:
            rows.extend(_inherited_units(root, config, errors))
    _require(seen_kinds == {"protocol_sections", "zip_documents", "inherited_bitcoin_locations"}, "catalog must enumerate protocol, ZIP, and inherited implementation units", errors)
    _unique_ids(rows, "source", errors)
    for row in rows:
        _require(isinstance(row.get("owner"), str) and row["owner"], f"source {row.get('id')} has no owner", errors)
        _validate_disposition(row, f"source {row.get('id')}", errors)
        _require(isinstance(row.get("digest"), str) and len(row["digest"]) == 64, f"source {row.get('id')} lacks a digest", errors)
        _require(isinstance(row.get("locator"), str) and row["locator"], f"source {row.get('id')} lacks a stable locator", errors)
    return rows, snapshot


def _execution_profiles(root: Path, errors: list[str]) -> dict[str, dict[str, Any]]:
    path = _relative_path(root, "profiles/execution.json", "execution profile index", errors)
    if path is None:
        return {}
    raw = _read_json(path)
    _require(isinstance(raw, dict) and raw.get("schemaVersion") == 1, "execution profile index schemaVersion must be 1", errors)
    profiles = raw.get("profiles") if isinstance(raw, dict) else None
    _require(isinstance(profiles, dict), "execution profile index must contain profiles", errors)
    if not isinstance(profiles, dict):
        return {}
    result: dict[str, dict[str, Any]] = {}
    for selector, profile in profiles.items():
        _require(isinstance(selector, str) and selector, "execution profile selector must be a string", errors)
        _require(isinstance(profile, dict) and isinstance(profile.get("mode"), str), f"execution profile {selector} lacks mode", errors)
        if isinstance(selector, str) and isinstance(profile, dict):
            result[selector] = profile
    return result


def _validate_upgrades(value: Any, where: str, upgrade_order: dict[str, int],
                       errors: list[str]) -> None:
    _require(isinstance(value, list) and value, f"{where} has no upgrade applicability", errors)
    if not isinstance(value, list) or not value:
        return
    _require(all(isinstance(upgrade, str) for upgrade in value), f"{where} has malformed upgrade applicability", errors)
    if value == ["all"]:
        return
    _require("all" not in value, f"{where} may not combine all with named upgrades", errors)
    _require(len(value) == len(set(value)), f"{where} repeats an upgrade", errors)
    unknown = [upgrade for upgrade in value if upgrade not in upgrade_order]
    _require(not unknown, f"{where} has unknown upgrade applicability: {unknown}", errors)
    if not unknown:
        _require(value == sorted(value, key=upgrade_order.__getitem__),
                 f"{where} upgrades must use canonical modeled order", errors)


def _provision_digest(path: Path, start: int, end: int) -> str | None:
    lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
    if start < 1 or end < start or end > len(lines):
        return None
    return _sha256_bytes("".join(lines[start - 1 : end]).encode("utf-8"))


def _validate_obligations(
    root: Path,
    sources: dict[str, dict[str, Any]],
    rules: dict[str, dict[str, Any]],
    obligations: list[dict[str, Any]],
    errors: list[str],
) -> dict[str, dict[str, Any]]:
    obligation_by_id = _unique_ids(obligations, "obligation", errors)
    for obligation_id, obligation in obligation_by_id.items():
        _require(isinstance(obligation.get("subject"), str) and obligation["subject"],
                 f"obligation {obligation_id} lacks subject", errors)
        _require(obligation.get("support") in OBLIGATION_SUPPORT,
                 f"obligation {obligation_id} has invalid support state", errors)
        exclusion = obligation.get("exclusion")
        if obligation.get("support") == "excluded":
            _require(isinstance(exclusion, str) and exclusion,
                     f"excluded obligation {obligation_id} requires an exclusion", errors)
        elif exclusion is not None:
            _require(False, f"non-excluded obligation {obligation_id} cannot declare an exclusion", errors)
        _require(isinstance(obligation.get("scope"), str) and obligation["scope"],
                 f"obligation {obligation_id} lacks scope", errors)
        _require(isinstance(obligation.get("unknown_gaps"), list),
                 f"obligation {obligation_id} unknown_gaps must be an array", errors)
        _require(all(isinstance(gap, str) and gap for gap in obligation.get("unknown_gaps", [])),
                 f"obligation {obligation_id} has malformed unknown gap", errors)
        _require(isinstance(obligation.get("rules"), list) and obligation["rules"],
                 f"obligation {obligation_id} has no rule owner", errors)
        for rule_id in obligation.get("rules", []):
            _require(rule_id in rules, f"obligation {obligation_id} points to missing rule {rule_id}", errors)
        provisions = obligation.get("provisions")
        _require(isinstance(provisions, list) and provisions,
                 f"obligation {obligation_id} has no pinned provision", errors)
        if not isinstance(provisions, list):
            continue
        for provision in provisions:
            _require(isinstance(provision, dict), f"obligation {obligation_id} has malformed provision", errors)
            if not isinstance(provision, dict):
                continue
            container = provision.get("container")
            path_value = provision.get("path")
            start = provision.get("line_start")
            end = provision.get("line_end")
            locator = provision.get("locator")
            digest = provision.get("digest")
            _require(container in sources, f"obligation {obligation_id} points to missing source container {container}", errors)
            _require(isinstance(path_value, str) and path_value,
                     f"obligation {obligation_id} provision has no path", errors)
            _require(type(start) is int and type(end) is int,
                     f"obligation {obligation_id} provision has invalid line range", errors)
            _require(isinstance(locator, str) and locator,
                     f"obligation {obligation_id} provision has no stable locator", errors)
            _require(isinstance(digest, str) and len(digest) == 64,
                     f"obligation {obligation_id} provision has no digest", errors)
            if not isinstance(path_value, str) or type(start) is not int or type(end) is not int:
                continue
            path = _relative_path(root, path_value, f"obligation {obligation_id} provision", errors)
            if path is None:
                continue
            expected_locator = f"{path_value}:{start}-{end}"
            _require(locator == expected_locator,
                     f"obligation {obligation_id} provision locator must be {expected_locator}", errors)
            actual = _provision_digest(path, start, end)
            _require(actual is not None, f"obligation {obligation_id} provision range is outside source: {expected_locator}", errors)
            if actual is not None:
                _require(digest == actual,
                         f"obligation {obligation_id} provision digest changed: {expected_locator}", errors)
            if container in sources:
                source = sources[container]
                _require(str(source.get("locator", "")).split("#", 1)[0] == path_value,
                         f"obligation {obligation_id} provision is outside source container {container}", errors)
                if source["id"].startswith("source:protocol:"):
                    _require(source.get("line_start", 0) <= start <= end <= source.get("line_end", 0),
                             f"obligation {obligation_id} provision is outside protocol section {container}", errors)
        if obligation.get("support") == "implemented":
            _require(not obligation.get("unknown_gaps"),
                     f"implemented obligation {obligation_id} must not hide unknown gaps", errors)
    return obligation_by_id


def _validate_reviewed_obligations(value: Any, obligations: dict[str, dict[str, Any]],
                                  errors: list[str]) -> None:
    _require(isinstance(value, list) and value, "reviewed obligation inventory must be a non-empty array", errors)
    if not isinstance(value, list):
        return
    _require(all(isinstance(obligation_id, str) for obligation_id in value),
             "reviewed obligation inventory has malformed id", errors)
    _require(len(value) == len(set(value)), "reviewed obligation inventory repeats an id", errors)
    _require(set(value) == set(obligations),
             "reviewed obligation inventory must exactly enumerate the authored obligations", errors)

def _validate_assurance_anchor(root: Path, value: Any, label: str, errors: list[str]) -> None:
    _require(isinstance(value, dict), f"{label} must be an anchor object", errors)
    if not isinstance(value, dict):
        return
    _require(set(value) == {"path", "anchor"}, f"{label} has unknown or missing fields", errors)
    path_value = value.get("path")
    anchor = value.get("anchor")
    target = _relative_path(root, path_value, label, errors) if isinstance(path_value, str) else None
    _require(isinstance(anchor, str) and anchor, f"{label} lacks an anchor", errors)
    if target is not None and isinstance(anchor, str) and anchor:
        _require(anchor in target.read_text(encoding="utf-8"),
                 f"{label} anchor is missing: {path_value}#{anchor}", errors)


_SCOPE_REASONS = {
    "wallet-construction", "wallet-scanning", "wallet-key-import", "public-history-evidence",
    "consensus-rule", "networking", "governance", "wallet-and-relay", "networking-and-undeployed",
}


def _validate_route_scope(root, scope, operations, obligations, primitives, theorem_roles, upgrades, errors):
    """Validate selectors, residual schedules and exact theorem-role use references."""
    fields = {"milestone", "routes", "uses", "job_upgrades", "formal_roles", "obligation_reasons"}
    if not isinstance(scope, dict) or set(scope) != fields:
        errors.append(f"route_scope must contain {', '.join(sorted(fields))}")
        return
    upgrade_ids = set(upgrades)

    def valid_refs(values, allowed):
        return (isinstance(values, list) and all(isinstance(value, str) and value in allowed for value in values)
                and len(values) == len(set(values)))

    def valid_upgrades(values):
        return bool(values) and valid_refs(values, upgrade_ids)

    _require(isinstance(scope["milestone"], str) and scope["milestone"], "route milestone is empty", errors)
    if not isinstance(scope["routes"], list) or not isinstance(scope["uses"], list) or not scope["uses"]:
        errors.append("route scope requires route and operation-use arrays")
        return
    routes = _unique_ids(scope["routes"], "route", errors)
    accelerated = {"offline-setup", "offline-sapling-setup"}
    offline = accelerated | {"offline-reference"}
    _require(set(routes) == {"local", "hybrid", "positional", "comparison"} | offline,
             "route scope must enumerate dedicated, older, comparison and offline runtime routes", errors)
    selectors = {}
    for name, row in routes.items():
        where = f"route {name}"
        _require(set(row) == {"id", "entrypoints", "adoption", "applicability", "host", "selectors", "ffi"},
                 f"{where} has unknown or missing fields", errors)
        for field in ("adoption", "applicability", "host"):
            _require(isinstance(row.get(field), str) and row[field], f"{where} lacks {field}", errors)
        anchors = row.get("entrypoints")
        _require(isinstance(anchors, list) and anchors, f"{where} lacks source entrypoints", errors)
        if isinstance(anchors, list):
            for anchor in anchors:
                _validate_assurance_anchor(root, anchor, where, errors)
        route_selectors = row.get("selectors")
        if not isinstance(route_selectors, dict) or not route_selectors:
            errors.append(f"{where} lacks selectors")
            continue
        for selector_id, selector in route_selectors.items():
            label = f"{where} selector {selector_id}"
            if (not isinstance(selector_id, str) or not selector_id or ":" in selector_id
                    or not isinstance(selector, dict) or set(selector) - {"upgrades"} != {"selector", "entrypoints"}):
                errors.append(f"{label} has an invalid ID or fields")
                continue
            _require(isinstance(selector["selector"], str) and selector["selector"], f"{label} is empty", errors)
            points = selector["entrypoints"]
            _require(isinstance(points, list) and points and isinstance(anchors, list)
                     and all(type(point) is int and 0 <= point < len(anchors) for point in points)
                     and len(points) == len(set(points)), f"{label} has invalid entrypoints", errors)
            if "upgrades" in selector:
                _require(valid_upgrades(selector["upgrades"]), f"{label} has invalid upgrades", errors)
            selectors[f"{name}:{selector_id}"] = selector
        ffi = row.get("ffi")
        _require(isinstance(ffi, list) and all(isinstance(item, str) and item for item in ffi)
                 and bool(ffi) == (name in accelerated), f"{where} has incorrect offline FFI scope", errors)

    operation_upgrades = {
        row["id"]: upgrade_ids if row.get("upgrades") == ["all"] else set(row["upgrades"])
        for row in operations
        if isinstance(row, dict) and isinstance(row.get("id"), str) and valid_refs(row.get("upgrades"), upgrade_ids | {"all"})
    }
    job_ids = {row["id"] for row in primitives["jobs"]}
    job_upgrades = scope["job_upgrades"]
    valid_job_upgrades = (isinstance(job_upgrades, dict) and set(job_upgrades) == job_ids
                          and all(valid_upgrades(labels) for labels in job_upgrades.values()))
    _require(valid_job_upgrades, "route scope must assign canonical upgrades to each external job", errors)
    seen = set()
    used_selectors = set()
    component_choices = defaultdict(set)
    for use in scope["uses"]:
        if not isinstance(use, dict) or not isinstance(use.get("route"), str):
            errors.append("route use requires an object with a route identifier")
            continue
        route = use["route"]
        where = f"route use {route}"
        _require(set(use) == {"route", "operations", "choices", "formal_link", "scope"},
                 f"{where} has unknown or missing fields", errors)
        _require(route in routes, f"{where} is unregistered", errors)
        linked = use.get("operations")
        choices = use.get("choices")
        if not isinstance(choices, list) or not choices:
            errors.append(f"{where} has no selector choices")
            continue
        choice_ids = set()
        choice_jobs = {}
        for choice in choices:
            fields = {"selector", "external_jobs"}
            if route == "comparison":
                fields.add("native_authority")
            if (not isinstance(choice, dict) or set(choice) != fields
                    or not isinstance(choice["selector"], str)):
                errors.append(f"{where} has a malformed selector choice")
                continue
            choice_id = f"{route}:{choice['selector']}"
            label = f"{where} selector {choice['selector']}"
            _require(choice_id in selectors and choice_id not in choice_ids,
                     f"{label} is unknown or repeated", errors)
            choice_ids.add(choice_id)
            jobs = choice["external_jobs"]
            if valid_refs(jobs, job_ids):
                choice_jobs[choice_id] = jobs
            else:
                errors.append(f"{where} references unknown or repeated external jobs")
            _require(route != "local" and route not in offline or jobs == [],
                     f"{where} cannot consume a per-input external verdict", errors)
            _require(route != "hybrid" or jobs in ([], ["job:phgr"]),
                     f"{where} can consume only original PHGR jobs", errors)
            if route == "comparison":
                _require(bool(jobs), f"{label} lacks a comparison reference", errors)
                authority = choice["native_authority"]
                _require(isinstance(authority, list) and all(isinstance(role, str) and role.strip() for role in authority)
                         and len(set(authority)) == len(authority),
                         f"{label} needs the remaining native validation roles", errors)
        used_selectors.update(choice_ids)
        formal_link = use.get("formal_link")
        _require(formal_link in ("operation", "component-only", "not-registered"),
                 f"{where} lacks a scoped formal link", errors)
        _require(isinstance(use.get("scope"), str) and use["scope"], f"{where} lacks selected use scope", errors)
        if not isinstance(linked, list) or not linked or not all(isinstance(value, str) for value in linked):
            errors.append(f"{where} has no operations")
            continue
        for operation in linked:
            key = route, operation
            _require(operation in operation_upgrades and key not in seen,
                     f"{where} references unknown or repeated operation {operation}", errors)
            seen.add(key)
            if operation in operation_upgrades and valid_job_upgrades:
                for choice_id, jobs in choice_jobs.items():
                    selector = selectors.get(choice_id)
                    if selector is None:
                        continue
                    applicable = selector.get("upgrades", upgrades)
                    if not valid_upgrades(applicable) and "upgrades" in selector:
                        continue
                    eras = operation_upgrades[operation].intersection(applicable)
                    _require(bool(eras), f"{operation} cannot select {choice_id} in a registered upgrade", errors)
                    for job in jobs:
                        _require(not eras.isdisjoint(job_upgrades[job]),
                                 f"{operation} {choice_id} cannot reach {job} in a registered upgrade", errors)
            if formal_link == "component-only":
                component_choices[operation].update(choice_ids)
    _require({route for route, _ in seen} == set(routes), "every route needs a registered operation use", errors)
    _require(used_selectors == set(selectors), "every route selector needs a registered operation use", errors)

    roles_by_operation = defaultdict(set)
    for row in theorem_roles:
        if isinstance(row, dict) and all(isinstance(row.get(key), str) for key in ("operation", "claim", "direction")):
            roles_by_operation[row["operation"]].add(semantic_inventory.role_ref(row))
    formal_roles = scope["formal_roles"]
    if not isinstance(formal_roles, dict) or not formal_roles.keys() <= component_choices.keys():
        errors.append("route scope formal roles must name known component operation uses")
    if isinstance(formal_roles, dict):
        for operation, groups in formal_roles.items():
            if not isinstance(groups, list) or not groups:
                errors.append(f"{operation} has no route role groups")
                continue
            bindings = set()
            for group in groups:
                label = f"{operation} route role group"
                if not isinstance(group, dict) or set(group) - {"upgrades"} != {"choices", "roles"}:
                    errors.append(f"{label} has unknown or missing fields")
                    continue
                choices, refs = group["choices"], group["roles"]
                if not (choices and valid_refs(choices, component_choices.get(operation, ()))
                        and refs and valid_refs(refs, roles_by_operation.get(operation, ()))):
                    errors.append(f"{label} references unknown or repeated selectors or theorem roles")
                    continue
                eras = group.get("upgrades", upgrades)
                if "upgrades" in group and not valid_upgrades(eras):
                    errors.append(f"{label} has invalid upgrades")
                    continue
                keys = {(choice, ref, era) for choice in choices for ref in refs for era in eras}
                _require(bindings.isdisjoint(keys), f"{label} repeats a selector and theorem role binding", errors)
                bindings.update(keys)

    reasons = scope["obligation_reasons"]
    required = {row["id"] for row in obligations if row.get("support") in {"unknown", "excluded"}}
    _require(isinstance(reasons, dict) and set(reasons) == required
             and all(isinstance(reason, str) and reason in _SCOPE_REASONS for reason in reasons.values()),
             "route scope must classify every unknown or excluded obligation", errors)


def _validate_operation_provisions(
    operation_id: str,
    operation: dict[str, Any],
    rule: dict[str, Any],
    obligations: dict[str, dict[str, Any]],
    errors: list[str],
) -> None:
    if "provisions" not in operation and "assurance" not in operation:
        return
    prefix = f"operation {operation_id}"
    bindings = operation.get("provisions")
    _require(isinstance(bindings, list) and bindings, f"{prefix} has no provision binding", errors)
    seen_bindings: set[tuple[str, str]] = set()
    source_rules = {rule["id"]}
    source_rules.update(edge["rule"] for edge in rule.get("depends_on", [])
                        if isinstance(edge, dict) and isinstance(edge.get("rule"), str))
    if isinstance(bindings, list):
        for number, binding in enumerate(bindings):
            binding_label = f"{prefix} provision {number}"
            _require(isinstance(binding, dict), f"{binding_label} must be an object", errors)
            if not isinstance(binding, dict):
                continue
            _require(set(binding) == {"obligation", "locator"},
                     f"{binding_label} has unknown or missing fields", errors)
            obligation_id = binding.get("obligation")
            locator = binding.get("locator")
            _require(isinstance(obligation_id, str) and obligation_id in obligations,
                     f"{binding_label} points to an unknown obligation", errors)
            _require(isinstance(locator, str) and locator,
                     f"{binding_label} lacks a pinned provision locator", errors)
            if isinstance(obligation_id, str) and isinstance(locator, str):
                _require((obligation_id, locator) not in seen_bindings,
                         f"{binding_label} repeats an operation provision binding", errors)
                seen_bindings.add((obligation_id, locator))
                obligation = obligations.get(obligation_id)
                if obligation is not None:
                    _require("exclusion" not in obligation,
                             f"{binding_label} cannot represent an excluded obligation", errors)
                    _require(not source_rules.isdisjoint(obligation.get("rules", [])),
                             f"{binding_label} is not owned by {rule['id']} or a declared dependency", errors)
                    _require(any(provision.get("locator") == locator
                                 for provision in obligation.get("provisions", [])),
                             f"{binding_label} does not bind an existing pinned provision", errors)

def _validate_assurance(
    root: Path,
    operation_id: str,
    operation: dict[str, Any],
    rule: dict[str, Any],
    errors: list[str],
) -> None:
    assurance = operation.get("assurance")
    if assurance is None:
        return
    prefix = f"operation {operation_id} assurance"
    _require(isinstance(assurance, dict), f"{prefix} must be an object", errors)
    if not isinstance(assurance, dict):
        return
    required = ASSURANCE_FIELDS - {"selector_audit"}
    _require(required <= assurance.keys() <= ASSURANCE_FIELDS, f"{prefix} has unknown or missing fields", errors)
    _require(assurance.get("critical") is True, f"{prefix} must mark its operation critical", errors)
    owner = assurance.get("owner")
    _require(isinstance(owner, str) and owner == rule.get("owner"),
             f"{prefix} owner must match rule owner", errors)
    _require(isinstance(assurance.get("applicability"), str) and assurance["applicability"],
             f"{prefix} lacks applicability", errors)

    formal = assurance.get("formal_surface")
    _require(isinstance(formal, dict), f"{prefix} formal_surface must be an object", errors)
    if isinstance(formal, dict):
        _require(set(formal) == {"predicates", "executors", "claims"},
                 f"{prefix} formal_surface has unknown or missing fields", errors)
        predicates = formal.get("predicates")
        executors = formal.get("executors")
        claims = formal.get("claims")
        for field, value in (("predicates", predicates), ("executors", executors), ("claims", claims)):
            _require(isinstance(value, list) and all(isinstance(item, str) for item in value),
                     f"{prefix} formal_surface {field} must be an array of strings", errors)
        if isinstance(predicates, list) and all(isinstance(value, str) for value in predicates):
            _require(predicates and all(value.startswith("Zcash.") for value in predicates),
                     f"{prefix} formal_surface has malformed predicates", errors)
            _require(len(predicates) == len(set(predicates)),
                     f"{prefix} formal_surface repeats a predicate", errors)
            definition = operation.get("definition")
            definition_declaration = definition.get("declaration") if isinstance(definition, dict) else None
            allowed_predicates = set(rule.get("spec", []))
            if isinstance(definition_declaration, str):
                allowed_predicates.add(definition_declaration)
            _require(set(predicates) <= allowed_predicates,
                     f"{prefix} formal_surface predicate is not owned by the rule or operation", errors)
        if isinstance(executors, list) and all(isinstance(value, str) for value in executors):
            _require(executors and all(value.startswith("Zcash.") for value in executors),
                     f"{prefix} formal_surface has malformed executors", errors)
            _require(len(executors) == len(set(executors)),
                     f"{prefix} formal_surface repeats an executor", errors)
            lean_executors = {
                executor.get("declaration")
                for executor in operation.get("executors", [])
                if isinstance(executor, dict) and executor.get("kind") == "lean"
            }
            _require(set(executors) <= lean_executors,
                     f"{prefix} formal_surface executor is not owned by the operation", errors)
        if isinstance(claims, list) and all(isinstance(value, str) for value in claims):
            _require(len(claims) == len(set(claims)),
                     f"{prefix} formal_surface repeats a claim", errors)
            _require(set(claims) == set(operation.get("claims", [])),
                     f"{prefix} formal_surface must bind exactly the operation claims", errors)

    comparison = assurance.get("operational_comparison")
    _require(isinstance(comparison, dict), f"{prefix} operational_comparison must be an object", errors)
    if isinstance(comparison, dict):
        kind = comparison.get("kind")
        if kind == "pinned_upstream":
            fields = {"kind", "owner", "revision", "target", "scope"}
            _require(set(comparison) == fields, f"{prefix} pinned comparison has unknown or missing fields", errors)
            _require(isinstance(comparison.get("owner"), str) and comparison["owner"],
                     f"{prefix} pinned comparison lacks owner", errors)
            revision = comparison.get("revision")
            _require(isinstance(revision, str) and bool(re.fullmatch(r"[0-9a-f]{40}", revision)),
                     f"{prefix} pinned comparison lacks a revision pin", errors)
            for field in ("target", "scope"):
                _require(isinstance(comparison.get(field), str) and comparison[field],
                         f"{prefix} pinned comparison lacks {field}", errors)
        elif kind == "no_upstream_comparison":
            fields = {"kind", "scope", "rationale"}
            _require(set(comparison) == fields,
                     f"{prefix} no-comparison record has unknown or missing fields", errors)
            for field in ("scope", "rationale"):
                _require(isinstance(comparison.get(field), str) and comparison[field],
                         f"{prefix} no-comparison record lacks {field}", errors)
        else:
            errors.append(f"{prefix} has an unknown comparison kind")

    origin = assurance.get("expected_result_origin")
    _require(isinstance(origin, dict), f"{prefix} expected_result_origin must be an object", errors)
    if isinstance(origin, dict):
        _require(set(origin) == {"kind", "description"},
                 f"{prefix} expected_result_origin has unknown or missing fields", errors)
        _require(origin.get("kind") in ASSURANCE_EXPECTED_ORIGINS,
                 f"{prefix} has an unknown expected-result origin", errors)
        _require(isinstance(origin.get("description"), str) and origin["description"],
                 f"{prefix} expected_result_origin lacks description", errors)

    dependencies = assurance.get("common_dependencies")
    _require(isinstance(dependencies, list) and dependencies,
             f"{prefix} has no common-dependency audit", errors)
    if isinstance(dependencies, list):
        for number, dependency in enumerate(dependencies):
            dependency_label = f"{prefix} dependency {number}"
            _require(isinstance(dependency, dict), f"{dependency_label} must be an object", errors)
            if not isinstance(dependency, dict):
                continue
            _require(set(dependency) == {"kind", "name", "role"},
                     f"{dependency_label} has unknown or missing fields", errors)
            _require(dependency.get("kind") in ASSURANCE_DEPENDENCY_KINDS,
                     f"{dependency_label} has an unknown kind", errors)
            for field in ("name", "role"):
                _require(isinstance(dependency.get(field), str) and dependency[field],
                         f"{dependency_label} lacks {field}", errors)

    evidence = assurance.get("evidence")
    _require(isinstance(evidence, list) and evidence, f"{prefix} has no evidence disposition", errors)
    formal_evidence: set[str] = set()
    coverage_plans = 0
    if isinstance(evidence, list):
        for number, record in enumerate(evidence):
            record_label = f"{prefix} evidence {number}"
            _require(isinstance(record, dict), f"{record_label} must be an object", errors)
            if not isinstance(record, dict):
                continue
            kind = record.get("kind")
            if kind == "formal_claim":
                _require(set(record) == {"kind", "status", "scope", "anchor", "claim"},
                         f"{record_label} has unknown or missing formal-claim fields", errors)
                _require(record.get("status") == "confirmed",
                         f"{record_label} formal claim must be confirmed", errors)
                claim = record.get("claim")
                _require(isinstance(claim, str) and claim in operation.get("claims", []),
                         f"{record_label} is not bound to an operation claim", errors)
                if isinstance(claim, str):
                    formal_evidence.add(claim)
            elif kind in ASSURANCE_EVIDENCE_KINDS:
                _require(set(record) == {"kind", "status", "scope", "anchor"},
                         f"{record_label} coverage plan has unknown or missing fields", errors)
                _require(record.get("status") == "coverage_plan",
                         f"{record_label} must be labeled as a coverage plan", errors)
                coverage_plans += 1
            else:
                errors.append(f"{record_label} has an unknown evidence kind")
            _require(isinstance(record.get("scope"), str) and record["scope"],
                     f"{record_label} lacks scope", errors)
            _validate_assurance_anchor(root, record.get("anchor"), f"{record_label} anchor", errors)
    _require(formal_evidence == set(operation.get("claims", [])),
             f"{prefix} confirmed formal evidence must bind exactly the operation claims", errors)
    _require(coverage_plans > 0, f"{prefix} must distinguish at least one coverage plan", errors)

    witnesses = assurance.get("acceptance_witnesses")
    _require(isinstance(witnesses, list) and witnesses, f"{prefix} has no acceptance witness", errors)
    if isinstance(witnesses, list):
        for number, witness in enumerate(witnesses):
            witness_label = f"{prefix} acceptance witness {number}"
            _require(isinstance(witness, dict), f"{witness_label} must be an object", errors)
            if not isinstance(witness, dict):
                continue
            _require(set(witness) == {"description", "status", "anchor"},
                     f"{witness_label} has unknown or missing fields", errors)
            _require(isinstance(witness.get("description"), str) and witness["description"],
                     f"{witness_label} lacks description", errors)
            _require(witness.get("status") == "coverage_plan",
                     f"{witness_label} must be labeled as a coverage plan", errors)
            _validate_assurance_anchor(root, witness.get("anchor"), f"{witness_label} anchor", errors)

    assumptions = assurance.get("remaining_assumptions")
    _require(isinstance(assumptions, list) and all(isinstance(item, str) and item for item in assumptions),
             f"{prefix} has malformed remaining assumptions", errors)

    mutations = assurance.get("mutation_coverage")
    _require(isinstance(mutations, list) and mutations, f"{prefix} has no mutation coverage plan", errors)
    if isinstance(mutations, list):
        for number, mutation in enumerate(mutations):
            mutation_label = f"{prefix} mutation {number}"
            _require(isinstance(mutation, dict), f"{mutation_label} must be an object", errors)
            if not isinstance(mutation, dict):
                continue
            _require(set(mutation) == {"behavior", "observation", "status", "anchor"},
                     f"{mutation_label} has unknown or missing fields", errors)
            for field in ("behavior", "observation"):
                _require(isinstance(mutation.get(field), str) and mutation[field],
                         f"{mutation_label} lacks {field}", errors)
            _require(mutation.get("status") == "coverage_plan",
                     f"{mutation_label} must be labeled as a coverage plan", errors)
            _validate_assurance_anchor(root, mutation.get("anchor"), f"{mutation_label} anchor", errors)

    selector_audit = assurance.get("selector_audit")
    if selector_audit is not None:
        _require(isinstance(selector_audit, dict), f"{prefix} selector_audit must be an object", errors)
        if isinstance(selector_audit, dict):
            fields = {"selector", "deployment_property", "validation", "failure_behavior"}
            _require(set(selector_audit) == fields,
                     f"{prefix} selector_audit has unknown or missing fields", errors)
            for field in ("selector", "deployment_property", "failure_behavior"):
                _require(isinstance(selector_audit.get(field), str) and selector_audit[field],
                         f"{prefix} selector_audit lacks {field}", errors)
            validation = selector_audit.get("validation")
            _require(isinstance(validation, list) and validation,
                     f"{prefix} selector_audit has no validation binding", errors)
            if isinstance(validation, list):
                for number, anchor in enumerate(validation):
                    _validate_assurance_anchor(root, anchor,
                                               f"{prefix} selector_audit validation {number}", errors)


def _validate_operations(
    root: Path,
    rules: dict[str, dict[str, Any]],
    obligations: dict[str, dict[str, Any]],
    claim_ids: set[str],
    operations: list[dict[str, Any]],
    canonical_upgrades: tuple[str, ...],
    errors: list[str],
) -> dict[str, list[dict[str, Any]]]:
    upgrade_order = {upgrade: index for index, upgrade in enumerate(canonical_upgrades)}
    operation_by_id = _unique_ids(operations, "operation", errors)
    by_rule: defaultdict[str, list[dict[str, Any]]] = defaultdict(list)
    for operation_id, operation in operation_by_id.items():
        _require(set(operation) <= OPERATION_FIELDS,
                 f"operation {operation_id} has unknown fields", errors)
        rule_id = operation.get("rule")
        _require(rule_id in rules, f"operation {operation_id} points to missing rule {rule_id}", errors)
        _require(isinstance(operation.get("subject"), str) and operation["subject"],
                 f"operation {operation_id} lacks subject", errors)
        _require(isinstance(operation.get("definition_scope"), str) and operation["definition_scope"],
                 f"operation {operation_id} lacks definition_scope", errors)
        if "application_conditions" in operation:
            _require(isinstance(operation["application_conditions"], str) and operation["application_conditions"],
                     f"operation {operation_id} has malformed application_conditions", errors)
        _require(isinstance(operation.get("revision"), str) and operation["revision"],
                 f"operation {operation_id} lacks a rule revision", errors)
        upgrades = operation.get("upgrades")
        _validate_upgrades(upgrades, f"operation {operation_id}", upgrade_order, errors)
        inherited = rules.get(rule_id, {}).get("upgrades")
        if all(isinstance(value, list) and all(isinstance(item, str) for item in value)
               for value in (upgrades, inherited)):
            _require(set(_effective_upgrades(upgrades, canonical_upgrades))
                     <= set(_effective_upgrades(inherited, canonical_upgrades)),
                     f"operation {operation_id} exceeds its rule's upgrade applicability", errors)
        definition = operation.get("definition")
        _require(isinstance(definition, dict) or definition is None and operation.get("support") == "unknown",
                 f"operation {operation_id} lacks definition owner", errors)
        if isinstance(definition, dict):
            _require(definition.get("kind") == "lean", f"operation {operation_id} definition must be Lean", errors)
            declaration = definition.get("declaration")
            _require(isinstance(declaration, str) and declaration.startswith("Zcash."),
                     f"operation {operation_id} has invalid definition declaration", errors)
            _require(definition.get("meaning", "concrete") in {"concrete", "abstract-contract", "shared-selector"},
                     f"operation {operation_id} has invalid semantic definition meaning", errors)
            if "application_module" in definition:
                home = definition["application_module"]
                _require(isinstance(home, str) and home.startswith("Zcash.") and home != "Zcash."
                         and bool(rules.get(rule_id, {}).get("spec")),
                         f"operation {operation_id} needs an application module and a source specification", errors)
        formats = operation.get("transaction_formats")
        if formats is not None:
            _require(isinstance(formats, list) and all(type(format) is int and 1 <= format <= 6 for format in formats)
                     and formats == sorted(set(formats)), f"operation {operation_id} has invalid transaction formats", errors)
        if "exclusion" in operation:
            _require(definition is None and isinstance(operation["exclusion"], str) and operation["exclusion"],
                     f"operation {operation_id} has an invalid scope exclusion", errors)
        executors = operation.get("executors")
        _require(isinstance(executors, list), f"operation {operation_id} executors must be an array", errors)
        _require(not isinstance(executors, list) or executors or operation.get("support") == "unknown",
                 f"operation {operation_id} must name an executor unless support is unknown", errors)
        if isinstance(executors, list):
            for executor in executors:
                _require(isinstance(executor, dict), f"operation {operation_id} has malformed executor", errors)
                if not isinstance(executor, dict):
                    continue
                kind = executor.get("kind")
                _require(kind in EXECUTOR_KINDS, f"operation {operation_id} has invalid executor kind", errors)
                if kind == "lean":
                    declaration = executor.get("declaration")
                    _require(isinstance(declaration, str) and declaration.startswith("Zcash."),
                             f"operation {operation_id} has invalid Lean executor", errors)
                if kind == "native":
                    path = executor.get("path")
                    symbol = executor.get("symbol")
                    _require(isinstance(path, str) and path and isinstance(symbol, str) and symbol,
                             f"operation {operation_id} has invalid native executor", errors)
                    if isinstance(path, str) and isinstance(symbol, str):
                        target = _relative_path(root, path, f"operation {operation_id} native executor", errors)
                        if target is not None:
                            _require(symbol in target.read_text(encoding="utf-8"),
                                     f"operation {operation_id} native executor anchor is missing: {path}#{symbol}", errors)
        _require(operation.get("support") in OPERATION_SUPPORT,
                 f"operation {operation_id} has invalid support state", errors)
        _require(isinstance(operation.get("unknown_gaps"), list),
                 f"operation {operation_id} unknown_gaps must be an array", errors)
        claims = operation.get("claims")
        _require(isinstance(claims, list), f"operation {operation_id} claims must be an array", errors)
        if isinstance(claims, list):
            for claim_id in claims:
                _require(claim_id in claim_ids, f"operation {operation_id} points to missing claim {claim_id}", errors)
        if rule_id in rules:
            _validate_operation_provisions(operation_id, operation, rules[rule_id], obligations, errors)
            _validate_assurance(root, operation_id, operation, rules[rule_id], errors)
            by_rule[rule_id].append(operation)
    return by_rule
def _validate_theorem_roles(
    rows: Any,
    operations: list[dict[str, Any]],
    errors: list[str],
) -> None:
    """Require explicit, operation-scoped theorem direction and predicate roles."""
    if not isinstance(rows, list):
        return
    operation_by_id = {operation["id"]: operation for operation in operations
                       if isinstance(operation.get("id"), str)}
    expected = {
        (operation["id"], claim)
        for operation in operations
        if isinstance(operation.get("id"), str) and isinstance(operation.get("claims"), list)
        for claim in operation["claims"] if isinstance(claim, str)
    }
    pairs: set[tuple[str, str]] = set()
    seen: set[tuple[str, str, str]] = set()
    for index, row in enumerate(rows):
        label = f"theorem role {index}"
        _require(isinstance(row, dict), f"{label} must be an object", errors)
        if not isinstance(row, dict):
            continue
        _require(set(row) - {"assures"} == {"operation", "claim", "role", "direction", "source_predicates",
                                            "executable_predicates"}, f"{label} has unknown or missing fields", errors)
        if "assures" in row:
            roles = row["assures"]
            _require(isinstance(roles, list) and roles and all(isinstance(value, str) and value in
                     {"constructive-realization", "state-preservation", "session-composition"} for value in roles)
                     and len(roles) == len(set(roles)), f"{label} has invalid formal assurance labels", errors)
        operation_id = row.get("operation")
        claim_id = row.get("claim")
        role = row.get("role")
        direction = row.get("direction")
        valid_pair = isinstance(operation_id, str) and isinstance(claim_id, str)
        _require(isinstance(operation_id, str) and operation_id in operation_by_id,
                 f"{label} has an unknown operation", errors)
        _require(valid_pair and (operation_id, claim_id) in expected,
                 f"{label} has a claim not registered by its operation", errors)
        expected_direction = THEOREM_ROLE_DIRECTIONS.get(role) if isinstance(role, str) else None
        _require(expected_direction is not None, f"{label} has an unknown role", errors)
        _require(direction == expected_direction, f"{label} direction does not match its role", errors)
        if valid_pair:
            pairs.add((operation_id, claim_id))
            key = (operation_id, claim_id, str(direction))
            _require(key not in seen, f"{label} repeats an operation claim direction", errors)
            seen.add(key)
        source_predicates = row.get("source_predicates")
        executable_predicates = row.get("executable_predicates")
        for field, predicates in (("source", source_predicates), ("executable", executable_predicates)):
            _require(isinstance(predicates, list) and all(isinstance(value, str) and value.startswith("Zcash.")
                     for value in predicates) and len(predicates) == len(set(predicates)),
                     f"{label} has malformed {field} predicates", errors)
        if role in ("executable_to_source", "source_to_executable"):
            _require(bool(source_predicates) and bool(executable_predicates),
                     f"{label} executable/source role requires both predicate sides", errors)
        elif role == "source_property":
            _require(bool(source_predicates) and not executable_predicates,
                     f"{label} source property requires only source predicates", errors)
        elif role == "executable_property":
            _require(bool(executable_predicates) and not source_predicates,
                     f"{label} executable property requires only executable predicates", errors)
        elif role in ("representation_property", "schedule_selection_property"):
            _require(bool(source_predicates) or bool(executable_predicates),
                     f"{label} property requires a statement endpoint", errors)
    _require(pairs == expected, "theorem roles must register exactly every operation claim", errors)




def _validate_neutral_campaign(scenario: dict, obligations: set[str], errors: list[str]) -> None:
    table = scenario.get("neutral_campaign")
    if scenario.get("id") != ADVERSARIAL_SCENARIO:
        _require("neutral_campaign" not in scenario, "neutral cases must be owned by the historical adversarial scenario", errors)
        return
    if not isinstance(table, dict) or set(table) != {"curated", "generated_families", "fast_operators"}:
        errors.append(f"{ADVERSARIAL_SCENARIO} must declare a complete neutral campaign")
        return
    generated = table["generated_families"]
    _require(isinstance(generated, dict) and set(generated) == set(NEUTRAL_DOMAINS)
             and all(isinstance(names, list) and names and all(isinstance(name, str) and name for name in names)
                     and len(set(names)) == len(names) for names in generated.values()),
             f"{ADVERSARIAL_SCENARIO} must declare each neutral generator domain", errors)
    fast = table["fast_operators"]
    _require(isinstance(fast, list) and fast and all(isinstance(name, str) and CASE_SLUG.fullmatch(name) for name in fast)
             and len(set(fast)) == len(fast), f"{ADVERSARIAL_SCENARIO} lacks a unique fast operator selection", errors)
    groups = table["curated"]
    if not isinstance(groups, list) or not groups:
        errors.append(f"{ADVERSARIAL_SCENARIO} has no curated cases")
        return
    identifiers = set()
    covered = set()
    for group in groups:
        if not isinstance(group, dict) or set(group) != {"cases", "domain", "level", "obligation", "role"}:
            errors.append(f"{ADVERSARIAL_SCENARIO} has a malformed curated case group")
            continue
        domain, role, level, owner, cases = (group[key] for key in ("domain", "role", "level", "obligation", "cases"))
        _require(isinstance(domain, str) and domain in NEUTRAL_DOMAINS,
                 f"{ADVERSARIAL_SCENARIO} has an unknown curated domain {domain!r}", errors)
        _require(isinstance(owner, str) and owner in obligations,
                 f"{ADVERSARIAL_SCENARIO} has an unknown curated obligation {owner!r}", errors)
        _require(isinstance(role, str) and role in CASE_ROLES
                 and level == ("model-only" if role == "model-only" else "component"),
                 f"{ADVERSARIAL_SCENARIO} has an invalid curated role/level: {role!r}/{level!r}", errors)
        if not isinstance(cases, list) or not cases or not all(
                isinstance(name, str) and CASE_SLUG.fullmatch(name) for name in cases):
            errors.append(f"{ADVERSARIAL_SCENARIO} has invalid curated case IDs")
            continue
        for name in cases:
            _require(name not in identifiers, f"{ADVERSARIAL_SCENARIO} repeats curated case {name}", errors)
            identifiers.add(name)
        if level == "component" and isinstance(domain, str):
            covered.add(domain)
    _require(covered == set(NEUTRAL_DOMAINS), f"{ADVERSARIAL_SCENARIO} lacks curated components for every domain", errors)


def _validate_model_links(
    root: Path,
    sources: list[dict[str, Any]],
    rules: list[dict[str, Any]],
    obligations: list[dict[str, Any]],
    reviewed_obligations: list[str],
    operations: list[dict[str, Any]],
    theorem_roles: list[dict[str, Any]],
    scenarios: list[dict[str, Any]],
    discrepancies: list[dict[str, Any]],
    execution_profiles: dict[str, dict[str, Any]],
    canonical_upgrades: tuple[str, ...],
    errors: list[str],
) -> None:
    source_by_id = _unique_ids(sources, "source", errors)
    rule_by_id = _unique_ids(rules, "rule", errors)
    scenario_by_id = _unique_ids(scenarios, "scenario", errors)
    discrepancy_by_id = _unique_ids(discrepancies, "discrepancy", errors)
    claim_ids: set[str] = set()
    source_rules: defaultdict[str, list[str]] = defaultdict(list)
    scenario_rules: defaultdict[str, list[str]] = defaultdict(list)
    upgrade_order = {upgrade: index for index, upgrade in enumerate(canonical_upgrades)}
    required_selectors = {
        selector
        for selector, profile in execution_profiles.items()
        if profile.get("mode") != "unsupported"
    }
    for discrepancy in discrepancies:
        _require(isinstance(discrepancy.get("owner"), str) and discrepancy["owner"], f"discrepancy {discrepancy.get('id')} has no owner", errors)
        label = f"discrepancy {discrepancy.get('id')}"
        status = discrepancy.get("status")
        _require(isinstance(status, str) and status in DISCREPANCY_SECTIONS,
                 f"{label} has invalid status", errors)
        selection = discrepancy.get("decision")
        if status == "locally-resolved":
            if not isinstance(selection, dict) or set(selection) != {"id", "path"}:
                errors.append(f"{label} lacks a local authority decision")
            else:
                path = _relative_path(root, selection["path"], f"{label} local decision", errors)
                if path is not None:
                    decision = _read_json(path)
                    identifier = selection["id"]
                    _require(isinstance(identifier, str) and identifier and isinstance(decision, dict)
                             and decision.get("id") == identifier,
                             f"{label} local decision identity does not match: {path.name}", errors)
                    if isinstance(decision, dict) and isinstance(identifier, str) and not identifier.startswith("decision:"):
                        _require(decision.get("status") == "approved_compatibility_decision",
                                 f"{label} local decision is not an approved compatibility decision: {path.name}", errors)
        else:
            _require("decision" not in discrepancy, f"{label} may only bind a decision when locally resolved", errors)
        for field in ("scope", "source", "rationale"):
            _require(isinstance(discrepancy.get(field), str) and discrepancy[field], f"discrepancy {discrepancy.get('id')} lacks {field}", errors)
        if "issue" in discrepancy:
            issue = discrepancy["issue"]
            if not isinstance(issue, str) or not is_external_issue(issue):
                _relative_path(root, issue, f"discrepancy {discrepancy.get('id')} issue reference", errors)
        source = discrepancy.get("source")
        if isinstance(source, str):
            target = _relative_path(root, source, f"discrepancy {discrepancy.get('id')} source", errors)
            if target is not None:
                text = target.read_text(encoding="utf-8")
                if discrepancy.get("id") == "discrepancy:ironwood-coinbase-accounting":
                    _require(discrepancy.get("status") == "resolved" and "resolved_upstream" in text,
                             f"discrepancy source does not retain resolved Ironwood status: {source}", errors)
                if discrepancy.get("id") == "discrepancy:historical-short-history-difficulty":
                    try:
                        decision = json.loads(text)
                        inputs = decision["reproducer"]
                        profile = _relative_path(root, inputs["profile"], "short-history profile", errors)
                        corpus = root / inputs["corpus"]
                        if profile is None:
                            continue
                        manifest = json.loads((corpus / "manifest.json").read_bytes())
                        digest = hashlib.sha256(profile.read_bytes()).hexdigest()
                        height = json.loads(profile.read_bytes())["consensus"]["activations"]["canopy"]
                        with (corpus / "prefix.index.jsonl").open(encoding="utf-8") as stream:
                            endpoint = next(row for row in map(json.loads, stream) if row["height"] == height)
                        block = _relative_path(root, f"{inputs['corpus']}/{endpoint['path']}", "short-history block", errors)
                        _require(decision["status"] == "unresolved" and height == inputs["height"]
                                 and manifest["profileSha256"] == digest
                                 and endpoint["blockHash"] == inputs["blockHash"]
                                 and block is not None and hashlib.sha256(block.read_bytes()).hexdigest() == inputs["rawSha256"],
                                 f"short-history disagreement lacks exact original input binding: {source}", errors)
                    except (OSError, ValueError, TypeError, KeyError, StopIteration) as error:
                        errors.append(f"invalid short-history reproducer {source}: {error}")
    for rule in rules:
        rule_id = rule.get("id")
        _require("coverage" not in rule,
                 f"rule {rule_id} must use scoped operations instead of handwritten coverage metadata", errors)
        _require(isinstance(rule.get("owner"), str) and rule["owner"], f"rule {rule_id} has no owner", errors)
        _require(isinstance(rule.get("domain"), str) and rule["domain"], f"rule {rule_id} has no domain", errors)
        _validate_upgrades(rule.get("upgrades"), f"rule {rule_id}", upgrade_order, errors)
        for field in ("source_refs", "depends_on", "spec", "exec", "claims", "native_premises", "scenarios"):
            _require(isinstance(rule.get(field), list), f"rule {rule_id} {field} must be an array", errors)
        _require(bool(rule.get("source_refs")), f"rule {rule_id} has no source references", errors)
        _require(bool(rule.get("scenarios")), f"rule {rule_id} has no required scenarios", errors)
        _require(isinstance(rule.get("incomplete_reason"), str) and rule["incomplete_reason"], f"rule {rule_id} lacks incomplete_reason", errors)
        for source_id in rule.get("source_refs", []):
            _require(source_id in source_by_id, f"rule {rule_id} points to missing source {source_id}", errors)
            if source_id in source_by_id:
                source_rules[source_id].append(str(rule_id))
        for dependency in rule.get("depends_on", []):
            _require(isinstance(dependency, dict), f"rule {rule_id} has malformed dependency", errors)
            if not isinstance(dependency, dict):
                continue
            target = dependency.get("rule")
            status = dependency.get("status")
            _require(target in rule_by_id, f"rule {rule_id} has dangling dependency {target}", errors)
            _require(dependency.get("kind") in DEPENDENCY_KINDS, f"rule {rule_id} has invalid dependency kind", errors)
            _require(status in DEPENDENCY_STATUSES, f"rule {rule_id} has invalid dependency status", errors)
            if status == "unresolved":
                _require(isinstance(dependency.get("rationale"), str) and dependency["rationale"], f"rule {rule_id} unresolved dependency {target} lacks rationale", errors)
        for declaration in [*rule.get("spec", []), *rule.get("exec", [])]:
            _require(isinstance(declaration, str) and declaration.startswith("Zcash."), f"rule {rule_id} has invalid Lean declaration reference {declaration}", errors)
        for claim in rule.get("claims", []):
            _require(isinstance(claim, dict), f"rule {rule_id} has malformed claim", errors)
            if not isinstance(claim, dict):
                continue
            claim_id = claim.get("id")
            _require(isinstance(claim_id, str) and claim_id, f"rule {rule_id} claim lacks id", errors)
            if isinstance(claim_id, str) and claim_id:
                _require(claim_id not in claim_ids, f"duplicate claim id: {claim_id}", errors)
                claim_ids.add(claim_id)
            _require(isinstance(claim.get("declaration"), str) and claim["declaration"].startswith("Zcash."), f"rule {rule_id} claim lacks Lean declaration", errors)
            for field in ("kind", "subject", "scope"):
                _require(isinstance(claim.get(field), str) and claim[field], f"rule {rule_id} claim {claim_id} lacks {field}", errors)
            _require(claim.get("kind") in CLAIM_KINDS, f"rule {rule_id} claim {claim_id} has unknown kind", errors)
            properties = claim.get("properties", [])
            _require(isinstance(properties, list) and all(isinstance(item, str) and item for item in properties)
                     and len(properties) == len(set(properties))
                     and (claim.get("kind") != "property" or bool(properties)),
                     f"rule {rule_id} claim {claim_id} has malformed mathematical properties", errors)
        for premise in rule.get("native_premises", []):
            _require(isinstance(premise, str) and premise, f"rule {rule_id} has an empty native premise", errors)
        for scenario_id in rule.get("scenarios", []):
            _require(scenario_id in scenario_by_id, f"rule {rule_id} points to missing scenario {scenario_id}", errors)
            if scenario_id in scenario_by_id:
                scenario_rules[scenario_id].append(str(rule_id))
        for discrepancy_id in rule.get("discrepancies", []):
            _require(discrepancy_id in discrepancy_by_id, f"rule {rule_id} points to missing discrepancy {discrepancy_id}", errors)
    obligation_by_id = _validate_obligations(root, source_by_id, rule_by_id, obligations, errors)
    _validate_reviewed_obligations(reviewed_obligations, obligation_by_id, errors)
    operations_by_rule = _validate_operations(root, rule_by_id, obligation_by_id, claim_ids, operations,
                                              canonical_upgrades, errors)
    for operation in operations:
        name = operation.get("id")
        if "application_only" in operation:
            _require(isinstance(operation["application_only"], str) and operation["application_only"].strip()
                     and "provisions" not in operation,
                     f"operation {name} has a missing or contradictory application-only scope", errors)
        for field in ("remaining_assumptions", "discrepancies"):
            if field not in operation:
                continue
            values = operation[field]
            _require(isinstance(values, list) and values and all(isinstance(value, str) and value.strip()
                     and (field != "discrepancies" or value in discrepancy_by_id) for value in values)
                     and len(values) == len(set(values)), f"operation {name} has invalid {field}", errors)
        families = operation.get("scenario_families", {})
        if not isinstance(families, dict):
            errors.append(f"operation {name} requires a scenario-to-family mapping")
            continue
        owner = rule_by_id.get(operation.get("rule"), {})
        for scenario, selected in families.items():
            record = scenario_by_id.get(scenario, {})
            _require(scenario in owner.get("scenarios", []) and isinstance(selected, list) and selected
                     and all(isinstance(family, str) and family in record.get("required_families", [])
                             for family in selected) and len(selected) == len(set(selected))
                     and any(era in record.get("upgrades", []) or era == "all" or "all" in record.get("upgrades", [])
                             for era in operation.get("upgrades", [])),
                     f"operation {name} has an unregistered scenario family or deployment: {scenario}", errors)
    _validate_theorem_roles(theorem_roles, operations, errors)
    case_obligations = set(rule_by_id) | set(obligation_by_id) | {op["id"] for op in operations if "id" in op}
    for rule in rules:
        rule["operations"] = operations_by_rule.get(rule["id"], [])
        rule["operation_ids"] = [operation["id"] for operation in rule["operations"]]
    for source_id, source in source_by_id.items():
        if source["classification"] == "consensus_obligation":
            _require(source_id in source_rules, f"consensus source {source_id} has no owning rule", errors)
    seen_selectors: set[str] = set()
    for scenario in scenarios:
        scenario_id = scenario.get("id")
        _require(isinstance(scenario.get("owner"), str) and scenario["owner"], f"scenario {scenario_id} has no owner", errors)
        mode = scenario.get("mode")
        _require(isinstance(mode, str) and mode, f"scenario {scenario_id} has no mode", errors)
        selector = scenario.get("selector")
        gate = scenario.get("gate")
        if mode == "control":
            _require(selector is None, f"control scenario {scenario_id} must not select a profile", errors)
            _require(isinstance(gate, str) and gate, f"control scenario {scenario_id} requires one gate", errors)
        elif selector is None:
            _require(mode in {"required", "investigative"},
                     f"unselected scenario {scenario_id} must be required or investigative", errors)
            _require(gate is None, f"unselected scenario {scenario_id} must not declare a gate", errors)
        else:
            _require(gate is None, f"profile scenario {scenario_id} must not declare a gate", errors)
            _require(isinstance(selector, str) and selector in execution_profiles, f"scenario {scenario_id} has unknown execution selector {selector}", errors)
            if isinstance(selector, str) and selector in execution_profiles:
                seen_selectors.add(selector)
                _require(mode == execution_profiles[selector]["mode"], f"scenario {scenario_id} mode does not match selector {selector}", errors)
        families = scenario.get("required_families")
        _require(isinstance(families, list) and families, f"scenario {scenario_id} has no required families", errors)
        if isinstance(families, list):
            _require(all(isinstance(family, str) and family for family in families), f"scenario {scenario_id} has malformed required family", errors)
            _require(len(families) == len(set(families)), f"scenario {scenario_id} repeats a required family", errors)
        if scenario_id == "scenario:nu7-historical-composition":
            pin = scenario.get("difficulty_vectors_sha256")
            _require(selector == "configured-regtest-nu7" and isinstance(families, list)
                     and "semantics-exact-difficulty-vectors" in families and isinstance(pin, str)
                     and bool(re.fullmatch(r"[0-9a-f]{64}", pin)),
                     f"scenario {scenario_id} requires a sealed exact difficulty vector inventory", errors)
        else:
            _require("difficulty_vectors_sha256" not in scenario,
                     f"scenario {scenario_id} cannot claim the configured NU7 difficulty vector inventory", errors)
        if scenario_id == UTXO_SCENARIO:
            try:
                utxo_inventory(scenario)
            except ValueError as error:
                errors.append(f"scenario {scenario_id}: {error}")
        else:
            _require("provenance_cases" not in scenario,
                     f"scenario {scenario_id} cannot claim the provenance case inventory", errors)
        _require(not any(field in scenario for field in ("status", "observation", "observed", "passed", "results")), f"scenario {scenario_id} must not manufacture execution status", errors)
        _require(isinstance(scenario.get("domains"), list) and scenario["domains"], f"scenario {scenario_id} has no domains", errors)
        _validate_upgrades(scenario.get("upgrades"), f"scenario {scenario_id}", upgrade_order, errors)
        _require(isinstance(scenario.get("expected"), str) and scenario["expected"], f"scenario {scenario_id} lacks independent expectation", errors)
        _require(scenario_id in scenario_rules, f"scenario {scenario_id} is not registered by a rule", errors)
        _require("checks" not in scenario, f"scenario {scenario_id} must use anchors, not checks", errors)
        _validate_neutral_campaign(scenario, case_obligations, errors)
        anchors = scenario.get("anchors")
        _require(isinstance(anchors, list) and anchors, f"scenario {scenario_id} has no source anchor", errors)
        if not isinstance(anchors, list):
            continue
        for anchor_row in anchors:
            _require(isinstance(anchor_row, dict), f"scenario {scenario_id} has malformed anchor", errors)
            if not isinstance(anchor_row, dict):
                continue
            anchor_path = anchor_row.get("path")
            anchor = anchor_row.get("anchor")
            target = _relative_path(root, anchor_path, f"scenario {scenario_id} anchor", errors) if isinstance(anchor_path, str) else None
            _require(isinstance(anchor, str) and anchor, f"scenario {scenario_id} anchor lacks symbol", errors)
            if target is not None and isinstance(anchor, str) and anchor:
                _require(anchor in target.read_text(encoding="utf-8"), f"scenario {scenario_id} anchor is missing: {anchor_path}#{anchor}", errors)
    _require(required_selectors <= seen_selectors, f"missing required execution selectors: {sorted(required_selectors - seen_selectors)}", errors)


def _semantics_deployments(root: Path, profiles: dict[str, dict], errors: list[str]) -> dict:
    rows = {}
    for selector, profile in profiles.items():
        if profile["mode"] == "unsupported":
            continue
        row = {"selector": selector, "deployment": profile.get("deployment"), "mode": profile["mode"]}
        if isinstance(profile.get("document"), str):
            document = _relative_path(root, profile["document"], f"execution selector {selector} document", errors)
            if document is not None:
                details = _read_json(document)
                if isinstance(details, dict):
                    consensus = details.get("consensus", {})
                    activations = consensus.get("activations") if isinstance(consensus, dict) else None
                    row.update(document=profile["document"], document_sha256=_sha256_file(document),
                               declared_network=details.get("network", details.get("network_routing")),
                               activation_heights=activations)
                    if isinstance(activations, dict) and activations.get("nu7") is not None:
                        row["scheduled_nu7_parameters"] = "present" if consensus.get("nu7") is not None else "absent"
        rows[selector] = row
    return rows


def load(root: Path) -> dict[str, Any]:
    """Load and validate the single current requirements model rooted at *root*."""
    root = Path(root).resolve()
    try:
        upgrade_rows = upgrade_identities.load(root)
    except (ValueError, OSError) as error:
        raise CatalogError(f"upgrade identity projection validation failed: {error}") from error
    canonical_upgrades = tuple(row["label"] for row in upgrade_rows)
    model_path = root / MODEL_PATH
    model = _read_json(model_path)
    errors: list[str] = []
    _require(isinstance(model, dict), "requirements model must be an object", errors)
    if not isinstance(model, dict):
        raise CatalogError("requirements model must be an object")
    _validate_fact_shape(model, errors)
    profiles = _execution_profiles(root, errors)
    source_configs = model.get("sources") if isinstance(model.get("sources"), list) else []
    sources, source_snapshot = _enumerate_sources(root, source_configs, errors)
    rules = model.get("rules") if isinstance(model.get("rules"), list) else []
    obligations = model.get("obligations") if isinstance(model.get("obligations"), list) else []
    reviewed_obligations = model.get("reviewed_obligations") if isinstance(model.get("reviewed_obligations"), list) else []
    operations = model.get("operations") if isinstance(model.get("operations"), list) else []
    theorem_roles = model.get("theorem_roles") if isinstance(model.get("theorem_roles"), list) else []
    scenarios = model.get("scenarios") if isinstance(model.get("scenarios"), list) else []
    discrepancies = model.get("discrepancies") if isinstance(model.get("discrepancies"), list) else []
    _validate_model_links(root, sources, rules, obligations, reviewed_obligations, operations, theorem_roles,
                          scenarios, discrepancies, profiles, canonical_upgrades, errors)
    deployments = _semantics_deployments(root, profiles, errors)
    _require(model.get("historical_primitives") == native_semantics.INVENTORY_PATH.as_posix(),
             "requirements model must select the historical primitive inventory", errors)
    try:
        backlog = semantic_inventory.backlog(model.get("semantics_backlog"), {rule["id"] for rule in rules})
        historical_primitives = native_semantics.load(root)
        _validate_route_scope(root, model.get("route_scope"), operations, obligations, historical_primitives,
                              theorem_roles, canonical_upgrades, errors)
    except (OSError, ValueError) as error:
        errors.append(str(error))
    if errors:
        raise CatalogError("catalog validation failed:\n- " + "\n- ".join(errors))
    return {
        "upgrade_identities": upgrade_rows,
        "sources": sources,
        "source_snapshot": source_snapshot,
        "rules": rules,
        "obligations": obligations,
        "reviewed_obligations": reviewed_obligations,
        "operations": operations,
        "scenarios": scenarios,
        "discrepancies": discrepancies,
        "theorem_roles": theorem_roles,
        "historical_primitives": historical_primitives,
        "semantics_backlog": backlog,
        "semantics_deployments": deployments,
        "route_scope": model["route_scope"],
    }


def _effective_upgrades(upgrades: list[str], canonical_upgrades: tuple[str, ...]) -> tuple[str, ...]:
    return canonical_upgrades if upgrades == ["all"] else tuple(upgrades)


def missing_coverage(catalog: dict[str, Any]) -> dict[str, list[Any]]:
    """Return declared gaps without inventing family-wide coverage from a scoped claim."""
    result: dict[str, list[Any]] = {
        "source_classification": [],
        "source_coverage": [],
        "obligation_gaps": [],
        "operation_gaps": [],
        "rule_links": [],
    }
    referenced = {source_id for rule in catalog["rules"] for source_id in rule["source_refs"]}
    for source in catalog["sources"]:
        if source["classification"] == "unresolved":
            result["source_classification"].append(source["id"])
        if source["classification"] == "consensus_obligation" and source["id"] not in referenced:
            result["source_coverage"].append(source["id"])
    for obligation in catalog["obligations"]:
        if obligation["support"] != "implemented" or obligation["unknown_gaps"]:
            result["obligation_gaps"].append({
                "obligation": obligation["id"],
                "support": obligation["support"],
                "gaps": obligation["unknown_gaps"],
                "scope_reason": catalog["route_scope"]["obligation_reasons"].get(obligation["id"]),
            })
    for rule in catalog["rules"]:
        if not rule["operations"]:
            result["rule_links"].append({
                "rule": rule["id"],
                "kind": "missing_operation",
                "reason": rule["incomplete_reason"],
            })
        for operation in rule["operations"]:
            if operation["support"] != "implemented" or operation["unknown_gaps"]:
                result["operation_gaps"].append({
                    "operation": operation["id"],
                    "rule": rule["id"],
                    "support": operation["support"],
                    "gaps": operation["unknown_gaps"],
                })
        for dependency in rule["depends_on"]:
            if dependency["status"] == "unresolved":
                result["rule_links"].append({
                    "rule": rule["id"],
                    "kind": "unresolved_dependency",
                    "target": dependency["rule"],
                    "reason": dependency["rationale"],
                })
    return result


def _obligation_with_owners(catalog: dict[str, Any],
                            obligation: dict[str, Any]) -> dict[str, Any]:
    rule_by_id = {rule["id"]: rule for rule in catalog["rules"]}
    rules = [rule_by_id[rule_id] for rule_id in obligation["rules"]]
    claims = [
        claim
        for rule in rules
        for claim in rule["claims"]
    ]
    scenarios = [
        scenario
        for scenario in catalog["scenarios"]
        if any(scenario["id"] in rule["scenarios"] for rule in rules)
    ]
    return {
        **obligation,
        "owners": {
            "rules": rules,
            "claims": claims,
            "scenarios": scenarios,
        },
    }


def obligation_view(
    catalog: dict[str, Any],
    *,
    obligation_id: str | None = None,
    source: str | None = None,
) -> dict[str, Any]:
    """Query atomic obligations by stable identifier or source-container identifier."""
    source_by_id = {row["id"]: row for row in catalog["sources"]}
    if source is not None and source not in source_by_id:
        raise CatalogError(f"unknown source container query: {source}")
    obligation_by_id = {row["id"]: row for row in catalog["obligations"]}
    if obligation_id is not None and obligation_id not in obligation_by_id:
        raise CatalogError(f"unknown obligation query: {obligation_id}")
    obligations = catalog["obligations"]
    if obligation_id is not None:
        obligations = [obligation_by_id[obligation_id]]
    if source is not None:
        obligations = [
            row for row in obligations
            if any(provision["container"] == source for provision in row["provisions"])
        ]
    container_ids = {
        provision["container"]
        for row in obligations
        for provision in row["provisions"]
    }
    if source is not None:
        container_ids.add(source)
    return {
        "sources": [row for row in catalog["sources"] if row["id"] in container_ids],
        "obligations": [_obligation_with_owners(catalog, row) for row in obligations],
    }


def graph(catalog: dict[str, Any]) -> dict[str, list[dict[str, Any]]]:
    """Generate a typed requirements graph from the validated catalog only."""
    nodes: list[dict[str, Any]] = []
    edges: list[dict[str, Any]] = []
    emitted: set[str] = set()

    def node(node_id: str, kind: str, **attributes: Any) -> None:
        if node_id in emitted:
            return
        emitted.add(node_id)
        nodes.append({"id": node_id, "kind": kind, **attributes})

    def edge(source: str, target: str, kind: str, **attributes: Any) -> None:
        edges.append({"source": source, "target": target, "kind": kind, **attributes})
    identities = catalog["upgrade_identities"]
    canonical_upgrades = tuple(identity["label"] for identity in identities)
    identity_by_label = {identity["label"]: identity for identity in identities}

    def upgrade_node(label: str) -> str:
        identity = identity_by_label[label]
        node(f"upgrade:{label}", "upgrade", name=label,
             constructor=identity["constructor"], code=identity["code"], phase=identity["phase"])
        return f"upgrade:{label}"

    for upgrade in canonical_upgrades:
        upgrade_node(upgrade)


    for source in catalog["sources"]:
        node(source["id"], "source", classification=source["classification"],
             status=source["status"], locator=source["locator"], digest=source["digest"])
    for obligation in catalog["obligations"]:
        node(obligation["id"], "obligation", subject=obligation["subject"],
             scope=obligation["scope"], support=obligation["support"])
        for provision in obligation["provisions"]:
            edge(provision["container"], obligation["id"], "contains_obligation",
                 locator=provision["locator"], digest=provision["digest"])
        for rule_id in obligation["rules"]:
            edge(obligation["id"], rule_id, "obligation_ownership")
    for scenario in catalog["scenarios"]:
        node(scenario["id"], "scenario", selector=scenario.get("selector"), gate=scenario.get("gate"),
             mode=scenario["mode"], required_families=scenario["required_families"],
             expected=scenario["expected"])
        campaign = scenario.get("neutral_campaign")
        if campaign is not None:
            for group in campaign["curated"]:
                for name in group["cases"]:
                    case_id = f"case:{name}"
                    node(case_id, "neutral_case", domain=group["domain"], level=group["level"], role=group["role"])
                    edge(scenario["id"], case_id, "requires_case")
                    edge(case_id, group["obligation"], "observes_obligation")
        for upgrade in _effective_upgrades(scenario["upgrades"], canonical_upgrades):
            edge(scenario["id"], upgrade_node(upgrade), "scenario_applicability")
    for discrepancy in catalog["discrepancies"]:
        node(discrepancy["id"], "discrepancy", status=discrepancy["status"],
             issue=discrepancy.get("issue"), decision=discrepancy.get("decision"))
    for rule in catalog["rules"]:
        rule_id = rule["id"]
        node(rule_id, "rule", owner=rule["owner"], domain=rule["domain"])
        domain_id = f"domain:{rule['domain']}"
        node(domain_id, "domain", name=rule["domain"])
        edge(rule_id, domain_id, "domain_ownership")
        domain_query_id = f"query:domain:{rule['domain']}"
        node(domain_query_id, "query", query="domain", value=rule["domain"])
        edge(domain_query_id, domain_id, "query_scope")
        for upgrade in _effective_upgrades(rule["upgrades"], canonical_upgrades):
            upgrade_id = upgrade_node(upgrade)
            edge(rule_id, upgrade_id, "upgrade_applicability")
            upgrade_query_id = f"query:upgrade:{upgrade}"
            node(upgrade_query_id, "query", query="upgrade", value=upgrade)
            edge(upgrade_query_id, upgrade_id, "query_scope")
        affected_query_id = f"query:affected:{rule_id}"
        node(affected_query_id, "query", query="affected", value=rule_id)
        edge(affected_query_id, rule_id, "query_root")
        for source_id in rule["source_refs"]:
            edge(source_id, rule_id, "source_support")
        for dependency in rule["depends_on"]:
            edge(rule_id, dependency["rule"], f"{dependency['kind']}_dependency",
                 status=dependency["status"], rationale=dependency.get("rationale"))
        for declaration in rule["spec"]:
            declaration_id = f"declaration:{declaration}"
            node(declaration_id, "lean_declaration", declaration=declaration)
            edge(declaration_id, rule_id, "semantic_definition")
        for declaration in rule["exec"]:
            declaration_id = f"declaration:{declaration}"
            node(declaration_id, "lean_declaration", declaration=declaration)
            edge(declaration_id, rule_id, "executable_refinement")
        for claim in rule["claims"]:
            claim_id = claim["id"]
            node(claim_id, "claim", declaration=claim["declaration"], claim_kind=claim["kind"],
                 subject=claim["subject"], scope=claim["scope"])
            edge(claim_id, rule_id, "proof_dependency")
        for operation in rule["operations"]:
            node(operation["id"], "operation", subject=operation["subject"], revision=operation["revision"],
                 definition_scope=operation["definition_scope"], support=operation["support"])
            edge(operation["id"], rule_id, "operation_ownership")
            for discrepancy_id in operation.get("discrepancies", []):
                edge(discrepancy_id, operation["id"], "live_discrepancy")
            for scenario_id, families in operation.get("scenario_families", {}).items():
                edge(scenario_id, operation["id"], "operation_evidence", families=families)
            for upgrade in _effective_upgrades(operation["upgrades"], canonical_upgrades):
                edge(operation["id"], upgrade_node(upgrade), "operation_applicability")
            if operation["definition"] is not None:
                definition = operation["definition"]["declaration"]
                definition_id = f"declaration:{definition}"
                node(definition_id, "lean_declaration", declaration=definition)
                edge(definition_id, operation["id"], "operation_definition")
            for executor in operation["executors"]:
                executor_id = (
                    f"declaration:{executor['declaration']}"
                    if executor["kind"] == "lean"
                    else f"native:{executor['path']}#{executor['symbol']}"
                )
                node(executor_id, "lean_declaration" if executor["kind"] == "lean" else "native_executor",
                     **({"declaration": executor["declaration"]}
                        if executor["kind"] == "lean"
                        else {"path": executor["path"], "symbol": executor["symbol"]}))
                edge(executor_id, operation["id"], "operation_executor")
            for claim_id in operation["claims"]:
                edge(claim_id, operation["id"], "operation_claim")
            for binding in operation.get("provisions", []):
                edge(binding["obligation"], operation["id"], "operation_provision", locator=binding["locator"])
            assurance = operation.get("assurance")
            if isinstance(assurance, dict):
                assurance_id = f"assurance:{operation['id']}"
                node(assurance_id, "assurance", critical=assurance["critical"], owner=assurance["owner"],
                     applicability=assurance["applicability"])
                edge(assurance_id, operation["id"], "assures_operation")
                for declaration in assurance["formal_surface"]["predicates"]:
                    declaration_id = f"declaration:{declaration}"
                    node(declaration_id, "lean_declaration", declaration=declaration)
                    edge(declaration_id, assurance_id, "assurance_predicate")
                for declaration in assurance["formal_surface"]["executors"]:
                    declaration_id = f"declaration:{declaration}"
                    node(declaration_id, "lean_declaration", declaration=declaration)
                    edge(declaration_id, assurance_id, "assurance_executor")
                for claim_id in assurance["formal_surface"]["claims"]:
                    edge(claim_id, assurance_id, "assurance_claim")
                comparison = assurance["operational_comparison"]
                comparison_id = f"comparison:{operation['id']}"
                node(comparison_id, "operational_comparison", comparison_kind=comparison["kind"],
                     **{key: value for key, value in comparison.items() if key != "kind"})
                edge(comparison_id, assurance_id, "operational_comparison")
                origin = assurance["expected_result_origin"]
                origin_id = f"expectation:{operation['id']}"
                node(origin_id, "expected_result_origin", origin_kind=origin["kind"],
                     **{key: value for key, value in origin.items() if key != "kind"})
                edge(origin_id, assurance_id, "expected_result_origin")
                for number, dependency in enumerate(assurance["common_dependencies"]):
                    dependency_id = f"dependency:{operation['id']}:{number}"
                    node(dependency_id, "common_dependency", dependency_kind=dependency["kind"],
                         **{key: value for key, value in dependency.items() if key != "kind"})
                    edge(dependency_id, assurance_id, "common_dependency")
                for number, evidence in enumerate(assurance["evidence"]):
                    evidence_id = f"evidence:{operation['id']}:{number}"
                    node(evidence_id, "assurance_evidence", evidence_kind=evidence["kind"],
                         **{key: value for key, value in evidence.items() if key != "kind"})
                    edge(evidence_id, assurance_id, "assurance_evidence")
                    if evidence["kind"] == "formal_claim":
                        edge(evidence_id, evidence["claim"], "confirms_claim")
                for number, witness in enumerate(assurance["acceptance_witnesses"]):
                    witness_id = f"witness:{operation['id']}:{number}"
                    node(witness_id, "acceptance_witness", **witness)
                    edge(witness_id, assurance_id, "acceptance_witness")
                for number, mutation in enumerate(assurance["mutation_coverage"]):
                    mutation_id = f"mutation:{operation['id']}:{number}"
                    node(mutation_id, "mutation_coverage", **mutation)
                    edge(mutation_id, assurance_id, "mutation_coverage")
                selector_audit = assurance.get("selector_audit")
                if selector_audit is not None:
                    selector_id = f"selector-audit:{operation['id']}"
                    node(selector_id, "selector_audit", **selector_audit)
                    edge(selector_id, assurance_id, "selector_audit")
        for number, premise in enumerate(rule["native_premises"]):
            premise_id = f"premise:{rule_id}:{number}"
            node(premise_id, "native_premise", statement=premise)
            edge(premise_id, rule_id, "primitive_assumption")
        for scenario_id in rule["scenarios"]:
            edge(scenario_id, rule_id, "test_coverage")
        for discrepancy_id in rule.get("discrepancies", []):
            edge(discrepancy_id, rule_id, "live_discrepancy")
    for route in catalog["route_scope"]["routes"]:
        node(f"route:{route['id']}", "assurance_route", **{key: value for key, value in route.items() if key != "id"})
    jobs = {row["id"]: row for row in catalog["historical_primitives"]["jobs"]}
    for use in catalog["route_scope"]["uses"]:
        route = f"route:{use['route']}"
        selectors_by_job = defaultdict(list)
        for choice in use["choices"]:
            for job in choice["external_jobs"]:
                selectors_by_job[job].append(choice["selector"])
        for operation in use["operations"]:
            edge(route, operation, "route_operation", scope=use["scope"], formal_link=use["formal_link"])
            for job, selectors in selectors_by_job.items():
                node(job, "historical_external_job", constructor=jobs[job]["constructor"],
                     source_clause=jobs[job]["source_clause"], era_labels=catalog["route_scope"]["job_upgrades"][job])
                edge(operation, job, "route_external_job", route=route, selectors=selectors)
    return {"nodes": nodes, "edges": edges}


def view(
    catalog: dict[str, Any],
    *,
    domain: str | None = None,
    upgrade: str | None = None,
    affected: str | None = None,
    source: str | None = None,
    obligation: str | None = None,
    operation: str | None = None,
    missing: bool = False,
) -> dict[str, Any]:
    """Return derived domain, upgrade, affected, source, and obligation views."""
    identities = catalog["upgrade_identities"]
    canonical_upgrades = tuple(identity["label"] for identity in identities)
    identity_by_label = {identity["label"]: identity for identity in identities}
    if upgrade is not None and upgrade not in identity_by_label:
        raise CatalogError(f"unknown canonical upgrade query: {upgrade}")
    selected_obligations = obligation_view(catalog, obligation_id=obligation, source=source)["obligations"]
    rules = catalog["rules"]
    if operation is not None:
        row = next((row for row in catalog["operations"] if row["id"] == operation), None)
        if row is None:
            raise CatalogError(f"unknown operation query: {operation}")
        rules = [rule for rule in rules if rule["id"] == row["rule"]]
    if domain is not None:
        rules = [rule for rule in rules if rule["domain"] == domain]
    if upgrade is not None:
        rules = [rule for rule in rules if upgrade in _effective_upgrades(rule["upgrades"], canonical_upgrades)]
    if affected is not None:
        known = {rule["id"]: rule for rule in catalog["rules"]}
        if affected not in known:
            raise CatalogError(f"unknown rule for affected query: {affected}")
        reverse: defaultdict[str, list[str]] = defaultdict(list)
        for rule in catalog["rules"]:
            for dependency in rule["depends_on"]:
                reverse[dependency["rule"]].append(rule["id"])
        selected = {affected}
        queue: deque[str] = deque([affected])
        while queue:
            current = queue.popleft()
            for child in reverse[current]:
                if child not in selected:
                    selected.add(child)
                    queue.append(child)
        rules = [rule for rule in rules if rule["id"] in selected]
    owner_ids = None
    exact_operation_ids = None
    if source is not None or obligation is not None:
        owner_ids = {rule["id"] for row in selected_obligations for rule in row["owners"]["rules"]}
        selected_bindings = {
            (row["id"], provision["locator"])
            for row in selected_obligations
            for provision in row["provisions"]
            if source is None or provision["container"] == source
        }
        exact_operations = [
            operation for rule in rules for operation in rule["operations"]
            if (upgrade is None or upgrade in _effective_upgrades(operation["upgrades"], canonical_upgrades))
            and any((binding["obligation"], binding["locator"]) in selected_bindings
                    for binding in operation.get("provisions", []))
        ]
        exact_operation_ids = {operation["id"] for operation in exact_operations}
        included = owner_ids | {operation["rule"] for operation in exact_operations}
        rules = [rule for rule in rules if rule["id"] in included]
    rule_ids = {rule["id"] for rule in rules}
    obligations = [
        row for row in selected_obligations
        if any(owner["id"] in rule_ids for owner in row["owners"]["rules"])
    ] if source is not None or obligation is not None else [
        _obligation_with_owners(catalog, row)
        for row in catalog["obligations"]
        if any(rule_id in rule_ids for rule_id in row["rules"])
    ]
    scenarios = [
        scenario for scenario in catalog["scenarios"]
        if any(scenario["id"] in rule["scenarios"] for rule in rules)
        and (upgrade is None or upgrade in _effective_upgrades(scenario["upgrades"], canonical_upgrades))
    ]
    source_ids = {source_id for rule in rules for source_id in rule["source_refs"]}
    source_ids.update(
        provision["container"] for row in obligations for provision in row["provisions"]
    )
    if source is not None:
        source_ids.add(source)
    operations = [
        operation for rule in rules for operation in rule["operations"]
        if upgrade is None or upgrade in _effective_upgrades(operation["upgrades"], canonical_upgrades)
    ]
    if operation is not None:
        operations = [row for row in operations if row["id"] == operation]
    owner_operations = [operation for operation in operations
                        if owner_ids is None or operation["rule"] in owner_ids]
    if exact_operation_ids is not None:
        operations = [operation for operation in operations if operation["id"] in exact_operation_ids]
    if upgrade is not None or operation is not None:
        by_rule = defaultdict(list)
        for row in operations:
            by_rule[row["rule"]].append(row)
        scenario_ids = {scenario["id"] for scenario in scenarios}
        rules = [{**rule, "operations": by_rule[rule["id"]],
                  "operation_ids": [operation["id"] for operation in by_rule[rule["id"]]],
                  "scenarios": [scenario_id for scenario_id in rule["scenarios"]
                                if scenario_id in scenario_ids]}
                 for rule in rules]
    unfiltered = all(value is None for value in (domain, upgrade, source, obligation, operation, affected))
    sources = catalog["sources"] if unfiltered else [row for row in catalog["sources"] if row["id"] in source_ids]
    result: dict[str, Any] = {
        "upgrade_identities": [identity_by_label[upgrade]] if upgrade is not None else [],
        "selected_upgrade": upgrade,
        "rules": rules,
        "operations": operations,
        "owner_operations": owner_operations,
        "sources": sources,
        "obligations": obligations,
        "scenarios": scenarios,
        "discrepancies": [d for d in catalog["discrepancies"]
                          if any(d["id"] in rule.get("discrepancies", []) for rule in rules)
                          or any(d["id"] in op.get("discrepancies", []) for op in operations)],
    }
    if missing:
        gaps = missing_coverage(catalog)
        obligation_ids = {row["id"] for row in obligations}
        operation_ids = {row["id"] for row in operations}
        result["missing"] = {
            key: [
                item for item in values
                if (not isinstance(item, dict)
                    or item.get("rule") in rule_ids
                    or item.get("obligation") in obligation_ids)
                and (key != "operation_gaps" or item["operation"] in operation_ids)
            ]
            for key, values in gaps.items()
        }
    return result


def rendered_views(catalog: dict[str, Any]) -> dict[str, Any]:
    """Return derived-only data for documentation renderers; no status is invented."""
    domains = sorted({rule["domain"] for rule in catalog["rules"]})
    return {
        "source_index": catalog["sources"],
        "obligation_index": obligation_view(catalog),
        "domain_index": {domain: view(catalog, domain=domain) for domain in domains},
        "upgrade_index": {identity["label"]: view(catalog, upgrade=identity["label"])
                          for identity in catalog["upgrade_identities"]},
        "missing": missing_coverage(catalog),
        "graph": graph(catalog),
        "semantics": semantic_inventory.view(catalog),
    }


def _json_dump(value: Any, output: Path | None = None) -> None:
    text = json.dumps(value, indent=2, sort_keys=True) + "\n"
    if output is None:
        print(text, end="")
    else:
        output.write_text(text, encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    subparsers = parser.add_subparsers(dest="command")
    subparsers.add_parser("check", help="validate the current requirements model")
    graph_parser = subparsers.add_parser("graph", help="emit the typed derived graph")
    graph_parser.add_argument("--output", type=Path)
    view_parser = subparsers.add_parser("view", help="emit a derived requirements view")
    view_parser.add_argument("--domain")
    view_parser.add_argument("--upgrade")
    view_parser.add_argument("--affected")
    view_parser.add_argument("--source")
    view_parser.add_argument("--obligation")
    view_parser.add_argument("--missing", action="store_true")
    view_parser.add_argument("--output", type=Path)
    views_parser = subparsers.add_parser("views", help="emit all documentation-ready derived views")
    views_parser.add_argument("--output", type=Path)
    args = parser.parse_args(argv)
    command = args.command or "check"
    try:
        catalog = load(args.root)
        if command == "check":
            summary = {
                "sources": len(catalog["sources"]),
                "rules": len(catalog["rules"]),
                "obligations": len(catalog["obligations"]),
                "operations": len(catalog["operations"]),
                "scenarios": len(catalog["scenarios"]),
                "discrepancies": len(catalog["discrepancies"]),
                "missing": {key: len(value) for key, value in missing_coverage(catalog).items()},
            }
            _json_dump(summary)
        elif command == "graph":
            _json_dump(graph(catalog), args.output)
        elif command == "view":
            _json_dump(view(catalog, domain=args.domain, upgrade=args.upgrade, affected=args.affected,
                            source=args.source, obligation=args.obligation, missing=args.missing), args.output)
        elif command == "views":
            _json_dump(rendered_views(catalog), args.output)
        else:
            raise CatalogError(f"unknown command: {command}")
    except CatalogError as error:
        print(error, file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
