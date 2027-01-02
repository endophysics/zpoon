"""Elaborated Lean integrity contracts.

This module intentionally treats Lean's environment export as the semantic source.
It neither parses theorem text nor hashes Lean source files.  ``check`` is read-only;
``apply`` is the only function here which writes a selected contract.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from hashlib import sha256
from itertools import pairwise, zip_longest
import json
import os
import re
from pathlib import Path
import subprocess
from typing import Any, Iterable, Mapping, Sequence

if __package__:
    from .lean_artifacts import (CORE_MODULES, PACKAGE_MODULES, module_files, package_artifact_roots,
                                 require_fixture_package, require_package)
    from .lean_owners import (IRONWOOD_LEGACY, NU8_IRONWOOD_LEGACY, OWNED_PREFIXES, PHYSICAL_PREFIXES,
                              PORT_PREFIXES, declaration_exclusions, locked_vendor_files, module_source)
    from .lean_header import read_header
    from .offline_config import strict_json
else:
    from lean_artifacts import (CORE_MODULES, PACKAGE_MODULES, module_files, package_artifact_roots,
                                require_fixture_package, require_package)
    from lean_owners import (IRONWOOD_LEGACY, NU8_IRONWOOD_LEGACY, OWNED_PREFIXES, PHYSICAL_PREFIXES,
                             PORT_PREFIXES, declaration_exclusions, locked_vendor_files, module_source)
    from lean_header import read_header
    from offline_config import strict_json


CONTRACT_SCHEMA = "zpoon.integrity.contract.v1"
_STORAGE_V1 = "zpoon.integrity.contract.compact.v1"
_STORAGE_SCHEMA = "zpoon.integrity.contract.compact.v2"
LEAN_EXPORT_SCHEMA = "zpoon.integrity.lean-export.v1"

# Primitive operation interfaces must remain below validation composition. These
# are checked against Lean's elaborated .olean import graph, not source text.
_PRIMITIVE_DEPENDENCY_RULES = (
    {
        "id": "primitive:no-composed-validation",
        "from_prefix": "Zcash.Primitives",
        "to_prefix": "Zcash.Validation",
    },
    {
        "id": "primitive:no-chain-acceptance",
        "from_prefix": "Zcash.Primitives",
        "to_prefix": "Zcash.Chain",
    },
    {
        "id": "primitive:no-experimental-validation",
        "from_prefix": "Zcash.Primitives",
        "to_prefix": "Zcash.Experimental",
    },
    {
        "id": "primitive:no-runtime",
        "from_prefix": "Zcash.Primitives",
        "to_prefix": "Zcash.Runtime",
    },
)

_PRIMITIVE_INTERFACE_OWNERS = {
    "Zcash.Primitives.Historical.Block": "Zcash.Primitives.Historical.Types",
    "Zcash.Primitives.Historical.Job": "Zcash.Primitives.Historical.Types",
    "Zcash.Primitives.Historical.Receipt": "Zcash.Primitives.Historical.Types",
    "Zcash.Primitives.Historical.NativeBlockContext": "Zcash.Primitives.Historical",
    "Zcash.Primitives.Historical.HistoricalPrimitives": "Zcash.Primitives.Historical",
    "Zcash.Primitives.Historical.SourceNativeJob": "Zcash.Primitives.Historical",
    "Zcash.Primitives.Offline.Input": "Zcash.Primitives.Offline.Types",
    "Zcash.Primitives.Offline.PrimitiveContext": "Zcash.Primitives.Offline.Types",
    "Zcash.Primitives.Offline.ReceiptFor": "Zcash.Primitives.Offline.Contracts",
    "Zcash.Primitives.Offline.ConsensusCommitmentMismatch": "Zcash.Primitives.Offline.Contracts",
}


def primitive_dependency_policy() -> dict[str, list[dict[str, str]]]:
    """Return the non-negotiable primitive-to-composed-validation boundary."""
    return {"forbidden": [dict(rule) for rule in _PRIMITIVE_DEPENDENCY_RULES]}


class IntegrityError(ValueError):
    """Raised for malformed integrity inputs rather than silently weakening a check."""


@dataclass(frozen=True)
class ContractCheck:
    ok: bool
    differences: list[str]
    violations: list[str]
    expected_digest: str | None
    selected_digest: str | None
    expected_digest_used: bool


def canonical_json(value: Any) -> bytes:
    """Return the sole canonical representation used for contract identities."""
    try:
        return json.dumps(
            value,
            sort_keys=True,
            separators=(",", ":"),
            ensure_ascii=False,
            allow_nan=False,
        ).encode("utf-8")
    except (TypeError, ValueError) as error:
        raise IntegrityError(f"value is not canonical JSON: {error}") from error


def digest(value: Any) -> str:
    return sha256(canonical_json(value)).hexdigest()


def _json_copy(value: Any, context: str) -> Any:
    try:
        return json.loads(canonical_json(value))
    except IntegrityError as error:
        raise IntegrityError(f"{context}: {error}") from error


def _required_string(value: Any, context: str) -> str:
    if not isinstance(value, str) or not value:
        raise IntegrityError(f"{context} must be a non-empty string")
    return value

def _normalise_configuration_inputs(catalog: Mapping[str, Any]) -> dict[str, str] | None:
    """Validate optional configuration source identities supplied by the workflow."""
    if "configuration_inputs" not in catalog:
        return None
    raw = catalog["configuration_inputs"]
    if not isinstance(raw, Mapping):
        raise IntegrityError("catalog.configuration_inputs must be an object")
    rows: dict[str, str] = {}
    hex_digits = set("0123456789abcdef")
    for path, identity in raw.items():
        if not isinstance(path, str) or not path or path.startswith("/") or "\\" in path:
            raise IntegrityError("catalog.configuration_inputs paths must be non-empty relative POSIX paths")
        if any(part in ("", ".", "..") for part in path.split("/")):
            raise IntegrityError(f"catalog.configuration_inputs has unsafe path {path!r}")
        if (not isinstance(identity, str) or len(identity) != 64 or
                any(character not in hex_digits for character in identity)):
            raise IntegrityError(
                f"catalog.configuration_inputs[{path!r}] must be a lowercase SHA-256 digest"
            )
        rows[path] = identity
    if not rows:
        raise IntegrityError("catalog.configuration_inputs must not be empty when present")
    return dict(sorted(rows.items()))


def _required_rows(document: Mapping[str, Any], key: str) -> list[dict[str, Any]]:
    value = document.get(key)
    if not isinstance(value, list):
        raise IntegrityError(f"catalog.{key} must be an array")
    rows: list[dict[str, Any]] = []
    seen: set[str] = set()
    for index, row in enumerate(value):
        if not isinstance(row, dict):
            raise IntegrityError(f"catalog.{key}[{index}] must be an object")
        identifier = _required_string(row.get("id"), f"catalog.{key}[{index}].id")
        if identifier in seen:
            raise IntegrityError(f"catalog.{key} has duplicate id {identifier!r}")
        seen.add(identifier)
        rows.append(_json_copy(row, f"catalog.{key}[{index}]"))
    return sorted(rows, key=lambda row: row["id"])



def _declaration_name(row: Mapping[str, Any], context: str) -> str:
    return _required_string(row.get("name_text"), f"{context}.name_text")


def _export_declarations(export: Mapping[str, Any]) -> dict[str, dict[str, Any]]:
    if export.get("schema") != LEAN_EXPORT_SCHEMA:
        raise IntegrityError(
            f"Lean export schema must be {LEAN_EXPORT_SCHEMA!r}, got {export.get('schema')!r}"
        )
    value = export.get("declarations")
    if not isinstance(value, list):
        raise IntegrityError("Lean export declarations must be an array")
    declarations: dict[str, dict[str, Any]] = {}
    for index, raw in enumerate(value):
        if not isinstance(raw, dict):
            raise IntegrityError(f"Lean export declaration {index} must be an object")
        row = _json_copy(raw, f"Lean export declaration {index}")
        name = _declaration_name(row, f"Lean export declaration {index}")
        if name in declarations:
            raise IntegrityError(f"Lean export has duplicate declaration {name!r}")
        _required_string(row.get("kind"), f"Lean export declaration {name}.kind")
        if "type" not in row:
            raise IntegrityError(f"Lean export declaration {name} has no elaborated type")
        for field in ("axioms", "premises"):
            if not isinstance(row.get(field), list):
                raise IntegrityError(f"Lean export declaration {name}.{field} must be an array")
        dependencies = row.get("dependencies")
        if not isinstance(dependencies, dict):
            raise IntegrityError(f"Lean export declaration {name}.dependencies must be an object")
        for field in ("type", "body", "semantic", "owned"):
            values = dependencies.get(field)
            if not isinstance(values, list) or not all(isinstance(item, str) and item for item in values):
                raise IntegrityError(
                    f"Lean export declaration {name}.dependencies.{field} must be an array of names"
                )
        declarations[name] = row
    module_modes = {
        row.get("module"): row.get("is_module", False)
        for row in export.get("modules", []) if isinstance(row, dict)
    }
    for name, row in declarations.items():
        if module_modes.get(row.get("home_module")):
            for field in ("exported", "exposed_body", "meta"):
                if not isinstance(row.get(field), bool):
                    raise IntegrityError(f"Lean export declaration {name} lacks boolean {field}")
            if row["kind"] == "thm":
                if not isinstance(row.get("proof_term_hash"), str) or not row["proof_term_hash"].isdecimal():
                    raise IntegrityError(f"Lean export theorem {name} has no private proof body")
                dependencies = row.get("proof_dependencies")
                if not isinstance(dependencies, list) or not all(isinstance(item, str) and item for item in dependencies):
                    raise IntegrityError(f"Lean export theorem {name} has malformed proof dependencies")
    return declarations

def primitive_interface_ownership_violations(
    declarations: Mapping[str, Mapping[str, Any]],
) -> list[str]:
    """Require elaborated primitive declarations to have their lower-layer homes."""
    violations = []
    for name, expected in sorted(_PRIMITIVE_INTERFACE_OWNERS.items()):
        row = declarations.get(name)
        if row is None:
            continue
        actual = _required_string(row.get("home_module"), f"primitive interface {name}.home_module")
        if actual != expected:
            violations.append(
                f"primitive interface {name} is owned by {actual}, expected {expected}"
            )
    return violations


def primitive_dependency_violations(export: Mapping[str, Any]) -> list[str]:
    """Check real transitive module paths for the primitive boundary."""
    return check_import_graph(export, primitive_dependency_policy())


def primitive_boundary_violations(
    export: Mapping[str, Any], declarations: Mapping[str, Mapping[str, Any]]
) -> list[str]:
    """Combine actual declaration ownership with elaborated import-path checks."""
    return sorted([
        *primitive_interface_ownership_violations(declarations),
        *primitive_dependency_violations(export),
    ])


def _normalise_allowed_axioms(
    catalog: Mapping[str, Any], declarations: Mapping[str, Mapping[str, Any]]
) -> dict[str, Any]:
    if "allowed_axioms" not in catalog:
        observed: set[str] = set()
        for declaration in declarations.values():
            axioms = declaration["axioms"]
            if not all(isinstance(item, str) and item for item in axioms):
                raise IntegrityError(
                    f"declaration {declaration['name_text']} has malformed observed axioms"
                )
            observed.update(axioms)
        return {"global": sorted(observed), "claims": []}
    value = catalog["allowed_axioms"]
    if not isinstance(value, dict) or set(value) != {"global", "claims"}:
        raise IntegrityError("catalog.allowed_axioms must be {global: [...], claims: {...}}")
    global_axioms = value["global"]
    claims = value["claims"]
    if not isinstance(global_axioms, list) or not all(isinstance(item, str) and item for item in global_axioms):
        raise IntegrityError("catalog.allowed_axioms.global must be an array of non-empty names")
    if len(global_axioms) != len(set(global_axioms)):
        raise IntegrityError("catalog.allowed_axioms.global has duplicate names")
    if not isinstance(claims, dict):
        raise IntegrityError("catalog.allowed_axioms.claims must be an object")
    claim_rows: list[dict[str, Any]] = []
    for claim, allowed in claims.items():
        claim_id = _required_string(claim, "catalog.allowed_axioms.claims key")
        if not isinstance(allowed, list) or not all(isinstance(item, str) and item for item in allowed):
            raise IntegrityError(f"catalog.allowed_axioms.claims.{claim_id} must be an array of names")
        if len(allowed) != len(set(allowed)):
            raise IntegrityError(f"catalog.allowed_axioms.claims.{claim_id} has duplicate names")
        claim_rows.append({"claim": claim_id, "axioms": sorted(allowed)})
    return {"global": sorted(global_axioms), "claims": sorted(claim_rows, key=lambda row: row["claim"])}


def _allowed_for_claim(allowed: Mapping[str, Any], claim_id: str) -> set[str]:
    for row in allowed["claims"]:
        if row["claim"] == claim_id:
            return set(allowed["global"]) | set(row["axioms"])
    return set(allowed["global"])


def _declaration_local_digest(declaration: Mapping[str, Any]) -> str:
    """Hash a declaration's semantic material, deliberately excluding theorem proofs."""
    body = declaration.get("body")
    payload: dict[str, Any] = {
        "name": declaration["name_text"],
        "kind": declaration["kind"],
        "type": declaration["type"],
    }
    if declaration["kind"] in {"defn", "opaque"}:
        if body is None:
            raise IntegrityError(f"semantic declaration {declaration['name_text']} has no body")
        payload["body"] = body
    return digest(payload)


def _semantic_definition_rows(declarations: Mapping[str, Mapping[str, Any]]) -> list[dict[str, Any]]:
    local = {name: _declaration_local_digest(row) for name, row in declarations.items()}
    result: list[dict[str, Any]] = []
    for name, declaration in sorted(declarations.items()):
        if declaration["kind"] not in {"defn", "opaque"}:
            continue
        if declaration.get("body") is None:
            continue
        closure: set[str] = set()
        seen = {name}
        todo: deque[str] = deque(declaration["dependencies"]["owned"])
        while todo:
            dependency = todo.popleft()
            if dependency in seen:
                continue
            seen.add(dependency)
            if dependency not in declarations:
                raise IntegrityError(
                    f"Lean export declaration {name} names missing owned dependency {dependency}"
                )
            closure.add(dependency)
            todo.extend(declarations[dependency]["dependencies"]["owned"])
        transitive = [
            {"name": dependency, "local_digest": local[dependency]}
            for dependency in sorted(closure)
        ]
        result.append(
            {
                "name": name,
                "kind": declaration["kind"],
                "local_digest": local[name],
                "semantic_digest": digest(
                    {
                        "local_digest": local[name],
                        "transitive_owned_dependencies": transitive,
                    }
                ),
            }
        )
    return result


def _require_references(
    rule: Mapping[str, Any],
    field: str,
    declarations: Mapping[str, Mapping[str, Any]],
    violations: list[str],
) -> list[str]:
    values = rule.get(field)
    if not isinstance(values, list) or not all(isinstance(value, str) and value for value in values):
        raise IntegrityError(f"rule {rule['id']}.{field} must be an array of declaration names")
    if len(values) != len(set(values)):
        raise IntegrityError(f"rule {rule['id']}.{field} has duplicate declaration names")
    for declaration in values:
        if declaration not in declarations:
            violations.append(f"rule {rule['id']} references missing {field} declaration {declaration}")
    return sorted(values)


_CLAIM_FIELDS = ("rule", "declaration", "kind", "scope")


def _registrations(rules: Sequence[Mapping[str, Any]]) -> dict[str, dict[str, Any]]:
    claims: dict[str, dict[str, Any]] = {}
    for rule in rules:
        raw_claims = rule.get("claims")
        if not isinstance(raw_claims, list):
            raise IntegrityError(f"rule {rule['id']}.claims must be an array")
        for index, row in enumerate(raw_claims):
            if not isinstance(row, dict):
                raise IntegrityError(f"rule {rule['id']}.claims[{index}] must be an object")
            claim_id = _required_string(row.get("id"), f"rule {rule['id']} claim id")
            if claim_id in claims:
                raise IntegrityError(f"claims have duplicate id {claim_id!r}")
            for field in ("declaration", "kind", "scope"):
                _required_string(row.get(field), f"claim {claim_id}.{field}")
            claims[claim_id] = {**row, "rule": rule["id"]}
    return claims


def _claim_rows(
    rules: Sequence[Mapping[str, Any]],
    declarations: Mapping[str, Mapping[str, Any]],
    allowed_axioms: Mapping[str, Any],
    violations: list[str],
) -> list[dict[str, Any]]:
    claims: list[dict[str, Any]] = []
    registrations = _registrations(rules)
    for claim_id in sorted(registrations):
        registration = registrations[claim_id]
        declaration_name = registration["declaration"]
        declaration = declarations.get(declaration_name)
        if declaration is None:
            violations.append(f"claim {claim_id} references missing declaration {declaration_name}")
            continue
        if declaration["kind"] != "thm":
            violations.append(
                f"claim {claim_id} declaration {declaration_name} is {declaration['kind']}, not thm"
            )
        if declaration.get("exported") is False or declaration.get("meta") is True:
            violations.append(f"claim {claim_id} requires a public runtime-phase theorem: {declaration_name}")
        actual_axioms = sorted(declaration["axioms"])
        allowed = _allowed_for_claim(allowed_axioms, claim_id)
        unexpected = sorted(set(actual_axioms) - allowed)
        if unexpected:
            violations.append(
                f"claim {claim_id} uses unallowed axioms: {', '.join(unexpected)}"
            )
        claims.append({
            **{field: registration[field] for field in _CLAIM_FIELDS},
            "id": claim_id,
            "statement": declaration["type"],
            "premises": declaration["premises"],
            "statement_dependencies": declaration["dependencies"]["type"],
            "axioms": actual_axioms,
        })
    return claims

def _theorem_role_dependency_violations(
    rows: Any, claims: Sequence[Mapping[str, Any]]
) -> list[str]:
    """Require each declared role endpoint to occur in its elaborated statement."""
    if not isinstance(rows, list):
        raise IntegrityError("catalog.theorem_roles must be an array")
    claim_dependencies = {
        claim["id"]: set(claim["statement_dependencies"])
        for claim in claims
    }
    violations: list[str] = []
    for index, row in enumerate(rows):
        if not isinstance(row, Mapping):
            raise IntegrityError(f"catalog.theorem_roles[{index}] must be an object")
        claim_id = _required_string(row.get("claim"), f"catalog.theorem_roles[{index}].claim")
        dependencies = claim_dependencies.get(claim_id)
        if dependencies is None:
            violations.append(f"theorem role {index} references unavailable claim {claim_id}")
            continue
        for field in ("source_predicates", "executable_predicates"):
            endpoints = row.get(field)
            if not isinstance(endpoints, list) or not all(isinstance(endpoint, str) for endpoint in endpoints):
                raise IntegrityError(f"catalog.theorem_roles[{index}].{field} must be an array of names")
            for endpoint in endpoints:
                if endpoint not in dependencies:
                    violations.append(
                        f"theorem role {index} endpoint {endpoint} is absent from elaborated "
                        f"statement for {claim_id}"
                    )
    return sorted(violations)


def _normalise_import_policy(catalog: Mapping[str, Any]) -> dict[str, Any]:
    policy = catalog.get("import_policy", {"forbidden": []})
    if not isinstance(policy, dict) or set(policy) != {"forbidden"}:
        raise IntegrityError("catalog.import_policy must be {forbidden: [...]}")
    raw_rows = policy["forbidden"]
    if not isinstance(raw_rows, list):
        raise IntegrityError("catalog.import_policy.forbidden must be an array")
    rows: list[dict[str, str]] = []
    ids: set[str] = set()
    for index, raw_row in enumerate(raw_rows):
        if not isinstance(raw_row, dict) or set(raw_row) != {"id", "from_prefix", "to_prefix"}:
            raise IntegrityError(
                "catalog.import_policy.forbidden "
                f"entry {index} must be {{id, from_prefix, to_prefix}}"
            )
        row = {
            field: _required_string(raw_row[field], f"catalog.import_policy.forbidden[{index}].{field}")
            for field in ("id", "from_prefix", "to_prefix")
        }
        if row["id"] in ids:
            raise IntegrityError(f"catalog.import_policy.forbidden has duplicate id {row['id']!r}")
        ids.add(row["id"])
        rows.append(row)
    return {"forbidden": sorted(rows, key=lambda row: row["id"])}


# These concrete APIs package computation with correctness proofs. Only paths
# through the indicated pure entry points may carry proofs into their workers.
_HISTORY_LOCAL_STATE = frozenset({"Zcash.Validation.Historical.LocalStateExec"})
_HISTORY_RECOVERY_APIS = _HISTORY_LOCAL_STATE | {
    "Zcash.Validation.Historical.ConcretePedersen",
    "Zcash.Validation.Historical.RecoveryKeys",
    "Zcash.Validation.Historical.RecoveryLocal",
}
_HISTORY_SIGNATURE_APIS = _HISTORY_RECOVERY_APIS | {
    "Zcash.Validation.Historical.RedPallas.Route", "Zcash.Validation.Historical.Pallas.Plan",
    "Zcash.Validation.Historical.ConcreteSinsemilla",
}
# Branch validation uses the proof-carrying RedJubjub primitive, not the
# original-block correspondence proofs. Keep every other generic layer rule
# in place, even for paths through this primitive.
_SAPLING_SIGNATURE = frozenset({"Zcash.Primitives.RedJubjub"})
# Full-local Action execution reaches the same Pallas wire codec via the
# RedPallas verifier. Its own entry below restricts it to Pallas.Concrete;
# neither SDK readback nor historical correspondence proofs are admitted.
_ACTION_CODEC = frozenset({"Zcash.Validation.Historical.Pallas.Realization", "Zcash.Primitives.RedPallas.Exec"})
_SAPLING_SIGNATURE_USERS = {
    "Zcash.Exec",
    "Zcash.Chain.Historical.BranchExec", "Zcash.Chain.Historical.SelectionExec",
    "Zcash.Chain.Historical.SproutExec", "Zcash.Chain.Historical.ScriptLocalExec",
    "Zcash.Chain.Historical.Witness.ObserverExec",
}
_SIGNATURE_CODEC_PROOFS = {
    "Zcash.Encoding.Words.Proofs", "Zcash.Encoding.Fields.Proofs",
    "Zcash.Encoding.Fields.CompositionProofs", "Zcash.Encoding.Fields.LocalityProofs",
    "Zcash.Primitives.Blake2b512.Proofs", "Zcash.Primitives.Blake2b.Proofs",
    "Zcash.Primitives.Blake2b.CompressionProofs",
}
_HISTORY_WIRE_APIS = frozenset({
    "Zcash.Runtime.Historical.NoteTree", "Zcash.Runtime.Historical.SaplingTree",
    "Zcash.Primitives.Sha256.Batch.Concrete",
})
_SPROUT_SETUP_APIS = frozenset({
    "Zcash.Pools.Sprout.Circuit.HistoricalSetupCertificate",
    "Zcash.Pools.Sapling.Circuit.BellmanSetupBasis",
})
# Despite its name, this module loads selected keys and reports observations.
# It is not a proof entry: its imports still undergo the regular traversal.
_HISTORY_PROOF_TRANSPORT = "Zcash.Runtime.Historical.JoinSplitProofs"

# New concrete entries authorize exact proof-bearing paths, not their entire
# import closure. Every edge after entry must be listed, including intermediate
# codecs, so a new path to even a previously admitted proof is still checked.
_CONCRETE_PROOF_EDGES = {
    # Sized tree-wire requests and checked byte/field codecs.
    "Runtime.Historical.NoteTree": {"Encoding.Fields.Proofs"},
    "Runtime.Historical.SaplingTree": {"Encoding.Fields.Proofs", "Runtime.Historical.NoteTree"},
    "Encoding.Fields.Proofs": {"Accounting.ArithmeticProofs"},
    "Encoding.Fields.CompositionProofs": {"Encoding.Fields.Proofs"},
    "Encoding.Fields.LocalityProofs": {"Encoding.Fields.CompositionProofs"},
    "Encoding.Words.Proofs": {"Encoding.Fields.LocalityProofs"},
    "Primitives.Sha256.Batch.Concrete": {"Primitives.Sha256.Batch.Proofs", "Primitives.Sha256.Proofs"},
    # Orchard note recovery and the concrete Sinsemilla exchange.
    "Pools.Orchard.Recovery.Local": {
        "Pools.Orchard.Recovery.Aead", "Pools.Orchard.Recovery.Commitment", "Pools.Orchard.Recovery.Keys",
    },
    "Pools.Orchard.Recovery.Aead": {"Pools.Orchard.Recovery.Keys"},
    "Pools.Orchard.Recovery.Commitment": {
        "Pools.Orchard.Recovery.CommitmentDiversify", "Pools.Orchard.Recovery.Keys", "Primitives.Sinsemilla.Concrete",
    },
    "Pools.Orchard.Recovery.CommitmentDiversify": {
        "Pools.Orchard.Recovery.KeyAgreement", "Primitives.Pallas.GroupHash.Sound",
    },
    "Pools.Orchard.Recovery.Keys": {"Pools.Orchard.Recovery.KeyAgreement"},
    "Pools.Orchard.Recovery.KeyAgreement": {"Primitives.Pallas.Concrete"},
    "Pools.Orchard.NoteTree.CompressionProofs": {"Encoding.Words.Proofs"},
    "Primitives.Sinsemilla.Concrete": {
        "Pools.Orchard.NoteTree.CompressionProofs", "Primitives.Pallas.Generators", "Primitives.Sinsemilla.Kernel",
    },
    "Primitives.Sinsemilla.Kernel": {"Primitives.Pallas.Concrete"},
    "Primitives.Pallas.Concrete": {"Primitives.Pallas.Decode"},
    "Primitives.Pallas.Decode": {"Primitives.Pallas.Wire"},
    "Primitives.Pallas.Wire": {"Encoding.Words.Proofs"},
    "Primitives.Pallas.Generators": {"Primitives.Pallas.Concrete"},
    "Primitives.Pallas.GroupHash": {"Primitives.Pallas.Decode", "Primitives.Pallas.GroupHash.XMD"},
    "Primitives.Pallas.GroupHash.Certificate": {"Primitives.Pallas.Generators", "Primitives.Pallas.GroupHash"},
    "Primitives.Pallas.GroupHash.Sound": {"Primitives.Pallas.GroupHash.Certificate"},
    "Primitives.Pallas.GroupHash.XMD": {"Primitives.Blake2b512.Proofs"},
    "Primitives.Blake2b512.Proofs": {"Primitives.Blake2b.Proofs"},
    "Primitives.Blake2b.Proofs": {"Primitives.Blake2b.CompressionProofs"},
    # Concrete Sapling tree compression for mixed-block execution.
    "Pools.Sapling.Recovery.Pedersen": {"Primitives.Pedersen.Protocol"},
    "Primitives.Pedersen.Protocol": {
        "Pools.Sapling.NoteTree.CompressionProofs", "Pools.Sapling.Statement.ProtocolBases",
        "Primitives.Pedersen.FixedWindows",
    },
    "Pools.Sapling.NoteTree.CompressionProofs": {"Encoding.Words.Proofs", "Pools.Sapling.Statement.Proofs"},
    "Pools.Sapling.Statement.ProtocolBases": {"Primitives.Blake2s256.Proofs", "Primitives.Jubjub.GroupHash.Generators"},
    "Pools.Sapling.Statement.JubjubCodec": {"Encoding.Words.Proofs"},
    "Pools.Sapling.Statement.JubjubOrder": {"Pools.Sapling.Statement.JubjubCodec"},
    "Primitives.Pedersen.FixedWindows": {"Primitives.Pedersen.Proofs"},
    "Primitives.Pedersen.Proofs": {"Pools.Sapling.Statement.JubjubOrder"},
    "Primitives.Blake2s256.Proofs": {"Primitives.Blake2s256.Compression.Proofs"},
    "Primitives.Jubjub.GroupHash": {"Pools.Sapling.Statement.JubjubOrder", "Primitives.Blake2s256.Proofs"},
    "Primitives.Jubjub.GroupHash.Generators": {
        "Encoding.Fields.Proofs", "Pools.Sapling.Statement.JubjubCodec", "Primitives.Jubjub.GroupHash",
        "Primitives.Jubjub.GroupHash.SignatureBases",
    },
    "Primitives.Jubjub.GroupHash.SignatureBases": {"Pools.Sapling.Statement.JubjubCodec", "Primitives.Jubjub.GroupHash"},
    # The circuit path's hash encoding, not the JoinSplit source proof fan-in.
    "Pools.Sprout.Circuit.HashModel": {
        "Pools.Sprout.NoteTree.CompressionProofs", "Pools.Sprout.Statement.Opening", "Primitives.Sha256.Proofs",
    },
    "Pools.Sprout.NoteTree.CompressionProofs": {"Encoding.Words.Proofs"},
    "Pools.Sprout.Statement.Opening": {"Encoding.Words.Proofs"},
    # Offline file certificates and Bellman basis checks, not the loader's
    # separate witness construction and selected-equation layer.
    "Pools.Sprout.Circuit.HistoricalSetupCertificate": {
        "Pools.Sapling.Circuit.BellmanSetupPhase2", "Pools.Sprout.Circuit.HistoricalSetup",
    },
    "Pools.Sprout.Circuit.HistoricalSetup": {
        "Pools.Sapling.Circuit.BellmanParameters", "Pools.Sprout.Circuit.Artifact",
        "Primitives.Groth16.SaplingCeremonyWire", "Primitives.Groth16.Sprout", "Primitives.Sha256.Proofs",
    },
    "Pools.Sprout.Circuit.Artifact": {"Pools.Sapling.Circuit.ArtifactWire"},
    "Pools.Sapling.Circuit.ArtifactWire": {"Encoding.Fields.Proofs"},
    "Pools.Sapling.Circuit.BellmanSetupPhase2": {
        "Pools.Sapling.Circuit.BellmanSetupCore", "Pools.Sapling.Circuit.BellmanSetupTranscript",
        "Primitives.Groth16.SaplingCeremonyWire",
    },
    "Pools.Sapling.Circuit.BellmanSetupCore": {
        "Pools.Sapling.Circuit.BellmanSetupQueries", "Pools.Sapling.Circuit.BellmanSetupUpdate",
    },
    "Pools.Sapling.Circuit.BellmanSetupQueries": {"Pools.Sapling.Circuit.BellmanParameters"},
    "Pools.Sapling.Circuit.BellmanSetupTranscript": {
        "Pools.Sapling.Circuit.BellmanSetupUpdate", "Primitives.Blake2b512.Proofs",
    },
    "Pools.Sapling.Circuit.BellmanSetupUpdate": {"Pools.Sapling.Circuit.BellmanSetupBasis"},
    "Pools.Sapling.Circuit.BellmanSetupBasis": {"Pools.Sapling.Circuit.BellmanSetupPairing"},
    "Pools.Sapling.Circuit.BellmanSetupPairing": {
        "Pools.Sapling.Circuit.BellmanParameters", "Primitives.Groth16.SetupKeyChecks",
    },
    "Pools.Sapling.Circuit.BellmanParameters": {
        "Primitives.Groth16.ParameterWire", "Primitives.Groth16.Verifier.AccumulatorProofs",
    },
    "Primitives.Groth16.SaplingCeremonyWire": {"Primitives.Groth16.ParameterWire"},
    "Primitives.Groth16.ParameterWire": {"Primitives.Groth16.CodecProofs"},
    "Primitives.Groth16.SetupKeyChecks": {"Primitives.Groth16.CodecProofs"},
    "Primitives.Groth16.Sprout": {"Primitives.Groth16.Verifier"},
    "Primitives.Groth16.Verifier": {
        "Primitives.BLS12381.Proofs", "Primitives.Groth16.CodecProofs", "Primitives.Groth16.Verifier.Equation",
    },
    "Primitives.Groth16.Verifier.Equation": {"Primitives.Groth16.Verifier.AccumulatorProofs"},
}
_CONCRETE_PROOF_EDGES = {
    "Zcash." + parent: frozenset("Zcash." + child for child in children)
    for parent, children in _CONCRETE_PROOF_EDGES.items()
}
# Only these *entries* are edge-checked. A codec that occurs inside an
# edge-checked chain remains an independent API for its own direct workers.
_SCOPED_PROOF_ENTRIES = _HISTORY_WIRE_APIS | _SPROUT_SETUP_APIS | {
    "Zcash.Pools.Orchard.Recovery.Local", "Zcash.Pools.Sapling.Recovery.Pedersen",
    "Zcash.Primitives.Sinsemilla.Concrete", "Zcash.Pools.Sprout.Circuit.HashModel",
}
_PALLAS_PROOF_CONSUMERS = {
    **dict.fromkeys(_SAPLING_SIGNATURE_USERS, _SAPLING_SIGNATURE | _ACTION_CODEC),
    # The receipt-free dispatcher may cross into a concrete producer, but
    # neither workers nor the dispatcher may otherwise import its proofs.
    "Zcash.Validation.Historical.LocalStateExec": {
        "Zcash.Validation.Historical.LocalTrees",
        "Zcash.Validation.Historical.LocalSaplingRecovery",
        "Zcash.Validation.Historical.LocalIronwoodRecovery",
        "Zcash.Pools.Orchard.Recovery.Local",
    },
    "Zcash.Pools.Orchard.Recovery.LocalExec": {"Zcash.Pools.Orchard.Recovery.Local"},
    "Zcash.Runtime.Historical.MixedBlockMain": _HISTORY_LOCAL_STATE | _HISTORY_WIRE_APIS | {
        "Zcash.Pools.Sapling.Recovery.Pedersen", "Zcash.Primitives.Sinsemilla.Concrete",
    },
    "Zcash.Runtime.Historical.BranchMain": (
        _HISTORY_LOCAL_STATE | _SAPLING_SIGNATURE | _ACTION_CODEC | _HISTORY_WIRE_APIS |
        {"Zcash.Validation.Historical.ConcretePedersen", "Zcash.Validation.Historical.SinsemillaExchange"}
    ),
    "Zcash.Runtime.Historical.PedersenBranch": (
        _HISTORY_RECOVERY_APIS | _SAPLING_SIGNATURE | _ACTION_CODEC | _HISTORY_WIRE_APIS |
        {"Zcash.Validation.Historical.SinsemillaExchange"}
    ),
    # The canonical point codec carries its word and field readback proofs.
    "Zcash.Primitives.RedPallas.Exec": {"Zcash.Primitives.Pallas.Concrete"},
    # Replay decodes compressed points via the proved Pallas wire codec.
    "Zcash.Runtime.Ironwood.Main": {"Zcash.Primitives.Pallas.Decode"},
    "Zcash.Runtime.Pallas.Arithmetic": {"Zcash.Validation.Historical.Pallas.Realization"},
    "Zcash.Runtime.Pallas.GroupHash": {"Zcash.Primitives.Pallas.GroupHash", "Zcash.Primitives.Pallas.Generators"},
    "Zcash.Runtime.Historical.Pallas.Main": {
        "Zcash.Validation.Historical.Pallas", "Zcash.Validation.Historical.Pallas.Plan",
    },
    "Zcash.Runtime.Historical.RedPallas.Main": _HISTORY_SIGNATURE_APIS | _HISTORY_WIRE_APIS | {
        "Zcash.Primitives.Sinsemilla.Concrete",
    },
    "Zcash.Runtime.Historical.RedJubjub.Main": (
        _HISTORY_SIGNATURE_APIS | _SAPLING_SIGNATURE | _ACTION_CODEC | _HISTORY_WIRE_APIS |
        {"Zcash.Validation.Historical.RedJubjub.Route", "Zcash.Primitives.Sinsemilla.Concrete"}
    ),
    "Zcash.Pools.Sprout.Circuit.PathExec": {"Zcash.Pools.Sprout.Circuit.HashModel"},
    "Zcash.Pools.Sprout.Circuit.HistoricalSetupMain": _SPROUT_SETUP_APIS,
    "Zcash.Pools.Sprout.Circuit.HistoricalSetupReference": _SPROUT_SETUP_APIS,
}


# These two gadget contracts quantify over an already compiled circuit's
# Lookup/Build, not the public transaction specification. Their only imports
# are the selected witness projection and layout stability laws. A rule or
# ordinary operation registering either one still has to pass Zcash.Spec.
_CIRCUIT_REALIZATIONS = {
    "Zcash.Pools.Sprout.Circuit.JoinSplitOldSpec",
    "Zcash.Pools.Sprout.Circuit.JoinSplitNewSpec",
}
_CIRCUIT_INTERFACES = {
    "Zcash.Pools.Sprout.Circuit.Projection",
    "Zcash.Pools.Sprout.Circuit.LayoutProofs",
}


def _facade_module(name: str) -> bool:
    # The authorization and state proofs are clients of the same workers as
    # the public facade. Ordinary validation code must not reach these clients.
    return _matches_prefix("Zcash.Validator.Historical", name) or name in {
        "Zcash.Validation.Historical.ActionFailureOrder",
        "Zcash.Validation.Historical.AuthorizationFieldFailure",
        "Zcash.Validation.Historical.LocalOriginalFailuresState",
    }


def _check_facade_edges(export: Mapping[str, Any], violations: list[str]) -> None:
    if __package__:
        from .public_consumer import FACADE_RUNTIME_ENTRIES
    else:
        from public_consumer import FACADE_RUNTIME_ENTRIES
    for row in export["modules"]:
        source = row["module"]
        if source in _CIRCUIT_REALIZATIONS:
            entries = {(edge["module"], edge.get("meta", False), edge.get("exported", True),
                        edge.get("import_all", False)) for edge in row["imports"] if edge["module"] != "Init"}
            if entries != {(name, False, True, False) for name in _CIRCUIT_INTERFACES}:
                violations.append(f"unexpected circuit projection imports for {source}")
        if not _facade_module(source):
            continue
        for edge in row["imports"]:
            target = edge["module"]
            if _matches_prefix("Zcash.Runtime", target):
                crossing = (source, target, edge.get("meta", False), edge.get("exported", True),
                            edge.get("import_all", False))
                if crossing not in FACADE_RUNTIME_ENTRIES:
                    violations.append(f"unreviewed facade crossing: {crossing}")


def selected_import_policy(modules: Sequence[str], applications: Sequence[str]) -> dict[str, Any]:
    """Describe the public pure surface and the owned executable layers."""
    execs = sorted(set(applications) | {name for name in modules
                   if name == "Zcash.Exec" or name.endswith(("Exec", ".Finalize"))})
    proofs = [name for name in modules if name == "Zcash.Proofs" or name.endswith("Proofs")]
    pure = [name for name in modules if name.startswith("Zcash.")
            and not _matches_prefix("Zcash.Runtime", name) and not _facade_module(name)]
    pairs = {(name, "Zcash.Runtime") for name in pure}
    pairs |= {(name, theorem) for name in execs for theorem in proofs
              # Constructive termination/arithmetic helpers are below the checkers.
              if theorem != "Zcash.Accounting.ArithmeticProofs" and
              (name not in _PALLAS_PROOF_CONSUMERS or
               (name in _SAPLING_SIGNATURE_USERS and theorem not in _SIGNATURE_CODEC_PROOFS))}
    pairs.update((name, "Tests") for name in PHYSICAL_PREFIXES)
    pairs.update((name, "Zcash") for name in PORT_PREFIXES)
    if "Zcash.Primitives.Ironwood" in modules:
        # Keep the existing umbrella and focused wire/hash surfaces independent
        # of the formal verifier, its certificates and the imported proof port.
        # BranchExec carries the original Action input, occurrence inventory
        # and finisher, never the deployed checker. Admit those exact leaves,
        # not arbitrary descendants of a shared Ironwood namespace.
        light = {"Zcash.Primitives.Ironwood.Input", "Zcash.Validation.Historical.Ironwood.Input",
                 "Zcash.Validation.Historical.Ironwood.LocalAuthorization",
                 "Zcash.Validation.Historical.Ironwood.LocalFinish"}
        roots = ("Zcash.Primitives.Ironwood", "Zcash.Validation.Historical.Ironwood")
        heavy = {m for m in modules if m not in light and any(_matches_prefix(r, m) for r in roots)}
        for source in ("Zcash.Spec", "Zcash.Exec", "Zcash.Proofs", "Zcash.Hash", "Zcash.Bytes", "Zcash.Transaction"):
            targets = {"Ironwood", "Clean", "Zcash.Chain.Historical.Ironwood"}
            if source in ("Zcash.Exec", "Zcash.Proofs"):
                targets.update(heavy.difference(roots))
            else:
                targets.update(roots)
            pairs.update((source, target) for target in targets)
        # Only the two pure adapter/checker leaves may reach the comparator.
        # In particular, not LocalDecision, the finisher or any installation.
        adapter = "Zcash.Validation.Historical.Ironwood."
        allowed = {adapter + "Replay", adapter + "Local"}
        comparator = "Zcash.Runtime.Ironwood.Main"
        pairs.update((comparator, mod) for mod in modules if mod.startswith(adapter) and mod not in allowed)
        pairs.update((comparator, target) for target in (
            "Zcash.Chain.Historical.Ironwood", "Zcash.Experimental.NU8.Acceptance.Ironwood"))
    return {
        "forbidden": [
            *primitive_dependency_policy()["forbidden"],
            *[
                {"id": f"layer:{left}->{right}", "from_prefix": left, "to_prefix": right}
                for left, right in sorted(pairs)
            ],
        ],
        "specification": {
            "public": "Zcash.Spec",
            "conventional": sorted(name for name in modules
                                   if name.endswith("Spec") and name not in _CIRCUIT_REALIZATIONS),
            "forbidden": ["Zcash.Runtime", *execs],
        },
    }


def _registered_specification_policy(policy: dict, rules: Sequence[Mapping[str, Any]],
                                     operations: Sequence[Mapping[str, Any]],
                                     declarations: Mapping[str, Mapping[str, Any]], export: Mapping[str, Any],
                                     violations: list[str]) -> dict:
    specification = policy["specification"]
    graph = _module_graph(export, public_only=True)
    public = specification["public"]
    reachable = {public}
    pending = [public]
    while pending:
        for child in graph.get(pending.pop(), ()):
            if child not in reachable:
                reachable.add(child)
                pending.append(child)
    owners = set(specification["conventional"]) | {public}
    names = {name for rule in rules for name in rule["spec"]}
    # Operation owners may describe applications of an independently
    # registered rule, e.g. a handle or a worker itinerary. Pin those owners
    # to the declared implementation module, never infer an exception from
    # a failed reachability check or from a Runtime.* declaration name.
    rules_by_id = {rule["id"]: rule for rule in rules}
    for operation in operations:
        definition = operation.get("definition")
        if not definition:
            continue
        name = definition["declaration"]
        if "application_module" not in definition:
            names.add(name)
            continue
        home = _required_string(definition["application_module"], "application_module")
        if not rules_by_id.get(operation.get("rule"), {}).get("spec"):
            violations.append(f"application {operation['id']} lacks a source rule specification")
        declaration = declarations.get(name)
        if declaration is not None:
            if declaration.get("home_module") != home or home not in graph:
                violations.append(f"application {name} is not owned by {home}")
            if declaration.get("exported") is False or declaration.get("meta") is True:
                violations.append(f"application {name} is not a public runtime-phase declaration")
    _check_facade_edges(export, violations)
    for name in sorted(names & declarations.keys()):
        home = _required_string(declarations[name].get("home_module"), f"specification {name}.home_module")
        owners.add(home)
        if home not in reachable:
            violations.append(f"registered specification {name} in {home} is not reachable from {public}")
        declaration = declarations[name]
        if declaration.get("exported") is False:
            violations.append(f"registered specification {name} in {home} is not publicly exported")
        if declaration.get("meta") is True:
            violations.append(f"registered specification {name} in {home} is meta-only")
    additional = []
    for owner in sorted(owners):
        for target in specification["forbidden"]:
            if _matches_prefix(target, owner):
                violations.append(f"specification owner {owner} is in executable/transport layer {target}")
            else:
                additional.append({"id": f"spec:{owner}->{target}", "from_prefix": owner, "to_prefix": target})
    return {"forbidden": [*policy["forbidden"], *additional]}


def _module_graph(export: Mapping[str, Any], *, public_only: bool = False) -> dict[str, list[str]]:
    raw_modules = export.get("modules")
    if not isinstance(raw_modules, list):
        raise IntegrityError("Lean export modules must be an array")
    graph: dict[str, list[str]] = {}
    for index, raw_module in enumerate(raw_modules):
        if not isinstance(raw_module, dict):
            raise IntegrityError(f"Lean export module {index} must be an object")
        module = _required_string(raw_module.get("module"), f"Lean export module {index}.module")
        if module in graph:
            raise IntegrityError(f"Lean export has duplicate module {module!r}")
        imports = raw_module.get("imports")
        if not isinstance(imports, list):
            raise IntegrityError(f"Lean export module {module}.imports must be an array")
        module_mode = raw_module.get("is_module", False)
        if not isinstance(module_mode, bool):
            raise IntegrityError(f"Lean export module {module}.is_module must be boolean")
        names: list[str] = []
        for imported in imports:
            if not isinstance(imported, dict):
                raise IntegrityError(f"Lean export module {module} has malformed import")
            target = _required_string(imported.get("module"), f"Lean import of {module}")
            for field in ("exported", "meta", "import_all"):
                if field in imported and not isinstance(imported[field], bool):
                    raise IntegrityError(f"Lean import of {module}.{field} must be boolean")
                if module_mode and field not in imported:
                    raise IntegrityError(f"Lean import of {module} lacks {field}")
            if not public_only or (imported.get("exported", True) and not imported.get("meta", False)):
                names.append(target)
        graph[module] = sorted(set(names))
    return graph


# Startup, JoinSplit, circuit packing and file setup are proof-carrying
# APIs. E.g. LocalStartup also proves initializeLocal_source, while
# LocalGroth16 consumes groth16Scalars from PackingProofs. A module-name
# exception here would admit an arbitrary proof dependency behind the API.
# Instead bind (1) every edge on *any* path to a proof, including private
# and meta edges; (2) the concrete non-theorem references across that cut.
# The explicit ingress pairs below still have to match. Neither an unpinned
# worker nor a different path to an already reviewed proof can use them.
_MIXED_PROOF_SURFACES = {
    "Zcash.Pools.Sprout.Circuit.HistoricalSetupMain":
        "63c3d628c76d8cf9f69702824d5bee3582b5bfc2fb7c6c9c37b24f3884f84802",
    "Zcash.Pools.Sprout.Circuit.HistoricalSetupReference":
        "5bbcf4a8f1b455c6a6230e8472e07a1d73af768357c714f25dfce4a950f523c6",
    "Zcash.Pools.Sprout.Circuit.PathExec":
        "645262173cd80922a541afc5a6d264163fa7dfa15f9df0357b6bd0c4830c3742",
    "Zcash.Runtime.Historical.BranchMain":
        "c43c4790070bf9813be8adec284a3161cbe091893a215393f96d2093c00783ec",
    "Zcash.Runtime.Historical.MixedBlockMain":
        "eb3d983e7cf0f1e02e503636b73ad3572613576271326df0a215289962e293d0",
    "Zcash.Runtime.Historical.PedersenBranch":
        "86224f5dfa296ac67a0299c33479aab6100692a89bcbc894324efaba4ba2619f",
    "Zcash.Runtime.Historical.RedJubjub.Main":
        "bbfba5cc233c4f9a1ecb4975508317e583f32f0ab93afa0617e24518ae06c9b1",
    "Zcash.Runtime.Historical.RedPallas.Main":
        "d51dea99a85b21ad9e4ebba125e6db660489033cbb61e3494da3c4d5456a58f9",
}

_PLAN = "Zcash.Validation.Historical.JoinSplitPlan."
_CIRCUIT = "Zcash.Pools.Sprout.Circuit."
_HISTORICAL_BRIDGES = {
    (_PLAN + "LocalAuthorization", _PLAN + "SourceProofs"),
    (_PLAN + "LocalAuthorization", "Zcash.Validation.Historical.Proofs"),
    (_PLAN + "ProofSchedule", "Zcash.Validation.Historical.Proofs"),
    (_PLAN + "LocalGroth16", _PLAN + "PackingProofs"),
    (_PLAN + "LocalPhgr", _PLAN + "PackingProofs"),
    ("Zcash.Runtime.Historical.LocalStartup", "Zcash.Validation.Historical.LocalHeaderGenesisProofs"),
}
_CIRCUIT_BRIDGES = {
    ("Zcash.Pools.Sapling.Circuit.ArtifactWire", "Zcash.Encoding.Fields.Proofs"),
    ("Zcash.Pools.Sapling.Statement.JubjubCodec", "Zcash.Encoding.Words.Proofs"),
    (_CIRCUIT + "HashModel", "Zcash.Pools.Sprout.NoteTree.CompressionProofs"),
    (_CIRCUIT + "HashModel", "Zcash.Primitives.Sha256.Proofs"),
    (_CIRCUIT + "Packing", _PLAN + "BytesProofs"),
    (_CIRCUIT + "Path", _CIRCUIT + "HashProofs"),
    (_CIRCUIT + "JoinSplitSuffix", _CIRCUIT + "ProjectionProofs"),
    ("Zcash.Pools.Sprout.Statement.Opening", "Zcash.Encoding.Words.Proofs"),
    (_PLAN + "LocalGroth16", _PLAN + "PackingProofs"),
    *((_CIRCUIT + "JoinSplit" + kind, _CIRCUIT + "NoteProofs") for kind in ("Old", "New")),
    *((_CIRCUIT + "JoinSplit" + kind, _CIRCUIT + "LayoutProofs") for kind in ("Header", "OldSpec", "NewSpec")),
}


def _mixed_proof_surfaces(export, graph):
    """Reproducible review material; do not generate approvals from this in check/update."""
    roots = _MIXED_PROOF_SURFACES.keys() & graph.keys()
    if not roots or not export.get("declarations"):
        return {}
    proofs = {m for m in graph if m.startswith("Zcash.") and m.endswith("Proofs")
              and m != _HISTORY_PROOF_TRANSPORT}
    proofs.update({m for m in graph if "Proofs." in m and any(
        m.startswith(parent + ".") for parent in proofs)})
    # Reverse reachability keeps *all* alternate paths, not only a BFS tree.
    parents = {}
    for module, children in graph.items():
        for child in children:
            parents.setdefault(child, []).append(module)
    reaches = proofs.copy()
    pending = list(proofs)
    while pending:
        for parent in parents.get(pending.pop(), ()):
            if parent not in reaches:
                reaches.add(parent)
                pending.append(parent)
    imports = {row["module"]: [(e["module"], e.get("meta", False), e.get("exported", True),
                                e.get("import_all", False)) for e in row["imports"] if e["module"] in reaches]
               for row in export["modules"] if row["module"] in reaches}
    homes = {r["name_text"]: r["home_module"] for r in export["declarations"] if r.get("home_module") in proofs}
    uses = {}
    for row in export["declarations"]:
        owner = row.get("home_module")
        if owner not in reaches or owner in proofs or row["kind"] == "thm":
            continue
        for name in row["dependencies"]["owned"]:
            if name in homes:
                uses.setdefault(owner, []).append((owner, row["name_text"], homes[name], name))

    result = {}
    for root in roots:
        edges, crossings = [], []
        pending, seen = [root], {root}
        while pending:
            source = pending.pop()
            for edge in imports.get(source, ()):
                edges.append((source, *edge))
                if edge[0] not in seen:
                    seen.add(edge[0])
                    pending.append(edge[0])
        # Only a caller that can be reached without crossing a proof module
        # is on the application side. A second non-proof path counts too.
        pending, seen = [root], {root}
        while pending:
            source = pending.pop()
            crossings.extend(uses.get(source, ()))
            for child, *_ in imports.get(source, ()):
                if child not in proofs and child not in seen:
                    seen.add(child)
                    pending.append(child)
        result[root] = {"imports": sorted(edges), "uses": sorted(crossings)}
    return result


def check_import_graph(export: Mapping[str, Any], policy: Mapping[str, Any]) -> list[str]:
    """Return forbidden *real import paths*, using direct imports from Lean's .olean data."""
    graph = _module_graph(export)
    normalised = _normalise_import_policy({"import_policy": policy})
    by_source: dict[str, list[dict[str, str]]] = {}
    prefixes = {}
    for module in graph.keys() | {child for edges in graph.values() for child in edges}:
        prefix, matches = module, []
        while prefix:
            matches.append(prefix)
            prefix = prefix.rpartition(".")[0]
        prefixes[module] = matches
    for rule in normalised["forbidden"]:
        by_source.setdefault(rule["from_prefix"], []).append(rule)
    violations = []
    reviewed = {root for root, surface in _mixed_proof_surfaces(export, graph).items()
                if digest(surface) == _MIXED_PROOF_SURFACES[root]}
    for start in graph:
        pending_rules: dict[str, list[str]] = {}
        for prefix in prefixes[start]:
            for rule in by_source.get(prefix, ()):
                pending_rules.setdefault(rule["to_prefix"], []).append(rule["id"])
        # One traversal per source, not per source/target rule. A pinned
        # dependency can add many transitive modules common to all targets.
        if (entries := _PALLAS_PROOF_CONSUMERS.get(start)) is not None:
            mixed = ()
            if start in reviewed:
                mixed = _CIRCUIT_BRIDGES if start.startswith(_CIRCUIT) else _HISTORICAL_BRIDGES
            scoped = entries & _SCOPED_PROOF_ENTRIES
            # Keep approved and unapproved visits separate: a valid path must
            # not hide a second, private path to the same module.
            unchecked = {start}
            unchecked.update(entries - scoped)
            checked = set()
            work = [(start, False)]
            while work:
                parent, inside = work.pop()
                approved = _CONCRETE_PROOF_EDGES.get(parent, ()) if inside else ()
                for target in graph.get(parent, ()):
                    if (parent, target) in mixed:
                        continue
                    inside_entry = target in scoped or target in approved
                    seen = checked if inside_entry else unchecked
                    if target in seen:
                        continue
                    seen.add(target)
                    transport = (target == _HISTORY_PROOF_TRANSPORT and start in _MIXED_PROOF_SURFACES
                                 and start.startswith("Zcash.Runtime.Historical."))
                    if (not inside_entry and target.startswith("Zcash.") and not transport
                            and (target.endswith("Proofs") or ("Proofs." in target and any(
                                prefix in graph and prefix.endswith("Proofs") for prefix in prefixes[target][1:]
                            )))):
                        violations.append(f"{start} imports {target} outside its concrete entry points")
                    work.append((target, inside_entry))
        queue = deque([start])
        parents: dict[str, str | None] = {start: None}
        while pending_rules and queue:
            parent = queue.popleft()
            for child in graph.get(parent, ()):
                if child in parents:
                    continue
                parents[child] = parent
                queue.append(child)
                for prefix in prefixes[child]:
                    if ids := pending_rules.pop(prefix, ()):
                        path = [child]
                        while (ancestor := parents[path[-1]]) is not None:
                            path.append(ancestor)
                        text = " -> ".join(reversed(path))
                        violations.extend(f"import policy {rule_id} forbids {text}" for rule_id in ids)
    return sorted(violations)


def _matches_prefix(prefix: str, value: str) -> bool:
    return value == prefix or value.startswith(prefix + ".")


def _catalog_rule_rows(
    catalog: Mapping[str, Any], declarations: Mapping[str, Mapping[str, Any]], violations: list[str]
) -> list[dict[str, Any]]:
    rules = _required_rows(catalog, "rules")
    scenarios = {row["id"] for row in _required_rows(catalog, "scenarios")}
    for rule in rules:
        _required_string(rule.get("domain"), f"rule {rule['id']}.domain")
        rule["spec"] = _require_references(rule, "spec", declarations, violations)
        rule["exec"] = _require_references(rule, "exec", declarations, violations)
        required_scenarios = rule.get("scenarios")
        if not isinstance(required_scenarios, list) or not all(
            isinstance(scenario, str) and scenario for scenario in required_scenarios
        ):
            raise IntegrityError(f"rule {rule['id']}.scenarios must be an array of scenario ids")
        if len(required_scenarios) != len(set(required_scenarios)):
            raise IntegrityError(f"rule {rule['id']}.scenarios has duplicate ids")
        for scenario in required_scenarios:
            if scenario not in scenarios:
                violations.append(f"rule {rule['id']} references missing scenario {scenario}")
        rule["scenarios"] = sorted(required_scenarios)
        rule.pop("operations", None)  # Operations bind to rule IDs in a separate table.
    return rules


def _operation_rows(catalog: dict, declarations: Mapping[str, Mapping[str, Any]], violations: list[str]) -> list[dict]:
    operations = _required_rows(catalog, "operations")
    for operation in operations:
        definition = operation.get("definition")
        owners = [*operation["executors"], *([definition] if definition else [])]
        for owner in owners:
            if owner["kind"] == "lean" and owner["declaration"] not in declarations:
                violations.append(f"operation {operation['id']} references missing Lean owner {owner['declaration']}")
    return operations




# The exporter reports only an extern bit, not the linker symbol. The reviewed
# Lean source pins the actual attributes; the C shim and its Linux build inputs
# pin the separate executable substitution, not a proof or a consensus service.
_OFFLINE_SPROUT_MODULE = "Zcash.Pools.Sprout.Circuit.HistoricalSetupMain"
_OFFLINE_SPROUT_TARGET = {"name": "sprout_setup_certificate", "root": _OFFLINE_SPROUT_MODULE}
_OFFLINE_SPROUT_EXTERNALS = {
    f"_private.{_OFFLINE_SPROUT_MODULE}.0.Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline.{name}": symbol
    for name, symbol in (
        ("nativePair", "zpoon_sprout_setup_pair_eq"),
        ("abiControls", "zpoon_sprout_setup_abi_controls"),
    )
}
_OFFLINE_SPROUT_METADATA = {
    "home_module": _OFFLINE_SPROUT_MODULE,
    "kind": "defn",
    "visibility": "private",
    "exported": False,
    "exposed_body": False,
    "meta": False,
    "compiler": {
        "compiler_lowering_of": None,
        "extern": True,
        "implemented_by": None,
        "partial": False,
        "safety": "safe",
        "unsafe": False,
    },
}
# Exact reviewed inputs from the offline Linux build evidence. Do not derive
# these approvals from the checkout or from a newly proposed contract.
_OFFLINE_SPROUT_SOURCE_PINS = {
    "lean/Zcash/Pools/Sprout/Circuit/HistoricalSetupMain.lean": "9b2112eaa3bf3a06c846a6cc3353e32a2ea11f73684603870ed97b1c78c5cff2",
    "tools/sapling-setup/lean_sprout.c": "c72a387e179229b06ee0e8e07cabb9560e7642d36a7628e726993f021e9c27a8",
    "tools/sapling-setup/build-sprout-certificate": "977e7f7f12dcde5e1dcd0b8e526677b3736ec4e4f8449a1d990baae25f531cab",
    "tools/sapling-setup/Cargo.toml": "753633a50b54f89a98b736c3b2983d6bb58bc82426964b2759faea969f691778",
    "tools/sapling-setup/Cargo.lock": "ae83045d20e74b23de9cc32836917dea002c0259a71403d2412a6ec2531fabbf",
    "tools/sapling-setup/src/lib.rs": "2b20eaeb3a4ebb0a13e77e2219cff2ff8b0eda8124fcec959497bc26df9ed6f2",
}
# Logical configuration key, not another source file. Compare it on the cheap
# consistency path as well as in the elaborated contract.
_OFFLINE_SPROUT_POLICY_INPUT = "policy/offline-sprout-externs"


def _offline_sprout_policy_digest() -> str:
    return digest({
        "scope": "standalone offline executable; no importing module",
        "target": _OFFLINE_SPROUT_TARGET,
        "external_symbols": _OFFLINE_SPROUT_EXTERNALS,
        "declaration_metadata": _OFFLINE_SPROUT_METADATA,
        "source_pins": _OFFLINE_SPROUT_SOURCE_PINS,
    })


def offline_sprout_extern_policy(executables: Sequence[Mapping[str, Any]], *,
                                declared: bool) -> tuple[dict[str, str], dict[str, str]]:
    """Return reviewed source pins to measure, and their semantic policy binding."""
    selected = [exe for exe in executables if any(exe.get(k) == v for k, v in _OFFLINE_SPROUT_TARGET.items())]
    if not selected and not declared:
        return {}, {}
    if selected != [_OFFLINE_SPROUT_TARGET]:
        raise IntegrityError("offline Sprout externs require the exact sprout_setup_certificate Lake target")
    return _OFFLINE_SPROUT_SOURCE_PINS.copy(), {_OFFLINE_SPROUT_POLICY_INPUT: _offline_sprout_policy_digest()}


def _offline_sprout_extern_gate(
    export: Mapping[str, Any], declarations: Mapping[str, Mapping[str, Any]], inputs: Mapping[str, str],
    violations: list[str],
) -> set[str]:
    if (inputs[_OFFLINE_SPROUT_POLICY_INPUT] != _offline_sprout_policy_digest()
            or any(inputs.get(path) != pin for path, pin in _OFFLINE_SPROUT_SOURCE_PINS.items())):
        violations.append("offline Sprout extern policy lacks its exact approved source identities")
        return set()

    graph = _module_graph(export)
    if _OFFLINE_SPROUT_MODULE not in graph:
        violations.append(f"missing offline Sprout extern worker: {_OFFLINE_SPROUT_MODULE}")
        return set()
    # Any path into this worker ends with a direct import. Restrict all such
    # edges, including private and meta imports, not just known validator roots.
    importers = [module for module, imports in graph.items() if _OFFLINE_SPROUT_MODULE in imports]
    if importers:
        violations.extend(f"offline Sprout extern worker must not be imported: {module} -> {_OFFLINE_SPROUT_MODULE}"
                          for module in importers)
        return set()

    approved = set()
    metadata = canonical_json(_OFFLINE_SPROUT_METADATA)
    for name, row in declarations.items():
        if row.get("home_module") != _OFFLINE_SPROUT_MODULE or row.get("compiler", {}).get("extern") is not True:
            continue
        if (name in _OFFLINE_SPROUT_EXTERNALS
                and canonical_json({field: row.get(field) for field in _OFFLINE_SPROUT_METADATA}) == metadata
                and row.get("body") is not None
                and row.get("integrity_violations") == [{"code": "extern", "detail": name}]):
            approved.add(name)
        else:
            violations.append(f"unapproved offline Sprout extern declaration or compiler metadata: {name}")
    return approved


def _export_integrity_violations(export: Mapping[str, Any], declarations: Mapping[str, Mapping[str, Any]],
                                 policy: Mapping[str, Any]) -> tuple[list[str], list[str]]:
    raw = export.get("integrity_violations")
    if not isinstance(raw, list):
        raise IntegrityError("Lean export integrity_violations must be an array")
    permitted = policy.get("runtime_partial_loops", [])
    if not isinstance(permitted, list) or any(not isinstance(name, str) for name in permitted) or len(permitted) != len(set(permitted)):
        raise IntegrityError("runtime_partial_loops must list distinct exact declaration names")
    result = []
    accepted = set()
    bindings = policy.get("configuration_inputs", {})
    offline_sprout_selected = isinstance(bindings, Mapping) and _OFFLINE_SPROUT_POLICY_INPUT in bindings
    approved_externs = (_offline_sprout_extern_gate(export, declarations, bindings, result)
                        if offline_sprout_selected else set())
    seen_externs = set()
    for entry in raw:
        declaration = entry.get("declaration")
        violation = entry.get("violation", {})
        code = violation.get("code")
        detail = violation.get("detail")
        if not all(isinstance(value, str) and value for value in (declaration, code, detail)):
            raise IntegrityError("Lean export has malformed integrity violation")
        row = declarations.get(declaration, {})
        if (code == "partial_declaration" and declaration in permitted
                and row.get("home_module", "").startswith("Zcash.Runtime.")
                and row.get("compiler", {}).get("partial") is True):
            accepted.add(declaration)
        elif code == "extern" and declaration in approved_externs and detail == declaration and declaration not in seen_externs:
            seen_externs.add(declaration)
        else:
            result.append(f"declaration {declaration}: {code}: {detail}")
    result.extend(f"unused runtime partial-loop allowance: {name}" for name in sorted(set(permitted) - accepted))
    if offline_sprout_selected:
        result.extend(f"missing approved offline Sprout extern: {name}"
                      for name in _OFFLINE_SPROUT_EXTERNALS.keys() - seen_externs)
    return sorted(result), sorted(permitted)


# These certificate declarations are justified separately at the bridge
# endpoints, including origin and the actual native evaluation closure.
_NATIVE_CERTIFICATES = {
    "Zcash.Snark.Keygen.certificate._native.native_decide.ax_1_1": "Ironwood.Snark.Keygen.Certificate",
}


def ironwood_certificate_axioms(declarations: Iterable[Mapping[str, Any]], ordinary: Iterable[str]) -> dict:
    """Candidate exact per-declaration allowances; never select or write them here."""
    allowed = set(ordinary)
    owners = IRONWOOD_LEGACY | NU8_IRONWOOD_LEGACY
    result = {}
    for row in declarations:
        if row["home_module"] not in owners:
            continue
        if extra := sorted(set(row["axioms"]) - allowed):
            result[row["name_text"]] = extra
    return result


def _check_certificate_axioms(selected, declarations, axiom_modules, ordinary, violations) -> dict:
    if not isinstance(selected, dict):
        raise IntegrityError("native certificate allowances must map exact declarations to axiom lists")
    for name, axioms in selected.items():
        if (not isinstance(name, str) or not name or not isinstance(axioms, list) or not axioms
                or any(not isinstance(axiom, str) or axiom not in _NATIVE_CERTIFICATES for axiom in axioms)
                or axioms != sorted(set(axioms))):
            raise IntegrityError(f"invalid Ironwood native certificate allowance: {name}")
    actual = ironwood_certificate_axioms(declarations.values(), ordinary)
    for name, axioms in actual.items():
        for axiom in axioms:
            if axiom in _NATIVE_CERTIFICATES and axiom_modules.get(axiom) != _NATIVE_CERTIFICATES[axiom]:
                violations.append(f"declaration {name} has a native certificate axiom from an unapproved module: {axiom}")
    for name in sorted(selected.keys() | actual.keys()):
        if selected.get(name) != actual.get(name):
            violations.append(f"Ironwood native certificate allowance differs for {name}: "
                              f"selected={selected.get(name)}, actual={actual.get(name)}")
    return selected


def propose(root: Path, catalog: dict[str, Any], export: dict[str, Any]) -> dict[str, Any]:
    """Build a replacement candidate from validated catalog data and Lean environment data.

    ``root`` is accepted so callers keep one uniform project-oriented API.  It is
    intentionally not read here: the candidate is bound to its supplied catalog
    and elaborated export, not to unelaborated files in the checkout.
    """
    del root
    if not isinstance(catalog, dict):
        raise IntegrityError("catalog must be an object")
    if not isinstance(export, dict):
        raise IntegrityError("Lean export must be an object")
    declarations = _export_declarations(export)
    violations, runtime_partial_loops = _export_integrity_violations(export, declarations, catalog)
    violations.extend(primitive_boundary_violations(export, declarations))
    configuration_inputs = _normalise_configuration_inputs(catalog)
    allowed_axioms = _normalise_allowed_axioms(catalog, declarations)
    theorem_roles = catalog.get("theorem_roles", [])

    rules = _catalog_rule_rows(catalog, declarations, violations)
    operations = _operation_rows(catalog, declarations, violations)
    claims = _claim_rows(rules, declarations, allowed_axioms, violations)
    violations.extend(_theorem_role_dependency_violations(theorem_roles, claims))
    policy = catalog.get("import_policy", {"forbidden": []})
    if "specification" in policy:
        policy = _registered_specification_policy(policy, rules, operations, declarations, export, violations)
    policy = _normalise_import_policy({"import_policy": policy})
    violations.extend(check_import_graph(export, policy))

    all_axioms = set(allowed_axioms["global"])
    certificate_axioms = _check_certificate_axioms(catalog.get("ironwood_certificate_axioms", {}), declarations,
                                                 export.get("axiom_modules", {}), all_axioms, violations)
    for declaration in declarations.values():
        for axiom in declaration["axioms"]:
            if not isinstance(axiom, str) or not axiom:
                raise IntegrityError(f"declaration {declaration['name_text']} has malformed axiom data")
            if axiom not in all_axioms and axiom not in certificate_axioms.get(declaration["name_text"], ()):
                violations.append(
                    f"declaration {declaration['name_text']} uses unallowed axiom {axiom}"
                )

    sources = _required_rows(catalog, "sources")
    obligations = _required_rows(catalog, "obligations")
    reviewed = sorted(catalog["reviewed_obligations"])
    if reviewed != [row["id"] for row in obligations]:
        violations.append("reviewed obligations do not match the independent provision inventory")
    scenarios = _required_rows(catalog, "scenarios")
    discrepancies = _required_rows(catalog, "discrepancies")
    import_graph = _json_copy(export["modules"], "Lean export module graph")
    declaration_rows = [
        {"name_text": name, "home_module": row["home_module"], "kind": row["kind"],
         "visibility": row["visibility"], "type_digest": digest(row["type"]), "axioms": row["axioms"],
         "compiler": row["compiler"],
         **{key: row[key] for key in ("exported", "exposed_body", "meta") if key in row}}
        for name, row in sorted(declarations.items())
    ]

    core = {
        "schema": CONTRACT_SCHEMA,
        "toolchain": _json_copy(export.get("toolchain"), "Lean export toolchain"),
        "binding": {
            "requirements": {
                "sources": [row["id"] for row in sources],
                "obligations": [row["id"] for row in obligations],
                "operations": [row["id"] for row in operations],
                "rules": [row["id"] for row in rules],
                "scenarios": [row["id"] for row in scenarios],
                "discrepancies": [row["id"] for row in discrepancies],
            },
            "claims": [row["id"] for row in claims],
            "declarations": [row["name_text"] for row in declaration_rows],
        },
        "requirements": {
            "sources": sources,
            "obligations": obligations,
            "reviewed_obligations": reviewed,
            "operations": operations,
            "rules": rules,
            "theorem_roles": _json_copy(theorem_roles, "catalog theorem roles"),
            "scenarios": scenarios,
            "discrepancies": discrepancies,
        },
        "declarations": declaration_rows,
        "definitions": _semantic_definition_rows(declarations),
        "claims": claims,
        "allowed_axioms": allowed_axioms,
        "runtime_partial_loops": runtime_partial_loops,
        "import_policy": policy,
        "import_graph": import_graph,
        "integrity": {"violations": sorted(set(violations))},
    }
    if export.get("worker_proof_occurrences"):
        core["worker_proof_occurrences"] = export["worker_proof_occurrences"]
    if certificate_axioms:
        core["ironwood_certificate_axioms"] = certificate_axioms
    for key in ("source_snapshot", "historical_primitives", "semantics_backlog", "semantics_deployments"):
        if key in catalog:
            core["requirements"][key] = _json_copy(catalog[key], f"catalog {key}")
    if "route_scope" in catalog:
        core["requirements"]["route_scope"] = catalog["route_scope"]
    if configuration_inputs is not None:
        core["configuration"] = {"inputs": configuration_inputs}
    contract = _json_copy(core, "proposed contract")
    contract["digest"] = digest(core)
    return contract


def _rows_by_id(contract: Mapping[str, Any], path: Sequence[str], key: str = "id") -> dict[str, Any]:
    current: Any = contract
    for part in path:
        if not isinstance(current, Mapping):
            return {}
        current = current.get(part)
    if not isinstance(current, list):
        return {}
    result: dict[str, Any] = {}
    for row in current:
        if isinstance(row, Mapping) and isinstance(row.get(key), str):
            result[row[key]] = row
    return result


def _row_differences(label: str, before: Mapping[str, Any], after: Mapping[str, Any]) -> list[str]:
    differences: list[str] = []
    before_rows = _rows_by_id(before, ("requirements", label))
    after_rows = _rows_by_id(after, ("requirements", label))
    singular = {"sources": "source", "obligations": "obligation", "operations": "operation",
                "rules": "rule", "scenarios": "scenario", "discrepancies": "discrepancy"}[label]
    for identifier in sorted(before_rows.keys() - after_rows.keys()):
        differences.append(f"{singular} removed: {identifier}")
    for identifier in sorted(after_rows.keys() - before_rows.keys()):
        differences.append(f"{singular} added: {identifier}")
    for identifier in sorted(before_rows.keys() & after_rows.keys()):
        left, right = before_rows[identifier], after_rows[identifier]
        if left != right:
            fields = sorted(field for field in left.keys() | right.keys() if left.get(field) != right.get(field))
            differences.append(f"{singular} changed: {identifier} ({', '.join(fields)})")
            for field in fields:
                if field in {"application_conditions", "native_premises", "upgrades", "transaction_formats"}:
                    differences.append(f"{singular} {identifier}: {field}: "
                                       f"{_format_delta(left.get(field), right.get(field))}")
    return differences


def _format_delta(before: Any, after: Any) -> str:
    def shown(value: Any) -> str:
        return "<absent>" if value is None else canonical_json(value).decode("utf-8")

    return f"{shown(before)} -> {shown(after)}"


def _keyed_differences(label: str, before: Mapping[str, Any], after: Mapping[str, Any]) -> list[str]:
    return [f"{label} {key}: {_format_delta(before.get(key), after.get(key))}"
            for key in sorted(before.keys() | after.keys()) if before.get(key) != after.get(key)]


def route_scope_differences(before: Mapping[str, Any], after: Mapping[str, Any]) -> list[str]:
    """Compare the complete route policy in two validated requirements inventories."""
    if "route_scope" not in before:
        return ["route scope added (previous contract did not bind it)"] if "route_scope" in after else []
    if "route_scope" not in after:
        return ["route scope removed"]

    absent = object()
    result: list[str] = []

    def compare(path: str, left: Any, right: Any) -> None:
        if isinstance(left, dict) and isinstance(right, dict):
            for key in sorted(left.keys() | right.keys()):
                compare(f"{path}.{key}", left.get(key, absent), right.get(key, absent))
        elif (isinstance(left, list) and isinstance(right, list)
              and all(isinstance(row, dict) for rows in (left, right) for row in rows)):
            for index, (old, new) in enumerate(zip_longest(left, right, fillvalue=absent)):
                compare(f"{path}[{index}]", old, new)
        else:
            old = b"<absent>" if left is absent else canonical_json(left)
            new = b"<absent>" if right is absent else canonical_json(right)
            if old != new:
                result.append(f"{path}: {old.decode('utf-8')} -> {new.decode('utf-8')}")

    compare("route scope", before["route_scope"], after["route_scope"])
    return result


def _registration_differences(before: Mapping[str, Any], after: Mapping[str, Any]) -> list[str]:
    result = []
    for action, old, new in (("removed", before, after), ("added", after, before)):
        for identifier in sorted(old.keys() - new.keys()):
            row = old[identifier]
            result.append(f"claim {action}: {identifier} ({row['declaration']}, {row['rule']}, {row['kind']})")
    for identifier in sorted(before.keys() & after.keys()):
        if before[identifier] != after[identifier]:
            result.extend(_keyed_differences(f"claim {identifier}: catalog", before[identifier], after[identifier]))
    return result


def _role_differences(before: Iterable[dict], after: Iterable[dict]) -> list[str]:
    def by_operation_claim(rows: Iterable[dict]) -> dict[tuple[str, str], list[dict]]:
        result: dict[tuple[str, str], list[dict]] = {}
        for row in rows:
            key = row["operation"], row["claim"]
            result.setdefault(key, []).append(row)
        for items in result.values():
            items.sort(key=lambda row: row["direction"])
        return result

    def roles(items: Iterable[dict]) -> list[dict]:
        return [{k: v for k, v in row.items() if k not in ("operation", "claim")} for row in items]

    result = []
    left, right = by_operation_claim(before), by_operation_claim(after)
    for operation, claim in sorted(left.keys() | right.keys()):
        key = operation, claim
        if left.get(key) == right.get(key):
            continue

        delta = _format_delta(roles(left.get(key, ())), roles(right.get(key, ())))
        result.append(f"theorem role {operation} / {claim}: {delta}")
    return result


def _policy_differences(before: Mapping[str, Any], after: Mapping[str, Any]) -> list[str]:
    result = _keyed_differences(
        "configuration input", before.get("configuration", {}).get("inputs", {}),
        after.get("configuration", {}).get("inputs", {}),
    )
    left, right = before.get("allowed_axioms", {}), after.get("allowed_axioms", {})
    if left.get("global") != right.get("global"):
        result.append(f"global allowed axioms: {_format_delta(left.get('global'), right.get('global'))}")
    result.extend(_keyed_differences(
        "claim allowed axioms", {row["claim"]: row["axioms"] for row in left.get("claims", ())},
        {row["claim"]: row["axioms"] for row in right.get("claims", ())},
    ))
    result.extend(_keyed_differences(
        "Ironwood certificate axioms", before.get("ironwood_certificate_axioms", {}),
        after.get("ironwood_certificate_axioms", {}),
    ))
    left, right = before.get("runtime_partial_loops"), after.get("runtime_partial_loops")
    if left != right:
        result.append(f"runtime partial-loop allowances: {_format_delta(left, right)}")
    return result


def _premise_description(premise: dict | None) -> str:
    if premise is None:
        return "<absent>"
    expression = premise["type"]
    head = expression
    while "app" in head or "forallE" in head:
        head = head["app"][0] if "app" in head else head["forallE"]["body"]
    name = head.get("const")
    parts = []
    while isinstance(name, dict):
        parent, component = name["str"] if "str" in name else name["num"]
        parts.append(str(component))
        name = parent
    if isinstance(name, str):
        parts.append(name)
    label = ".".join(reversed(parts)) if parts else next(iter(head), "expression")
    # Keep the head readable while distinguishing changed arguments/universes.
    return f"{premise['binder_info']} {label} [{digest(expression)[:12]}]"


def differences(before: dict[str, Any], after: dict[str, Any]) -> list[str]:
    """Describe contract drift without trying to judge theorem strength."""
    if not isinstance(before, dict) or not isinstance(after, dict):
        raise IntegrityError("both contracts must be objects")
    result: list[str] = []
    for label in ("sources", "obligations", "operations", "rules", "scenarios", "discrepancies"):
        result.extend(_row_differences(label, before, after))
    for label in ("source_snapshot", "historical_primitives", "semantics_backlog", "semantics_deployments"):
        left = before.get("requirements", {}).get(label)
        right = after.get("requirements", {}).get(label)
        if canonical_json(left) != canonical_json(right):
            result.append(f"{label.replace('_', ' ')} changed")
    before_requirements, after_requirements = before["requirements"], after["requirements"]
    result.extend(route_scope_differences(before_requirements, after_requirements))
    before_registrations = _registrations(before_requirements["rules"])
    after_registrations = _registrations(after_requirements["rules"])
    result.extend(_registration_differences(before_registrations, after_registrations))
    result.extend(_role_differences(before_requirements.get("theorem_roles", ()),
                                    after_requirements.get("theorem_roles", ())))

    before_claims = _rows_by_id(before, ("claims",))
    after_claims = _rows_by_id(after, ("claims",))
    for identifier in sorted((before_claims.keys() - after_claims.keys()) & after_registrations.keys()):
        result.append(f"claim {identifier}: no longer in the elaborated export")
    for identifier in sorted((after_claims.keys() - before_claims.keys()) & before_registrations.keys()):
        result.append(f"claim {identifier}: now in the elaborated export")
    for identifier in sorted(before_claims.keys() & after_claims.keys()):
        left, right = before_claims[identifier], after_claims[identifier]
        if left["statement"] != right["statement"]:
            result.append(f"claim {identifier}: elaborated statement changed")
        if left["premises"] != right["premises"]:
            for index, (old, new) in enumerate(zip_longest(left["premises"], right["premises"]), 1):
                if old != new:
                    result.append(f"claim {identifier}: premise {index}: "
                                  f"{_premise_description(old)} -> {_premise_description(new)}")
        for field in ("axioms", "statement_dependencies"):
            if left.get(field) != right.get(field):
                label = "actual axioms" if field == "axioms" else "statement dependencies"
                result.append(f"claim {identifier}: {label}: {_format_delta(left.get(field), right.get(field))}")

    prior = before.get("worker_proof_occurrences", {})
    current = after.get("worker_proof_occurrences", {})
    for module in sorted(prior.keys() | current.keys()):
        result.extend(_keyed_differences(f"worker proof {module}:", prior.get(module, {}), current.get(module, {})))

    before_declarations = _rows_by_id(before, ("declarations",), key="name_text")
    after_declarations = _rows_by_id(after, ("declarations",), key="name_text")
    for identifier in sorted(before_declarations.keys() - after_declarations.keys()):
        result.append(f"declaration removed: {identifier}")
    for identifier in sorted(after_declarations.keys() - before_declarations.keys()):
        result.append(f"declaration added: {identifier}")
    for identifier in sorted(before_declarations.keys() & after_declarations.keys()):
        left, right = before_declarations[identifier], after_declarations[identifier]
        if left.get("type_digest") != right.get("type_digest"):
            result.append(f"declaration {identifier}: elaborated type changed")
        if left.get("home_module") != right.get("home_module"):
            result.append(f"declaration {identifier}: elaborated owner changed")
        if left.get("compiler") != right.get("compiler"):
            result.append(f"declaration {identifier}: compiler trust metadata changed")
        if any(left.get(field) != right.get(field) for field in ("exported", "exposed_body", "meta")):
            result.append(f"declaration {identifier}: public visibility, body exposure or phase changed")
        if left.get("axioms") != right.get("axioms"):
            result.append(f"declaration {identifier}: actual axioms changed")

    before_definitions = _rows_by_id(before, ("definitions",), key="name")
    after_definitions = _rows_by_id(after, ("definitions",), key="name")
    for identifier in sorted(before_definitions.keys() - after_definitions.keys()):
        result.append(f"semantic definition removed: {identifier}")
    for identifier in sorted(after_definitions.keys() - before_definitions.keys()):
        result.append(f"semantic definition added: {identifier}")
    for identifier in sorted(before_definitions.keys() & after_definitions.keys()):
        if before_definitions[identifier].get("semantic_digest") != after_definitions[identifier].get(
            "semantic_digest"
        ):
            result.append(f"definition {identifier}: semantic body or owned dependency changed")

    for label in ("import_policy", "import_graph"):
        if before.get(label) != after.get(label):
            result.append(f"{label.replace('_', ' ')} changed")
    result.extend(_policy_differences(before, after))
    if before.get("toolchain") != after.get("toolchain"):
        result.append(f"toolchain: {_format_delta(before.get('toolchain'), after.get('toolchain'))}")
    return result


def _compact_index(index: Any, table: list, label: str, used: int | None = None) -> int:
    if type(index) is not int or not 0 <= index < len(table) or (used is not None and index > used):
        raise IntegrityError(f"invalid compact {label} index")
    return index


def _pack_policy(rules: list[dict], *, shared: bool) -> dict:
    """Factor only reversible rule IDs. Never infer edges from the current module inventory."""
    groups = {"layer": {}, "spec": {}}
    explicit = []
    for rule in rules:
        source, target = rule["from_prefix"], rule["to_prefix"]
        kind, _, pair = rule["id"].partition(":")
        if kind in groups and pair == f"{source}->{target}":
            groups[kind].setdefault(source, []).append(target)
        else:
            explicit.append(rule)
    if not shared:
        return {**groups, "explicit": explicit}
    # Many sources forbid precisely the same ordered set of targets.
    indices = {}
    for sources in groups.values():
        for source, targets in sources.items():
            sources[source] = indices.setdefault(tuple(targets), len(indices))
    return {**groups, "targets": [list(key) for key in indices], "explicit": explicit}


def _unpack_policy(packed: dict, *, shared: bool) -> dict:
    keys = {"layer", "spec", "explicit", "targets"} if shared else {"layer", "spec", "explicit"}
    if not isinstance(packed, dict) or packed.keys() != keys:
        raise IntegrityError("malformed compact import policy")
    table = packed.get("targets", [])
    if not isinstance(table, list):
        raise IntegrityError("malformed compact import target table")
    rules = _normalise_import_policy({"import_policy": {"forbidden": packed["explicit"]}})["forbidden"]
    for kind in ("layer", "spec"):
        if not isinstance(packed[kind], dict):
            raise IntegrityError(f"malformed compact {kind} groups")
        for source, value in packed[kind].items():
            targets = table[_compact_index(value, table, "target list")] if shared else value
            if not source or not isinstance(targets, list) or not targets:
                raise IntegrityError(f"malformed compact {kind} targets")
            for target in targets:
                _required_string(target, f"compact {kind} target")
                rules.append({"id": f"{kind}:{source}->{target}", "from_prefix": source, "to_prefix": target})
    rules.sort(key=lambda row: row["id"])
    if any(a["id"] == b["id"] for a, b in pairwise(rules)) or _pack_policy(rules, shared=shared) != packed:
        raise IntegrityError("duplicate or noncanonical compact import policy")
    return {"forbidden": rules}


def _definition_rows(declarations: list[dict], rows: list):
    # Both inventories are sorted by declaration name. Only these kinds carry bodies.
    if not isinstance(rows, list):
        raise IntegrityError("malformed compact definition table")
    owners = (d for d in declarations if d.get("kind") in ("defn", "opaque"))
    for owner, row in zip_longest(owners, rows):
        if owner is None or row is None:
            raise IntegrityError("definition binding length differs")
        yield owner, row


def _pack_contract(contract: Mapping[str, Any]) -> dict:
    # The binding already carries each name, in exactly the declaration row order.
    names = contract["binding"]["declarations"]
    declarations = contract["declarations"]
    if len(names) != len(declarations):
        raise IntegrityError("declaration binding length differs")
    indices: dict[bytes, int] = {}
    modules: dict[str, int] = {}
    metadata = []
    rows = []
    for name, declaration in zip(names, declarations, strict=True):
        fields = declaration.copy()
        if fields.pop("name_text") != name:
            raise IntegrityError("declaration binding order differs")
        type_digest = fields.pop("type_digest")
        home = _required_string(fields.pop("home_module"), "declaration home module")
        index = indices.setdefault(canonical_json(fields), len(metadata))
        if index == len(metadata):
            metadata.append(fields)
        rows.append([index, modules.setdefault(home, len(modules)), type_digest])

    definitions = []
    for owner, row in _definition_rows(declarations, contract["definitions"]):
        if (not isinstance(row, dict) or row.keys() != {"name", "kind", "local_digest", "semantic_digest"}
                or row["name"] != owner["name_text"] or row["kind"] != owner["kind"]):
            raise IntegrityError("definition binding differs")
        definitions.append([row["local_digest"], row["semantic_digest"]])
    return {**contract, "schema": _STORAGE_SCHEMA, "definitions": definitions,
            "declarations": {"modules": list(modules), "metadata": metadata, "rows": rows},
            "import_policy": _pack_policy(contract["import_policy"]["forbidden"], shared=True)}


def _unpack_contract(stored: dict) -> dict:
    shared = stored["schema"] == _STORAGE_SCHEMA
    table = stored.get("declarations")
    binding = stored.get("binding")
    keys = {"modules", "metadata", "rows"} if shared else {"metadata", "rows"}
    if not isinstance(table, dict) or table.keys() != keys or not isinstance(binding, dict):
        raise IntegrityError("malformed compact declaration table")
    names, metadata, rows = binding.get("declarations"), table["metadata"], table["rows"]
    if not all(isinstance(part, list) for part in (names, metadata, rows)) or len(names) != len(rows):
        raise IntegrityError("malformed compact declaration inventory")
    modules = table.get("modules", [])
    if (not isinstance(modules, list) or not all(isinstance(m, str) and m for m in modules)
            or len(set(modules)) != len(modules)):
        raise IntegrityError("malformed compact module table")
    for fields in metadata:
        if (not isinstance(fields, dict) or "name_text" in fields or "type_digest" in fields
                or (shared and "home_module" in fields)
                or not isinstance(fields.get("compiler"), dict) or not isinstance(fields.get("axioms"), list)):
            raise IntegrityError("malformed compact declaration metadata")
    if len({canonical_json(fields) for fields in metadata}) != len(metadata):
        raise IntegrityError("duplicate compact declaration metadata")

    declarations = []
    used = modules_used = 0
    width = 3 if shared else 2
    for name, row in zip(names, rows, strict=True):
        if not isinstance(row, list) or len(row) != width:
            raise IntegrityError("malformed compact declaration row")
        index = _compact_index(row[0], metadata, "declaration metadata", used)
        if index == used:
            used += 1
        fields = metadata[index]
        # Sharing is on disk only: a consumer editing one row must not change another.
        declaration = {**fields, "name_text": _required_string(name, "declaration name"),
                       "type_digest": _required_string(row[-1], "declaration type digest"),
                       "compiler": fields["compiler"].copy(), "axioms": fields["axioms"].copy()}
        if shared:
            home = _compact_index(row[1], modules, "module", modules_used)
            if home == modules_used:
                modules_used += 1
            declaration["home_module"] = modules[home]
        declarations.append(declaration)
    if used != len(metadata) or modules_used != len(modules):
        raise IntegrityError("unused compact declaration metadata or module")
    result = {**stored, "schema": CONTRACT_SCHEMA, "declarations": declarations,
              "import_policy": _unpack_policy(stored.get("import_policy"), shared=shared)}
    if shared:
        definitions = []
        for owner, row in _definition_rows(declarations, stored.get("definitions")):
            if not isinstance(row, list) or len(row) != 2:
                raise IntegrityError("malformed compact definition row")
            definitions.append({"name": owner["name_text"], "kind": owner["kind"],
                                "local_digest": _required_string(row[0], "local digest"),
                                "semantic_digest": _required_string(row[1], "semantic digest")})
        result["definitions"] = definitions
    return result


def read_contract(path: Path) -> dict[str, Any]:
    """Verify the same logical contract for compact selections and archived expanded contracts."""
    try:
        value = strict_json(path.read_text(encoding="utf-8"), path)
    except (OSError, ValueError) as error:
        raise IntegrityError(f"cannot read contract {path}: {error}") from error
    if not isinstance(value, dict):
        raise IntegrityError(f"contract {path} must be an object")
    if value.get("schema") in (_STORAGE_V1, _STORAGE_SCHEMA):
        value = _unpack_contract(value)
    if value.get("schema") != CONTRACT_SCHEMA:
        raise IntegrityError(f"contract {path} has unsupported schema {value.get('schema')!r}")
    recorded = _required_string(value.get("digest"), f"contract {path}.digest")
    core = dict(value)
    del core["digest"]
    actual = digest(core)
    if actual != recorded:
        raise IntegrityError(f"contract {path} digest is corrupt: expected {recorded}, computed {actual}")
    return value


def _comparison(selected: dict[str, Any], expected_digest: str | None,
                diff: list[str], violations: list[str]) -> ContractCheck:
    selected_digest = selected["digest"]
    expected = None if expected_digest is None else _required_string(expected_digest, "expected contract digest")
    if expected is not None and expected != selected_digest:
        violations.append(
            f"external expected digest {expected} does not match selected contract {selected_digest}"
        )
    return ContractCheck(
        ok=not diff and not violations,
        differences=diff,
        violations=sorted(violations),
        expected_digest=expected,
        selected_digest=selected_digest,
        expected_digest_used=expected is not None,
    )


def check(
    root: Path,
    catalog: dict[str, Any],
    export: dict[str, Any],
    selected_contract: Path,
    expected_digest: str | None = None,
) -> ContractCheck:
    """Compare without writing contract data or refreshing any expectation."""
    candidate = propose(root, catalog, export)
    selected = read_contract(selected_contract)
    diff = differences(selected, candidate)
    if not diff and selected["digest"] != candidate["digest"]:
        diff.append("structured current contract digest changed")
    return _comparison(selected, expected_digest, diff, list(candidate["integrity"]["violations"]))


def selected_requirements_drift(selected: dict[str, Any], catalog: dict[str, Any]) -> tuple[list[str], list[str]]:
    """Compare catalog registrations, operations and routes to an already verified selection."""
    requirements = selected["requirements"]
    before, current = _registrations(requirements["rules"]), _registrations(catalog["rules"])
    diff = _registration_differences(before, current)
    diff.extend(_role_differences(requirements.get("theorem_roles", ()), catalog.get("theorem_roles", ())))
    diff.extend(route_scope_differences(requirements, catalog))
    if "operations" in catalog:
        diff.extend(_row_differences("operations", selected, {"requirements": catalog}))

    claims = _rows_by_id(selected, ("claims",))
    binding = selected["binding"]["claims"]
    violations = list(selected["integrity"]["violations"])
    if sorted(binding) != sorted(claims) or len(claims) != len(selected["claims"]):
        violations.append("selected claim records disagree with the claim binding")
    # A claim present only in stored catalog metadata is not an elaborated claim.
    for identifier in sorted(before.keys() - claims.keys()):
        violations.append(f"selected registration has no elaborated claim: {identifier} ({before[identifier]['declaration']})")
    for identifier in sorted(claims.keys() - before.keys()):
        violations.append(f"selected elaborated claim has no stored registration: {identifier}")
    declarations = set(selected["binding"]["declarations"])
    for identifier in sorted(before.keys() & claims.keys()):
        row = claims[identifier]
        if row.get("declaration") not in declarations:
            violations.append(f"selected claim {identifier} has no bound declaration: {row.get('declaration')}")
        registration = before[identifier]
        if any(row.get(field) != registration[field] for field in _CLAIM_FIELDS):
            violations.extend(_keyed_differences(
                f"selected claim {identifier} disagrees with stored registration on",
                {field: row.get(field) for field in _CLAIM_FIELDS},
                {field: registration[field] for field in _CLAIM_FIELDS},
            ))
    return diff, violations


def consistency(catalog: dict[str, Any], selected_contract: Path,
                expected_digest: str | None = None) -> ContractCheck:
    """Compare registrations, route policy and measured pins; no elaboration or writes."""
    selected = read_contract(selected_contract)
    diff, violations = selected_requirements_drift(selected, catalog)
    pins = _normalise_configuration_inputs(catalog)
    policy: dict[str, Any] = {"configuration": {"inputs": pins or {}}}
    # Without an explicit catalog policy these allowances are observed by
    # propose, not known without elaboration.
    policy["allowed_axioms"] = (_normalise_allowed_axioms(catalog, {}) if "allowed_axioms" in catalog
                                else selected["allowed_axioms"])
    if "ironwood_certificate_axioms" in catalog:
        policy["ironwood_certificate_axioms"] = catalog["ironwood_certificate_axioms"]
    policy["runtime_partial_loops"] = sorted(catalog.get("runtime_partial_loops", ()))
    diff.extend(_policy_differences(selected, policy))
    return _comparison(selected, expected_digest, diff, violations)


def apply(path: Path, candidate: Mapping[str, Any]) -> None:
    """Explicitly replace a selected contract.  Routine checks never call this."""
    if candidate.get("schema") != CONTRACT_SCHEMA:
        raise IntegrityError("replacement has an unsupported contract schema")
    recorded = _required_string(candidate.get("digest"), "replacement digest")
    core = dict(candidate)
    del core["digest"]
    if digest(core) != recorded:
        raise IntegrityError("replacement digest does not match its content")
    packed = _pack_contract(candidate)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_bytes(canonical_json(packed) + b"\n")
    temporary.replace(path)


def _check_source_headers(package: Path, export: Mapping[str, Any], *,
                          external: frozenset[str] = frozenset(),
                          builtin: frozenset[str] = frozenset()) -> None:
    """Cross-check compiled edges for owned modules, keeping actual external edges."""
    graph = _module_graph(export)
    for row in export["modules"]:
        module = row["module"]
        if module in external or module in builtin:
            continue
        _module_path(module)
        path = module_source(package, module)
        if path.resolve() != path.absolute():
            raise IntegrityError(f"indirect Lean module source: {path}")
        try:
            header = read_header(path.read_text(encoding="utf-8"))
        except (OSError, UnicodeError, ValueError) as error:
            raise IntegrityError(f"cannot inventory source header for {module}: {error}") from error
        if header.is_module != row.get("is_module", False):
            raise IntegrityError(f"source and compiled module mode differ for {module}")
        compiled = {
            (edge["module"], edge.get("exported", True), edge.get("meta", False),
             edge.get("import_all", False))
            for edge in row["imports"]
        }
        source = {(edge.module, edge.exported, edge.meta, edge.import_all) for edge in header.imports}
        implicit = set()
        if not header.prelude:
            implicit = {("Init", True, False, False), ("Init", True, True, False)}
        if source - compiled or compiled - source - implicit:
            raise IntegrityError(f"source and compiled imports differ for {module}: "
                                 f"source-only {sorted(source - compiled)}, "
                                 f"compiled-only {sorted(compiled - source - implicit)}")
        for edge in header.imports:
            if edge.module.partition('.')[0] not in ('Init', 'Std', 'Lean', 'Lake') and edge.module not in graph:
                raise IntegrityError(f"missing imported module in private export: {edge.module}")


def verify_artifact_groups(root: Path, modules: Iterable[str], *, lake: str = "lake",
                           isolated_fixture: bool = False, relocated: bool = False,
                           env: Mapping[str, str] | None = None, capture=None) -> None:
    """Compare every selected Lake module artifact with its recorded build trace.

    This detects stale or substituted companions, not a forged trace. The caller
    must use a trusted fresh build and include the entire owned import closure.
    Raw ``lean -o`` overlays have no Lake trace and need their own sealed receipt.
    """

    names = list(modules)
    if not names or len(set(names)) != len(names):
        raise IntegrityError("artifact verification requires distinct selected modules")
    package = root / "lean"
    (require_fixture_package if isolated_fixture else require_package)(package)
    paths: list[Path] = []
    expected: list[str] = []
    sources: list[Path] = []
    source_hashes: list[str] = []
    for name in names:
        olean = package / ".lake/build/lib/lean" / _module_path(name)
        if olean.resolve() != package.resolve() / olean.relative_to(package):
            raise IntegrityError(f"indirect module artifact: {olean}")
        trace = olean.with_suffix(".trace")
        try:
            if trace.is_symlink() or not trace.is_file():
                raise ValueError("missing or indirect trace")
            record = strict_json(trace.read_text(encoding="utf-8"), trace)
            outputs = record["outputs"]
            if (record["schemaVersion"] != "2025-09-10" or record["synthetic"] is not False
                    or type(outputs["m"]) is not bool):
                raise ValueError("unsupported or synthetic Lake trace")
            source = module_source(package, name)
            if source.resolve() != package.resolve() / source.relative_to(package):
                raise ValueError("indirect module source")
            if read_header(source.read_text(encoding="utf-8")).is_module != outputs["m"]:
                raise ValueError("source and trace module modes differ")
            compiler = "Lean 4.37.1, commit 6be762c4573d467cf3159beda61a8e74cc269a36"
            if not any(isinstance(row, list) and len(row) == 2 and row[0] == compiler
                       for row in record["inputs"]):
                raise ValueError("wrong or missing compiler identity")
            source_suffix = ("lean", *source.relative_to(package).parts)
            source_rows = [
                row for row in record["inputs"] if isinstance(row, list) and len(row) == 2
                and isinstance(row[0], str) and (row[0] == str(source.resolve()) or
                    (relocated and Path(row[0]).is_absolute()
                     and Path(row[0]).parts[-len(source_suffix):] == source_suffix))
            ]
            if (len(source_rows) != 1 or not isinstance(source_rows[0][1], str)
                    or not re.fullmatch(r"[0-9a-f]{16}", source_rows[0][1])):
                raise ValueError("missing source identity")
            sources.append(source)
            source_hashes.append(source_rows[0][1])
            group = module_files(olean) if outputs["m"] else {".olean": olean}
            descriptors = outputs["o"] + ([outputs["r"], outputs["rs"]] if outputs["m"] else [])
            if len(descriptors) != len(group):
                raise ValueError("incomplete artifact descriptors")
            for (suffix, path), descriptor in zip(group.items(), descriptors, strict=True):
                if not isinstance(descriptor, str) or not re.fullmatch(r"[0-9a-f]{16}" + re.escape(suffix), descriptor):
                    raise ValueError(f"invalid descriptor for {suffix}")
                if path.is_symlink() or not path.is_file():
                    raise ValueError(f"missing or indirect artifact {path}")
                paths.append(path)
                expected.append(descriptor[:16])
        except (OSError, UnicodeError, ValueError, KeyError, TypeError) as error:
            raise IntegrityError(f"invalid Lake artifact group for {name}: {error}") from error

    command = [lake, "env", "lean", "--run", str(Path(__file__).with_name("LeanArtifactHashes.lean").resolve())]
    try:
        data = json.dumps([[str(path.resolve()) for path in group] for group in (paths, sources)])
        result = subprocess.run(command, cwd=package, env=env, input=data, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                check=False) if capture is None else capture(command, package, data)
    except OSError as error:
        raise IntegrityError(f"cannot run Lake artifact verification: {error}") from error
    if result.returncode:
        raise IntegrityError("Lake artifact verification failed: " + (result.stderr.strip() or result.stdout.strip()))
    try:
        actual = strict_json(result.stdout, "Lake artifact hashes")
    except ValueError as error:
        raise IntegrityError(f"invalid Lake artifact hashes: {error}") from error
    if not isinstance(actual, list) or len(actual) != len(expected) + len(source_hashes):
        raise IntegrityError("incomplete Lake artifact hashes")
    for path, want, got in zip(paths + sources, expected + source_hashes, actual, strict=True):
        if got != want:
            raise IntegrityError(f"Lake artifact differs from build trace: {path}")


def _module_path(name: str) -> Path:
    if not isinstance(name, str) or not all(
        re.fullmatch(r"[A-Za-z_][\w'!?]*", part) for part in name.split(".")
    ):
        raise IntegrityError(f"unsafe Lean module name {name!r}")
    return Path(*name.split(".")).with_suffix(".olean")


def _resolved_module_owners(package: Path, export: dict[str, Any], prefixes: Sequence[str],
                            dependency_roots: Mapping[str, Path], *,
                            recorded_toolchain_lib: Path | None = None) -> tuple[frozenset[str], frozenset[str]]:
    """Bind the compiled graph to the resolving compiler's actual artifact roots."""
    graph = _module_graph(export)
    artifacts = export.pop("resolved_artifacts", None)
    if not isinstance(artifacts, dict) or artifacts.keys() != graph.keys():
        raise IntegrityError("incomplete Lean resolved artifact inventory")
    toolchain = Path(_required_string(export.pop("toolchain_lib", None), "Lean toolchain library"))
    if not toolchain.is_absolute() or (recorded_toolchain_lib is not None and toolchain != recorded_toolchain_lib):
        raise IntegrityError(f"unapproved Lean toolchain library: {toolchain}")
    local = package / ".lake/build/lib/lean"
    physical_prefixes = (*prefixes, *PHYSICAL_PREFIXES)
    builtin, external = set(), set()
    for module, raw in artifacts.items():
        relative = _module_path(module)
        path = Path(os.path.abspath(package / _required_string(raw, f"{module} artifact")))
        if recorded_toolchain_lib is None and (path.resolve() != path or not path.is_file()):
            raise IntegrityError(f"missing or indirect resolved Lean artifact for {module}: {path}")
        owned = any(_matches_prefix(prefix, module) for prefix in physical_prefixes)
        if owned and path == local / relative:
            continue
        top = module.partition(".")[0]
        dependency = dependency_roots.get(PACKAGE_MODULES.get(top, ""))
        if not owned and top in CORE_MODULES and path == toolchain / relative:
            builtin.add(module)
        elif not owned and dependency is not None and path == dependency / relative:
            external.add(module)
        else:
            raise IntegrityError(f"unapproved resolved Lean artifact owner for {module}: {path}")
    for source, targets in graph.items():
        for target in targets:
            if target not in graph:
                raise IntegrityError(f"missing imported module in private export: {source} -> {target}")
            if source in builtin and target not in builtin:
                raise IntegrityError(f"Lean toolchain module imports a package module: {source} -> {target}")
    return frozenset(external), frozenset(builtin)


def export_environment(
    root: Path,
    modules: Iterable[str],
    *,
    owned_prefixes: Iterable[str] = OWNED_PREFIXES,
    reviewed_vendor: Mapping[str, str] | None = None,
    lake: str = "lake",
    isolated_fixture: bool = False,
    resolution: dict[str, Any] | None = None,
    graph_only: bool = False,
    env: Mapping[str, str] | None = None,
    capture=None,
) -> dict[str, Any]:
    """Run the pinned Lean exporter; optionally retain its actual resolved graph."""
    module_names = list(modules)
    if not module_names:
        raise IntegrityError("at least one Lean module is required for integrity export")
    package = (root / "lean").resolve()
    if isolated_fixture:
        require_fixture_package(root / "lean")
        dependencies = {}
    else:
        dependencies = {path.parents[3].name: path for path in package_artifact_roots(root / "lean")}
    prefixes = list(owned_prefixes)
    excluded = [] if isolated_fixture else declaration_exclusions(
        locked_vendor_files(root) if reviewed_vendor is None else reviewed_vendor)
    command = [lake, "env", "lean", "--run", "Zcash/Meta/IntegrityExport.lean", "--", "--check-closure"]
    if graph_only:
        command.append("--graph-only")
    for module in module_names:
        command.extend(("--module", _required_string(module, "Lean module")))
    for prefix in prefixes:
        command.extend(("--owned-prefix", _required_string(prefix, "owned module prefix")))
    for module in excluded:
        command.extend(("--dependency-module", module))
    result = subprocess.run(
        command,
        cwd=package,
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    ) if capture is None else capture(command, package)
    if result.returncode != 0:
        raise IntegrityError(
            "Lean integrity export failed: " + (result.stderr.strip() or result.stdout.strip())
        )
    try:
        value = strict_json(result.stdout, "Lean integrity export")
    except ValueError as error:
        raise IntegrityError(f"Lean integrity export did not emit JSON: {error}") from error
    if not isinstance(value, dict):
        raise IntegrityError("Lean integrity export must emit one object")
    if (value.get("requested_modules") != module_names or value.get("owned_prefixes") != prefixes
            or value.get("dependency_modules", []) != excluded):
        raise IntegrityError("Lean integrity export selection differs")
    if resolution is not None:
        resolution.update(modules=value.get("modules"), artifacts=value.get("resolved_artifacts"),
                          toolchain_lib=value.get("toolchain_lib"))
    external, builtin = _resolved_module_owners(package, value, prefixes, dependencies)
    if set(module_names) - {row["module"] for row in value["modules"]}:
        raise IntegrityError("Lean integrity export is missing requested modules")
    _check_source_headers(package, value, external=external, builtin=builtin)
    # The compiler pin owns the isolated toolchain graph. Keep the resolved
    # package graph (owned and locked third-party) in the contract.
    value["modules"] = [row for row in value["modules"] if row["module"] not in builtin]
    return value


def _proof_occurrence(first, other, declarations, worker):
    """Keep distinct generated equation proofs, never conflate private helpers.

    Lean may synthesize the same equation in independent imports. The kernel
    can select different private match equations or splitters in the two
    load orders, even when getModuleIdxFor? reports the same home. Check
    their exact compiled records and retain the exact proof per worker.
    """
    def reject():
        raise IntegrityError(f"contradictory duplicate declaration: {other['home_module']}::{other['name_text']}")

    scope = {"home_module", "proof_term_hash", "proof_dependencies"}
    # The exported environment can expose the body of a generated equation
    # in the library but not in an executable's narrower public imports.
    # Keep the bit per worker, without relaxing owner or proof checks.
    if first.get("exposed_body") != other.get("exposed_body"):
        # Lean also emits public defining equations and match congruences.
        # For those, require the same parent definition in both environments
        # and a direct type dependency on it.
        parent, _, suffix = first["name_text"].rpartition(".")
        congruence = re.search(r"\.match_\d+\.congr_eq_\d+$", first["name_text"])
        if first["visibility"] == "public" and (suffix == "eq_def" or congruence):
            definition = declarations.get(parent)
            if (not definition or definition["kind"] != "defn" or definition != worker.get(parent)
                    or parent not in first["dependencies"]["type"]):
                reject()
        elif first["visibility"] != "generated" or not re.fullmatch(r"eq_(?:\d+|def)", suffix):
            reject()
        if not (first["kind"] == "thm"
                and first.get("exported") is True and first.get("exposed_body") is True
                and other.get("exposed_body") is False and first.get("proof_term_hash")
                and other.get("proof_term_hash") and "proof_dependencies" in first
                and first["home_module"] == other["home_module"]):
            reject()
        scope.add("exposed_body")
    if (first["kind"] != "thm" or first.keys() != other.keys()
            or any(first[k] != other[k] for k in first.keys() - scope)):
        reject()
    left, right = (set(row.get("proof_dependencies", ())) for row in (first, other))
    if left == right:
        if first.get("proof_term_hash") != other.get("proof_term_hash"):
            reject()
    else:
        def helpers(names, index):
            result = {}
            for name in names:
                helper = index.get(name)
                if helper is None or helper["visibility"] != "private":
                    reject()
                local = name.removeprefix("_private." + helper["home_module"] + ".0.")
                if local == name or local in result:
                    reject()
                if helper["kind"] == "thm":
                    if (not re.search(r"\.match_\d+\.eq_\d+$", local)
                            or not helper.get("proof_term_hash") or "proof_dependencies" not in helper):
                        reject()
                elif (helper["kind"] != "defn" or helper["body"] is None
                      or not re.search(r"\.(?:splitter|_sparseCasesOn_\d+)$", local)):
                    reject()
                fields = {k: v for k, v in helper.items() if k not in ("home_module", "name", "name_text")}
                if local.endswith(".splitter"):
                    # Splitters can call their own private sparse matchers. Bind
                    # each such constant to its entire declaration before
                    # comparing the expressions modulo those names alone.
                    nested = [dep for dep in helper["dependencies"]["body"]
                              if dep.startswith(name + "._sparseCasesOn_")]
                    if nested:
                        fields["sparse"] = helpers(nested, index)
                        aliases = {dep: dep.removeprefix(name) for dep in nested}
                        fields["dependencies"] = {
                            key: [aliases.get(dep, dep) for dep in names]
                            for key, names in helper["dependencies"].items()
                        }
                        def scoped(value):
                            if isinstance(value, dict):
                                if "str" in value:
                                    for dep, alias in aliases.items():
                                        if value == index[dep]["name"]:
                                            return ("sparse", alias)
                                return {k: scoped(v) for k, v in value.items()}
                            if isinstance(value, list):
                                return [scoped(v) for v in value]
                            return value
                        fields["body"] = scoped(helper["body"])
                result[local] = fields
            return result
        if helpers(left - right, declarations) != helpers(right - left, worker):
            reject()
    return {k: other[k] for k in scope if k in other}


def merge_selected_environment(library, workers):
    """Assemble the maintained contract view, retaining its scoped `main` names.

    Lean may generate the same auxiliary name in more than one environment.
    Occurrences with distinct owners are not interchangeable. The maintained
    library-first order selects the contract occurrence, as in the full export.
    """
    declared = {row["name_text"]: row for row in library["declarations"]}
    imported = {row["module"]: row for row in library["modules"]}
    axioms = dict(library["axiom_modules"])
    violations = {canonical_json(row) for row in library["integrity_violations"]}
    occurrences = {}
    for module, export in workers:
        worker = None
        for row in export["declarations"]:
            name = row["name_text"]
            if row["home_module"] == module and name == "main":
                name = module + "#main"
                row = {**row, "name_text": name}
            previous = declared.setdefault(name, row)
            if previous is not row and previous != row:
                if worker is None:
                    worker = {r["name_text"]: r for r in export["declarations"]}
                occurrences.setdefault(module, {})[name] = _proof_occurrence(previous, row, declared, worker)
        for row in export["modules"]:
            if imported.setdefault(row["module"], row) != row:
                raise IntegrityError(f"conflicting module record: {row['module']}")
        for axiom, owner in export["axiom_modules"].items():
            if axioms.setdefault(axiom, owner) != owner:
                raise IntegrityError(f"conflicting axiom owner: {axiom}")
        violations.update(map(canonical_json, export["integrity_violations"]))
    return {**library, **({"worker_proof_occurrences": occurrences} if occurrences else {}),
            "declarations": [declared[name] for name in sorted(declared)],
            "modules": [imported[name] for name in sorted(imported)], "axiom_modules": axioms,
            "integrity_violations": [json.loads(row) for row in sorted(violations)]}


def export_selected_environment(root, modules, applications, **options):
    """Uncached, authoritative export for the maintained selector and checkpoint."""
    library = export_environment(root, modules, **options)

    # Keep one worker environment live at a time; each can contain hundreds
    # of megabytes of repeated elaborated data before decoding.
    return merge_selected_environment(library, ((name, export_environment(root, [name], **options))
                                                for name in applications))
