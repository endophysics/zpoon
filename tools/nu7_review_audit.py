#!/usr/bin/env python3
"""Export a source- and contract-bound NU7 and legacy-identity review audit."""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any, Iterable


TOOL_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOL_ROOT / "tools"))

import integrity
from lean_header import private_imports
from observations import source_closure
import zpoon


class AuditError(ValueError):
    """Raised when the checked-out source cannot produce a reviewable audit."""


GENERIC_HISTORICAL_REFINEMENT_ROOTS = (
    "Zcash.Chain.Historical.acceptedStep_prepared_sound",
    "Zcash.Chain.Historical.acceptedStep_sound",
    "Zcash.Chain.Historical.acceptedStep_native_sound",
    "Zcash.Chain.Historical.interpretedExecutionHistory_sound",
)

BYTE_RULES = {"rule:encoding:scalar-wire", "rule:transaction:legacy-v1-wire",
              "rule:validation:legacy-v1-original-fields", "rule:header:raw-wire",
              "rule:encoding:all-v1-block-framing", "rule:validation:all-v1-block-projection",
              "rule:encoding:shared-wire-words", "rule:sprout:bctv14-wire",
              "rule:sprout:bctv14-prefix-shape", "rule:sprout:public-value-adapter",
              "rule:transaction:effective-v2-wire", "rule:transaction:legacy-wire",
              "rule:encoding:mixed-legacy-block-framing", "rule:validation:legacy-original-fields",
              "rule:validation:mixed-legacy-block-projection", "rule:transaction:lossless-envelope",
              "rule:sprout:joinsplit-authorization", "rule:transaction:overwinter-v3-wire",
              "rule:sapling:spend-v4-wire", "rule:sapling:output-v4-wire",
              "rule:sprout:groth16-wire", "rule:transaction:sapling-v4-wire",
              "rule:transaction:supported-wire", "rule:encoding:supported-block-framing",
              "rule:validation:supported-original-fields", "rule:validation:supported-block-projection"}
BYTE_VERSION_WORD = "operation:transaction:raw-version-word"
LEGACY_IDENTITY_RULES = {
    "rule:transaction:pre-v5-identity",
    "rule:inherited:block-merkle",
}
REVIEW_SOURCE_RULES = BYTE_RULES | {
    "rule:transaction:historical-version-format",
    "rule:validation:historical-composition",
} | LEGACY_IDENTITY_RULES
POSITIVE_HISTORY_WITNESSES = {
    "Tests.HistoricalNu7SourceHistory.nu7_source_history_witness": (
        "synthetic source-model non-vacuity; native primitive meanings are supplied"
    ),
    "Tests.HistoricalNu7SourceHistory.nu7_executable_history_witness": (
        "finite executable trace witness; not an independence proof"
    ),
    "Tests.HistoricalNu7SourceHistory.nu7_source_history_monetary": (
        "source monetary theorem applied to the synthetic source-history witness"
    ),
    "Tests.HistoricalNu7SourceHistory.height_one_predecessor_mature_at_nu7": (
        "finite source-relation maturity witness; not a genuine-native execution claim"
    ),
    "Tests.HistoricalNu7SourceHistory.sprout_frozen_through_nu7": (
        "finite synthetic source-history witness; not a cryptography or ancestry proof"
    ),
}

NEGATIVE_CONTROL_ID = "registered source predicate alias through acceptPrepared"


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AuditError(message)




def _requirements(document: dict[str, Any]) -> dict[str, Any]:
    requirements = document.get("requirements", document)
    require(isinstance(requirements, dict), "catalog/contract requirements must be an object")
    return requirements


def registered_source_owners(document: dict[str, Any]) -> dict[str, dict[str, list[str]]]:
    """Derive the source-root ownership inventory used by the integrity gate."""
    owners: dict[str, dict[str, list[str]]] = {}
    requirements = _requirements(document)
    rules = requirements.get("rules")
    operations = requirements.get("operations")
    require(isinstance(rules, list), "catalog/contract rules must be an array")
    require(isinstance(operations, list), "catalog/contract operations must be an array")

    for rule in rules:
        require(isinstance(rule, dict), "catalog/contract rule must be an object")
        rule_id = rule.get("id")
        specifications = rule.get("spec")
        require(isinstance(rule_id, str) and rule_id, "catalog/contract rule has no id")
        require(isinstance(specifications, list), f"rule {rule_id} specification roots must be an array")
        for declaration in specifications:
            require(isinstance(declaration, str) and declaration,
                    f"rule {rule_id} has an invalid specification root")
            owners.setdefault(declaration, {"rules": [], "operations": []})["rules"].append(rule_id)

    for operation in operations:
        require(isinstance(operation, dict), "catalog/contract operation must be an object")
        operation_id = operation.get("id")
        definition = operation.get("definition")
        require(isinstance(operation_id, str) and operation_id, "catalog/contract operation has no id")
        if definition is None:
            continue
        require(isinstance(definition, dict), f"operation {operation_id} definition must be an object")
        if definition.get("kind") != "lean":
            continue
        declaration = definition.get("declaration")
        require(isinstance(declaration, str) and declaration,
                f"operation {operation_id} has an invalid Lean definition root")
        owners.setdefault(declaration, {"rules": [], "operations": []})["operations"].append(operation_id)

    return {
        declaration: {kind: sorted(set(values)) for kind, values in ownership.items()}
        for declaration, ownership in sorted(owners.items())
    }


def selected_source_roots(catalog: dict[str, Any]) -> set[str]:
    """Select the source roots of the NU7 and legacy-byte review surfaces."""
    requirements = _requirements(catalog)
    rules = requirements["rules"]
    selected_rules = {
        rule["id"] for rule in rules
        if rule["id"] in REVIEW_SOURCE_RULES or "NU7" in rule.get("upgrades", [])
    }
    roots = {
        declaration
        for rule in rules if rule["id"] in selected_rules
        for declaration in rule["spec"]
    }
    roots.update(
        operation["definition"]["declaration"]
        for operation in requirements["operations"]
        if operation.get("rule") in selected_rules
        and isinstance(operation.get("definition"), dict)
        and operation["definition"].get("kind") == "lean"
    )
    return roots


def declaration_view(row: dict[str, Any], module_graph: dict[str, list[str]]) -> dict[str, Any]:
    dependencies = row["dependencies"]
    return {
        "name": row["name_text"],
        "homeModule": row["home_module"],
        "homeModuleDirectImports": module_graph.get(row["home_module"], []),
        "kind": row["kind"],
        "visibility": row["visibility"],
        "elaboratedType": row["type"],
        "premises": row["premises"],
        "definitionBody": row["body"],
        "elaboratedDependencies": {
            "type": dependencies["type"],
            "body": dependencies["body"],
            "semantic": dependencies["semantic"],
            "owned": dependencies["owned"],
        },
        "axioms": row["axioms"],
        "compiler": row["compiler"],
    }


def _target_rows(export: dict[str, Any], names: Iterable[str]) -> dict[str, dict[str, Any]]:
    rows = {row["name_text"]: row for row in export["declarations"]}
    missing = sorted(set(names) - rows.keys())
    require(not missing, f"compiled export is missing selected declarations: {missing}")
    return rows


def kernel_reports(root: Path, target_rows: dict[str, dict[str, Any]]) -> dict[str, dict[str, Any]]:
    """Ask Lean for the compiled declaration and proof-term dependency records."""
    names = sorted(target_rows)
    modules = sorted({row["home_module"] for row in target_rows.values()})
    package = root / "lean"
    subprocess.run(
        [zpoon.LAKE, "--no-ansi", "build", "Zcash.Meta.Nu7ReviewAudit", *modules],
        cwd=package,
        check=True,
    )
    source = "\n".join([
        "module", "", "import Zcash.Meta.Nu7ReviewAudit",
        *private_imports(package, modules),
        "",
        *(f"#nu7_review_audit {name}" for name in names),
        "",
    ])
    with tempfile.TemporaryDirectory(prefix="zpoon-nu7-review-audit-") as temporary:
        probe = Path(temporary) / "Audit.lean"
        probe.write_text(source, encoding="utf-8")
        completed = subprocess.run(
            [zpoon.LAKE, "env", "lean", str(probe)],
            cwd=package,
            check=False,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
    if completed.returncode:
        raise AuditError(completed.stdout + completed.stderr)
    try:
        records = [json.loads(line) for line in completed.stdout.splitlines() if line]
    except json.JSONDecodeError as error:
        raise AuditError(f"compiled audit emitted non-JSON output: {error}") from error
    reports = {record.get("name"): record for record in records}
    require(len(reports) == len(records), "compiled audit emitted duplicate declaration records")
    require(set(reports) == set(names), "compiled audit did not cover the selected declarations")
    return reports


def parse_arguments() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path("."), help="extracted checkout root")
    parser.add_argument("output", type=Path, help="fresh JSON audit path")
    return parser.parse_args()


def main() -> int:
    arguments = parse_arguments()
    root = arguments.root.resolve(strict=True)
    require(root == TOOL_ROOT, "run this checkout's tools/nu7_review_audit.py against the same checkout")
    output = arguments.output if arguments.output.is_absolute() else root / arguments.output
    output = output.resolve()
    require(not output.exists(), "audit output must be fresh")
    source = source_closure(root)

    catalog = zpoon.catalog.load(root)
    contract_path = root / "requirements/current-contract.json"
    contract = integrity.read_contract(contract_path)
    model, export = zpoon.current_model({**catalog, "configuration_inputs": zpoon.offline_config.check(root)})
    gate = integrity.check(root, model, export, contract_path)
    require(gate.ok, "authoritative integrity gate did not pass: " +
            "; ".join([*gate.differences, *gate.violations]))

    catalog_owners = registered_source_owners(catalog)
    contract_owners = registered_source_owners(contract)
    require(catalog_owners == contract_owners,
            "selected contract registered-source inventory differs from the catalog")
    source_names = selected_source_roots(catalog)
    require(source_names <= catalog_owners.keys(), "selected source roots are absent from registered ownership")

    claims = {claim["id"]: claim for claim in contract["claims"]}
    nu7_claims = {claim_id: claim for claim_id, claim in claims.items() if ":nu7-" in claim_id}
    registered_claims = {claim["id"]: claim["declaration"] for rule in catalog["rules"]
                         for claim in rule["claims"] if ":nu7-" in claim["id"]}
    require(registered_claims and {name: row["declaration"] for name, row in nu7_claims.items()} == registered_claims,
            "NU7 claim inventory differs from the registered source catalog")
    difficulty_claims = {claim["id"]: claims[claim["id"]] for rule in catalog["rules"]
                         if rule["id"] == "rule:header:contextual-validity" for claim in rule["claims"]}
    legacy_identity_ids = {
        claim_id
        for operation in catalog["operations"] if operation["rule"] in LEGACY_IDENTITY_RULES
        for claim_id in operation["claims"]
    }
    legacy_identity_claims = {claim_id: claims[claim_id] for claim_id in legacy_identity_ids}
    registered_legacy_identity_claims = {
        claim["id"]: claim["declaration"]
        for rule in catalog["rules"] if rule["id"] in LEGACY_IDENTITY_RULES
        for claim in rule["claims"]
    }
    require({name: row["declaration"] for name, row in legacy_identity_claims.items()}
            == registered_legacy_identity_claims,
            "legacy identity claim inventory differs from the registered source catalog")
    byte_ids = {claim for operation in catalog["operations"]
                if operation["rule"] in BYTE_RULES or operation["id"] == BYTE_VERSION_WORD
                for claim in operation["claims"]}
    byte_claims = {name: claims[name] for name in byte_ids}

    witness_export = integrity.export_environment(
        root, ["Tests.HistoricalNu7SourceHistory"], owned_prefixes=("Zcash", "Tests"), lake=zpoon.LAKE
    )
    rows = _target_rows(export, source_names | set(GENERIC_HISTORICAL_REFINEMENT_ROOTS) |
                        {claim["declaration"] for claim in (*nu7_claims.values(), *difficulty_claims.values(),
                                                             *legacy_identity_claims.values(), *byte_claims.values())})
    rows.update(_target_rows(witness_export, POSITIVE_HISTORY_WITNESSES))
    module_graph = integrity._module_graph(export)
    module_graph.update(integrity._module_graph(witness_export))

    targets: dict[str, list[dict[str, str]]] = defaultdict(list)
    for name in sorted(source_names):
        targets[name].append({"role": "registered-source-root"})
    for name in GENERIC_HISTORICAL_REFINEMENT_ROOTS:
        targets[name].append({"role": "generic-historical-execution-to-source-refinement"})
    for claim_id, claim in sorted(nu7_claims.items()):
        targets[claim["declaration"]].append({"role": "nu7-claim", "claimId": claim_id})
    for claim_id, claim in sorted(difficulty_claims.items()):
        targets[claim["declaration"]].append({"role": "difficulty-semantics-claim", "claimId": claim_id})
    for claim_id, claim in sorted(legacy_identity_claims.items()):
        targets[claim["declaration"]].append({"role": "legacy-identity-claim", "claimId": claim_id})
    for claim_id, claim in sorted(byte_claims.items()):
        targets[claim["declaration"]].append({"role": "byte-semantics-claim", "claimId": claim_id})
    for name, scope in POSITIVE_HISTORY_WITNESSES.items():
        targets[name].append({"role": "positive-history-witness", "scope": scope})

    reports = kernel_reports(root, {name: rows[name] for name in targets})
    allowed_axioms = set(contract["allowed_axioms"]["global"])
    for name, report in reports.items():
        require(set(report["axioms"]) <= allowed_axioms,
                f"compiled audit found unallowed axioms for {name}: {report['axioms']}")
        row = rows[name]
        require(report["kind"] == row["kind"] and report["axioms"] == row["axioms"]
                and report["directTypeDependencies"] == row["dependencies"]["type"],
                f"compiled kernel record differs from the elaborated export for {name}")

    declared_contracts = {row["name_text"]: row for row in contract["declarations"]}
    for claim_id, claim in {**nu7_claims, **difficulty_claims, **legacy_identity_claims, **byte_claims}.items():
        declaration = claim["declaration"]
        require(declared_contracts[declaration]["type_digest"] == integrity.digest(rows[declaration]["type"]),
                f"selected contract type digest differs for {claim_id}")

    forbidden_import_routes = integrity.check_import_graph(export, contract["import_policy"])
    primitive_violations = integrity.primitive_boundary_violations(
        export, {row["name_text"]: row for row in export["declarations"]}
    )
    require(not forbidden_import_routes, "authoritative import policy found forbidden routes")
    require(not primitive_violations, "authoritative primitive boundary found violations")
    require(source_closure(root) == source, "source changed during the compiled audit")

    audit = {
        "schemaVersion": 3,
        "sourceSha256": source,
        "contractSha256": contract["digest"],
        "toolchain": export["toolchain"],
        "reproduction": {
            "command": ["python3", "-B", "tools/nu7_review_audit.py", "evidence/lean-audit.json"],
            "outputRequirement": "the requested audit output must not already exist",
        },
        "authoritativeIntegrityGate": {
            "implementation": "tools/integrity.py:integrity.check",
            "policyScope": {
                "selectedImportPolicy": model["import_policy"],
                "registeredImportPolicy": contract["import_policy"],
                "registeredSpecificationScope": model["import_policy"]["specification"],
            },
            "checkedOutcomes": {
                "contractMatchesCurrentElaboration": gate.ok,
                "contractDifferences": gate.differences,
                "integrityViolations": gate.violations,
                "forbiddenImportRoutes": forbidden_import_routes,
                "primitiveBoundaryViolations": primitive_violations,
            },
        },
        "dependencyInterpretation": {
            "elaboratedExport": (
                "IntegrityExport supplies elaborated declarations, source definition bodies, owned "
                "dependencies, and real .olean import routes; these are checked by the authoritative gate."
            ),
            "kernelDependencyReport": (
                "The compiled type/value/proof-term dependency records below are inspection evidence. "
                "They are not a second independence policy or a replacement for the authoritative gate."
            ),
        },
        "registeredSourceOwnership": {
            "catalogAndContractMatch": True,
            "selectedRuleIds": sorted({
                rule["id"] for rule in catalog["rules"]
                if rule["id"] in REVIEW_SOURCE_RULES or "NU7" in rule.get("upgrades", [])
            }),
            "roots": [
                {
                    "registeredBy": catalog_owners[name],
                    "elaboratedDeclaration": declaration_view(rows[name], module_graph),
                }
                for name in sorted(source_names)
            ],
        },
        "rootInventory": {
            "genericHistoricalExecutionToSourceRefinements": list(GENERIC_HISTORICAL_REFINEMENT_ROOTS),
            "nu7Claims": [
                {"id": claim_id, "declaration": claim["declaration"]}
                for claim_id, claim in sorted(nu7_claims.items())
            ],
            "difficultySemanticsClaims": [
                {"id": claim_id, "declaration": claim["declaration"]}
                for claim_id, claim in sorted(difficulty_claims.items())
            ],
            "byteSemanticsClaims": [
                {"id": claim_id, "declaration": claim["declaration"]}
                for claim_id, claim in sorted(byte_claims.items())
            ],
            "legacyIdentityClaims": [
                {"id": claim_id, "declaration": claim["declaration"]}
                for claim_id, claim in sorted(legacy_identity_claims.items())
            ],
            "positiveHistoryWitnesses": [
                {"declaration": name, "scope": scope}
                for name, scope in POSITIVE_HISTORY_WITNESSES.items()
            ],
        },
        "historicalPrimitiveAssumptions": catalog["historical_primitives"],
        "compiledDeclarations": [
            {
                "roles": targets[name],
                "elaboratedExport": declaration_view(rows[name], module_graph),
                "kernelDependencies": reports[name],
            }
            for name in sorted(targets)
        ],
        "requiredNegativeControl": {
            "id": NEGATIVE_CONTROL_ID,
            "requiredGate": "lean-integrity",
            "controlScript": "tests/lean_integrity_mutations.py",
            "receiptSelector": f"mutations contains {NEGATIVE_CONTROL_ID}",
            "scope": (
                "A compiled alias of the registered SourceAcceptedHistory predicate calls the actual "
                "Zcash.Validation.Historical.acceptPrepared production entry. The shared registered "
                "source-owner import policy must report its forbidden elaborated route."
            ),
        },
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("x", encoding="utf-8") as stream:
        json.dump(audit, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(f"{len(audit['compiledDeclarations'])} compiled declarations; "
          f"{len(source_names)} registered source roots; {len(nu7_claims)} NU7 claims")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (AuditError, integrity.IntegrityError, subprocess.CalledProcessError) as error:
        print(f"nu7 review audit: {error}", file=sys.stderr)
        raise SystemExit(1)
