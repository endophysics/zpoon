#!/usr/bin/env python3
"""Regression controls for elaborated integrity contracts, not source-text hashes."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import integrity


def constant(name: str) -> dict:
    return {"const": name, "levels": []}


def premise(name: str, binder_info: str = "default") -> dict:
    return {
        "forallE": {
            "name": name,
            "type": constant("Prop"),
            "body": constant("Prop"),
            "bi": binder_info,
        }
    }


def declaration(
    name: str,
    kind: str,
    expression: dict,
    *,
    body: dict | None = None,
    dependencies: tuple[str, ...] = (),
    axioms: tuple[str, ...] = (),
) -> dict:
    return {
        "name": {"str": [None, name]},
        "name_text": name,
        "kind": kind,
        "home_module": "Zcash.Spec",
        "visibility": "public",
        "level_params": [],
        "type": expression,
        "premises": [],
        "body": body,
        "dependencies": {
            "type": list(dependencies),
            "body": list(dependencies if body is not None else ()),
            "semantic": list(dependencies),
            "owned": list(dependencies),
        },
        "axioms": list(axioms),
        "compiler": {
            "unsafe": False,
            "partial": False,
            "safety": "safe",
            "implemented_by": None,
            "extern": False,
            "compiler_lowering_of": None,
        },
        "integrity_violations": [],
    }


def export(*, definition_body: dict | None = None, theorem_type: dict | None = None) -> dict:
    semantic = declaration(
        "Zcash.Spec.semanticGuard",
        "defn",
        constant("Prop"),
        body=definition_body or constant("True"),
    )
    theorem = declaration(
        "Zcash.Proofs.acceptance",
        "thm",
        theorem_type or constant("Prop"),
    )
    return {
        "schema": integrity.LEAN_EXPORT_SCHEMA,
        "toolchain": {"lean": "4.35.0"},
        "modules": [
            {"module": "Zcash.Spec", "imports": []},
            {"module": "Zcash.Proofs", "imports": [{"module": "Zcash.Spec"}]},
        ],
        "declarations": [semantic, theorem],
        "integrity_violations": [],
    }


def catalog(*, import_policy: dict | None = None) -> dict:
    return {
        "sources": [{"id": "source.consensus", "disposition": "consensus"}],
        "obligations": [{"id": "obligation.coinbase", "source": "source.consensus"}],
        "reviewed_obligations": ["obligation.coinbase"],
        "operations": [{"id": "operation.coinbase", "definition": {"kind": "lean", "declaration": "Zcash.Spec.semanticGuard"},
                        "executors": [{"kind": "lean", "declaration": "Zcash.Spec.semanticGuard"}]}],
        "rules": [
            {
                "id": "rule.acceptance",
                "domain": "validation",
                "spec": ["Zcash.Spec.semanticGuard"],
                "exec": [],
                "obligations": ["obligation.coinbase"],
                "claims": [
                    {
                        "id": "claim.acceptance",
                        "declaration": "Zcash.Proofs.acceptance",
                        "kind": "soundness",
                        "scope": "configured",
                    }
                ],
                "scenarios": ["scenario.reject"],
            }
        ],
        "scenarios": [{"id": "scenario.reject", "mode": "bounded"}],
        "discrepancies": [],
        "allowed_axioms": {"global": [], "claims": {}},
        "import_policy": import_policy or {"forbidden": []},
    }


class ElaboratedIntegrityContractRegression(unittest.TestCase):
    def proposed(self, document: dict, environment: dict) -> dict:
        return integrity.propose(ROOT, document, environment)

    def test_definition_body_change_changes_transitive_semantic_digest(self):
        before = self.proposed(catalog(), export(definition_body=constant("True")))
        after = self.proposed(catalog(), export(definition_body=constant("False")))
        self.assertIn(
            "definition Zcash.Spec.semanticGuard: semantic body or owned dependency changed",
            integrity.differences(before, after),
        )

    def test_extra_implicit_premise_changes_claim_statement(self):
        before = self.proposed(catalog(), export(theorem_type=constant("Prop")))
        changed = export(theorem_type=premise("inst", "instImplicit"))
        changed["declarations"][1]["premises"] = [
            {
                "name": {"str": [None, "inst"]},
                "name_text": "inst",
                "binder_info": "instImplicit",
                "type": constant("Prop"),
            }
        ]
        after = self.proposed(catalog(), changed)
        self.assertIn("claim claim.acceptance: elaborated statement changed", integrity.differences(before, after))

    def test_rule_and_its_scenario_cannot_disappear_from_selected_contract(self):
        before = self.proposed(catalog(), export())
        deleted = catalog()
        deleted["rules"] = []
        deleted["obligations"] = []
        deleted["reviewed_obligations"] = []
        deleted["operations"] = []
        deleted["scenarios"] = []
        after = self.proposed(deleted, export())
        differences = integrity.differences(before, after)
        self.assertIn("obligation removed: obligation.coinbase", differences)
        self.assertIn("operation removed: operation.coinbase", differences)
        self.assertIn("rule removed: rule.acceptance", differences)
        self.assertIn("scenario removed: scenario.reject", differences)
        self.assertIn("claim removed: claim.acceptance", differences)

    def test_real_forbidden_import_path_is_rejected(self):
        policy = {
            "forbidden": [
                {
                    "id": "spec-no-runtime",
                    "from_prefix": "Zcash.Spec",
                    "to_prefix": "Zcash.Runtime",
                }
            ]
        }
        environment = export()
        environment["modules"][0]["imports"] = [{"module": "Zcash.Runtime.Protocol"}]
        proposal = self.proposed(catalog(import_policy=policy), environment)
        self.assertIn(
            "import policy spec-no-runtime forbids Zcash.Spec -> Zcash.Runtime.Protocol",
            proposal["integrity"]["violations"],
        )

    def test_registered_owner_is_checked_even_without_a_spec_suffix(self):
        environment = export()
        environment["declarations"][0]["home_module"] = "Zcash.Historical.Relation"
        environment["modules"] += [
            {"module": "Zcash.Historical.Relation", "imports": [{"module": "Zcash.Historical.Exec"}]},
            {"module": "Zcash.Historical.Exec", "imports": []},
        ]
        policy = integrity.selected_import_policy([row["module"] for row in environment["modules"]], [])
        candidate = self.proposed(catalog(import_policy=policy), environment)
        self.assertIn("registered specification Zcash.Spec.semanticGuard in Zcash.Historical.Relation "
                      "is not reachable from Zcash.Spec", candidate["integrity"]["violations"])
        self.assertIn("import policy spec:Zcash.Historical.Relation->Zcash.Historical.Exec forbids "
                      "Zcash.Historical.Relation -> Zcash.Historical.Exec", candidate["integrity"]["violations"])

        environment["declarations"][0]["home_module"] = "Zcash.Historical.Exec"
        candidate = self.proposed(catalog(import_policy=policy), environment)
        self.assertIn("specification owner Zcash.Historical.Exec is in executable/transport layer "
                      "Zcash.Historical.Exec", candidate["integrity"]["violations"])

    def test_scope_rejects_nonexistent_lean_operation_owner(self):
        document = catalog()
        document["operations"][0]["executors"][0]["declaration"] = "Zcash.NoSuchOwner"
        result = self.proposed(document, export())
        self.assertIn("operation operation.coinbase references missing Lean owner Zcash.NoSuchOwner",
                      result["integrity"]["violations"])

    def test_wrong_claim_premise_is_not_a_catalog_label_change(self):
        baseline = self.proposed(catalog(), export(theorem_type=constant("Prop")))
        weakened = self.proposed(catalog(), export(theorem_type=premise("guard")))
        differences = integrity.differences(baseline, weakened)
        self.assertIn("claim claim.acceptance: elaborated statement changed", differences)
        self.assertIn("declaration Zcash.Proofs.acceptance: elaborated type changed", differences)

    def test_role_cannot_relabel_an_endpoint_absent_from_the_elaborated_statement(self):
        document = catalog()
        environment = export(theorem_type=constant("Zcash.Spec.semanticGuard"))
        environment["declarations"][-1]["dependencies"]["type"] = ["Zcash.Spec.semanticGuard"]
        document["theorem_roles"] = [{
            "operation": "operation.coinbase",
            "claim": "claim.acceptance",
            "role": "source_property",
            "direction": "none",
            "source_predicates": ["Zcash.Spec.semanticGuard"],
            "executable_predicates": [],
        }]
        baseline = self.proposed(document, environment)
        self.assertFalse(baseline["integrity"]["violations"])
        document["theorem_roles"][0]["source_predicates"] = ["Zcash.Proofs.acceptance"]
        changed = self.proposed(document, environment)
        self.assertIn("theorem role metadata changed", integrity.differences(baseline, changed))
        self.assertIn("theorem role 0 endpoint Zcash.Proofs.acceptance is absent from elaborated "
                      "statement for claim.acceptance", changed["integrity"]["violations"])

    def test_optional_configuration_inputs_are_bound_and_reported(self):
        baseline_document = catalog()
        baseline_document["configuration_inputs"] = {
            "tools/config_generator.py": "0" * 64,
        }
        changed_document = catalog()
        changed_document["configuration_inputs"] = {
            "tools/config_generator.py": "1" * 64,
        }
        baseline = self.proposed(baseline_document, export())
        changed = self.proposed(changed_document, export())
        self.assertEqual(
            baseline["configuration"],
            {"inputs": {"tools/config_generator.py": "0" * 64}},
        )
        self.assertIn("configuration inputs changed", integrity.differences(baseline, changed))

        invalid = catalog()
        invalid["configuration_inputs"] = {"../generated.py": "0" * 64}
        with self.assertRaisesRegex(integrity.IntegrityError, "unsafe path"):
            self.proposed(invalid, export())


if __name__ == "__main__":
    unittest.main()
