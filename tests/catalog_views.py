#!/usr/bin/env python3
"""Derived graph and query controls for the current requirement catalog."""
from __future__ import annotations
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import catalog, upgrade_identities
sys.path.insert(0, str(ROOT / "tools"))
from execution import CONTROL_GATES
import integrity
import zpoon


class CatalogViews(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = catalog.load(ROOT)
        cls.selected_claims = {
            claim["id"]: claim
            for claim in integrity.read_contract(ROOT / "requirements/current-contract.json")["claims"]
        }

    def test_graph_exposes_obligation_and_scoped_operation_edges(self) -> None:
        graph = catalog.graph(self.catalog)
        kinds = {edge["kind"] for edge in graph["edges"]}
        self.assertTrue({
            "source_support", "semantic_dependency", "composition_dependency",
            "executable_refinement", "proof_dependency", "primitive_assumption",
            "test_coverage", "domain_ownership", "upgrade_applicability",
            "contains_obligation", "obligation_ownership", "operation_ownership",
            "operation_definition", "operation_executor", "operation_claim",
            "scenario_applicability",
        }.issubset(kinds))
        node_kinds = {node["kind"] for node in graph["nodes"]}
        self.assertIn("native_premise", node_kinds)
        self.assertIn("operation", node_kinds)
        self.assertIn("obligation", node_kinds)
        self.assertIn("domain", node_kinds)
        self.assertIn("upgrade", node_kinds)
        self.assertIn("query", node_kinds)
        self.assertTrue({"query_scope", "query_root"}.issubset(kinds))

    def test_domain_upgrade_and_affected_queries_derive_from_one_model(self) -> None:
        header = catalog.view(self.catalog, domain="header", missing=True)
        self.assertTrue(header["rules"])
        self.assertTrue(all(rule["domain"] == "header" for rule in header["rules"]))
        overwinter = catalog.view(self.catalog, upgrade="Overwinter")
        overwinter_ids = {rule["id"] for rule in overwinter["rules"]}
        self.assertTrue({
            "rule:header:compact-work",
            "rule:header:contextual-validity",
            "rule:transparent:state-transition",
            "rule:validation:historical-composition",
        }.issubset(overwinter_ids))
        affected = catalog.view(self.catalog, affected="rule:types:hash-outpoint")
        affected_ids = {rule["id"] for rule in affected["rules"]}
        self.assertIn("rule:types:hash-outpoint", affected_ids)
        self.assertIn("rule:encoding:canonical-bytes", affected_ids)

    def test_compact_scalar_refinement_is_not_header_admission_or_native_work(self) -> None:
        selected = catalog.semantic_inventory.view(
            self.catalog, catalog.view(self.catalog, domain="header", upgrade="Sprout"),
            selected_claims=self.selected_claims,
        )
        operations = {row["id"]: row for row in selected["operations"]}
        for suffix, obligation, declaration, source in (
            ("target", "obligation:header:compact-target", "decodeCompact_eq_some_iff", "SourceCompactTarget"),
            ("work", "obligation:header:compact-work", "workFor_eq_some_iff", "SourceCompactWork"),
        ):
            with self.subTest(component=suffix):
                operation = operations[f"operation:header:historical-compact-{suffix}"]
                self.assertEqual(operation["obligations"], [obligation])
                for direction in ("forward", "converse"):
                    proof, = [row for row in operation["refinement"][direction]["claims"]
                              if row["declaration"] == f"Zcash.Header.Compact.{declaration}"]
                    self.assertEqual(proof["role"]["source_predicates"], [f"Zcash.Header.Compact.{source}"])
                    self.assertEqual(proof["selected_statement"]["status"], "selected")
        target_gaps = operations["operation:header:historical-compact-target"]["remaining_work"]
        work_gaps = operations["operation:header:historical-compact-work"]["remaining_work"]
        self.assertIn("profile target limit", " ".join(target_gaps))
        self.assertIn("u128", " ".join(work_gaps))

    def test_legacy_v1_wire_evidence_does_not_claim_native_framing_or_era_admission(self) -> None:
        selected = catalog.semantic_inventory.view(
            self.catalog, catalog.view(self.catalog, upgrade="Sprout"),
            selected_claims=self.selected_claims,
        )
        ops = {row["id"]: row for row in selected["operations"]}
        body_id = "operation:transaction:legacy-v1-body"
        body = ops[body_id]
        self.assertEqual(body["applicability"]["transaction_formats"], {"kind": "listed", "versions": [1]})
        self.assertEqual(body["semantics"]["declaration"], "Zcash.Transaction.V1.ViewWireSpec")
        for direction in ("forward", "converse"):
            proof, = [row for row in body["refinement"][direction]["claims"]
                      if row["declaration"] == "Zcash.Transaction.V1.decodeExact_view_iff"]
            self.assertEqual(proof["selected_statement"]["status"], "selected")
        original = ops["operation:transaction:legacy-v1-original-byte-reconstruction"]
        proof, = original["properties"]
        self.assertEqual(proof["role"]["executable_predicates"], ["Zcash.Transaction.V1.encode"])
        self.assertEqual(proof["selected_statement"]["status"], "selected")
        check = ops["operation:validation:legacy-v1-native-projection-check"]
        self.assertEqual(check["execution"]["native"], [])
        indexed, = check["properties"]
        self.assertIn("Zcash.Validation.Historical.V1Projection.BlockFraming",
                      indexed["selected_statement"]["statement_dependencies"])
        nu7 = {row["id"] for row in catalog.view(self.catalog, upgrade="NU7")["operations"]}
        self.assertNotIn(body_id, nu7)
        self.assertIn("operation:transaction:raw-version-word", nu7)
        backlog = {row["id"]: row for row in selected["backlog"]}
        for gap in ("original-v2-to-v6-bodies", "original-block-header-framing", "original-provider-assumptions"):
            self.assertIn(gap, backlog)

    def test_missing_coverage_exposes_scoped_gaps_not_completeness(self) -> None:
        missing = catalog.missing_coverage(self.catalog)
        self.assertTrue(missing["source_classification"])
        self.assertTrue(missing["obligation_gaps"])
        self.assertTrue(missing["operation_gaps"])
        self.assertTrue(any(row["kind"] == "unresolved_dependency" for row in missing["rule_links"]))
        self.assertEqual(missing["source_coverage"], [])
        offline = {operation["id"].rsplit(":", 1)[-1]: operation
                   for operation in catalog.view(self.catalog, upgrade="NU7")["operations"]
                   if operation["rule"] == "rule:validation:offline-composition"}
        self.assertEqual(set(offline), {"offline-preparation", "offline-completion", "offline-completeness",
                                       "offline-projection-fidelity"})
        self.assertEqual(offline["offline-preparation"]["claims"], ["claim:validation:offline-prepare"])
        self.assertEqual(offline["offline-completion"]["claims"], ["claim:validation:offline-receipts"])
        self.assertEqual(offline["offline-completeness"]["support"], "unknown")
        self.assertEqual(offline["offline-completeness"]["claims"], [])
        self.assertTrue(all(operation["rule"] != "rule:validation:offline-composition"
                            for operation in catalog.view(self.catalog, upgrade="NU5")["operations"]))
        blossom = catalog.view(self.catalog, upgrade="Blossom")
        self.assertIn("rule:commitments:merkle-and-history",
                      {rule["id"] for rule in blossom["rules"]})
        nu5 = catalog.view(self.catalog, upgrade="NU5")
        nu5_obligations = {row["id"]: row for row in nu5["obligations"]}
        self.assertEqual(nu5_obligations["obligation:nu5:deployment-schedule"]["support"], "partial")
        self.assertEqual(nu5_obligations["obligation:nu5:v4-v5-pool-policy"]["support"], "partial")
        self.assertTrue(nu5_obligations["obligation:nu5:v4-v5-pool-policy"]["unknown_gaps"])
        continuous = next(row for row in nu5["operations"] if row["id"] == "operation:validation:nu5-continuous")
        self.assertEqual(set(continuous["claims"]), {"claim:validation:historical-step", "claim:validation:historical-ancestry"})
        self.assertNotIn("operation:validation:nu5-continuous",
                         {row["id"] for row in catalog.view(self.catalog, upgrade="NU6")["operations"]})
        nu5_scenarios = {row["id"]: row for row in nu5["scenarios"]}
        self.assertEqual(nu5_scenarios["scenario:nu5-historical-composition"]["required_families"], [
            "nu5-genesis-handoff", "nu5-mixed-formats", "nu5-orchard-spend",
            "nu5-orchard-state", "nu5-negative-controls", "nu5-orchard-circuit",
            "nu5-zip212-active", "nu5-zip216-canonical",
        ])

    def test_nu5_queries_require_the_repaired_historical_operations_and_source_edges(self) -> None:
        nu5 = catalog.view(self.catalog, upgrade="NU5")
        operations = {row["id"]: row for row in nu5["operations"]}
        required_operations = {
            "operation:validation:historical-raw-step": "historical-sprout-through-nu5",
            "operation:header:historical-retarget": "historical-before-nu7",
            "operation:upgrades:historical-candidate-policy": "historical-sprout-through-nu5",
            "operation:validation:historical-ancestry": "historical-sprout-through-nu5",
            "operation:validation:historical-projection-fidelity": "historical-sprout-through-nu5",
            "operation:encoding:zip216-jubjub-rejection": "configured-historical-nu5",
            "operation:sapling:historical-coinbase-plaintext": "historical-canopy-through-nu5",
            "operation:orchard:historical-nu5-state": "historical-nu5",
        }
        self.assertEqual(
            {operation_id: operations[operation_id]["revision"]
             for operation_id in required_operations},
            required_operations,
        )
        self.assertTrue(all(
            "NU5" in operations[operation_id]["upgrades"]
            for operation_id in required_operations
        ))
        encoding = operations["operation:encoding:zip216-jubjub-rejection"]
        self.assertEqual(
            {(e["path"], e["symbol"]) for e in encoding["executors"]},
            {("crates/offline-native/src/historical/nu5_primitives.rs", symbol)
             for symbol in ("fn project(", "fn sapling(", "fn sapling_coinbase_recovery(")},
        )
        self.assertNotIn("claim:validation:historical-step", encoding["claims"])
        self.assertNotIn("claim:validation:historical-step",
                         operations["operation:sapling:historical-coinbase-plaintext"]["claims"])
        self.assertIn(
            {
                "kind": "native",
                "path": "crates/offline-native/src/historical/nu5_primitives.rs",
                "symbol": "VERIFYING_KEY_PRE_NU6_2",
            },
            operations["operation:orchard:historical-nu5-state"]["executors"],
        )
        historical = next(row for row in nu5["rules"]
                          if row["id"] == "rule:validation:historical-composition")
        dependencies = {row["rule"]: row for row in historical["depends_on"]}
        self.assertEqual(dependencies["rule:pool:sprout-historical"]["status"], "unresolved")
        self.assertIn("genesis", dependencies["rule:pool:sprout-historical"]["rationale"])
        self.assertEqual(dependencies["rule:header:contextual-validity"]["status"], "unresolved")
        self.assertIn("short-window", dependencies["rule:header:contextual-validity"]["rationale"])

        scenarios = {row["id"]: row for row in nu5["scenarios"]}
        self.assertEqual(scenarios["scenario:nu5-historical-composition"]["required_families"], [
            "nu5-genesis-handoff", "nu5-mixed-formats", "nu5-orchard-spend",
            "nu5-orchard-state", "nu5-negative-controls", "nu5-orchard-circuit",
            "nu5-zip212-active", "nu5-zip216-canonical",
        ])
        self.assertIn(
            {
                "path": "crates/offline-native/tests/historical_nu5_circuit.rs",
                "anchor": "original_mainnet_nu5_proof_rejects_the_later_circuit",
            },
            scenarios["scenario:nu5-historical-composition"]["anchors"],
        )
        self.assertEqual(scenarios["scenario:nu5-funded-sprout"]["required_families"], [
            "nu5-funded-sprout", "nu5-groth16-classification", "nu5-accepted-height",
        ])
        zip212 = catalog.view(self.catalog, source="source:zip:zip-0212-rst")
        self.assertIn("operation:sapling:coinbase-recovery", {row["id"] for row in zip212["operations"]})
        self.assertTrue(
            {"operation:sapling:historical-coinbase-plaintext", "operation:orchard:historical-nu5-state"}
            <= {row["id"] for row in zip212["owner_operations"]}
        )
        zip216 = catalog.view(self.catalog, source="source:zip:zip-0216-rst")
        self.assertCountEqual(
            [(row["id"], row["support"]) for row in zip216["operations"]],
            [("operation:encoding:zip216-jubjub-rejection", "partial"),
             ("operation:sapling:primary-inputs", "partial"),
             ("operation:sapling:proof-plan", "partial")],
        )
        self.assertIn(
            "operation:encoding:zip216-jubjub-rejection",
            {row["id"] for row in zip216["owner_operations"]},
        )


    def test_nu6_queries_preserve_the_old_lane_and_nu61_exposes_atomic_supported_operations(self) -> None:
        nu6 = catalog.view(self.catalog, upgrade="NU6")
        operations = {row["id"]: row for row in nu6["operations"]}
        self.assertEqual(
            {operation_id: operations[operation_id]["revision"] for operation_id in (
                "operation:upgrades:nu6-deployment",
                "operation:accounting:nu6-exact-claim",
                "operation:accounting:nu6-direct-funding",
                "operation:accounting:nu6-checked-amount-stages",
                "operation:validation:nu6-continuous",
            )},
            {
                "operation:upgrades:nu6-deployment": "historical-nu6",
                "operation:accounting:nu6-exact-claim": "historical-nu6",
                "operation:accounting:nu6-direct-funding": "historical-nu6",
                "operation:accounting:nu6-checked-amount-stages": "historical-nu6",
                "operation:validation:nu6-continuous": "historical-nu6",
            },
        )
        self.assertEqual(set(operations["operation:accounting:nu6-exact-claim"]["claims"]), {
            "claim:accounting:nu6-claim-correspondence", "claim:accounting:nu6-funding-derivation",
        })
        self.assertEqual(operations["operation:accounting:nu6-direct-funding"]["claims"],
                         ["claim:funding:nu6-payment-matching"])
        self.assertEqual(set(operations["operation:validation:nu6-continuous"]["claims"]), {
            "claim:historical:nu6-tracked-ledger", "claim:historical:nu6-monetary-history",
        })
        self.assertNotIn("operation:validation:nu5-continuous", operations)

        scenario = {row["id"]: row for row in nu6["scenarios"]}["scenario:nu6-historical-composition"]
        self.assertEqual(scenario["selector"], "configured-regtest-nu6")
        self.assertIn("nu6-public-parameters", scenario["required_families"])
        self.assertIn("nu6-cutoff-false-height", scenario["required_families"])
        self.assertNotIn("nu61-boundary", scenario["required_families"])
        accounting = {row["id"]: row for row in nu6["scenarios"]}["scenario:historical-checked-block-pools"]
        self.assertEqual(accounting["selector"], "configured-regtest-nu6")
        self.assertEqual(accounting["required_families"], ["checked-pool-fold-differential", "checked-pool-fold-bypass"])
        for operation in ("operation:accounting:historical-checked-pool-prefix",
                          "operation:accounting:historical-checked-pool-install"):
            self.assertEqual(operations[operation]["upgrades"], ["Canopy", "NU5", "NU6"])
            self.assertEqual(operations[operation]["rule"], "rule:accounting:historical-checked-block-pools")

        obligations = {row["id"] for row in nu6["obligations"]}
        self.assertTrue({
            "obligation:nu6:deployment-and-branch-context",
            "obligation:nu6:exact-coinbase-claim",
            "obligation:nu6:deferred-recipient-balance-and-no-payout",
            "obligation:nu6:direct-funding-output-distinctness",
            "obligation:nu6:funding-rates-periods-and-public-recipients",
            "obligation:nu6:inherited-chain-value-pool-and-zip256-boundary",
            "obligation:zebra:checked-block-pool-prefix",
            "obligation:zebra:checked-block-pool-installation",
        }.issubset(obligations))
        inherited_rules = {row["id"] for row in nu6["rules"]}
        self.assertTrue({
            "rule:pool:sprout-historical",
            "rule:pool:sapling",
            "rule:pool:orchard",
            "rule:commitments:merkle-and-history",
        }.issubset(inherited_rules))

        nu61 = catalog.view(self.catalog, upgrade="NU6.1")
        nu61_operations = {row["id"]: row for row in nu61["operations"]}
        self.assertTrue({
            "operation:upgrades:nu61-deployment",
            "operation:accounting:nu61-checked-net-deferred",
            "operation:accounting:nu61-output-occurrences",
            "operation:orchard:nu61-temporary-restriction",
            "operation:encoding:zip256-production-decoder",
            "operation:commitments:nu61-contextual-transition",
            "operation:validation:nu61-continuous",
        }.issubset(nu61_operations))
        self.assertNotIn("operation:upgrades:nu61-boundary", nu61_operations)
        self.assertNotIn("operation:validation:nu6-continuous", nu61_operations)
        self.assertEqual(
            set(nu61_operations["operation:accounting:nu61-checked-net-deferred"]["claims"]),
            {
                "claim:accounting:nu61-checked-net-deferred",
                "claim:accounting:nu61-public-predecessor-reserve",
                "claim:accounting:nu61-checked-claim-admission",
                "claim:accounting:nu61-checked-claim-stages",
                "claim:accounting:nu61-source-pre-debit",
                "claim:accounting:nu61-public-debit",
                "claim:accounting:nu61-installed-authority",
                "claim:accounting:nu61-installed-public-agreement",
            },
        )
        self.assertEqual(
            nu61_operations["operation:accounting:nu61-output-occurrences"]["claims"],
            ["claim:funding:nu61-output-occurrences"],
        )
        self.assertEqual(
            nu61_operations["operation:encoding:zip256-production-decoder"]["support"],
            "unknown",
        )

        nu61_obligations = {row["id"] for row in nu61["obligations"]}
        self.assertTrue({
            "obligation:nu61:activation-and-branch",
            "obligation:nu61:checked-net-deferred",
            "obligation:nu61:exact-disbursement-occurrences",
            "obligation:nu61:fixed-output-maturity",
            "obligation:nu61:continued-funding-schedules",
            "obligation:nu61:governance-provisions-excluded",
            "obligation:nu61:orchard-restriction",
            "obligation:zip256:production-decoder-and-accounting",
            "obligation:nu61:contextual-commitment-transition",
        }.issubset(nu61_obligations))
        self.assertNotIn("obligation:nu61:unsupported-lockbox-boundary", nu61_obligations)
        nu61_scenario = {
            row["id"]: row for row in nu61["scenarios"]
        }["scenario:nu61-historical-composition"]
        self.assertEqual(nu61_scenario["selector"], "configured-regtest-nu61")
        self.assertEqual(
            nu61_scenario["required_families"],
            [
                "nu61-ancestry",
                "nu61-exact-claim",
                "nu61-deferred-net-change",
                "nu61-lockbox-output-multiset",
                "nu61-funding-period",
                "nu61-lockbox-maturity",
                "nu61-history-transition",
                "nu61-orchard-restriction",
                "nu61-orchard-proof-padding",
                "zip256-production-decoder",
                "nu61-context-controls",
                "nu61-accounting-components",
                "nu61-policy-selection",
                "nu61-profile-validation",
            ],
        )

        nu62 = catalog.view(self.catalog, upgrade="NU6.2")
        operations = {row["id"]: row for row in nu62["operations"]}
        self.assertTrue({
            "operation:upgrades:nu62-deployment",
            "operation:orchard:nu62-circuit",
            "operation:orchard:nu62-proof-length",
            "operation:validation:nu62-continuous",
        } <= operations.keys())
        self.assertNotIn("operation:upgrades:nu62-capability", operations)
        self.assertEqual(operations["operation:orchard:nu62-proof-length"]["claims"], [
            "claim:orchard:nu62-proof-length-arithmetic", "claim:orchard:nu62-proof-length-admission",
        ])
        scenarios = {row["id"]: row for row in nu62["scenarios"]}
        self.assertIn("nu62-receipt-bindings", scenarios["scenario:nu62-historical-composition"]["required_families"])
        self.assertNotIn("nu62-nu63-boundary", scenarios["scenario:nu62-historical-composition"]["required_families"])
        nu63 = catalog.view(self.catalog, upgrade="NU6.3")
        self.assertIn("operation:upgrades:nu7-capability", {row["id"] for row in nu63["operations"]})
        required = {row["id"]: row["required_families"] for row in nu63["scenarios"]}
        self.assertIn("nu63-nu7-capability", required["scenario:nu63-historical-composition"])

    def test_discrepancy_rendering_keeps_statuses_and_usable_references(self) -> None:
        rendered = zpoon.render_docs(self.catalog, None)
        def section(title):
            return rendered.split(f"## {title}\n", 1)[1].split("\n## ", 1)[0]

        open_section = section("Open discrepancies")
        resolved_section = section("Resolved discrepancies")
        local_section = section("Local authority decisions")
        self.assertNotIn("discrepancy:ironwood-coinbase-accounting", open_section)
        self.assertIn("discrepancy:ironwood-coinbase-accounting", resolved_section)
        self.assertIn("https://github.com/zcash/zips/issues/1456", resolved_section)
        self.assertIn("- `discrepancy:nu6-direct-output-multiplicity`: ZIP 207 Revision 1", resolved_section)
        for entry in self.catalog["discrepancies"]:
            if entry["status"] == "locally-resolved":
                self.assertIn(entry["id"], local_section)
                self.assertNotIn(entry["id"], open_section + resolved_section)
                decision = ROOT / entry["decision"]["path"]
                self.assertIn(f"[Local decision](../{entry['decision']['path']})", local_section)
                self.assertTrue(decision.is_file())
        self.assertIn(
            "[`discrepancy:nu61-predecessor-debit-order`](https://github.com/zcash/zips/issues/1418)",
            local_section,
        )
        self.assertIn("https://github.com/zcash/zips/issues/1418#issuecomment-6469247120", local_section)
        self.assertIn("(../decisions/historical-short-window.json)", local_section)
        self.assertIn("[Local decision](../decisions/historical-short-history-difficulty.json)", local_section)
        funding_id = "discrepancy:nu8-funding-removal-selection"
        if "## Unselected deployment decisions" in rendered:
            self.assertIn(funding_id, section("Unselected deployment decisions"))
            self.assertNotIn(funding_id, local_section + open_section + resolved_section)
        else:
            self.assertIn(funding_id, local_section)

    def test_route_proofs_and_trust_do_not_transfer_across_selectors(self) -> None:
        semantics = catalog.semantic_inventory
        monetary = "operation:accounting:mixed-pool-history"
        local_claim = "claim:accounting:published-local"
        native_claim = "claim:accounting:published-native"
        for route, included, other in (("local", local_claim, native_claim), ("positional", native_claim, local_claim)):
            with self.subTest(route=route):
                inventory = semantics.view(self.catalog, catalog.view(self.catalog, operation=monetary, upgrade="NU7"),
                                           route=route, selected_claims=self.selected_claims)
                directions = semantics.report(inventory, "directions")[monetary]
                self.assertIn(included, {claim["id"] for claim in directions["soundness"]["claims"]})
                self.assertNotIn(other, {claim["id"] for claim in directions["soundness"]["claims"]})
                self.assertIn(other, {claim["id"] for claim in
                                      directions["operation_only"]["refinement"]["forward"]["claims"]})
                boundary, = semantics.report(inventory, "gaps")["fixed_artifacts_and_native_boundaries"]
                self.assertIn(included, boundary["routes"][route]["selected_claim_axioms"])
                self.assertNotIn(other, boundary["routes"][route]["selected_claim_axioms"])
                self.assertIn(other, boundary["operation_only_selected_claim_axioms"])
                self.assertEqual(bool(boundary["routes"][route]["external_per_input_jobs"]), route == "positional")

        action = "operation:validation:action-local-acceptance"
        comparison = "claim:action-local:actor-comparison"
        for route in ("local", "comparison"):
            with self.subTest(route=route):
                inventory = semantics.view(self.catalog, catalog.view(self.catalog, operation=action, upgrade="NU7"),
                                           route=route, selected_claims=self.selected_claims)
                directions = semantics.report(inventory, "directions")[action]
                selected = {claim["id"] for claim in directions["properties"]}
                operation_only = {claim["id"] for claim in directions["operation_only"]["properties"]}
                self.assertEqual(comparison in selected, route == "comparison")
                self.assertEqual(comparison in operation_only, route == "local")
                self.assertEqual(comparison in directions["selected_claim_axioms"], route == "comparison")

    def test_hybrid_direction_gaps_do_not_borrow_the_local_handle_roles(self) -> None:
        semantics = catalog.semantic_inventory
        operation = "operation:validation:historical-typed-session"
        inventory = semantics.view(self.catalog, catalog.view(self.catalog, operation=operation), route="hybrid",
                                   selected_claims=self.selected_claims)
        directions = semantics.report(inventory, "directions")[operation]
        self.assertEqual(directions["formal_link"], "not-registered")
        self.assertEqual(directions["selected_claim_axioms"], {})
        self.assertTrue(directions["operation_only"]["refinement"]["forward"]["claims"])
        self.assertTrue(directions["operation_only"]["refinement"]["converse"]["claims"])
        gap, = semantics.report(inventory, "gaps")["missing_directions"]
        self.assertEqual(gap["route"], "hybrid")
        self.assertEqual(gap["not_registered"], ["forward", "converse"])
        self.assertEqual(gap["not_registered"], directions["missing_directions"])

    def test_sapling_rejection_converses_apply_only_to_local_typed_validation(self) -> None:
        semantics = catalog.semantic_inventory
        for version, era, decision in (("v4", "Sapling", "v4"), ("modern", "NU7", "mixed")):
            operation = f"operation:validation:sapling-local-{version}-use"
            scope = catalog.view(self.catalog, operation=operation, upgrade=era)
            for route in ("local", "hybrid", "comparison"):
                with self.subTest(version=version, route=route):
                    inventory = semantics.view(self.catalog, scope, route=route, selected_claims=self.selected_claims)
                    directions = semantics.report(inventory, "directions")[operation]
                    decisions = [pair["selector_eras"] for pair in directions.get("equivalence", [])
                                 if pair["claim"] == f"claim:sapling-local:{decision}-typed-decision"]
                    self.assertEqual(decisions, [{"typed": [era]}] if route == "local" else [])

    def test_sapling_comparison_selectors_are_sequential_not_retained(self) -> None:
        semantics = catalog.semantic_inventory
        retained = "operation:validation:sapling-local-retained"
        sequential = "operation:validation:sapling-local-completion"
        retained_view = semantics.view(self.catalog, catalog.view(self.catalog, operation=retained), route="comparison")
        self.assertNotIn(retained, semantics.report(retained_view, "adoption"))
        sequential_view = semantics.view(self.catalog, catalog.view(self.catalog, operation=sequential), route="comparison")
        choices = semantics.report(sequential_view, "adoption")[sequential]["comparison"]["choices"]
        self.assertEqual({row["selector"] for row in choices}, {"--local-groth16", "--local-redjubjub"})
        for choice in choices:
            self.assertEqual({point["path"] for point in choice["entrypoints"]},
                             {"lean/Zcash/Runtime/Historical/RedJubjub/Cli.lean"})
            self.assertEqual([job["id"] for job in choice["external_per_input_jobs"]], ["job:sapling"])

    def test_recovery_comparisons_retain_the_original_reply_unlike_local_replacement(self) -> None:
        semantics = catalog.semantic_inventory
        for pool, upgrade, job in (("sapling", "NU5", "job:coinbase-recovery"),
                                   ("ironwood", "NU7", "job:ironwood-coinbase-recovery")):
            with self.subTest(pool=pool):
                operation = f"operation:{pool}:local-coinbase-recovery"
                inventory = semantics.view(self.catalog, catalog.view(self.catalog, operation=operation, upgrade=upgrade))
                reported = semantics.report(inventory, "availability")[operation]
                replacement, = [choice for choice in reported["positional"]["choices"]
                                if choice["selector"] == "--local-coinbase-recovery"]
                comparison, = [choice for choice in reported["comparison"]["choices"]
                               if choice["selector"] == "--local-recovery"]
                self.assertEqual(replacement["external_per_input_jobs"], [])
                self.assertEqual(reported["local"]["external_per_input_jobs"], [])
                reply, = comparison["external_per_input_jobs"]
                self.assertEqual((reply["id"], reply["residual_owner"], reply["era_labels"]),
                                 (job, "comparison-reference", [upgrade]))
                self.assertTrue(replacement["role_applicability"])
                self.assertFalse(comparison["role_applicability"])
        sapling = "operation:sapling:local-coinbase-recovery"
        early = semantics.view(self.catalog, catalog.view(self.catalog, operation=sapling, upgrade="Heartwood"))
        self.assertNotIn("comparison", semantics.report(early, "availability")[sapling])

    def test_hybrid_phgr_residual_and_local_role_stop_at_sapling(self) -> None:
        semantics = catalog.semantic_inventory
        operation = "operation:validation:sprout-original-calls"
        proof = "claim:sprout-input:original-phgr-selected-equations"
        for upgrade in ("Overwinter", "Sapling"):
            with self.subTest(upgrade=upgrade):
                selected = catalog.view(self.catalog, operation=operation, upgrade=upgrade)
                hybrid = semantics.view(self.catalog, selected, route="hybrid")
                availability = semantics.report(hybrid, "availability")[operation]["hybrid"]
                early = upgrade == "Overwinter"
                jobs = availability["external_per_input_jobs"]
                self.assertEqual([job["id"] for job in jobs], ["job:phgr"] if early else [])
                self.assertEqual([job["era_labels"] for job in jobs], [[upgrade]] if early else [])
                local = semantics.view(self.catalog, selected, route="local")
                properties = semantics.report(local, "directions")[operation]["properties"]
                self.assertEqual(proof in {claim["id"] for claim in properties}, early)
                properties = semantics.report(hybrid, "directions")[operation]["properties"]
                self.assertNotIn(proof, {claim["id"] for claim in properties})

    def test_original_sprout_sites_have_route_specific_boundaries(self) -> None:
        operation = "operation:validation:sprout-original-calls"
        selected = catalog.view(self.catalog, operation=operation)
        for route, expected in {
            "local": set(),
            "hybrid": {"job:phgr"},
            "comparison": {"job:phgr", "job:sprout-groth16", "job:joinsplit-signature"},
        }.items():
            with self.subTest(route=route):
                inventory = catalog.semantic_inventory.view(self.catalog, selected, route=route)
                report = catalog.semantic_inventory.report(inventory, "availability")
                self.assertEqual(set(report), {operation})
                boundary = report[operation][route]
                self.assertEqual({job["id"] for job in boundary["external_per_input_jobs"]}, expected)
                self.assertEqual(boundary["offline_ffi"], [])
                self.assertEqual(boundary["observation"]["status"], "not-executed-here")
        self.assertIn("disagreement is not a consensus verdict", catalog.semantic_inventory.report(
            catalog.semantic_inventory.view(self.catalog, selected, route="comparison"),
            "adoption")[operation]["comparison"]["adoption"]["applicability"])
        graph = catalog.graph(self.catalog)
        self.assertEqual(
            {edge["route"] for edge in graph["edges"] if edge["kind"] == "route_external_job"
             and edge["source"] == operation and edge["target"] == "job:phgr"},
            {"route:hybrid", "route:positional", "route:comparison"},
        )

    def test_application_owner_is_not_a_pure_protocol_specification(self) -> None:
        operation = "operation:validation:historical-typed-session"
        inventory = catalog.semantic_inventory.view(self.catalog, catalog.view(self.catalog, operation=operation))
        reported = catalog.semantic_inventory.report(inventory, "routes")["operations"][operation]
        owner = reported["selected_interpretation"]
        self.assertEqual(owner["application_module"], "Zcash.Validator.Historical")
        self.assertIn("Zcash.Validation.Historical.SourceCompletionRules", owner["rule_specifications"])
        self.assertNotIn(owner["declaration"], owner["rule_specifications"])

    def test_offline_ffi_does_not_create_per_transaction_verdict_or_proof(self) -> None:
        operation = "operation:sprout:offline-groth16-setup"
        inventory = catalog.semantic_inventory.view(self.catalog, catalog.view(self.catalog, operation=operation))
        report = catalog.semantic_inventory.report(inventory, "availability")[operation]
        self.assertFalse(report["offline-setup"]["external_per_input_jobs"])
        self.assertTrue(any("pair_eq" in name for name in report["offline-setup"]["offline_ffi"]))
        self.assertFalse(report["offline-reference"]["offline_ffi"])
        self.assertNotIn("local", report)

    def test_explicit_equivalence_is_scoped_and_hybrid_has_no_local_handle_theorem(self) -> None:
        helper_id = "operation:validation:historical-raw-step"
        handle_id = "operation:validation:historical-typed-session"
        for operation, route in ((helper_id, "positional"), (handle_id, "hybrid")):
            inventory = catalog.semantic_inventory.view(self.catalog, catalog.view(self.catalog, operation=operation),
                                                        route=route)
            reported = catalog.semantic_inventory.report(inventory, "directions")[operation]
            if route == "positional":
                self.assertTrue(reported["soundness"]["claims"])
                self.assertFalse(reported["equivalence"])
            else:
                self.assertEqual(reported["formal_link"], "not-registered")
                self.assertNotIn("equivalence", reported)
        codec_id = "operation:transaction:legacy-v1-body"
        inventory = catalog.semantic_inventory.view(self.catalog, catalog.view(self.catalog, operation=codec_id))
        claims = catalog.semantic_inventory.report(inventory, "directions")[codec_id]["equivalence"]
        exact, = [claim for claim in claims if claim["declaration"] == "Zcash.Transaction.V1.decodeExact_view_iff"]
        self.assertEqual(exact["forward"]["direction"], "forward")
        self.assertEqual(exact["converse"]["direction"], "converse")
        self.assertEqual(exact["forward"]["operation"], codec_id)

    def _coverage_fixture(self, work, selector, workload, receipt_name, receipt, command, *, inputs=(), evidence=()):
        runtime = work / "runtime"
        runtime.mkdir(exist_ok=True)
        measured = runtime / receipt_name
        measured.write_text(json.dumps(receipt))
        binding = {
            "sourceSha256": "source", "contractSha256": "contract", "toolchains": {},
            "inputs": [zpoon.identity(path) for path in inputs], "executables": [zpoon.identity(Path(sys.executable))],
        }
        invocation = work / "invocation.json"
        invocation.write_text(json.dumps({"argv": command, **binding}))
        self.enterContext(mock.patch.object(zpoon, "source_closure", return_value=binding["sourceSha256"]))
        self.enterContext(mock.patch.object(zpoon, "toolchain_identities", return_value=binding["toolchains"]))
        report = work / "observations.json"
        row = {**binding, "scenario": selector, "workload": workload, "command": command,
               "status": "passed", "exitCode": 0, "failure": None,
               "executions": receipt.get("executions", 1), "receipt": zpoon.identity(measured),
               "evidence": [zpoon.identity(path) for path in (invocation, *evidence)]}
        return report, row

    def test_coverage_retention_count_must_match_control_receipt(self) -> None:
        selector = "historical-retention"
        scenario = "scenario:historical-retention"
        families = dict.fromkeys(CONTROL_GATES[selector]["families"], 1)
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory).resolve()
            command = [sys.executable, "-B", str(ROOT / "tools/qualification.py"), "--root", str(ROOT),
                       "--output", str(work / "runtime"), selector]
            report, row = self._coverage_fixture(work, selector, "bounded-control", "receipt.json", {
                "gate": selector, "status": "passed", "families": families, "executions": sum(families.values()),
                "artifacts": [],
            }, command)
            row["scenarios"] = {scenario: families.copy()}
            report.write_text(json.dumps({"observations": [row]}))
            observed, _ = zpoon._coverage_observations(self.catalog, report, "contract")
            self.assertEqual(observed[scenario]["status"], "fresh")
            self.assertEqual(observed[scenario]["counts"], families)

            row["scenarios"][scenario]["fast-parity"] += 1
            report.write_text(json.dumps({"observations": [row]}))
            observed, _ = zpoon._coverage_observations(self.catalog, report, "contract")
            self.assertEqual(observed[scenario]["status"], "stale")
            self.assertEqual(observed[scenario]["counts"], {})

    def test_coverage_native_count_must_match_profile_receipt(self) -> None:
        selector = "standalone-layout"
        scenario = "scenario:wire-identity"
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory).resolve()
            command = [sys.executable, "layout-check", "--output", str(work / "runtime")]
            report, row = self._coverage_fixture(work, selector, "bounded-verification", "result.json", {
                "check": "layout", "status": "passed", "failures": 0, "executions": 4,
                "metadata": {"families": {"wire-identity": 4}},
            }, command, inputs=(ROOT / "profiles/execution.json", ROOT / "profiles/standalone-layout.json"))
            row["scenarios"] = {scenario: {"wire-identity": 4},
                                "scenario:codec-rejection": {"malformed-protocol": 1, "duplicate-record-id": 1,
                                                             "trailing-bytes": 1}}
            report.write_text(json.dumps({"observations": [row]}))
            observed, _ = zpoon._coverage_observations(self.catalog, report, "contract")
            self.assertEqual(observed[scenario]["status"], "fresh")
            self.assertEqual(observed[scenario]["counts"], {"wire-identity": 4})
            self.assertEqual(observed["scenario:codec-rejection"]["status"], "reported")
            self.assertEqual(observed["scenario:codec-rejection"]["counts"], {})

            row["scenarios"][scenario]["wire-identity"] = 5
            report.write_text(json.dumps({"observations": [row]}))
            observed, _ = zpoon._coverage_observations(self.catalog, report, "contract")
            self.assertEqual(observed[scenario]["status"], "stale")
            self.assertEqual(observed[scenario]["counts"], {})

    def test_coverage_replay_endpoint_must_match_profile_and_ledger(self) -> None:
        profile = ROOT / "profiles/zcash-historical-mainnet-v2.json"
        profile_id = json.loads(profile.read_text())["profileId"]
        profile_hash = zpoon.identity(profile)["sha256"]
        endpoint = "a" * 64
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory).resolve()
            runtime = work / "runtime"
            runtime.mkdir()
            corpus = work / "corpus"
            corpus.mkdir()
            manifest, index, controls = (corpus / part for part in
                                         ("manifest.json", "prefix.index.jsonl", "controls.index.jsonl"))
            manifest.write_text(json.dumps({"profileId": profile_id, "profileSha256": profile_hash,
                                            "selectedSnapshots": [0]}))
            index.write_text(json.dumps({"height": 0, "blockHash": endpoint}) + "\n")
            controls.touch()
            events = runtime / "events.jsonl"
            events.write_text("".join(json.dumps(event) + "\n" for event in (
                {"lane": "primary", "kind": "genesis", "height": 0, "blockHash": endpoint},
                {"lane": "primary", "kind": "complete_state_equal", "height": 0, "label": "accepted"},
                {"kind": "complete", "validatedThrough": 0, "status": "completed_not_promoted"},
            )))
            command = [sys.executable, "--work-root", str(runtime), "history-replay", "--profile", str(profile),
                       "--corpus", str(corpus), "--output", str(runtime), "--stop-height", "0"]
            report, row = self._coverage_fixture(work, "mainnet", "historical-replay", "qualification.json", {
                "status": "completed_not_promoted", "sourceReferenceReplay": True,
                "profileId": profile_id, "profileSha256": profile_hash, "validatedThrough": 0,
            }, command, inputs=(ROOT / "profiles/execution.json", profile, manifest, index, controls),
                evidence=(events,))
            row["detail"] = detail = {"lastHeight": 0, "lastBlockHash": endpoint}
            report.write_text(json.dumps({"observations": [row]}))
            _, replays = zpoon._coverage_observations(self.catalog, report, "contract")
            replay, = replays
            self.assertEqual(replay["status"], "fresh")
            self.assertEqual(replay["detail"], detail)
            self.assertIn(zpoon.identity(events), replay["binding"]["supportingEvidence"])

            for altered in (
                {**row, "detail": {**detail, "lastHeight": 1}},
                {**row, "detail": {**detail, "lastBlockHash": "b" * 64}},
                {**row, "scenario": "configured-regtest-sprout"},
            ):
                with self.subTest(altered=altered["scenario"], detail=altered["detail"]):
                    report.write_text(json.dumps({"observations": [altered]}))
                    _, replays = zpoon._coverage_observations(self.catalog, report, "contract")
                    self.assertEqual(replays, [])

    def test_exclusion_and_retained_evidence_are_not_current_admission(self) -> None:
        inventory = catalog.semantic_inventory.view(self.catalog, catalog.view(self.catalog))
        exclusions = catalog.semantic_inventory.report(inventory, "exclusions")
        wallet, = [row for row in exclusions["obligations"]
                   if row["id"] == "obligation:zip216:wallet-key-import-canonicality"]
        self.assertEqual(wallet["scope_reason"], "wallet-key-import")
        self.assertEqual(wallet["support"], "excluded")
        self.assertFalse(wallet["operations"])
        self.assertTrue(any(row["kind"].startswith("protocol_") for row in exclusions["source_review_open"]))
        report = catalog.semantic_inventory.report(inventory, "evidence", delivery=zpoon._coverage_delivery())
        retained = {row["freshness"] for row in report["retained_delivery_metadata"]}
        self.assertTrue({"retained-original", "retained-reconsumed", "retained-reused", "blocked"} <= retained)
        self.assertNotIn("fresh", retained)

    def test_rendered_views_do_not_invent_observation_status(self) -> None:
        rendered = catalog.rendered_views(self.catalog)
        self.assertIn("header", rendered["domain_index"])
        self.assertIn("NU7", rendered["upgrade_index"])
        self.assertTrue(rendered["obligation_index"]["obligations"])
        self.assertTrue(all(source["status"] in {"classified", "incomplete", "excluded"} for source in rendered["source_index"]))
        self.assertTrue(all("observation" not in rule for domain in rendered["domain_index"].values() for rule in domain["rules"]))

    def test_paired_scope_and_configured_worker_readback(self) -> None:
        inventory = catalog.semantic_inventory.view(self.catalog)
        directions = catalog.semantic_inventory.report(inventory, "directions")
        for operation, claim in (
            ("validation:retained-branch", "branch:comparison"),
            ("transparent:coinbase-layout", "transaction:coinbase-layout-acceptance"),
            ("upgrades:effective-selection", "upgrades:select-upgrade-spec"),
            ("orchard:historical-nu5-state", "orchard:historical-bundle"),
            ("orchard:nu61-temporary-restriction", "orchard:nu61-temporary-restriction"),
            ("validation:historical-typed-session", "historical-typed:two-sided"),
        ):
            scope = directions["operation:" + operation]
            pair, = [item for item in scope["equivalence"] if item["claim"] == "claim:" + claim]
            self.assertEqual(pair["forward"]["source_predicates"], pair["converse"]["source_predicates"])
            self.assertEqual(pair["forward"]["executable_predicates"], pair["converse"]["executable_predicates"])
        worker = directions["operation:validation:historical-configured-local-attempt"]
        self.assertIn("Zcash.Runtime.Historical.BranchProbe.LocalSource.allowed_of_checked_authorized",
                      [item["declaration"] for item in worker["soundness"]["claims"]])
        self.assertFalse(worker["equivalence"])

    def test_registered_source_and_agreement_are_operation_specific(self) -> None:
        inventory = catalog.semantic_inventory.view(self.catalog)
        operations = catalog.semantic_inventory.report(inventory, "routes")["operations"]
        revision = operations["operation:orchard:revision-selected-verifier"]
        self.assertTrue(any(link["obligation"] == "obligation:orchard:action-revision-policy" and
                            link["locator"].endswith("zip-0257.md:159-167") for link in revision["provisions"]))
        recovery = operations["operation:sapling:local-coinbase-recovery"]
        self.assertIn("discrepancy:sapling-v1-recovery-epk", [row["id"] for row in recovery["discrepancies"]])
        self.assertTrue(any("V1" in premise and "ephemeral key" in premise
                            for premise in recovery["remaining_assumptions"]))
        self.assertTrue(any(link["locator"].endswith("protocol.tex:8924-9060") for link in recovery["provisions"]))
        setup = operations["operation:sprout:offline-groth16-setup"]
        self.assertEqual(setup["provision_scope"]["kind"], "application-only")
        self.assertFalse(setup["provisions"])
        gaps = catalog.semantic_inventory.report(inventory, "gaps")
        deposit = "obligation:zip211:sprout-deposits-disabled"
        self.assertIn(deposit, [row["id"] for row in gaps["in_scope_consensus_obligation_gaps"]])
        pending, = [row for row in gaps["unlinked_provisions"] if row["obligation"] == deposit]
        self.assertTrue(any(loc.endswith("zip-0211.rst:74-75") for loc in pending["locators"]))

    def test_owner_profiles_do_not_certify_an_unrelated_operation(self) -> None:
        withdrawal = "scenario:nu5-funded-sprout"
        observations = {
            withdrawal: {"status": "fresh", "counts": {"nu5-funded-sprout": 1}},
            "scenario:nu7-historical-composition": {"status": "fresh", "counts": {
                "semantics-exact-difficulty-vectors": 13, "nu7-cold-replay": 4}},
        }
        inventory = catalog.semantic_inventory.view(self.catalog, observations=observations)
        evidence = catalog.semantic_inventory.report(inventory, "evidence")["operations"]
        setup = evidence["operation:sprout:offline-groth16-setup"]
        self.assertIn(withdrawal, setup["owner_scenarios"])
        self.assertFalse(setup["scenario_evidence"])
        self.assertFalse(evidence["operation:validation:historical-typed-session"]["scenario_evidence"])
        exact = evidence["operation:header:nu7-spacing-and-difficulty"]["scenario_evidence"]
        example, = [case for group in exact.values() for case in group if "observation" in case]
        self.assertEqual(example["observation"]["counts"], {"semantics-exact-difficulty-vectors": 13})

    def test_semantics_view_does_not_infer_full_header_or_native_completeness(self) -> None:
        selected = catalog.semantic_inventory.view(
            self.catalog,
            catalog.view(self.catalog, upgrade="NU7", missing=True),
            selected_claims=self.selected_claims,
        )
        operations = {row["id"]: row for row in selected["operations"]}
        difficulty = operations["operation:header:nu7-spacing-and-difficulty"]
        self.assertEqual(difficulty["semantics"]["declaration"], "Zcash.Header.Historical.SourceDifficulty")
        self.assertEqual(
            [claim["declaration"] for claim in difficulty["refinement"]["converse"]["claims"]
             if claim["kind"] == "completeness"],
            ["Zcash.Header.Historical.expectedBitsAt_complete"],
        )
        self.assertFalse(difficulty["premises"]["primitive"])
        self.assertTrue(difficulty["remaining_work"])
        deployments = {row["selector"]: row for row in difficulty["applicability"]["registered_evidence_deployments"]}
        self.assertEqual(deployments["configured-regtest-nu7"]["scheduled_nu7_parameters"], "present")
        selection = operations["operation:upgrades:nu7-deployment"]
        extension = {row["selector"]: row for row in selection["applicability"]["registered_evidence_deployments"]}
        self.assertEqual(extension["configured-regtest-nu7-funding"]["scheduled_nu7_parameters"], "present")
        legacy = operations["operation:upgrades:nu7-capability"]
        cutoffs = {row["selector"]: row for row in legacy["applicability"]["registered_evidence_deployments"]}
        self.assertEqual(cutoffs["configured-regtest-nu63"]["scheduled_nu7_parameters"], "absent")
        codec = operations["operation:validation:offline-projection-fidelity"]
        self.assertEqual(codec["semantics"]["kind"], "missing")
        self.assertTrue(codec["execution"]["native"])
        self.assertFalse(codec["refinement"]["converse"]["claims"])
        self.assertTrue(selected["missing"]["source_classification"])

    def test_semantics_inventory_uses_registered_scoped_roles_and_exact_provisions(self) -> None:
        selected = catalog.semantic_inventory.view(
            self.catalog,
            catalog.view(self.catalog, missing=True),
            selected_claims=self.selected_claims,
        )
        operations = {row["id"]: row for row in selected["operations"]}

        coinbase = operations["operation:transparent:coinbase-layout"]
        self.assertEqual(
            [claim["declaration"] for claim in coinbase["refinement"]["forward"]["claims"]],
            ["Zcash.Transaction.checkCoinbaseLayout_accept_iff"],
        )
        self.assertEqual(
            [claim["declaration"] for claim in coinbase["refinement"]["converse"]["claims"]],
            ["Zcash.Transaction.checkCoinbaseLayout_accept_iff"],
        )

        orchard = operations["operation:orchard:historical-nu5-state"]
        self.assertIn(
            "Zcash.Pools.Orchard.Historical.validBundle_iff",
            [claim["declaration"] for claim in orchard["refinement"]["forward"]["claims"]],
        )
        self.assertIn(
            "Zcash.Pools.Orchard.Historical.validBundle_iff",
            [claim["declaration"] for claim in orchard["refinement"]["converse"]["claims"]],
        )

        accepted_step = operations["operation:validation:historical-raw-step"]
        proof, = accepted_step["refinement"]["forward"]["claims"]
        self.assertEqual(proof["declaration"], "Zcash.Chain.Historical.acceptedStep_native_sound")
        self.assertEqual(proof["role"]["executable_predicates"], [
            "Zcash.Validation.Historical.prepareBlock", "Zcash.Validation.Historical.finalizePrepared",
        ])
        self.assertTrue({
            "Zcash.Primitives.Historical.FaithfulBlockProjection",
            "Zcash.Validation.Historical.HistoricalProviderContract",
        } <= set(proof["selected_statement"]["statement_dependencies"]))
        self.assertFalse(accepted_step["refinement"]["converse"]["claims"])

        legacy = operations["operation:upgrades:nu7-capability"]
        source_properties = {
            row["declaration"] for row in legacy["properties"]
            if row["role"]["role"] == "source_property"
        }
        self.assertIn("Zcash.Validation.Historical.SourceBlockAdmission.beforeNu7", source_properties)
        self.assertNotIn(
            "Zcash.Validation.Historical.SourceBlockAdmission.beforeNu7",
            [claim["declaration"] for claim in legacy["refinement"]["forward"]["claims"]],
        )

        nu62 = operations["operation:validation:nu62-continuous"]
        self.assertIn(
            "Zcash.Chain.Historical.SourcePreparedStep.ledgerDelta",
            {row["declaration"] for row in nu62["properties"]},
        )
        self.assertEqual(operations["operation:encoding:zip216-jubjub-rejection"]["semantics"]["kind"],
                         "abstract-contract")

        difficulty = operations["operation:header:nu7-spacing-and-difficulty"]
        logical = difficulty["premises"]["logical"]
        self.assertTrue(logical)
        selected_logical = [
            row for row in logical
            if row["claim"] in {
                "claim:header:difficulty-soundness",
                "claim:header:difficulty-completeness",
            }
        ]
        self.assertEqual({row["claim"] for row in selected_logical}, {
            "claim:header:difficulty-soundness",
            "claim:header:difficulty-completeness",
        })
        self.assertTrue(all(row["selected_statement"]["status"] == "selected" for row in selected_logical))
        self.assertFalse(any(
            dependency.startswith("Zcash.Primitives.") or "SourceAcceptedHistory" in dependency
            for row in selected_logical
            for dependency in row["selected_statement"]["statement_dependencies"]
        ))
        unselected_logical = [
            row for row in logical if row["selected_statement"]["status"] == "not_present"
        ]
        self.assertTrue(all(
            row["selected_statement"]["pointer"] == "requirements/current-contract.json#claims"
            for row in unselected_logical
        ))
        self.assertFalse(difficulty["premises"]["primitive"])
        self.assertIn("candidate-successor", difficulty["premises"]["application"])
        self.assertIn("authenticated chronological parent ancestry", difficulty["premises"]["application"])
        self.assertFalse(difficulty["premises"]["application_assumption_refs"])
        self.assertIn(
            "Raw header projection",
            difficulty["premises"]["evidence_limits"]["operation"][0],
        )

        obligations = {row["id"]: row for row in selected["obligations"]}
        wallet = obligations["obligation:zip216:wallet-key-import-canonicality"]
        self.assertEqual(wallet["support"], "excluded")
        self.assertIn("outside the selected validator", wallet["exclusion"])
        self.assertTrue(coinbase["premises"]["authored_assumptions"])
        self.assertEqual(wallet["definition_status"]["kind"], "excluded")
        self.assertFalse(wallet["operations"])
        self.assertIn("operation:encoding:zip216-jubjub-rejection", wallet["owner_operations"])
        self.assertIsNotNone(wallet["definition_gap"])
        retroactive = obligations["obligation:zip216:public-retroactive-applicability"]
        self.assertFalse(retroactive["operations"])
        self.assertEqual(retroactive["definition_status"]["kind"], "missing")
        self.assertIsNotNone(retroactive["definition_gap"])
        direct = obligations["obligation:zip216:direct-sapling-jubjub-encodings"]
        self.assertEqual(direct["operations"], ["operation:encoding:zip216-jubjub-rejection"])
        self.assertEqual(direct["definition_status"]["kind"], "abstract-contract")
        self.assertIsNotNone(direct["definition_gap"])
        zip208 = obligations["obligation:zip208:target-spacing-by-height"]
        self.assertEqual(zip208["definition_status"]["kind"], "defined")
        self.assertEqual(zip208["operations"], ["operation:header:historical-retarget"])

        header = obligations["obligation:nu7:spacing-difficulty-and-testnet-threshold"]
        self.assertEqual(header["definition_status"]["kind"], "incomplete")
        self.assertEqual(len(header["unlinked_provision_locators"]), len(header["provisions"]) - 1)
        self.assertEqual(header["operations"], ["operation:header:nu7-spacing-and-difficulty"])
        # Looking up another source container under the same obligation cannot
        # substitute the registered ZIP 259 locator for its ZIP 218 provisions.
        other_anchor = catalog.view(self.catalog, obligation=header["id"], source="source:zip:zip-0218-md")
        self.assertFalse(other_anchor["operations"])


        scoped = catalog.semantic_inventory.view(
            self.catalog,
            catalog.view(self.catalog, obligation="obligation:zip216:wallet-key-import-canonicality", missing=True),
            selected_claims=self.selected_claims,
        )
        self.assertFalse(scoped["operations"])
        self.assertEqual(
            scoped["obligations"][0]["id"],
            "obligation:zip216:wallet-key-import-canonicality",
        )

    def test_historical_version_queries_keep_field_layout_admission_and_modern_auth_separate(self) -> None:
        branch_id = "operation:transaction:historical-branch-authorization"
        sprout = {
            row["id"]: row
            for row in catalog.view(self.catalog, upgrade="Sprout")["operations"]
        }
        self.assertTrue({
            "operation:transaction:historical-version-format",
            "operation:transaction:historical-effective-version",
            "operation:transaction:context-timing",
        }.issubset(sprout))
        self.assertEqual(sprout[branch_id]["transaction_formats"], [1, 2, 3, 4, 5, 6])
        legacy = catalog.semantic_inventory.view(
            self.catalog, catalog.view(self.catalog, upgrade="Sprout"),
            selected_claims=self.selected_claims,
        )
        legacy_branch, = [row for row in legacy["operations"] if row["id"] == branch_id]
        conditions = legacy_branch["applicability"]["conditions"]
        self.assertIn("unflagged raw 5 or 6 selects legacy V2", conditions)
        self.assertIn("branch, authorization digest, Orchard, and Ironwood to be absent", conditions)
        self.assertEqual(legacy_branch["applicability"]["transaction_formats"],
                         {"kind": "listed", "versions": [1, 2, 3, 4, 5, 6]})
        proof, = [claim for claim in legacy_branch["refinement"]["converse"]["claims"]
                  if claim["declaration"] == "Zcash.Validation.Historical.validBranch_iff_source"]
        self.assertEqual(proof["selected_statement"]["status"], "selected")
        self.assertIn("Zcash.Chain.Historical.noOrchard_before_nu5",
                      {claim["declaration"] for claim in legacy_branch["properties"]})
        self.assertIn("obligation:transaction:legacy-effective-version-layout", legacy_branch["obligations"])
        for gap in ("raw decoder", "authorization-digest calculation", "complete transaction-validity"):
            self.assertIn(gap, " ".join(legacy_branch["remaining_work"]))
        self.assertEqual(
            sprout["operation:transaction:historical-effective-version"]["transaction_formats"],
            [1, 2, 3, 4, 5, 6],
        )
        self.assertEqual(
            sprout["operation:transaction:historical-version-format"]["transaction_formats"],
            [1, 2, 3, 4, 5, 6],
        )
        self.assertIn(
            "zero selects effective 0",
            sprout["operation:transaction:historical-effective-version"]["definition_scope"],
        )
        self.assertIn(
            "policy standardness",
            sprout["operation:transaction:historical-version-format"]["unknown_gaps"][0],
        )

        header = catalog.view(
            self.catalog, obligation="obligation:transaction:header-lower31-version-field",
        )
        self.assertEqual(
            {row["id"] for row in header["operations"]},
            {"operation:transaction:historical-effective-version", "operation:transaction:raw-version-word"},
        )
        modern = {
            row["id"]: row
            for row in catalog.view(self.catalog, upgrade="NU5")["operations"]
        }[branch_id]
        self.assertEqual(modern["transaction_formats"], [1, 2, 3, 4, 5, 6])
        self.assertIn("flagged V5 starting at NU5 and flagged V6 starting at NU6.3",
                      modern["application_conditions"])
        for detail in ("active era branch ID", "present authorization digest", "no JoinSplits",
                       "no Ironwood for non-V6", "Outside that family"):
            self.assertIn(detail, modern["definition_scope"])

        inventory = catalog.semantic_inventory.view(
            self.catalog, catalog.view(self.catalog, upgrade="NU5"),
            selected_claims=self.selected_claims,
        )
        operations = {row["id"]: row for row in inventory["operations"]}
        expected_refinements = {
            "operation:transaction:raw-version-word": (
                "Zcash.Transaction.VersionWord.WireSpec",
                "Zcash.Transaction.VersionWord.read",
                "Zcash.Transaction.VersionWord.read_iff",
            ),
            "operation:transaction:historical-effective-version": (
                "Zcash.Transaction.Historical.SourceEffectiveVersion",
                "Zcash.Transaction.Historical.effectiveVersion?",
                "Zcash.Transaction.Historical.effectiveVersion_eq_some_iff",
            ),
            "operation:transaction:historical-version-format": (
                "Zcash.Validation.Historical.SourceTransactionFormat",
                "Zcash.Validation.Historical.validTransactionFormat",
                "Zcash.Validation.Historical.validTransactionFormat_iff_source",
            ),
            "operation:transaction:historical-branch-authorization": (
                "Zcash.Validation.Historical.SourceBranchAuthorization",
                "Zcash.Validation.Historical.validBranch",
                "Zcash.Validation.Historical.validBranch_iff_source",
            ),
            "operation:transaction:context-timing": (
                "Zcash.Transaction.Context.TimingAccepted",
                "Zcash.Transaction.Context.checkTiming",
                "Zcash.Transaction.Context.checkTiming_accept_iff",
            ),
        }
        for operation_id, (source, executable, declaration) in expected_refinements.items():
            with self.subTest(operation=operation_id):
                refinement = operations[operation_id]["refinement"]
                for direction in ("forward", "converse"):
                    proof, = [
                        claim for claim in refinement[direction]["claims"]
                        if claim["declaration"] == declaration
                    ]
                    self.assertEqual(proof["role"]["source_predicates"], [source])
                    self.assertEqual(proof["role"]["executable_predicates"], [executable])
        effective = operations["operation:transaction:historical-effective-version"]
        for direction in ("forward", "converse"):
            proof, = [
                claim for claim in effective["refinement"][direction]["claims"]
                if claim["declaration"] == "Zcash.Transaction.Historical.effectiveVersion_eq_none_iff"
            ]
            self.assertEqual(
                proof["role"]["source_predicates"],
                ["Zcash.Transaction.Historical.SourceVersionField"],
            )
            self.assertEqual(
                proof["role"]["executable_predicates"],
                ["Zcash.Transaction.Historical.effectiveVersion?"],
            )

        modern_authorization = operations["operation:transaction:historical-branch-authorization"]
        for direction in ("forward", "converse"):
            proof, = [
                claim for claim in modern_authorization["refinement"][direction]["claims"]
                if claim["declaration"] == "Zcash.Validation.Historical.usesModernAuthorization_iff_source"
            ]
            self.assertEqual(
                proof["role"]["source_predicates"],
                ["Zcash.Validation.Historical.SourceModernAuthorization"],
            )
            self.assertEqual(
                proof["role"]["executable_predicates"],
                ["Zcash.Validation.Historical.Transaction.usesModernAuthorization"],
            )
        properties = {
            claim["declaration"]: claim["role"]
            for claim in modern_authorization["properties"]
        }
        self.assertEqual(
            properties["Zcash.Chain.Historical.noOrchard_before_nu5"]["source_predicates"],
            ["Zcash.Validation.Historical.SourceTransaction"],
        )
        self.assertEqual(
            properties["Zcash.Chain.Historical.noIronwood_before_nu6_3"]["source_predicates"],
            ["Zcash.Validation.Historical.SourceTransaction"],
        )
        projection = operations["operation:transaction:historical-effective-version"]["properties"]
        self.assertEqual(len(projection), 1)
        self.assertEqual(projection[0]["role"]["source_predicates"], [])
        self.assertEqual(
            projection[0]["role"]["executable_predicates"],
            ["Zcash.Runtime.Historical.Protocol.decodeTransactionProjection"],
        )
        timing_scope = operations["operation:transaction:context-timing"]["applicability"]["conditions"]
        self.assertIn("TimingInput", timing_scope)
        self.assertNotIn("historical full transaction", timing_scope.lower())

    def test_public_experimental_reservation_is_contextual_agreement_not_a_codec_verdict(self) -> None:
        suffix = "transaction:public-experimental-reservation"
        selected = catalog.semantic_inventory.view(
            self.catalog, catalog.view(self.catalog, obligation=f"obligation:{suffix}"),
            selected_claims=self.selected_claims,
        )
        obligation, = selected["obligations"]
        provision, = obligation["provisions"]
        self.assertEqual(provision["locator"], "atlas/source/zcash-zips-source/protocol/protocol.tex:14254-14256")
        self.assertEqual(provision["digest"], "2073380ed71f215f7c7c4e036069e4b44e5aa189321990e4edd5d9e003e594a0")
        self.assertIn("Public Mainnet", obligation["normative_scope"])
        self.assertIn("Testnet", obligation["normative_scope"])
        self.assertEqual(obligation["support"], "partial")
        operation, = selected["operations"]
        self.assertEqual(operation["id"], f"operation:{suffix}")
        for direction in ("forward", "converse"):
            proof, = operation["refinement"][direction]["claims"]
            self.assertTrue(proof["declaration"].endswith(".operational_format_iff_protocol_of_agreement"))
            self.assertEqual(proof["role"]["executable_predicates"],
                             ["Zcash.Validation.Historical.validTransactionFormat"])
            self.assertIn("Zcash.Validation.Historical.ExperimentalReservation.SourceExperimentalReservationAgreement",
                          proof["role"]["source_predicates"])
        self.assertEqual(operation["execution"]["native"], [])

    def test_zip213_queries_separate_shape_maturity_and_era_specific_recovery(self) -> None:
        source = "source:zip:zip-0213-rst"
        picked = {}
        for era in ("Blossom", "Heartwood", "NU5", "NU6.3"):
            query = catalog.view(self.catalog, source=source, upgrade=era)
            picked[era] = {row["id"]: row for row in query["operations"]}
        sapling = "operation:sapling:local-coinbase-recovery"
        orchard = "operation:orchard:local-coinbase-recovery"
        ironwood = "operation:ironwood:local-coinbase-recovery"
        self.assertNotIn(sapling, picked["Blossom"])
        self.assertIn(sapling, picked["Heartwood"])
        self.assertIn(orchard, picked["NU5"])
        self.assertNotIn(orchard, picked["NU6.3"])
        self.assertNotIn(ironwood, picked["NU5"])
        self.assertIn(ironwood, picked["NU6.3"])
        selected = catalog.semantic_inventory.view(self.catalog, catalog.view(self.catalog, source=source, upgrade="NU5"))
        operations = {row["id"]: row for row in selected["operations"]}
        admission = operations["operation:transaction:historical-coinbase-shielded-admission"]
        self.assertFalse(admission["refinement"]["converse"]["claims"])
        self.assertIn("obligation:zip213:coinbase-shielded-component-constraints", admission["obligations"])
        spend = operations["operation:transparent:historical-coinbase-spend"]
        self.assertIn("obligation:zip213:transparent-coinbase-spend-shielding", spend["obligations"])
        self.assertIn("obligation:transparent:coinbase-transparent-output-maturity", spend["obligations"])
        recovery, = operations[orchard]["refinement"]["converse"]["claims"]
        self.assertTrue(recovery["declaration"].endswith(".LocalOrchardRecovery.produce_complete"))

    def test_final_catalog_scopes_typed_completion_and_verifier_refinement(self) -> None:
        view = catalog.semantic_inventory.view(self.catalog, catalog.view(self.catalog))
        operations = {row["id"]: row for row in view["operations"]}
        typed = operations["operation:validation:historical-typed-session"]
        proofs = {claim["declaration"]: claim["role"]
                  for claim in typed["refinement"]["converse"]["claims"]}
        for declaration, source, op in (("validate_complete", "ReceivedAt", "validate"),
                                        ("install_complete", "NominatedAt", "install")):
            namespace = "Zcash.Validator.Historical.Proofs."
            proof = proofs[namespace + declaration]
            self.assertIn(namespace + source, proof["source_predicates"])
            self.assertIn(namespace + "LiveAt", proof["source_predicates"])
            self.assertEqual(proof["executable_predicates"], ["Zcash.Validator.Historical." + op])
        startup = operations["operation:validation:historical-raw-genesis-and-prefix"]
        self.assertIn("Zcash.Runtime.Historical.BranchProbe.RawLocalOpening.startLocal_complete",
                      {claim["declaration"] for claim in startup["refinement"]["converse"]["claims"]})
        phgr = operations["operation:primitives:phgr-final-reduction"]
        verdict, = [proof for proof in phgr["refinement"]["forward"]["claims"]
                    if proof["declaration"].endswith(".checkProof_eq_reference")]
        self.assertEqual(verdict["role"]["source_predicates"],
                         ["Zcash.Primitives.PHGR.checkProofReference"])
        self.assertEqual(verdict["role"]["executable_predicates"],
                         ["Zcash.Primitives.PHGR.checkProof"])


    def test_nu7_component_equivalences_have_both_scoped_directions(self) -> None:
        inventory = catalog.semantic_inventory.view(
            self.catalog, catalog.view(self.catalog, upgrade="NU7"), selected_claims=self.selected_claims,
        )
        operations = {row["id"]: row for row in inventory["operations"]}
        examples = (
            ("operation:transaction:nu7-v4-retirement-and-budgets", "Zcash.Upgrades.Historical.",
             "checkNu7ShieldedBudget_iff_source", "SourceNu7ShieldedBudget", "checkNu7ShieldedBudget"),
            ("operation:accounting:nu7-reserve-conservation", "Zcash.Accounting.Historical.",
             "checkedNsmTransition_iff_source", "SourceNsmTransition", "checkedNsmTransition"),
        )
        for operation_id, namespace, declaration, source, executable in examples:
            with self.subTest(operation=operation_id):
                refinement = operations[operation_id]["refinement"]
                self.assertEqual([claim["declaration"] for claim in refinement["converse"]["claims"]],
                                 [namespace + declaration])
                for direction in ("forward", "converse"):
                    proof, = [claim for claim in refinement[direction]["claims"]
                              if claim["declaration"] == namespace + declaration]
                    self.assertIsNone(refinement[direction]["gap"])
                    self.assertEqual(proof["role"]["source_predicates"], [namespace + source])
                    self.assertEqual(proof["role"]["executable_predicates"], [namespace + executable])
                    self.assertEqual(proof["selected_statement"]["status"], "selected")

    def test_interpreted_history_and_genesis_are_conditional_one_way_refinements(self) -> None:
        inventory = catalog.semantic_inventory.view(self.catalog, selected_claims=self.selected_claims)
        operations = {row["id"]: row for row in inventory["operations"]}
        chain = "Zcash.Chain.Historical."
        expected = {
            "historical-ancestry": "interpretedExecutionHistory_sound",
            "nu5-continuous": "interpretedExecutionHistory_sound",
            **{f"{era}-continuous": "interpretedExecutionHistory_monetary_sound"
               for era in ("nu6", "nu61", "nu62", "nu63")},
        }
        for operation, declaration in expected.items():
            with self.subTest(operation=operation):
                row = operations[f"operation:validation:{operation}"]
                proof, = [claim for claim in row["refinement"]["forward"]["claims"]
                          if claim["declaration"] == chain + declaration]
                self.assertIn(chain + "SourceAcceptedHistory", proof["role"]["source_predicates"])
                self.assertEqual(proof["role"]["executable_predicates"],
                                 [chain + "InterpretedExecutionHistory"])
                self.assertEqual(proof["selected_statement"]["status"], "selected")
                self.assertIn(chain + "InterpretedExecutionHistory",
                              proof["selected_statement"]["statement_dependencies"])
                self.assertFalse(row["refinement"]["converse"]["claims"])
                self.assertNotIn(chain + declaration, [claim["declaration"] for claim in row["properties"]])

        nu63 = operations["operation:validation:nu63-continuous"]
        validation = "Zcash.Validation.Historical."
        genesis, = [claim for claim in nu63["refinement"]["forward"]["claims"]
                    if claim["declaration"] == validation + "initializeGenesis_success_origin"]
        self.assertEqual(genesis["role"]["source_predicates"], [validation + "GenesisOrigin"])
        self.assertEqual(genesis["role"]["executable_predicates"], [validation + "initializeGenesis"])
        self.assertTrue({
            chain + "GenesisOrigin.trackedLedgerValue_zero",
            chain + "SourceAcceptedHistory.monetary_sound",
        } <= {claim["declaration"] for claim in nu63["properties"] if claim["role"]["role"] == "source_property"})

    def test_selector_equalities_and_worker_nonmutation_are_scoped_properties(self) -> None:
        inventory = catalog.semantic_inventory.view(self.catalog, catalog.view(self.catalog, upgrade="NU7"))
        operations = {row["id"]: row for row in inventory["operations"]}
        selection = operations["operation:upgrades:effective-selection"]["refinement"]
        for direction in ("forward", "converse"):
            proof, = selection[direction]["claims"]
            self.assertEqual(proof["declaration"], "Zcash.Transaction.Context.selectUpgrade_spec")
            self.assertEqual(proof["role"]["source_predicates"], ["Zcash.Network.UpgradeInterval"])
            self.assertEqual(proof["role"]["executable_predicates"], ["Zcash.Network.selectUpgrade"])

        header = "Zcash.Header.Historical."
        difficulty = operations["operation:header:nu7-spacing-and-difficulty"]
        properties = {claim["declaration"]: claim["role"] for claim in difficulty["properties"]}
        examples = (
            ("nu7ActiveAt_matches_source", "sourceNu7ActiveAt", "Zcash.Network.Historical.nu7ActiveAt"),
            ("targetSpacingAt_refines_source", "sourceTargetSpacing", header + "targetSpacingAt"),
            ("averagingWindowAt_refines_source", "sourceAveragingWindow", header + "averagingWindowAt"),
            ("testnetMinimumDifficultyDelayAt_refines_source", "sourceTestnetMinimumDifficultyDelay",
             header + "testnetMinimumDifficultyDelayAt"),
        )
        for declaration, source, executable in examples:
            with self.subTest(declaration=declaration):
                role = properties[header + declaration]
                self.assertEqual(role["role"], "schedule_selection_property")
                self.assertIn(header + source, role["source_predicates"])
                self.assertIn(executable, role["executable_predicates"])

        reserve = operations["operation:accounting:nu7-reserve-conservation"]
        declaration = "Zcash.Chain.Historical.workerFinalize_rejection_nsm_nonmutation"
        witness, = [claim for claim in reserve["properties"] if claim["declaration"] == declaration]
        role = witness["role"]
        self.assertEqual(role["role"], "executable_property")
        self.assertFalse(role["source_predicates"])
        self.assertTrue({
            "Zcash.Validation.Historical.finalizePrepared", "Zcash.Validation.Historical.workerFinalize",
        } <= set(role["executable_predicates"]))

    def test_semantics_view_marks_unavailable_selected_statement_metadata(self) -> None:
        inventory = catalog.semantic_inventory.view(
            self.catalog,
            catalog.view(self.catalog, upgrade="NU7"),
        )
        difficulty = next(
            row for row in inventory["operations"]
            if row["id"] == "operation:header:nu7-spacing-and-difficulty"
        )
        logical = difficulty["premises"]["logical"]
        self.assertTrue(logical)
        self.assertTrue(all(
            row["selected_statement"]["status"] == "not_supplied"
            and row["selected_statement"]["pointer"] == "requirements/current-contract.json#claims"
            for row in logical
        ))

    def test_semantics_view_rejects_reused_selected_claim_id(self) -> None:
        selected_claims = dict(self.selected_claims)
        claim_id = "claim:header:difficulty-soundness"
        selected_claims[claim_id] = {
            **selected_claims[claim_id],
            "declaration": "Zcash.Header.Historical.retargetBits",
        }
        inventory = catalog.semantic_inventory.view(
            self.catalog,
            catalog.view(self.catalog, upgrade="NU7"),
            selected_claims=selected_claims,
        )
        difficulty = next(
            row for row in inventory["operations"]
            if row["id"] == "operation:header:nu7-spacing-and-difficulty"
        )
        statement = next(
            row["selected_statement"]
            for row in difficulty["premises"]["logical"]
            if row["claim"] == claim_id
        )
        self.assertEqual(statement["status"], "not_selected")
        self.assertEqual(statement["pointer"], "requirements/current-contract.json#claims")
        self.assertIn("does not match authored declaration", statement["reason"])

    def test_modeled_upgrade_projection_drives_queries_graph_and_indexes(self) -> None:
        expected = {
            "Genesis": ("genesis", "genesis"),
            "Sprout": ("beforeOverwinter", "sprout"),
            "NU6.1": ("nu6_1", "network-upgrade"),
            "NU6.2": ("nu6_2", "network-upgrade"),
        }
        identities = {row["label"]: row for row in self.catalog["upgrade_identities"]}
        for label, (constructor, phase) in expected.items():
            self.assertEqual(
                (identities[label]["constructor"], identities[label]["phase"]),
                (constructor, phase),
            )
        for label in ("Overwinter", "NU6.1", "NU6.2"):
            result = catalog.view(self.catalog, upgrade=label)
            self.assertEqual(result["upgrade_identities"], [identities[label]])
            self.assertTrue(result["rules"])
            self.assertIn("rule:types:hash-outpoint", {row["id"] for row in result["rules"]})
        nu61_rules = {row["id"] for row in catalog.view(self.catalog, upgrade="NU6.1")["rules"]}
        self.assertTrue({
            "rule:header:compact-work",
            "rule:header:contextual-validity",
            "rule:accounting:coinbase-conservation",
            "rule:pool:sapling",
            "rule:pool:orchard",
        }.issubset(nu61_rules))
        self.assertNotIn("rule:validation:offline-composition", nu61_rules)
        nodes = {node["id"]: node for node in catalog.graph(self.catalog)["nodes"]}
        self.assertEqual(nodes["upgrade:NU6.2"]["constructor"], "nu6_2")
        self.assertEqual(nodes["upgrade:Sprout"]["phase"], "sprout")
        index = catalog.rendered_views(self.catalog)["upgrade_index"]
        self.assertEqual(index["NU6.1"]["upgrade_identities"], [identities["NU6.1"]])
        self.assertEqual(index["NU6.2"]["upgrade_identities"], [identities["NU6.2"]])

    def test_upgrade_queries_scope_scenarios_without_claiming_era_passes(self) -> None:
        sprout = catalog.view(self.catalog, upgrade="Sprout")
        sapling = catalog.view(self.catalog, upgrade="Sapling")
        canopy = catalog.view(self.catalog, upgrade="Canopy")
        sprout_ids = {scenario["id"] for scenario in sprout["scenarios"]}
        self.assertIn("scenario:historical-sprout-prefix", sprout_ids)
        self.assertNotIn("scenario:historical-sprout-prefix",
                         {scenario["id"] for scenario in sapling["scenarios"]})
        self.assertNotIn("scenario:historical-sprout-prefix",
                         {scenario["id"] for scenario in canopy["scenarios"]})
        self.assertIn("scenario:historical-fast-era", sprout_ids)
        self.assertIn("scenario:historical-fast-era",
                      {scenario["id"] for scenario in sapling["scenarios"]})
        canonical = tuple(row["label"] for row in self.catalog["upgrade_identities"])
        for upgrade in ("NU6.1", "NU6.2", "Overwinter"):
            result = catalog.view(self.catalog, upgrade=upgrade)
            scenario_ids = {scenario["id"] for scenario in result["scenarios"]}
            self.assertTrue(all(
                upgrade in catalog._effective_upgrades(scenario["upgrades"], canonical)
                for scenario in result["scenarios"]
            ))
            self.assertTrue(all(set(rule["scenarios"]) <= scenario_ids for rule in result["rules"]))

    def test_pre_v5_coverage_stays_discoverable_while_v4_is_active(self) -> None:
        identity = "operation:transaction:pre-v5-identity"
        batch = "operation:primitives:sha256-batch"
        root = "operation:commitments:historical-transaction-merkle-root"
        mutation = "operation:commitments:historical-tail-mutation"
        uniqueness = "operation:commitments:transaction-id-uniqueness"
        header = "operation:commitments:supported-pre-v5-header-match"
        framing = "operation:encoding:supported-block-framing"
        projection = "operation:validation:supported-block-projection"
        v4 = "operation:transaction:sapling-v4-wire"
        formats = {
            **dict.fromkeys((identity, batch, root, mutation, uniqueness, header, projection,
                             "operation:transaction:lossless-envelope", "operation:validation:supported-original-fields"), [1, 2, 3, 4]),
            **dict.fromkeys((framing, "operation:transaction:supported-wire"), [1, 2, 3, 4, 5, 6]),
            **dict.fromkeys((v4, "operation:sapling:spend-v4-wire", "operation:sapling:output-v4-wire",
                             "operation:sprout:groth16-wire"), [4]),
            "operation:sprout:joinsplit-authorization": [2, 3, 4],
        }
        active = ("Sapling", "Blossom", "Heartwood", "Canopy", "NU5", "NU6", "NU6.1", "NU6.2", "NU6.3")
        graph = {(edge["kind"], edge["source"], edge["target"]) for edge in catalog.graph(self.catalog)["edges"]}
        for upgrade in active:
            with self.subTest(upgrade=upgrade):
                scope = catalog.view(self.catalog, upgrade=upgrade)
                inventory = catalog.semantic_inventory.view(self.catalog, scope, selected_claims=self.selected_claims)
                operations = {row["id"]: row for row in inventory["operations"]}
                rules = {row["id"]: row for row in inventory["rules"]}
                self.assertLessEqual(formats.keys(), operations.keys())
                for operation_id, versions in formats.items():
                    operation = operations[operation_id]
                    applicability = operation["applicability"]
                    self.assertEqual(applicability["transaction_formats"], {"kind": "listed", "versions": versions})
                    self.assertIn(upgrade, rules[operation["rule"]]["applicable_eras"])
                    self.assertTrue(operation["pin_locators"] and operation["provisions"], operation_id)
                    claims = operation["properties"] + sum(
                        (part["claims"] for part in operation["refinement"].values()), [],
                    )
                    self.assertTrue(claims, operation_id)
                    self.assertTrue(all(claim["selected_statement"]["status"] == "selected" for claim in claims),
                                    operation_id)
                    self.assertIn(("operation_applicability", operation_id, f"upgrade:{upgrade}"), graph)
                for name in (identity, batch, root, mutation, uniqueness, header):
                    self.assertIn("V5/V6", operations[name]["applicability"]["conditions"])
                # Check the selected statements, not mutable explanatory prose.
                sha = {row["claim"]: row["selected_statement"]["statement_dependencies"]
                       for op in (batch, identity) for row in operations[op]["premises"]["logical"]}
                external = sha["claim:primitives:sha256-batch-truthful"]
                self.assertIn("Zcash.Primitives.Sha256.Batch.Truthful", external)
                self.assertIn("Zcash.Primitives.Sha256.Interpretation", external)
                for claim in ("claim:primitives:sha256-local-exchange", "claim:transaction:pre-v5-local"):
                    self.assertIn("Zcash.Primitives.Sha256.Model.hash", sha[claim])
                    self.assertNotIn("Zcash.Primitives.Sha256.Interpretation", sha[claim])
                self.assertTrue(operations[identity]["remaining_work"])
                self.assertIn("native parser fidelity", operations[projection]["premises"]["application"])
                self.assertIn("Zebra's post-Canopy duplicate-ID policy", operations[mutation]["premises"]["application"])
                framing_conditions = operations[framing]["applicability"]["conditions"]
                self.assertIn("V6 structural success does not imply computed block commitments", framing_conditions)
                self.assertIn("operation:transaction:historical-version-format", framing_conditions)
                header_conditions = operations[header]["applicability"]["conditions"]
                self.assertIn("only V4 contributes active-format coverage", header_conditions)
                self.assertIn("any V5/V6 transaction", header_conditions)
                self.assertIn("operation:transaction:historical-version-format", header_conditions)
                self.assertTrue({
                    "operation:transaction:overwinter-v3-wire", "operation:transaction:effective-v2-wire",
                    "operation:sprout:bctv14-wire", "operation:sprout:bctv14-prefix-shape",
                }.isdisjoint(operations))
                if upgrade != "Sapling":
                    self.assertNotIn("scenario:historical-legacy-identity", {row["id"] for row in scope["scenarios"]})

        nu7 = catalog.view(self.catalog, upgrade="NU7")
        nu7_ops = {row["id"] for row in nu7["operations"]}
        self.assertTrue(formats.keys().isdisjoint(nu7_ops))
        self.assertIn("operation:transaction:historical-version-format", nu7_ops)
        self.assertTrue(all(("operation_applicability", name, "upgrade:NU7") not in graph for name in formats))

    def test_v5_byte_catalog_keeps_wire_projection_and_identity_boundaries_separate(self) -> None:
        scenarios = {row["id"]: row for row in self.catalog["scenarios"]}
        scenario = scenarios["scenario:v5-nu5-component"]
        self.assertEqual(scenario["gate"], "v5-nu5-component")
        self.assertEqual(scenario["required_families"], [
            "v5-dispatch", "v5-presence", "v5-indexing", "v5-scalars", "v5-proof-length",
            "v5-counts-bounds", "v5-framing", "v5-mixed-blocks", "v5-identity-boundary",
            "v5-real-originals", "v5-lean-source-records", "v5-native-shared-domain",
            "v5-native-grounded-refusals", "v5-comparison-integrity", "v5-identity-literals",
            "v5-coupled-mutations", "v5-implementation-mutations",
        ])
        operations = {row["id"]: row for row in self.catalog["operations"]}
        self.assertEqual(operations["operation:transaction:supported-wire"]["transaction_formats"], [1, 2, 3, 4, 5, 6])
        self.assertEqual(operations["operation:encoding:supported-block-framing"]["transaction_formats"], [1, 2, 3, 4, 5, 6])
        self.assertEqual(operations["operation:validation:mixed-block-projection"]["transaction_formats"], [1, 2, 3, 4, 5, 6])
        self.assertEqual(operations["operation:validation:supported-original-fields"]["transaction_formats"], [1, 2, 3, 4])
        self.assertEqual(operations["operation:validation:supported-block-projection"]["transaction_formats"], [1, 2, 3, 4])
        self.assertEqual(operations["operation:transaction:pre-v5-identity"]["transaction_formats"], [1, 2, 3, 4])
        identity = next(row for row in self.catalog["rules"] if row["id"] == "rule:transaction:pre-v5-identity")
        self.assertIn("Zcash.Transaction.Identity.PreV5.IdentityDomain", identity["spec"])
        self.assertIn("IdentityDomain", operations["operation:transaction:pre-v5-identity"]["definition_scope"])

        selected = catalog.semantic_inventory.view(
            self.catalog, catalog.view(self.catalog, domain="validation"),
            selected_claims=self.selected_claims,
        )
        projection, = [row for row in selected["operations"] if row["id"] == "operation:validation:v5-original-fields"]
        namespace = "Zcash.Validation.Historical.V5Projection."
        source = namespace + "ExactSource"
        self.assertEqual(projection["semantics"]["declaration"], source)
        for direction in ("forward", "converse"):
            proof, = projection["refinement"][direction]["claims"]
            self.assertEqual(proof["declaration"], namespace + "decodeExact_iff")
            self.assertEqual(proof["role"]["source_predicates"], [source])
            self.assertEqual(proof["selected_statement"]["status"], "selected")
            self.assertIn(source, proof["selected_statement"]["statement_dependencies"])

        properties = {row["id"]: row for row in projection["properties"]}
        indexed = properties["claim:validation:v5-projection-indexed-body"]
        block_source = "Zcash.Block.Supported.ViewWireSpec"
        self.assertEqual(indexed["declaration"], namespace + "bodyAt_v5_exact_slice")
        self.assertEqual(indexed["role"]["source_predicates"], [block_source])
        self.assertEqual(indexed["selected_statement"]["status"], "selected")
        self.assertIn(block_source, indexed["selected_statement"]["statement_dependencies"])
        self.assertIn("prefix of a larger buffer", indexed["scope"])

        roles = properties["claim:validation:v5-projection-digest-free-roles"]
        scope_bound = namespace + "Scope.FromBody"
        self.assertEqual(roles["declaration"], namespace + "assemble_roles")
        self.assertEqual(roles["role"]["source_predicates"], [scope_bound])
        role_dependencies = roles["selected_statement"]["statement_dependencies"]
        self.assertIn(scope_bound, role_dependencies)
        self.assertNotIn(block_source, role_dependencies)
        self.assertIn("supplied scope index and byte slice", roles["scope"])
        self.assertIn("bodyAt_v5_exact_slice", projection["premises"]["application"])

        obligation, = [row for row in selected["obligations"] if row["id"] == "obligation:validation:v5-original-fields"]
        self.assertIn("two externally supplied roles", obligation["normative_scope"])
        self.assertIn("transaction identity and authorizing-data commitment", obligation["normative_scope"])
        self.assertNotIn("Signature Digest", obligation["normative_scope"])
        self.assertIn("Signature Digest construction and binding", " ".join(obligation["remaining_work"]))
        backlog = next(row for row in self.catalog["semantics_backlog"] if row["id"] == "identities-digests-script")
        self.assertIn("rule:transaction:v5-zip244-digests", backlog["rules"])
        self.assertIn("rule:transaction:nu63-v6-digest-boundary", backlog["rules"])


    def test_v5_zip244_digest_catalog_keeps_separate_semantic_roles_and_gate(self) -> None:
        scenarios = {row["id"]: row for row in self.catalog["scenarios"]}
        scenario = scenarios["scenario:v5-zip244-digests"]
        self.assertEqual(scenario["gate"], "v5-zip244-digests")
        self.assertEqual(scenario["required_families"], [
            "zip244-frozen-literals", "zip244-inventory-controls", "zip244-effect-tree", "zip244-authorization-tree",
            "zip244-signing-modes", "zip244-invalid-context", "zip244-source-occurrence",
            "zip244-branch-format", "zip244-noncanonical-compact", "zip244-previous-outputs",
            "zip244-signed-previous-outputs", "zip244-shielded-source-shapes", "zip244-context-binding",
            "zip244-prepared-success", "zip244-prepared-mutations", "zip244-prepared-context-omissions",
            "zip244-prepared-shielded-uses", "zip244-prepared-shielded-refusals",
            "zip244-prepared-shielded-mutations", "zip244-staged-transport", "zip244-probe-admission",
            "zip244-native-shared-domain", "zip244-native-refusals", "zip244-native-comparator-controls",
            "zip244-implementation-mutations", "zip244-coupled-mutations",
        ])

        operations = {row["id"]: row for row in self.catalog["operations"]}
        expected = {
            "operation:transaction:v5-effect-components": "Zcash.Transaction.Digest.V5.ComponentsSpec",
            "operation:transaction:v5-identity": "Zcash.Transaction.Identity.V5.DigestSpec",
            "operation:transaction:v5-authorization-commitment": "Zcash.Transaction.AuthorizationCommitment.V5.Spec",
            "operation:transaction:v5-signature-digest": "Zcash.Transaction.SignatureDigest.V5.DigestSpec",
            "operation:validation:v5-signing-context": "Zcash.Validation.Historical.V5SignatureDigest.PreparedOriginalContext",
            "operation:validation:v5-computed-projection": "Zcash.Validation.Historical.V5ComputedProjection.RawComputed",
            "operation:transaction:v5-digest-staged": "Zcash.Transaction.Digest.V5.Staged.WithinLimit",
        }
        for operation_id, declaration in expected.items():
            with self.subTest(operation=operation_id):
                self.assertEqual(operations[operation_id]["definition"]["declaration"], declaration)
                self.assertEqual(operations[operation_id]["transaction_formats"], [5])

        binding = "operation:validation:v5-signing-context"
        signing_roles = {row["claim"]: row for row in self.catalog["theorem_roles"]
                         if row["operation"] == binding and row["direction"] == "forward"}
        resolution = signing_roles["claim:validation:zip244-v5-ordered-resolution"]
        namespace = "Zcash.Validation.Historical.V5SignatureDigest."
        self.assertIn(namespace + "OrderedOriginalOutputs", resolution["source_predicates"])
        for kind, executor in (("transparent", "preparedTransparentAtRaw"), ("shielded", "preparedShieldedUseAtRaw")):
            role = signing_roles[f"claim:validation:zip244-v5-prepared-{kind}"]
            self.assertEqual(role["executable_predicates"], [namespace + executor])
            self.assertIn(namespace + "PreparedOriginalContext", role["source_predicates"])
            self.assertIn("Zcash.Transaction.SignatureDigest.V5.DigestSpec", role["source_predicates"])
        locator = signing_roles["claim:validation:zip244-v5-prepared-authorization-span"]
        self.assertEqual(locator["executable_predicates"], [namespace + "preparedShieldedAuthorizationAtRaw"])
        self.assertEqual(locator["source_predicates"],
                         [namespace + predicate for predicate in
                          ("V5BlockOccurrence", "OriginalPrefix", "ShieldedAuthorizationAt")] +
                         ["Zcash.Encoding.Fields.BytesSpec"])

        roles = [row for row in self.catalog["theorem_roles"]
                 if row["operation"] == "operation:transaction:v5-digest-staged"
                 and row["claim"] == "claim:transaction:zip244-staged-truthful"]
        self.assertEqual(roles, [{
            "operation": "operation:transaction:v5-digest-staged",
            "claim": "claim:transaction:zip244-staged-truthful",
            "role": "executable_to_source",
            "direction": "forward",
            "source_predicates": [
                "Zcash.Transaction.Digest.V5.Staged.WithinLimit",
                "Zcash.Primitives.Blake2b256.Batch.Truthful",
            ],
            "executable_predicates": ["Zcash.Transaction.Digest.V5.Staged.runM"],
        }])
    def test_overwinter_v3_keeps_its_bctv14_and_authorization_coverage(self) -> None:
        scope = catalog.view(self.catalog, upgrade="Overwinter")
        inventory = catalog.semantic_inventory.view(self.catalog, scope, selected_claims=self.selected_claims)
        operations = {row["id"]: row for row in inventory["operations"]}
        for name, declaration in (
            ("bctv14-wire", "Zcash.Pools.Sprout.Wire.ViewWireSpec"),
            ("bctv14-prefix-shape", "Zcash.Pools.Sprout.Wire.BCTV14PrefixShape"),
        ):
            operation = operations[f"operation:sprout:{name}"]
            self.assertEqual(operation["semantics"]["declaration"], declaration)
            self.assertEqual(operation["applicability"]["transaction_formats"]["versions"], [2, 3])
            self.assertTrue(operation["provisions"])
        self.assertIn("operation:sprout:joinsplit-authorization", operations)
        self.assertNotIn("operation:sprout:groth16-wire", operations)
        v3 = next(row for row in scope["rules"] if row["id"] == "rule:transaction:overwinter-v3-wire")
        self.assertIn({"rule": "rule:sprout:bctv14-wire", "kind": "semantic", "status": "resolved"},
                      v3["depends_on"])

    def test_zip143_is_a_historical_digest_not_later_format_admission(self) -> None:
        names = {operation["id"] for operation in self.catalog["operations"]
                 if operation["rule"] == "rule:transaction:v3-signature-digest"}
        self.assertEqual(names, {
            "operation:primitives:personalized-blake2b256", "operation:transaction:v3-signature-digest",
            "operation:transaction:v3-signature-original-fields", "operation:validation:v3-signing-context",
            "operation:transaction:v3-signature-digest-staged",
        })
        for era in ("Overwinter", "Sapling", "NU6.3", "NU7"):
            with self.subTest(era=era):
                scope = catalog.view(self.catalog, upgrade=era)
                operations = {operation["id"]: operation for operation in scope["operations"]}
                scenarios = {scenario["id"] for scenario in scope["scenarios"]}
                self.assertEqual(names & operations.keys(), names if era == "Overwinter" else set())
                self.assertEqual("scenario:historical-v3-signature-digest" in scenarios, era == "Overwinter")
                if era == "Overwinter":
                    self.assertTrue(all(operations[name]["transaction_formats"] == [3] for name in names))
                    self.assertIn("operation:transaction:historical-version-format", operations)

    def test_zip243_queries_keep_original_bytes_context_and_provider_truth_separate(self) -> None:
        rule = "rule:transaction:v4-zip243-signature-digest"
        names = {operation["id"] for operation in self.catalog["operations"] if operation["rule"] == rule}
        self.assertEqual(names, {
            "operation:transaction:v4-signature-digest", "operation:transaction:v4-signature-original-fields",
            "operation:transaction:v4-signature-digest-staged", "operation:validation:v4-signing-context",
            "operation:validation:v4-authorization-digest", "operation:primitives:zip243-personalized-blake2b256",
        })
        active = ("Sapling", "Blossom", "Heartwood", "Canopy", "NU5", "NU6", "NU6.1", "NU6.2", "NU6.3")
        for upgrade in (*active, "Overwinter", "NU7"):
            with self.subTest(upgrade=upgrade):
                scope = catalog.view(self.catalog, upgrade=upgrade)
                operations = {row["id"]: row for row in scope["operations"]}
                scenarios = {row["id"] for row in scope["scenarios"]}
                self.assertEqual(names & operations.keys(), names if upgrade in active else set())
                self.assertEqual("scenario:historical-v4-signature-digest" in scenarios, upgrade in active)
                if upgrade in active:
                    self.assertTrue(all(operations[name]["transaction_formats"] == [4] for name in names))
                    self.assertIn("historical-version-format", operations["operation:transaction:v4-signature-digest"][
                        "application_conditions"])
                    self.assertIn("Truthful", operations["operation:transaction:v4-signature-digest-staged"][
                        "application_conditions"])
        graph = {(edge["kind"], edge["source"], edge["target"]) for edge in catalog.graph(self.catalog)["edges"]}
        for dependency in ("rule:transaction:sapling-v4-wire", "rule:transaction:v3-signature-digest",
                           "rule:validation:supported-block-projection", "rule:upgrades:effective-selection",
                           "rule:transparent:state-transition"):
            self.assertIn(("semantic_dependency", rule, dependency), graph)
        roles = self.catalog["theorem_roles"]
        exact = [row for row in roles if row["claim"] == "claim:transaction:zip243-exact-staged-truthful"]
        self.assertEqual({row["direction"] for row in exact}, {"forward", "converse"})
        self.assertTrue(all("Zcash.Transaction.V4.ViewWireSpec" in row["source_predicates"] for row in exact))
        selected = catalog.semantic_inventory.view(self.catalog, catalog.view(self.catalog, upgrade="NU5"),
                                                   selected_claims=self.selected_claims)
        authorization, = [operation for operation in selected["operations"]
                          if operation["id"] == "operation:validation:v4-authorization-digest"]
        namespace = "Zcash.Validation.Historical.V4SignatureDigest."
        forward = {row["id"]: row for row in authorization["refinement"]["forward"]["claims"]}
        for use, wrapper in (("joinsplit", "joinSplitDigest"), ("spend", "spendAuthDigest"),
                             ("binding", "bindingDigest")):
            statement = forward[f"claim:validation:zip243-block-{use}-digest"]["selected_statement"]
            self.assertEqual(statement["status"], "selected")
            self.assertTrue({namespace + name for name in (
                "V4BlockOccurrence", "V4Preparation", "BlockBoundAuthorizationDigest", wrapper,
            )}.issubset(statement["statement_dependencies"]))
        original, = [operation for operation in selected["operations"]
                     if operation["id"] == "operation:transaction:v4-signature-original-fields"]
        properties = {row["id"]: row["selected_statement"] for row in original["properties"]}
        for claim, endpoint in (
            ("component-byte-agreement", "Zcash.Transaction.SignatureDigest.V4.CommittedFieldsAgree"),
            ("binding-edit-decodes", "Zcash.Transaction.V4.decodeExact"),
            ("binding-edit-digest", "Zcash.Transaction.SignatureDigest.V4.digest"),
        ):
            statement = properties[f"claim:transaction:zip243-{claim}"]
            self.assertEqual(statement["status"], "selected")
            self.assertIn(endpoint, statement["statement_dependencies"])

    def test_identity_projection_is_source_only_and_rejects_stale_source(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zpoon-identities-") as directory:
            root = Path(directory)
            source = root / "lean/Zcash/Network"
            source.mkdir(parents=True)
            requirements = root / "requirements"
            requirements.mkdir()
            shutil.copy2(ROOT / "lean/Zcash/Network/Public.lean", source / "Public.lean")
            shutil.copy2(ROOT / "requirements/upgrade-identities.json",
                         requirements / "upgrade-identities.json")
            rows = upgrade_identities.load(root)
            self.assertEqual(rows[0]["label"], "Genesis")
            self.assertEqual(rows[1], {
                "constructor": "beforeOverwinter",
                "label": "Sprout",
                "code": 1,
                "phase": "sprout",
            })
            public = source / "Public.lean"
            public.write_text(public.read_text(encoding="utf-8") + "\n", encoding="utf-8")
            with self.assertRaisesRegex(upgrade_identities.UpgradeIdentityError, "stale"):
                upgrade_identities.load(root)
    def test_projection_consistency_controls_compare_full_modeled_rows(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zpoon-identities-") as directory:
            root = Path(directory)
            source = root / "lean/Zcash/Network"
            source.mkdir(parents=True)
            requirements = root / "requirements"
            requirements.mkdir()
            shutil.copy2(ROOT / "lean/Zcash/Network/Public.lean", source / "Public.lean")
            projection = requirements / "upgrade-identities.json"
            shutil.copy2(ROOT / "requirements/upgrade-identities.json", projection)
            modeled = upgrade_identities.load(root)
            original = projection.read_text(encoding="utf-8")

            def verify_mutation(mutate, message: str) -> None:
                document = json.loads(original)
                mutate(document["rows"])
                projection.write_text(json.dumps(document), encoding="utf-8")
                with mock.patch.object(upgrade_identities, "_export_rows", return_value=modeled):
                    with self.assertRaisesRegex(upgrade_identities.UpgradeIdentityError, message):
                        upgrade_identities.verify_lean(root, lake="unneeded")
                projection.write_text(original, encoding="utf-8")

            def remove_horizon(rows) -> None:
                self.assertEqual(rows[-1]["constructor"], "nu7")
                rows.pop()

            verify_mutation(remove_horizon, "does not match actual modeled Lean identities")
            verify_mutation(lambda rows: rows.pop(0), "missing required synthetic identities")
            verify_mutation(
                lambda rows: rows.append({
                    "constructor": "unmodeled",
                    "label": "Unmodeled",
                    "code": 13,
                    "phase": "network-upgrade",
                }),
                "does not match actual modeled Lean identities",
            )
            verify_mutation(
                lambda rows: rows.__setitem__(1, {
                    **rows[1],
                    "label": "ProtoSprout",
                }),
                "must map beforeOverwinter to Sprout/sprout",
            )
            verify_mutation(
                lambda rows: rows.__setitem__(2, {
                    **rows[2],
                    "phase": "sprout",
                }),
                "may not use a synthetic selection phase",
            )
            verify_mutation(
                lambda rows: rows.__setitem__(-1, {
                    **rows[-1],
                    "label": "NU6.2",
                }),
                "duplicates catalog label mapping",
            )



    def test_scenarios_use_profiles_or_explicit_control_gates_without_statuses(self) -> None:
        execution = json.loads((ROOT / "profiles/execution.json").read_text(encoding="utf-8"))["profiles"]
        selectors = {scenario["selector"] for scenario in self.catalog["scenarios"] if "selector" in scenario}
        self.assertEqual(selectors, {selector for selector, profile in execution.items() if profile["mode"] != "unsupported"})
        gates = set()
        for scenario in self.catalog["scenarios"]:
            self.assertTrue(scenario["required_families"])
            self.assertFalse({"status", "observation", "observed", "passed", "results", "checks"} & scenario.keys())
            self.assertTrue(scenario["anchors"])
            if "selector" in scenario:
                self.assertEqual(scenario["mode"], execution[scenario["selector"]]["mode"])
                self.assertNotIn("gate", scenario)
            elif scenario["mode"] == "control":
                gates.add(scenario["gate"])
            else:
                self.assertIn(scenario["mode"], {"required", "investigative"})
        self.assertEqual(gates, set(CONTROL_GATES))
        self.assertLessEqual({"history-mmr-component", "v6-zip229-digests", "mixed-v1-v6-block-commitments"}, gates)

    def test_source_obligation_and_unknown_upgrade_queries_fail_closed(self) -> None:
        query = catalog.obligation_view(self.catalog, source="source:zip:zip-0213-rst")
        maturity = next(row for row in query["obligations"]
                        if row["id"] == "obligation:transparent:coinbase-transparent-output-maturity")
        self.assertTrue(maturity["owners"]["rules"])
        self.assertTrue(maturity["owners"]["scenarios"])
        with self.assertRaisesRegex(catalog.CatalogError, "unknown canonical upgrade"):
            catalog.view(self.catalog, upgrade="typo-upgrade")
        with self.assertRaisesRegex(catalog.CatalogError, "unknown source container"):
            catalog.obligation_view(self.catalog, source="source:zip:not-present")


if __name__ == "__main__":
    unittest.main()
