#!/usr/bin/env python3
"""Structural controls for the current requirement model."""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import catalog, integrity


class CatalogRequirements(unittest.TestCase):
    def setUp(self) -> None:
        self.catalog = catalog.load(ROOT)

    def temporary_root(self):
        directory = tempfile.TemporaryDirectory(prefix="zpoon-catalog-")
        root = Path(directory.name)
        (root / "requirements").mkdir()
        for name in ("model.json", "inherited-bitcoin.json", "historical-primitives.json", "schema.json",
                     "upgrade-identities.json", "vendor-zebra.json"):
            shutil.copy2(ROOT / "requirements" / name, root / "requirements" / name)
        os.symlink(ROOT / "requirements/current-contract.json", root / "requirements/current-contract.json")
        for name in ("atlas", "vendor", "profiles", "decisions", "crates", "fixtures", "tests", "lean", "tools"):
            os.symlink(ROOT / name, root / name, target_is_directory=True)
        return directory, root

    def mutated_model_rejects(self, mutate, message: str) -> None:
        directory, root = self.temporary_root()
        with directory:
            model_path = root / "requirements/model.json"
            model = json.loads(model_path.read_text(encoding="utf-8"))
            mutate(model)
            model_path.write_text(json.dumps(model), encoding="utf-8")
            with self.assertRaisesRegex(catalog.CatalogError, message):
                catalog.load(root)

    def test_nu8_economics_is_experimental_and_claims_the_public_transition(self) -> None:
        rule = next(row for row in self.catalog["rules"]
                    if row["id"] == "rule:accounting:experimental-nu8-economics")
        operation = next(row for row in self.catalog["operations"]
                         if row["id"] == "operation:accounting:experimental-nu8-economics")
        self.assertEqual(rule["upgrades"], ["experimental"])
        self.assertEqual(operation["upgrades"], ["experimental"])
        self.assertEqual(operation["transaction_formats"], [5, 6, 7])
        self.assertEqual(operation["support"], "partial")
        self.assertEqual(set(rule["spec"]), {
            "Zcash.Experimental.NU8.Economics.FundingSchedule",
            "Zcash.Experimental.NU8.Economics.Payouts",
            "Zcash.Experimental.NU8.Economics.Settlement",
            "Zcash.Experimental.NU8.Economics.sourcePayments",
            "Zcash.Experimental.NU8.Economics.sourceFuture",
        })
        self.assertEqual(operation["definition"]["declaration"],
                         "Zcash.Experimental.NU8.Economics.Settlement")
        declarations = {claim["declaration"] for claim in rule["claims"]}
        self.assertTrue({
            "Zcash.Experimental.NU8.Economics.checked",
            "Zcash.Experimental.NU8.Economics.checked_staged",
            "Zcash.Experimental.NU8.Economics.assessment_iff",
            "Zcash.Experimental.NU8.Economics.settlement_iff",
            "Zcash.Experimental.NU8.Economics.Source.settlement",
            "Zcash.Experimental.NU8.Economics.Source.transition",
            "Zcash.Experimental.NU8.Economics.Source.accounting",
            "Zcash.Experimental.NU8.Economics.History.conservation",
            "Zcash.Experimental.NU8.Economics.History.supply",
        } <= declarations)
        self.assertEqual(catalog._effective_upgrades(
            rule["upgrades"], tuple(row["label"] for row in self.catalog["upgrade_identities"])), ())

    def test_nu8_economic_specification_uses_only_the_opt_in_root(self) -> None:
        owner = "Zcash.Experimental.NU8.Economics.Relation"
        name = owner + ".Transition"
        modules = ["Zcash.Spec", "Zcash.Experimental.NU8.Spec", owner]
        policy = integrity.selected_import_policy(modules, [])
        declarations = {name: {"home_module": owner, "exported": True, "meta": False}}
        rules = [{"spec": [name]}]
        environment = {"modules": [
            {"module": "Zcash.Spec", "imports": []},
            {"module": "Zcash.Experimental.NU8.Spec", "imports": [{"module": owner}]},
            {"module": owner, "imports": []},
        ]}
        violations = []
        integrity._registered_specification_policy(policy, rules, [], declarations, environment, violations)
        self.assertEqual(violations, [])
        environment["modules"][1]["imports"] = []
        violations = []
        integrity._registered_specification_policy(policy, rules, [], declarations, environment, violations)
        self.assertIn(f"registered specification {name} in {owner} is not reachable from "
                      "Zcash.Experimental.NU8.Spec", violations)

    def test_nu8_selection_specification_requires_its_opt_in_facade(self) -> None:
        facade = "Zcash.Experimental.NU8.Selection"
        owner = facade + ".Spec"
        name = facade + ".Greatest"
        policy = integrity.selected_import_policy(["Zcash.Spec", facade, owner], [])
        declarations = {name: {"home_module": owner, "exported": True, "meta": False}}
        rules = [{"spec": [name]}]
        environment = {"modules": [
            {"module": "Zcash.Spec", "imports": []},
            {"module": facade, "imports": [{"module": owner}]},
            {"module": owner, "imports": []},
        ]}
        violations = []
        integrity._registered_specification_policy(policy, rules, [], declarations, environment, violations)
        self.assertEqual(violations, [])
        environment["modules"][1]["imports"] = []
        violations = []
        integrity._registered_specification_policy(policy, rules, [], declarations, environment, violations)
        self.assertIn(f"registered specification {name} in {owner} is not reachable from {facade}", violations)
        environment["modules"][0]["imports"] = [{"module": owner}]
        environment["modules"][1]["imports"] = [{"module": owner}]
        violations = []
        integrity._registered_specification_policy(policy, rules, [], declarations, environment, violations)
        self.assertIn(f"experimental selection specification {name} in {owner} is reachable from Zcash.Spec",
                      violations)

    def test_nu8_selection_cannot_claim_a_modeled_upgrade(self) -> None:
        def promote(model):
            rule = next(row for row in model["rules"]
                        if row["id"] == "rule:validation:experimental-nu8-selection")
            rule["upgrades"] = ["NU7"]

        self.mutated_model_rejects(promote, "must not claim a modeled upgrade")

    def test_nu8_economics_cannot_claim_a_modeled_upgrade(self) -> None:
        def promote(model):
            rule = next(row for row in model["rules"] if row["id"] == "rule:accounting:experimental-nu8-economics")
            rule["upgrades"] = ["NU7"]

        self.mutated_model_rejects(promote, "must not claim a modeled upgrade")

    def test_nu7_qualification_cannot_drop_the_exact_difficulty_inventory(self) -> None:
        def omit_pin(model):
            scenario = next(row for row in model["scenarios"] if row["id"] == "scenario:nu7-historical-composition")
            scenario.pop("difficulty_vectors_sha256")

        self.mutated_model_rejects(omit_pin, "requires a sealed exact difficulty vector inventory")

    def test_backlog_cannot_precede_a_prerequisite(self) -> None:
        self.mutated_model_rejects(lambda model: model["semantics_backlog"].reverse(), "out-of-order depends_on")

    def test_primitive_job_cannot_disappear_from_its_routes(self) -> None:
        directory, root = self.temporary_root()
        with directory:
            path = root / "requirements/historical-primitives.json"
            inventory = json.loads(path.read_text(encoding="utf-8"))
            inventory["jobs"] = [job for job in inventory["jobs"] if job["constructor"] != "ironwoodAppend"]
            path.write_text(json.dumps(inventory), encoding="utf-8")
            with self.assertRaisesRegex(catalog.CatalogError, "ironwood-append"):
                catalog.load(root)

    def test_navigation_inventory_contains_pinned_protocol_zip_and_inherited_units(self) -> None:
        sources = self.catalog["sources"]
        protocol = sorted(
            (source for source in sources if source["kind"].startswith("protocol_")),
            key=lambda source: source["line_start"],
        )
        self.assertEqual(len(protocol), 151)
        self.assertTrue(all(
            left["line_end"] < right["line_start"]
            for left, right in zip(protocol, protocol[1:])
        ))
        lock = json.loads((ROOT / "atlas/source/source.lock.json").read_text(encoding="utf-8"))
        self.assertEqual(sum(source["kind"] == "zip_numbered" for source in sources), lock["numbered_zips"])
        self.assertEqual(sum(source["kind"] == "zip_draft" for source in sources), lock["unnumbered_drafts"])
        inherited = [source for source in sources if source["kind"] == "inherited_bitcoin_implementation_unit"]
        inventory = json.loads((ROOT / "requirements/inherited-bitcoin.json").read_text(encoding="utf-8"))
        self.assertCountEqual(
            [source["locator"] for source in inherited],
            [f"{location['path']}#{location['symbol']}"
             for item in inventory["items"] for location in item["code_locations"]],
        )
        for source in sources:
            self.assertTrue(source["id"])
            self.assertEqual(len(source["digest"]), 64)
            self.assertTrue(source["locator"])
            self.assertTrue(source["rationale"])
            if source["classification"] == "unresolved":
                self.assertEqual(source["status"], "incomplete")
        self.assertTrue(all(not source["locator"].startswith("coverage/") for source in inherited))
        pin = json.loads((ROOT / "requirements/vendor-zebra.json").read_text(encoding="utf-8"))
        self.assertEqual({(row["implementation_pin"], row["implementation_content_sha256"])
                          for row in inherited}, {(pin["revision"], pin["contentSha256"])})

    def test_all_inherited_rule_families_have_current_rule_owners(self) -> None:
        families = {source["family"] for source in self.catalog["sources"] if source["kind"] == "inherited_bitcoin_implementation_unit"}
        required = {
            "IBR-TRANSPARENT-SCRIPT", "IBR-TRANSACTION-STRUCTURE-VALUE", "IBR-DUPLICATES",
            "IBR-LOCKTIME-SEQUENCE", "IBR-COINBASE-MATURITY", "IBR-FEES-SUBSIDY-ACCOUNTING",
            "IBR-CANONICAL-ENCODINGS", "IBR-BLOCK-MERKLE", "IBR-POW-DIFFICULTY-WORK",
            "IBR-HISTORICAL-EXCEPTIONS", "IBR-RELAY-MEMPOOL-POLICY", "IBR-CONFIGURED-MODERN-FULL-BLOCK",
            "IBR-CHECKED-BLOCK-POOLS",
        }
        self.assertEqual(families, required)
        owners = {source for rule in self.catalog["rules"] for source in rule["source_refs"]}
        self.assertTrue(all(source["id"] in owners for source in self.catalog["sources"] if source["kind"] == "inherited_bitcoin_implementation_unit"))

    def test_discrepancy_inventory_keeps_source_oracle_boundaries_explicit(self) -> None:
        discrepancies = {row["id"]: row for row in self.catalog["discrepancies"]}
        self.assertEqual(discrepancies["discrepancy:ironwood-coinbase-accounting"]["status"], "resolved")
        for name in ("script-prohibited-message", "protocol-nu5-branch-literal",
                     "historical-short-history-difficulty", "nu61-predecessor-debit-order",
                     "nu7-short-window-threshold", "nu63-v5-input-output-presence"):
            with self.subTest(discrepancy=name):
                row = discrepancies[f"discrepancy:{name}"]
                self.assertEqual(row["status"], "locally-resolved")
                self.assertEqual(row["decision"]["path"], f"decisions/{name}.json")
        short_history = discrepancies["discrepancy:historical-short-history-difficulty"]
        self.assertEqual(short_history["issue"], "decisions/historical-short-window.json")
        self.assertNotEqual(short_history["issue"], short_history["decision"]["path"])
        funding = discrepancies["discrepancy:nu8-funding-removal-selection"]
        self.assertEqual(funding["status"], "locally-resolved")
        self.assertEqual(funding["decision"], {"id": "decision:nu8-conformance-2026-12-21",
                                               "path": "decisions/modern-conformance.json"})
        self.assertIn("1456", discrepancies["discrepancy:ironwood-coinbase-accounting"]["issue"])
        self.assertIn("Canopy activation 10", discrepancies["discrepancy:historical-short-history-difficulty"]["scope"])
        self.assertIn("distinct matching output", discrepancies["discrepancy:nu6-direct-output-multiplicity"]["rationale"])
        self.assertIn("at-most-three-stream", discrepancies["discrepancy:nu6-direct-output-multiplicity"]["rationale"])
        self.assertIn("individual arithmetic stages", discrepancies["discrepancy:nu6-checked-amount-staging"]["rationale"])
        self.assertIn("does not misreport ZIP 256", discrepancies["discrepancy:nu6-checked-amount-staging"]["rationale"])
        pool_scope = discrepancies["discrepancy:historical-zebra-checked-pools"]
        self.assertEqual(pool_scope["status"], "resolved")
        self.assertIn("excludes earlier zcashd and zcashd-only deployments", pool_scope["scope"])
        self.assertIn("not ZIP 256 activation", pool_scope["rationale"])
        self.assertIn("no deferred payout", discrepancies["discrepancy:nu6-no-deferred-payout"]["rationale"])
        debit_order = discrepancies["discrepancy:nu61-predecessor-debit-order"]
        self.assertEqual(debit_order["issue"], "https://github.com/zcash/zips/issues/1418")
        self.assertIn("D=9, L=10, C=1", debit_order["rationale"])
        self.assertIn("not a public replay", debit_order["rationale"])

    def test_local_decision_cannot_be_replaced_with_the_archived_observation(self) -> None:
        def use_observation(model):
            row = next(row for row in model["discrepancies"]
                       if row["id"] == "discrepancy:historical-short-history-difficulty")
            row["decision"]["path"] = row["source"]

        self.mutated_model_rejects(use_observation, "local decision identity does not match")

    def test_discrepancy_issue_cannot_be_explanatory_text(self) -> None:
        def prose_issue(model):
            row = next(row for row in model["discrepancies"]
                       if row["id"] == "discrepancy:nu61-predecessor-debit-order")
            row["issue"] = "ZIP 271 requires a nonnegative intermediate balance"

        self.mutated_model_rejects(prose_issue, r"discrepancy:nu61-predecessor-debit-order issue reference is missing")

    def test_historical_scenarios_keep_the_prefix_fast_era_and_nu6_lanes_separate(self) -> None:
        scenarios = {scenario["id"]: scenario for scenario in self.catalog["scenarios"]}
        sprout = scenarios["scenario:historical-sprout-prefix"]
        fast = scenarios["scenario:historical-fast-era"]
        self.assertEqual(sprout["selector"], "configured-regtest-sprout")
        self.assertEqual(sprout["anchors"][0]["anchor"], "0dac13f256c6688")
        self.assertEqual(fast["selector"], "configured-regtest-fast")
        self.assertEqual(fast["required_families"], [
            "originals", "state-comparisons", "consensus-controls", "receipt-controls", "remined-controls",
        ])

        short = scenarios["scenario:nu5-historical-composition"]
        self.assertEqual(short["selector"], "configured-regtest-nu5")
        self.assertEqual(short["required_families"], [
            "nu5-genesis-handoff", "nu5-mixed-formats", "nu5-orchard-spend",
            "nu5-orchard-state", "nu5-negative-controls", "nu5-orchard-circuit",
            "nu5-zip212-active", "nu5-zip216-canonical",
        ])
        funded = scenarios["scenario:nu5-funded-sprout"]
        self.assertEqual(funded["selector"], "configured-regtest-nu5-sprout")
        self.assertEqual(funded["required_families"], [
            "nu5-funded-sprout", "nu5-groth16-classification", "nu5-accepted-height",
        ])
        self.assertNotIn("nu5-nu6-boundary", funded["required_families"])

        nu6 = scenarios["scenario:nu6-historical-composition"]
        self.assertEqual(nu6["selector"], "configured-regtest-nu6")
        self.assertEqual(nu6["mode"], "historical")
        self.assertEqual(nu6["upgrades"], ["NU6"])
        self.assertEqual(nu6["required_families"], [
            "nu6-ancestry", "nu6-exact-claim", "nu6-deferred", "nu6-halving", "nu6-rotation",
            "nu6-expiry", "nu6-inherited", "nu6-context-controls", "nu6-cutoff-false-height",
            "nu6-public-parameters",
        ])

        nu61 = scenarios["scenario:nu61-historical-composition"]
        self.assertEqual(nu61["selector"], "configured-regtest-nu61")
        self.assertEqual(nu61["upgrades"], ["NU6", "NU6.1"])
        self.assertEqual(nu61["required_families"], [
            "nu61-ancestry", "nu61-exact-claim", "nu61-deferred-net-change",
            "nu61-lockbox-output-multiset", "nu61-funding-period", "nu61-lockbox-maturity",
            "nu61-history-transition", "nu61-orchard-restriction", "nu61-orchard-proof-padding",
            "zip256-production-decoder", "nu61-context-controls",
            "nu61-accounting-components", "nu61-policy-selection", "nu61-profile-validation",
        ])
        self.assertEqual(
            [(anchor["path"], anchor["anchor"]) for anchor in nu61["anchors"]],
            [
                ("tools/historical_nu61_evidence.py", "qualify_nu61_ledger"),
                ("tools/historical_nu61_evidence.py", "validate_nu61_accounting_component"),
                ("tools/historical_policy.py", "qualify_nu61_policy"),
                ("tools/historical_policy.py", "qualify_nu61_profiles"),
                ("tools/execution.py", "unit_gates"),
            ],
        )
        nu62 = scenarios["scenario:nu62-historical-composition"]
        self.assertEqual(nu62["selector"], "configured-regtest-nu62")
        self.assertEqual(nu62["upgrades"], ["NU6.1", "NU6.2", "NU6.3"])
        self.assertEqual(set(nu62["required_families"]), {
            "nu62-ancestry", "nu62-prefix-provenance", "nu62-policy-selection",
            "nu62-public-parameters", "nu62-restriction-continuity", "nu62-fixed-circuit",
            "nu62-orchard-key-separation", "nu62-key-separation", "nu62-canonical-proof-length",
            "nu62-orchard-length-guard", "nu62-retained-note-spend", "nu62-v4-v5-authorization",
            "nu62-v6-preactivation", "nu62-history-transition", "nu62-exact-coinbase-deferred",
            "nu62-receipt-bindings",
        })
        family_owners = {
            family: {row["id"] for row in scenarios.values() if family in row["required_families"]}
            for family in ("nu5-accepted-height", "nu5-nu6-boundary", "nu6-exact-claim",
                           "nu6-cutoff-false-height", "nu61-deferred-net-change", "nu62-boundary",
                           "nu62-nu63-boundary", "nu63-nu7-capability")
        }
        self.assertEqual(family_owners, {
            "nu5-accepted-height": {"scenario:nu5-funded-sprout"},
            "nu5-nu6-boundary": set(),
            "nu6-exact-claim": {"scenario:nu6-historical-composition"},
            "nu6-cutoff-false-height": {"scenario:nu6-historical-composition"},
            "nu61-deferred-net-change": {"scenario:nu61-historical-composition"},
            "nu62-boundary": set(),
            "nu62-nu63-boundary": set(),
            "nu63-nu7-capability": {"scenario:nu63-historical-composition"},
        })
        recent_curated = {
            (group["domain"], group["obligation"], group["role"]): group["cases"]
            for group in scenarios["scenario:historical-adversarial"]["neutral_campaign"]["curated"]
            if group["obligation"] in {
                "obligation:nu61:activation-and-branch",
                "obligation:nu7:unsupported-capability",
                "obligation:nu62:activation-and-branch",
                "obligation:nu62:orchard-proof-length",
                "obligation:nu62:contextual-commitment-transition",
                "obligation:nu61:orchard-restriction",
                "obligation:nu61:checked-net-deferred",
                "obligation:nu61:exact-disbursement-occurrences",
            }
        }
        self.assertEqual(recent_curated, {
            ("upgrade", "obligation:nu61:activation-and-branch", "positive"): [
                "upgrade-context-at-nu61",
            ],
            ("upgrade", "obligation:nu61:activation-and-branch", "negative"): [
                "upgrade-nu61-rejects-embedded-previous-branch",
            ],
            ("upgrade", "obligation:nu7:unsupported-capability", "capability"): [
                "upgrade-nu7-cutoff-no-native-dispatch", "upgrade-nu7-false-height-no-native-dispatch",
            ],
            ("upgrade", "obligation:nu62:activation-and-branch", "positive"): [
                "upgrade-nu62-predecessor", "upgrade-context-at-nu62", "upgrade-context-after-nu62",
                "upgrade-nu62-v4-without-wire-branch",
            ],
            ("upgrade", "obligation:nu62:activation-and-branch", "negative"): [
                "upgrade-nu62-rejects-previous-v5-branch", "upgrade-nu62-rejects-v6",
            ],
            ("upgrade", "obligation:nu62:orchard-proof-length", "positive"): [
                "orchard-proof-length-pre-nu62-padded", "orchard-proof-length-nu62-activation-exact",
                "orchard-proof-length-nu62-coinbase-exact", "orchard-proof-length-nu62-two-spend-only-actions",
                "orchard-proof-length-nu62-three-output-only-actions", "orchard-proof-length-nu62-absent-bundle",
            ],
            ("upgrade", "obligation:nu62:orchard-proof-length", "negative"): [
                "orchard-proof-length-nu62-activation-short", "orchard-proof-length-nu62-activation-long",
                "orchard-proof-length-nu62-coinbase-padded",
            ],
            ("transition", "obligation:nu62:contextual-commitment-transition", "positive"): [
                "transition-nu62-parent-commit-before-reset",
            ],
            ("upgrade", "obligation:nu61:orchard-restriction", "positive"): [
                "orchard-restriction-active-at-start",
                "orchard-restriction-inactive-at-nu62-end",
            ],
            ("monetary", "obligation:nu61:checked-net-deferred", "positive"): [
                "monetary-nu61-checked-net-deferred-order",
                "monetary-nu61-zero-subsidy-fixed-payout",
                "monetary-nu61-signed-installed-reserve",
            ],
            ("monetary", "obligation:nu61:checked-net-deferred", "negative"): [
                "monetary-nu61-equal-claim-overflows-both-sums",
            ],
            ("funding", "obligation:nu61:checked-net-deferred", "positive"): [
                "funding-nu61-signed-deferred-recurrence",
            ],
            ("funding", "obligation:nu61:exact-disbursement-occurrences", "positive"): [
                "funding-nu61-exact-disbursement-occurrences",
                "funding-nu61-extra-output-after-exact-obligations",
                "funding-nu61-payout-scheduled-at-activation",
                "funding-nu61-no-postactivation-extra-payout",
            ],
            ("funding", "obligation:nu61:exact-disbursement-occurrences", "negative"): [
                "funding-nu61-missing-disbursement-occurrence",
                "funding-nu61-compensating-disbursement-value",
                "funding-nu61-wrong-disbursement-script",
                "funding-nu61-direct-payment-disbursement-occurrence-collision",
            ],
        })

    def test_nu6_through_nu62_keep_atomic_source_ranges_and_digests(self) -> None:
        sources = {row["id"]: row for row in self.catalog["sources"]}
        self.assertEqual(sources["source:zip:zip-0201-rst"]["classification"], "excluded_scope")
        for source_id in (
            "source:zip:zip-0200-rst", "source:zip:zip-0207-rst", "source:zip:zip-0214-rst",
            "source:zip:zip-0236-rst", "source:zip:zip-0253-md", "source:zip:zip-0255-md",
            "source:zip:zip-0256-md", "source:zip:zip-0257-md", "source:zip:zip-0271-md",
            "source:zip:zip-1015-rst", "source:zip:zip-1016-md", "source:zip:zip-2001-rst",
        ):
            self.assertEqual(sources[source_id]["classification"], "consensus_obligation")

        obligations = {row["id"]: row for row in self.catalog["obligations"]}
        expected = {
            "obligation:nu6:deployment-and-branch-context": [
                ("atlas/source/zcash-zips-source/zips/zip-0253.md:45-58", "95725aac16b4d240e9e19118122597c63fc4fb67db441bf6a7253349c8679f3c"),
                ("atlas/source/zcash-zips-source/zips/zip-0253.md:66-66", "72b66dd394ed986980bda1fef36e402c5f88bb2607beb88cd6ae0c03c27f0522"),
                ("atlas/source/zcash-zips-source/zips/zip-0200.rst:119-146", "697911858147cde7755cc63d5d2ee038ee02168b38ba24e0a205c62b2c7a365b"),
            ],
            "obligation:nu6:exact-coinbase-claim": [
                ("atlas/source/zcash-zips-source/zips/zip-0236.rst:95-96", "a9bba3cbe561c0753b6624fb53c66f8d24ac49e653cecd070c33b0d0c6182df8"),
                ("atlas/source/zcash-zips-source/zips/zip-0236.rst:121-127", "2bc3288e59198fad23202a000ab8e1794a9d4b3414c356acdf6e8f230c721f36"),
                ("atlas/source/zcash-zips-source/zips/zip-2001.rst:183-213", "d895ddd0493fa47123b7a1dc0adc8165d928001ec1a6cbe2cac05ae86f25078b"),
                ("atlas/source/zcash-zips-source/protocol/protocol.tex:14162-14178", "2b2c3473aca89a11e0beab4f2d93e4422329e45d43d05206f2e2fc57962a9dbc"),
            ],
            "obligation:nu6:direct-funding-output-distinctness": [
                ("atlas/source/zcash-zips-source/zips/zip-2001.rst:123-143", "bc2caf2ec067decd908f07638490d9b7515a653028bcff891ea57f8536ec99cb"),
                ("atlas/source/zcash-zips-source/zips/zip-0207.rst:361-378", "b340afb932cc37703200538ceaa8d2c039a7a86915c59e9261cb0d438f6756a3"),
            ],
            "obligation:zebra:checked-block-pool-prefix": [
                ("vendor/zebra/zebra-chain/src/block.rs:326-354", "c5daeaefc1ded83f5c2dfdf1d14120254f410bc05402cd799913437adf1ced10"),
                ("vendor/zebra/zebra-chain/src/transaction.rs:690-757", "e96c9f9829325046dde6f0da0d58de6cf4c3f6d3e61c80c477b904be657bedf9"),
                ("vendor/zebra/zebra-chain/src/value_balance.rs:568-584", "1d2968068a53933d4b9c1fe513a07b1a9ff6014defe396afafd7c3eb7a54575d"),
            ],
            "obligation:zebra:checked-block-pool-installation": [
                ("vendor/zebra/zebra-chain/src/value_balance.rs:358-383", "bb198b457fcf28a49d9ee533984cfc789f3a2609d7ae32c6a77d38ed94efffbd"),
            ],
            "obligation:nu61:activation-and-branch": [
                ("atlas/source/zcash-zips-source/zips/zip-0255.md:35-63", "ea4f3e890e9716c9d5676c1d320d37e8b6ca77a7fd0314c403c8acbe0b62a230"),
                ("atlas/source/zcash-zips-source/zips/zip-0200.rst:119-146", "697911858147cde7755cc63d5d2ee038ee02168b38ba24e0a205c62b2c7a365b"),
            ],
            "obligation:nu62:activation-and-branch": [
                ("atlas/source/zcash-zips-source/zips/zip-0257.md:104-116", "bf24b8037070673f4731eadc289db224b2dab379c7ddf80b08843ee5ac0d0464"),
                ("atlas/source/zcash-zips-source/zips/zip-0200.rst:119-146", "697911858147cde7755cc63d5d2ee038ee02168b38ba24e0a205c62b2c7a365b"),
                ("atlas/source/zcash-zips-source/zips/zip-0225.rst:39-63", "7a83b4b57af8487dae2599b0a8627d6d9c182279aa6a036cddfc1b71f60570f5"),
            ],
            "obligation:nu7:unsupported-capability": [
                ("atlas/source/zcash-zips-source/zips/zip-0259.md:102-131", "98b480bf5aad4d3d0df62fa44bd64f1b255b8cd46ce4ec0f2654c34840e9c9fe"),
            ],
            "obligation:nu62:peer-metadata": [
                ("atlas/source/zcash-zips-source/zips/zip-0257.md:114-120", "64a4ee0f61f77aa1551367022ae252c2040cafbea25364ab5e7a1006a2ca1940"),
            ],
            "obligation:nu61:checked-net-deferred": [
                ("atlas/source/zcash-zips-source/zips/zip-0271.md:56-90", "f6d34120e06335726fed7a44e0d6d64796df7afaccff11b7715e461a97b27658"),
                ("atlas/source/zcash-zips-source/zips/zip-0207.rst:289-319", "5ce4af108ed75259e2df977543c0211e7a649a9c0d264b3e1f89e1a78b91f303"),
            ],
            "obligation:nu61:exact-disbursement-occurrences": [
                ("atlas/source/zcash-zips-source/zips/zip-0271.md:56-90", "f6d34120e06335726fed7a44e0d6d64796df7afaccff11b7715e461a97b27658"),
                ("atlas/source/zcash-zips-source/zips/zip-0207.rst:361-378", "b340afb932cc37703200538ceaa8d2c039a7a86915c59e9261cb0d438f6756a3"),
            ],
            "obligation:nu61:fixed-output-maturity": [
                ("atlas/source/zcash-zips-source/zips/zip-0271.md:101-123", "b9bccbb15b3db8cacab74b31e363765123e47b2fc04c0831c99b40a8b484c754"),
                ("atlas/source/zcash-zips-source/protocol/protocol.tex:14204-14208", "74da5984d924aeab1b06c111a57f52bc2571894997cfbe2ec607ded3aa2ed8e5"),
            ],
            "obligation:nu61:continued-funding-schedules": [
                ("atlas/source/zcash-zips-source/zips/zip-0214.rst:143-178", "86aa2b4600c85b7aa7529f947e2dc6a14f918c7ed648028ccea8cf925de01196"),
                ("atlas/source/zcash-zips-source/zips/zip-0214.rst:221-245", "129a2ee37cae74956a8e9e4b387279ab3470b9d5d82db65a555e30230485a9e6"),
                ("atlas/source/zcash-zips-source/zips/zip-1016.md:80-107", "2d8497ee57a63513178a931faab569e73d85ac6ce0212ba2a3d40ce06aae0e11"),
            ],
            "obligation:nu61:governance-provisions-excluded": [
                ("atlas/source/zcash-zips-source/zips/zip-1016.md:109-147", "9d8774a1548ffde55bfced7426a5d770923f4232b56a14edb9bfa168b089ca75"),
            ],
            "obligation:nu61:orchard-restriction": [
                ("atlas/source/zcash-zips-source/zips/zip-0257.md:53-75", "76e949748c2badb46029d79748eda9fff51833fad40ebec9618a7658e689e6fa"),
                ("atlas/source/zcash-zips-source/zips/zip-0257.md:93-96", "ef166a95978136e3588c2166cb604a3e190844c8e0e36c657f2d8893ac484045"),
                ("atlas/source/zcash-zips-source/protocol/protocol.tex:14106-14108", "7109b5540c5454cee4ee8b7737a1e28e3e79eea674bb8ac213f3b7d437815361"),
            ],
            "obligation:nu62:orchard-circuit": [
                ("atlas/source/zcash-zips-source/zips/zip-0257.md:159-167", "45858d978beaa7cfac267f0c4a0addf47a6a3038a4e914dc3b8d4927faead369"),
                ("atlas/source/zcash-zips-source/protocol/protocol.tex:6454-6467", "2b7de36f6fe5bc97644af505381b401836519190f2c907b3651aecbf6dfeca7a"),
            ],
            "obligation:nu62:orchard-proof-length": [
                ("atlas/source/zcash-zips-source/zips/zip-0257.md:183-197", "5de8705708fed06de771c4f2a3ec27f069308c0b20ba171507c6046ffd7c9fec"),
                ("atlas/source/zcash-zips-source/protocol/protocol.tex:14600-14605", "6700fe790a3aa3752f9d8abafa7c0134d92f8474b34b517aa8dae06978916886"),
            ],
            "obligation:zip256:production-decoder-and-accounting": [
                ("atlas/source/zcash-zips-source/zips/zip-0256.md:60-67", "9afc6c75d4986fff79dd294bb753a0dab9b23575aa077a520a9cf6d6b04bab6f"),
                ("atlas/source/zcash-zips-source/zips/zip-0256.md:69-120", "aff58d944192912fc63deff489f63b46f713f696873ac9b6e49c672cae823762"),
                ("atlas/source/zcash-zips-source/zips/zip-0256.md:167-199", "85e3817f20a254cfe9f6d16dc3142d152c1490a970e2d99d9658f844a39fc7db"),
            ],
            "obligation:nu61:contextual-commitment-transition": [
                ("atlas/source/zcash-zips-source/zips/zip-0244.rst:652-800", "74ee57549a062aa104785be545af327d69e2dab73de81b614ce17fa1b71ac3dd"),
                ("atlas/source/zcash-zips-source/zips/zip-0255.md:35-63", "ea4f3e890e9716c9d5676c1d320d37e8b6ca77a7fd0314c403c8acbe0b62a230"),
            ],
        }
        for obligation_id, provisions in expected.items():
            self.assertEqual(
                [(row["locator"], row["digest"]) for row in obligations[obligation_id]["provisions"][:len(provisions)]],
                provisions,
            )
        rules = {row["id"]: row for row in self.catalog["rules"]}
        inherited_sources = {
            "rule:accounting:nu6-funding-and-deferred": "source:zip:zip-0209-rst",
            "rule:pool:sprout-historical": "source:zip:zip-0211-rst",
            "rule:pool:sapling": "source:zip:zip-0243-rst",
            "rule:encoding:canonical-bytes": "source:zip:zip-0216-rst",
            "rule:commitments:merkle-and-history": "source:zip:zip-0244-rst",
            "rule:pool:orchard": "source:zip:zip-0212-rst",
        }
        for rule_id, source_id in inherited_sources.items():
            self.assertIn(source_id, rules[rule_id]["source_refs"])
            self.assertIn("scenario:nu6-historical-composition", rules[rule_id]["scenarios"])

    def test_historical_upgrade_graph_moves_the_cutoff_to_nu7_with_atomic_owners(self) -> None:
        obligations = {row["id"] for row in self.catalog["obligations"]}
        historical = {
            "obligation:nu61:activation-and-branch",
            "obligation:nu62:activation-and-branch",
            "obligation:nu7:unsupported-capability",
            "obligation:nu62:peer-metadata",
            "obligation:nu61:checked-net-deferred",
            "obligation:nu61:exact-disbursement-occurrences",
            "obligation:nu61:fixed-output-maturity",
            "obligation:nu61:continued-funding-schedules",
            "obligation:nu61:governance-provisions-excluded",
            "obligation:nu61:orchard-restriction",
            "obligation:nu62:orchard-circuit",
            "obligation:nu62:orchard-proof-length",
            "obligation:nu62:contextual-commitment-transition",
            "obligation:zip256:production-decoder-and-accounting",
            "obligation:nu61:contextual-commitment-transition",
        }
        self.assertTrue(historical <= obligations)
        self.assertNotIn("obligation:nu61:unsupported-lockbox-boundary", obligations)
        self.assertNotIn("obligation:nu62:unsupported-capability", obligations)
        self.assertNotIn("obligation:nu63:unsupported-capability", obligations)

        rules = {row["id"]: row for row in self.catalog["rules"]}
        self.assertEqual(rules["rule:upgrades:nu61-deployment"]["owner"], "Zcash.Upgrades")
        self.assertEqual(rules["rule:upgrades:nu62-deployment"]["owner"], "Zcash.Upgrades")
        self.assertEqual(rules["rule:upgrades:nu7-capability"]["owner"], "Zcash.Upgrades")
        accounting = rules["rule:accounting:nu61-funding-and-deferred"]
        self.assertEqual(accounting["owner"], "Zcash.Accounting")
        self.assertTrue({
            "Zcash.Validation.Historical.sourceScheduledLockboxDisbursements",
            "Zcash.Validation.Historical.sourceDeferredDisbursement",
            "Zcash.Validation.Historical.sourceDeferredNetChange",
        } <= set(accounting["spec"]))
        self.assertTrue({
            "Zcash.Validation.Historical.scheduledLockboxDisbursements",
            "Zcash.Validation.Historical.deferredContribution",
            "Zcash.Validation.Historical.deferredDisbursement",
            "Zcash.Validation.Historical.deferredNetChange",
            "Zcash.Validation.Historical.checkedCoinbaseClaimAndDelta",
            "Zcash.Validation.Historical.checkedCoinbaseClaim",
        } <= set(accounting["exec"]))
        self.assertIn("D < L <= D + C", accounting["native_premises"][1])
        self.assertEqual(rules["rule:funding:nu61-output-obligations"]["owner"],
                         "Zcash.Validation.Historical")
        self.assertEqual(rules["rule:orchard:nu61-temporary-restriction"]["owner"],
                         "Zcash.Pools.Orchard")
        decoder = rules["rule:encoding:zip256-production-decoder"]
        self.assertIn("deserialize_and_check", decoder["native_premises"][0])
        self.assertIn("storage/cache", decoder["native_premises"][2])

        operations = {row["id"]: row for row in self.catalog["operations"]}
        decoder_operation = operations["operation:encoding:zip256-production-decoder"]
        self.assertEqual(decoder_operation["support"], "unknown")
        self.assertEqual(
            {(executor["path"], executor["symbol"]) for executor in decoder_operation["executors"]},
            {
                ("vendor/zebra/zebra-chain/src/transaction.rs", "fn deserialize_and_check<"),
                ("vendor/zebra/zebra-chain/src/orchard/action.rs",
                 "Orchard action rk must not be the identity point"),
                ("vendor/zebra/zebra-chain/src/orchard/keys.rs",
                 "impl TryFrom<[u8; 32]> for EphemeralPublicKey"),
                ("vendor/zebra/zebra-chain/src/value_balance.rs",
                 "pub fn add_chain_value_pool_change("),
            },
        )
        self.assertNotIn("operation:upgrades:nu61-boundary", operations)
        self.assertEqual(
            {operation_id: operations[operation_id]["revision"] for operation_id in (
                "operation:upgrades:nu61-deployment",
                "operation:upgrades:nu62-deployment",
                "operation:upgrades:nu7-capability",
                "operation:accounting:nu61-checked-net-deferred",
                "operation:accounting:nu61-output-occurrences",
                "operation:orchard:nu61-temporary-restriction",
                "operation:validation:nu61-continuous",
            )},
            {
                "operation:upgrades:nu61-deployment": "historical-nu61",
                "operation:upgrades:nu62-deployment": "historical-nu62",
                "operation:upgrades:nu7-capability": "historical-nu63",
                "operation:accounting:nu61-checked-net-deferred": "historical-nu61",
                "operation:accounting:nu61-output-occurrences": "historical-nu61",
                "operation:orchard:nu61-temporary-restriction": "historical-nu62",
                "operation:validation:nu61-continuous": "historical-nu61",
            },
        )

    def test_zip212_and_zip216_provisions_keep_scoped_owners_and_native_limits(self) -> None:
        sources = {row["id"]: row for row in self.catalog["sources"]}
        self.assertEqual(sources["source:zip:zip-0212-rst"]["classification"], "consensus_obligation")
        self.assertEqual(sources["source:zip:zip-0216-rst"]["classification"], "consensus_obligation")

        zip212 = catalog.obligation_view(self.catalog, source="source:zip:zip-0212-rst")
        self.assertEqual(
            {row["id"] for row in zip212["obligations"]},
            {
                "obligation:zip212:sender-rseed-derivation",
                "obligation:zip212:recipient-plaintext-grace-window",
                "obligation:zip212:coinbase-plaintext-v2",
                "obligation:sapling:coinbase-zero-ovk",
                "obligation:zip212:orchard-note-plaintext-v2",
            },
        )
        coinbase = next(row for row in zip212["obligations"]
                        if row["id"] == "obligation:zip212:coinbase-plaintext-v2")
        self.assertEqual(coinbase["support"], "partial")
        self.assertEqual([rule["id"] for rule in coinbase["owners"]["rules"]], ["rule:pool:sapling"])
        self.assertIn("scenario:nu5-historical-composition",
                      {row["id"] for row in coinbase["owners"]["scenarios"]})
        orchard = next(row for row in zip212["obligations"]
                       if row["id"] == "obligation:zip212:orchard-note-plaintext-v2")
        self.assertEqual(orchard["support"], "partial")
        self.assertEqual([rule["id"] for rule in orchard["owners"]["rules"]], ["rule:pool:orchard"])
        for row in zip212["obligations"]:
            if row["id"] in ("obligation:zip212:sender-rseed-derivation",
                             "obligation:zip212:recipient-plaintext-grace-window"):
                self.assertEqual(row["support"], "unknown")

        zip216 = catalog.obligation_view(self.catalog, source="source:zip:zip-0216-rst")
        self.assertEqual(
            {row["id"] for row in zip216["obligations"]},
            {
                "obligation:sapling:primary-inputs",
                "obligation:zip216:direct-sapling-jubjub-encodings",
                "obligation:zip216:recovered-sapling-recipient",
                "obligation:zip216:small-order-field-rejection",
                "obligation:zip216:wallet-key-import-canonicality",
                "obligation:zip216:public-retroactive-applicability",
            },
        )
        primary = next(row for row in zip216["obligations"]
                       if row["id"] == "obligation:sapling:primary-inputs")
        self.assertEqual(primary["support"], "partial")
        self.assertEqual([rule["id"] for rule in primary["owners"]["rules"]], ["rule:sapling:statement-inputs"])
        direct = next(row for row in zip216["obligations"]
                      if row["id"] == "obligation:zip216:direct-sapling-jubjub-encodings")
        self.assertEqual(direct["support"], "partial")
        self.assertEqual(
            {rule["id"] for rule in direct["owners"]["rules"]},
            {"rule:encoding:canonical-bytes", "rule:pool:sapling"},
        )
        recipient = next(row for row in zip216["obligations"]
                         if row["id"] == "obligation:zip216:recovered-sapling-recipient")
        self.assertEqual(recipient["support"], "partial")
        self.assertEqual(
            {rule["id"] for rule in recipient["owners"]["rules"]},
            {"rule:encoding:canonical-bytes", "rule:pool:sapling"},
        )
        self.assertIn("scenario:nu5-historical-composition",
                      {row["id"] for row in recipient["owners"]["scenarios"]})
        retroactive = next(row for row in zip216["obligations"]
                          if row["id"] == "obligation:zip216:public-retroactive-applicability")
        self.assertEqual(retroactive["support"], "unknown")
        self.assertIn("public Mainnet/Testnet", retroactive["scope"])

    def test_zip212_consensus_source_cannot_lose_its_rule_owners(self) -> None:
        def mutate(model):
            for row in model["rules"]:
                if "source:zip:zip-0212-rst" in row["source_refs"]:
                    row["source_refs"].remove("source:zip:zip-0212-rst")
        self.mutated_model_rejects(
            mutate,
            "consensus source source:zip:zip-0212-rst has no owning rule",
        )

    def test_duplicate_source_configuration_is_rejected(self) -> None:
        self.mutated_model_rejects(lambda model: model["sources"].append(dict(model["sources"][0])), "duplicate source configuration id")

    def test_inherited_code_locators_require_real_anchors(self) -> None:
        directory, root = self.temporary_root()
        with directory:
            inventory_path = root / "requirements/inherited-bitcoin.json"
            inventory = json.loads(inventory_path.read_text(encoding="utf-8"))
            inventory["items"][0]["code_locations"][0]["symbol"] = "removed-anchor"
            inventory_path.write_text(json.dumps(inventory), encoding="utf-8")
            with self.assertRaisesRegex(catalog.CatalogError, "code anchor is missing"):
                catalog.load(root)

    def test_duplicate_rule_owner_is_rejected(self) -> None:
        self.mutated_model_rejects(lambda model: model["rules"].append(dict(model["rules"][0])), "duplicate rule id")

    def test_dangling_dependency_is_rejected(self) -> None:
        def mutate(model):
            model["rules"][0]["depends_on"] = [{"rule": "rule:missing", "kind": "semantic", "status": "resolved"}]
        self.mutated_model_rejects(mutate, "dangling dependency")

    def test_unresolved_dependency_requires_rationale(self) -> None:
        def mutate(model):
            dependency = model["rules"][1]["depends_on"][0]
            dependency["status"] = "unresolved"
            dependency.pop("rationale", None)
        self.mutated_model_rejects(mutate, "unresolved dependency.*lacks rationale")

    def test_unowned_consensus_unit_is_rejected(self) -> None:
        def mutate(model):
            compact = next(rule for rule in model["rules"] if rule["id"] == "rule:header:compact-work")
            compact["source_refs"].remove("source:protocol:nbits")
        self.mutated_model_rejects(mutate, "consensus source source:protocol:nbits has no owning rule")

    def test_missing_scenario_anchor_is_rejected(self) -> None:
        def mutate(model):
            scenario = next(row for row in model["scenarios"] if row["id"] == "scenario:transparent-script")
            scenario["anchors"][0]["path"] = "tests/missing-script-control.rs"
        self.mutated_model_rejects(mutate, "scenario scenario:transparent-script anchor is missing")

    def test_reviewed_obligation_cannot_be_removed_without_contract_update(self) -> None:
        self.mutated_model_rejects(lambda model: model["obligations"].pop(),
                                   "reviewed obligation inventory must exactly enumerate")

    def test_shielded_provenance_exact_catalog_registration(self) -> None:
        chain = "Zcash.Chain.Historical."
        lifecycle = chain + "Lifecycle."
        relation = "Zcash.Pools.Orchard.Statement.ActionRelation"
        events = "Zcash.Validation.Historical.ShieldedEvents.blockEvents"
        expected = {
            "operation:validation:shielded-source-history": {
                "claim:shielded-history:original": ("source_property", ("Zcash.Chain.Historical.ShieldedHistory.SourceHistory", "Zcash.Validation.Historical.MixedBlockProjection.Source"), ()),
                "claim:shielded-history:inventory": ("source_property", ("Zcash.Chain.Historical.ShieldedHistory.SourceHistory", "Zcash.Chain.Historical.ShieldedHistory.Inventory"), ()),
                "claim:shielded-history:mixed": ("representation_property", ("Zcash.Chain.Historical.ShieldedHistory.SourceHistory",), ("Zcash.Validation.Historical.UtxoProvenance.MixedExecutionHistory",)),
            },
            "operation:validation:shielded-checked-history": {
                "claim:shielded-history:tree": ("representation_property", ("Zcash.Chain.Historical.ShieldedHistory.Inventory",), ("Zcash.Validation.Historical.UtxoProvenance.FixedNoteHistory", "Zcash.Validation.Historical.UtxoProvenance.CheckedTree")),
                "claim:shielded-history:anchor": ("representation_property", ("Zcash.Chain.Historical.ShieldedHistory.registration",), ("Zcash.Validation.Historical.UtxoProvenance.FixedNoteHistory", "Zcash.Validation.Historical.UtxoProvenance.CheckedTree")),
                "claim:shielded-history:position": ("representation_property", ("Zcash.Chain.Historical.ShieldedHistory.commitments", "Zcash.Validation.Historical.ShieldedEvents.blockEventsFrom"), ("Zcash.Validation.Historical.UtxoProvenance.FixedNoteStep", "Zcash.Validation.Historical.NoteTreeValidation.TreeRepresents")),
                "claim:shielded-history:mmr": ("representation_property", ("Zcash.Commitments.History.SourceLeaf",), ("Zcash.Validation.Historical.UtxoProvenance.FixedNoteStep", "Zcash.Validation.Historical.CheckedHistory.candidateLeaf")),
            },
            "operation:validation:shielded-verified-action": {
                "claim:shielded-history:verified": ("representation_property", ("Zcash.Validation.Historical.UtxoProvenance.ActionHistoryAt", "Zcash.Validation.Historical.UtxoProvenance.SelectedVerifierMeaning"), ("Zcash.Validation.Historical.ActionAuthorization.AcceptedUse", "Zcash.Validation.Historical.UtxoProvenance.FixedNoteStep")),
            },
            "operation:validation:shielded-action-contribution": {
                "claim:shielded-history:contribution": ("representation_property", ("Zcash.Pools.Orchard.Statement.ActionRelation", "Zcash.Validation.Historical.ActionAuthorization.FiniteExtraction"), ("Zcash.Validation.Historical.UtxoProvenance.FixedNoteStep", "Zcash.Validation.Historical.PoolEffects.sourceContributions")),
            },
            "operation:validation:shielded-publication": {
                "claim:shielded-history:publication": ("executable_property", (), ("Zcash.Runtime.Historical.History.publish", "Zcash.Validation.Historical.UtxoProvenance.FixedNoteHistory")),
            },
            "operation:validation:lifecycle-statement": {
                "claim:lifecycle:path": ("source_property", ("Zcash.Pools.Orchard.Statement.MerklePath.Valid", lifecycle + "PathFailure"), ()),
                "claim:lifecycle:opening": ("source_property", (relation, lifecycle + "OpeningFailure"), ()),
                "claim:lifecycle:identity": ("source_property", (relation, lifecycle + "preimage"), ()),
            },
            "operation:validation:lifecycle-refinement": {
                "claim:lifecycle:structural": ("representation_property", (lifecycle + "Structural",), (chain + "Branch.Observed",)),
                "claim:lifecycle:origin": ("representation_property", (lifecycle + "Earlier", lifecycle + "OriginFailure"), (lifecycle + "ParentCut",)),
                "claim:lifecycle:account": ("representation_property", (lifecycle + "Accounted",), (lifecycle + "Returned",)),
            },
            "operation:validation:lifecycle-consumer": {
                "claim:lifecycle:consume": ("representation_property", (lifecycle + "Earlier", chain + "Witness.Absent"),
                                            (lifecycle + "AcceptedLifecycle", lifecycle + "Installed")),
                "claim:lifecycle:creator": ("representation_property", (lifecycle + "OpeningFailure", lifecycle + "created"), (lifecycle + "Returned",)),
                "claim:lifecycle:connected": ("source_property", (lifecycle + "AcceptedLifecycle", chain + "Branch.Extension", lifecycle + "preimage"), ()),
            },
            "operation:validation:lifecycle-route": {
                "claim:lifecycle:checked": ("representation_property", (lifecycle + "Structural", lifecycle + "AcceptedLifecycle"), (chain + "Branch.Refines",)),
                "claim:lifecycle:follow": ("representation_property", (lifecycle + "ParentCut",), (chain + "Witness.liveView", chain + "Witness.Observer.follow")),
            },
        }
        obligation = "obligation:validation:shielded-history-provenance"
        definitions = {
            "operation:validation:shielded-source-history": "Zcash.Validation.Historical.ShieldedInventory.Exact",
            "operation:validation:shielded-checked-history": "Zcash.Validation.Historical.NoteTreeValidation.TreeRepresents",
            "operation:validation:shielded-verified-action": "Zcash.Validation.Historical.MixedBlockProjection.Source",
            "operation:validation:shielded-action-contribution": "Zcash.Pools.Orchard.Statement.ActionRelation",
            "operation:validation:shielded-publication": "Zcash.Validation.Historical.ShieldedInventory.Exact",
            "operation:validation:lifecycle-statement": relation,
            "operation:validation:lifecycle-refinement": events,
            "operation:validation:lifecycle-consumer": relation,
            "operation:validation:lifecycle-route": events,
        }
        def check(model):
            operations = [row for row in model["operations"] if row["rule"] == "rule:validation:shielded-state-provenance"]
            self.assertEqual(len(operations), len(expected))
            self.assertEqual({row["id"] for row in operations}, set(expected))
            for operation in operations:
                self.assertEqual(operation["definition"], {"kind": "lean", "declaration": definitions[operation["id"]]})
                self.assertCountEqual(operation["claims"], expected[operation["id"]])
                self.assertTrue(any(item["obligation"] == obligation for item in operation["provisions"]))
            roles = [row for row in model["theorem_roles"] if row["operation"] in expected]
            self.assertEqual(len(roles), sum(map(len, expected.values())))
            self.assertEqual({(row["operation"], row["claim"]) for row in roles},
                             {(operation, claim) for operation, claims in expected.items() for claim in claims})
            for row in roles:
                role, source, executable = expected[row["operation"]][row["claim"]]
                self.assertEqual((row["role"], row["direction"]), (role, "none"))
                self.assertEqual(tuple(row["source_predicates"]), source)
                self.assertEqual(tuple(row["executable_predicates"]), executable)
            self.assertEqual(sum(row["id"] == obligation for row in model["obligations"]), 1)
            self.assertEqual(model["reviewed_obligations"].count(obligation), 1)
            scenario = next(row for row in model["scenarios"] if row["id"] == "scenario:mixed-v1-v6-block-commitments")
            for family in ("mixed-block-genuine-shielded-history", "mixed-block-full-checked-shielded-history", "mixed-block-shielded-history-adequacy"):
                self.assertEqual(scenario["required_families"].count(family), 1)

        model = json.loads((ROOT / "requirements/model.json").read_text(encoding="utf-8"))
        check(model)
        import copy
        mutations = []
        missing_operation = copy.deepcopy(model)
        missing_operation["operations"] = [row for row in missing_operation["operations"] if row["id"] != "operation:validation:shielded-source-history"]
        mutations.append(missing_operation)
        missing_role = copy.deepcopy(model)
        missing_role["theorem_roles"] = [row for row in missing_role["theorem_roles"] if row["claim"] != "claim:shielded-history:original"]
        mutations.append(missing_role)
        substitute_role = copy.deepcopy(model)
        next(row for row in substitute_role["theorem_roles"] if row["claim"] == "claim:shielded-history:original")["source_predicates"][1] = "Zcash.Validation.Historical.MixedBlockProjection.Projection"
        mutations.append(substitute_role)
        wrong_membership = copy.deepcopy(model)
        origin = next(row for row in wrong_membership["theorem_roles"] if row["claim"] == "claim:lifecycle:origin")
        origin["executable_predicates"] = [lifecycle + "Insertion"]
        mutations.append(wrong_membership)
        missing_obligation = copy.deepcopy(model)
        missing_obligation["reviewed_obligations"].remove(obligation)
        mutations.append(missing_obligation)
        substitute_obligation = copy.deepcopy(model)
        reviewed = substitute_obligation["reviewed_obligations"]
        reviewed[reviewed.index(obligation)] = "obligation:note-tree:fixed-depth-geometry"
        mutations.append(substitute_obligation)
        substitute_family = copy.deepcopy(model)
        families = next(row for row in substitute_family["scenarios"] if row["id"] == "scenario:mixed-v1-v6-block-commitments")["required_families"]
        families[families.index("mixed-block-full-checked-shielded-history")] = "mixed-block-substitute-history"
        mutations.append(substitute_family)
        for mutant in mutations:
            with self.assertRaises((AssertionError, KeyError)):
                check(mutant)


    def test_historical_version_catalog_keeps_pinned_admission_split_and_controls(self) -> None:
        obligations = {row["id"]: row for row in self.catalog["obligations"]}
        expected = {
            "obligation:transaction:header-lower31-version-field": [
                ("atlas/source/zcash-zips-source/protocol/protocol.tex:13761-13765",
                 "53aefe2abe9e2999660a314f89076aa44e7ff82f6b6d2def2e490fdd4b67fecf"),
            ],
            "obligation:transaction:legacy-effective-version-layout": [
                ("atlas/source/zcash-zips-source/protocol/protocol.tex:13825-13830",
                 "13453ee3690fefe93fd74f4fb937565944c14c7c56a33d845cd7f3a59d4512f5"),
            ],
            "obligation:transaction:pre-overwinter-version-admission": [
                ("atlas/source/zcash-zips-source/protocol/protocol.tex:14070-14080",
                 "c65e48314080bdfac24598eee9d839b42f8dd269d7e730198d2edcadb6e741ce"),
                ("atlas/source/zcash-zips-source/protocol/protocol.tex:14248-14253",
                 "deb39936939a30f58f7735bbcb0308b07ae7cfe62b2b98c8d19dd641d0dcf2ea"),
            ],
            "obligation:transaction:modern-authorization-family": [
                ("atlas/source/zcash-zips-source/protocol/protocol.tex:14081-14085",
                 "2c6629e54f187777a4781734891fe1c89a79566a0c1a301ac63add232ea6e1e9"),
                ("atlas/source/zcash-zips-source/protocol/protocol.tex:14090-14090",
                 "39e7e4769b85170d2b7da21cc90b0edd52e949a5bea5743f25889f1b2d7618ee"),
            ],
        }
        for obligation_id, provisions in expected.items():
            with self.subTest(obligation=obligation_id):
                self.assertEqual(
                    [(row["locator"], row["digest"]) for row in obligations[obligation_id]["provisions"]],
                    provisions,
                )
        self.assertTrue(all(
            "14254-" not in provision["locator"] and "14255-" not in provision["locator"]
            for obligation_id in expected for provision in obligations[obligation_id]["provisions"]
        ))
        pre_overwinter = obligations["obligation:transaction:pre-overwinter-version-admission"]
        self.assertIn("consensus from the supplied zcashd standardness", pre_overwinter["scope"])
        self.assertIn("obligation:transaction:public-experimental-reservation", pre_overwinter["scope"])

        rule = next(row for row in self.catalog["rules"]
                    if row["id"] == "rule:transaction:historical-version-format")
        native = "\n".join(rule["native_premises"])
        for text in (
            "0512e9eb00f97172346e0fac854625d59771e4f7/src/main.cpp:1092-1122",
            "6d856869e9c4cb9e6f3332db6fb04b956bb9fd3d/src/main.cpp:1190-1220",
            "9cc14135466369b00e32071897ba5d4202fd637b1d15e0cd3dfda7296cef133d",
            "0512e9eb00f97172346e0fac854625d59771e4f7/src/main.cpp:657-680",
            "6d856869e9c4cb9e6f3332db6fb04b956bb9fd3d/src/policy/policy.cpp:59-82",
            "63a7feb8f16d13c35e8962a0adbc577df24bfd88f440c6c27f9490232bcf2972",
            "36066b65a4347ce781f4935d2d453580b010657a0ca505af0bc6c652917ec5c7",
            "16e94aa2c233b51b43f874cd5f2045c5bbcaa4d2d885d2e13035299504325372",
            "804341fb9356281a345fb8958552b27a8610462b273f3bea508a5224a3611391",
            "0512e9eb00f97172346e0fac854625d59771e4f7/src/primitives/transaction.h:576-619",
            "6d856869e9c4cb9e6f3332db6fb04b956bb9fd3d/src/primitives/transaction.h:577-615",
            "fast h101 input",
        ):
            self.assertIn(text, native)

        operations = {row["id"]: row for row in self.catalog["operations"]}
        self.assertEqual(
            operations["operation:transaction:historical-version-format"]["provisions"],
            [
                {"obligation": "obligation:transaction:pre-overwinter-version-admission",
                 "locator": "atlas/source/zcash-zips-source/protocol/protocol.tex:14070-14080"},
                {"obligation": "obligation:transaction:pre-overwinter-version-admission",
                 "locator": "atlas/source/zcash-zips-source/protocol/protocol.tex:14248-14253"},
            ],
        )
        self.assertEqual(
            operations["operation:transaction:historical-branch-authorization"]["provisions"],
            [
                {"obligation": "obligation:transaction:legacy-effective-version-layout",
                 "locator": "atlas/source/zcash-zips-source/protocol/protocol.tex:13825-13830"},
                {"obligation": "obligation:transaction:modern-authorization-family",
                 "locator": "atlas/source/zcash-zips-source/protocol/protocol.tex:14081-14085"},
                {"obligation": "obligation:transaction:modern-authorization-family",
                 "locator": "atlas/source/zcash-zips-source/protocol/protocol.tex:14090-14090"},
            ],
        )
        scenario = next(row for row in self.catalog["scenarios"]
                        if row["id"] == "scenario:historical-adversarial")
        self.assertTrue({
            "legacy-version-exec-cap", "legacy-version-coupled-cap",
        }.issubset(scenario["neutral_campaign"]["fast_operators"]))
        self.assertTrue({
            ("tools/historical_mutants.py", "LEGACY_VERSION_EXEC_CAP"),
            ("tools/historical_mutants.py", "LEGACY_VERSION_COUPLED_CAP"),
            ("tools/historical_adversarial.py", "operators"),
        }.issubset({(row["path"], row["anchor"]) for row in scenario["anchors"]}))
        self.assertTrue({
            "implementation-mutations", "coupled-mutations",
        }.issubset(scenario["required_families"]))
        nu7 = next(row for row in self.catalog["rules"]
                   if row["id"] == "rule:transaction:nu7-v4-retirement-and-budgets")
        no_joinsplits = next(row for row in nu7["claims"]
                             if row["id"] == "claim:transaction:nu7-modern-no-joinsplits")
        self.assertIn("genuine flagged", no_joinsplits["subject"])
        self.assertIn("raw-only numeric 5/6 legacy projections are excluded", no_joinsplits["scope"])

    def test_pinned_obligation_provision_digest_is_checked(self) -> None:
        def mutate(model):
            obligation = next(row for row in model["obligations"]
                              if row["id"] == "obligation:transparent:no-later-null-prevout")
            obligation["provisions"][0]["digest"] = "0" * 64
        self.mutated_model_rejects(mutate, "provision digest changed")

    def test_reviewed_zip221_locator_cannot_revert(self) -> None:
        obligation = "obligation:nu5:parent-history-before-reset"

        def mutate(model):
            binding, = [binding for operation in model["operations"] for binding in operation.get("provisions", [])
                        if binding["obligation"] == obligation]
            binding["locator"] = binding["locator"].removesuffix("172-195") + "172-193"

        self.mutated_model_rejects(mutate, "does not bind an existing pinned provision")

    def test_future_zip_dispositions_do_not_imply_deployment(self) -> None:
        sources = {row["id"]: row for row in self.catalog["sources"]}
        for name, upstream, disposition in (
            ("0219-md", "Draft", "unresolved"),
            ("0223-md", "Draft", "unresolved"),
            ("0230-rst", "Withdrawn", "superseded"),
            ("0233-md", "Draft", "unresolved"),
            ("0234-md", "Draft", "unresolved"),
            ("0246-rst", "Withdrawn", "superseded"),
            ("0280-md", "Draft", "unresolved"),
            ("0204-rst", "Draft", "excluded_scope"),
        ):
            with self.subTest(zip=name):
                row = sources["source:zip:zip-" + name]
                self.assertEqual((row["upstream_status"], row["classification"]), (upstream, disposition))
                self.assertEqual(row["status"], "excluded" if disposition in {"superseded", "excluded_scope"} else "incomplete")
        self.assertNotIn("source:zip:zip-0219-rst", sources)
        self.assertNotIn("NU8", {row["label"] for row in self.catalog["upgrade_identities"]})

    def test_experimental_envelope_has_no_active_upgrade(self) -> None:
        targets = {f"operation:transaction:experimental-v7-{component}"
                   for component in ("envelope", "shielded", "transparent", "shielded-authorization")}
        targets.add("operation:transaction:experimental-zip219")
        targets.add("operation:transaction:experimental-fees")
        targets.add("operation:transaction:experimental-nu8-policy")
        targets.add("operation:transaction:experimental-nu8-acceptance")
        targets.add("operation:transaction:experimental-v7-shielded-state")
        for identity in self.catalog["upgrade_identities"]:
            scoped = catalog.view(self.catalog, upgrade=identity["label"])
            self.assertFalse(targets.intersection(row["id"] for row in scoped["operations"]))
        for target in targets:
            operation = next(row for row in self.catalog["operations"] if row["id"] == target)
            self.assertEqual(operation["transaction_formats"],
                             [5, 6, 7] if target.endswith(("zip219", "fees", "nu8-policy", "nu8-acceptance", "shielded-state")) else [7])

            def promote(model):
                next(row for row in model["rules"] if row["id"] == operation["rule"])["upgrades"] = ["all"]
            self.mutated_model_rejects(promote, "must not claim a modeled upgrade")

    def test_handwritten_coverage_metadata_is_rejected(self) -> None:
        def mutate(model):
            model["rules"][0]["coverage"] = {"implemented": True}
        self.mutated_model_rejects(mutate, "must use scoped operations")


    def test_registered_theorem_role_metadata_cannot_be_missing_or_malformed(self) -> None:
        def missing(model):
            model["theorem_roles"] = [
                row for row in model["theorem_roles"]
                if not (row["operation"] == "operation:transparent:coinbase-layout"
                        and row["claim"] == "claim:transaction:coinbase-layout-acceptance")
            ]

        self.mutated_model_rejects(missing, "must register exactly")

        def missing_endpoint(model):
            row = next(row for row in model["theorem_roles"]
                       if row["operation"] == "operation:transparent:coinbase-layout"
                       and row["claim"] == "claim:transaction:coinbase-layout-acceptance"
                       and row["direction"] == "forward")
            row["source_predicates"] = []

        self.mutated_model_rejects(missing_endpoint, "executable/source role requires both predicate sides")

    def test_executable_property_requires_executable_endpoints_only(self) -> None:
        def replace_endpoint(model):
            role = next(row for row in model["theorem_roles"]
                        if row["claim"] == "claim:accounting:nu7-rejected-reserve-nonmutation")
            role["executable_predicates"] = []
            role["source_predicates"] = ["Zcash.Validation.Historical.Worker"]

        self.mutated_model_rejects(replace_endpoint, "executable property requires only executable predicates")

    def test_exact_provision_links_and_exclusions_cannot_be_weakened(self) -> None:
        def missing_locator(model):
            operation = next(row for row in model["operations"]
                             if row["id"] == "operation:transparent:coinbase-layout")
            operation["provisions"][0]["locator"] = "atlas/source/zcash-zips-source/protocol/protocol.tex:1-1"

        self.mutated_model_rejects(missing_locator, "does not bind an existing pinned provision")

        def removed_exclusion(model):
            obligation = next(row for row in model["obligations"]
                              if row["id"] == "obligation:zip216:wallet-key-import-canonicality")
            obligation.pop("exclusion")

        self.mutated_model_rejects(removed_exclusion, "requires an exclusion")

        def linked_exclusion(model):
            obligation = next(row for row in model["obligations"]
                              if row["id"] == "obligation:zip216:wallet-key-import-canonicality")
            operation = next(row for row in model["operations"]
                             if row["id"] == "operation:encoding:zip216-jubjub-rejection")
            operation["provisions"].append({
                "obligation": obligation["id"], "locator": obligation["provisions"][0]["locator"],
            })

        self.mutated_model_rejects(linked_exclusion, "cannot represent an excluded obligation")


if __name__ == "__main__":
    unittest.main()
