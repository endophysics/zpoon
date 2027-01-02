#!/usr/bin/env python3
"""Regression controls for elaborated integrity contracts, not source-text hashes."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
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
    theorem["home_module"] = "Zcash.Proofs"
    return {
        "schema": integrity.LEAN_EXPORT_SCHEMA,
        "toolchain": {"lean": "4.37.1"},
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
    def test_equation_load_order_keeps_worker_proof_and_rejects_different_splitter(self):
        def loaded(owner, proof):
            data = export()
            data["axiom_modules"] = {}
            helper = f"_private.{owner}.0.f.match_1.splitter"
            data["declarations"][1].update(proof_dependencies=[helper], proof_term_hash=proof)
            body = declaration(helper, "defn", constant("Prop"), body=constant("True"))
            body.update(home_module=owner, visibility="private")
            data["declarations"].append(body)
            return data

        library, worker = loaded("Zcash.One", "1"), loaded("Zcash.Two", "2")
        merged = integrity.merge_selected_environment(library, [("Zcash.Worker", worker)])
        occurrence = merged["worker_proof_occurrences"]["Zcash.Worker"]["Zcash.Proofs.acceptance"]
        self.assertEqual(occurrence["proof_dependencies"], ["_private.Zcash.Two.0.f.match_1.splitter"])
        self.assertEqual(occurrence["proof_term_hash"], "2")
        worker["declarations"][-1]["body"] = constant("False")
        with self.assertRaisesRegex(integrity.IntegrityError, "contradictory duplicate"):
            integrity.merge_selected_environment(library, [("Zcash.Worker", worker)])

    def test_generated_equation_body_visibility_is_bound_to_the_importing_worker(self):
        name = "Zcash.Spec.run.eq_1"

        def load(exposed):
            data = export()
            data["axiom_modules"] = {}
            row = declaration(name, "thm", constant("Prop"))
            row.update(visibility="generated", exported=True, exposed_body=exposed, meta=False,
                       proof_dependencies=["True.intro"], proof_term_hash="12")
            data["declarations"].append(row)
            return data

        library, worker = load(True), load(False)
        merged = integrity.merge_selected_environment(library, [("Zcash.Worker", worker)])
        selected = self.proposed(catalog(), merged)
        self.assertIs(selected["worker_proof_occurrences"]["Zcash.Worker"][name]["exposed_body"], False)
        self.assertTrue(any("Zcash.Worker" in delta and name in delta
                            for delta in integrity.differences(selected, self.proposed(catalog(), library))))
        for field, altered in (("proof_term_hash", "13"), ("proof_dependencies", []), ("exported", False),
                               ("home_module", "Zcash.Other"), ("axioms", ["foreign"]), ("type", constant("False"))):
            with self.subTest(field=field):
                changed = load(False)
                changed["declarations"][-1][field] = altered
                with self.assertRaisesRegex(integrity.IntegrityError, "contradictory duplicate"):
                    integrity.merge_selected_environment(library, [("Zcash.Worker", changed)])
        with self.assertRaisesRegex(integrity.IntegrityError, "contradictory duplicate"):
            integrity.merge_selected_environment(worker, [("Zcash.Worker", library)])

    def test_public_match_congruence_requires_its_original_matcher(self):
        parent = "Zcash.Spec.run.match_1"
        name = parent + ".congr_eq_1"

        def load(exposed, dependency=parent):
            data = export()
            data["axiom_modules"] = {}
            matcher = declaration(parent, "defn", constant("Prop"), body=constant("True"))
            row = declaration(name, "thm", constant("Prop"), dependencies=(dependency,))
            row.update(exported=True, exposed_body=exposed, meta=False,
                       proof_dependencies=["True.intro"], proof_term_hash="12")
            data["declarations"].extend([matcher, row])
            return data

        merged = integrity.merge_selected_environment(load(True), [("Zcash.Worker", load(False))])
        self.assertIs(merged["worker_proof_occurrences"]["Zcash.Worker"][name]["exposed_body"], False)
        with self.assertRaisesRegex(integrity.IntegrityError, "contradictory duplicate"):
            integrity.merge_selected_environment(load(True, "True"), [("Zcash.Worker", load(False, "True"))])

    def test_load_order_only_accepts_identical_private_match_equations(self):
        def loaded(owner, suffix="f.match_1.eq_3"):
            data = export()
            data["axiom_modules"] = {}
            name = f"_private.{owner}.0.{suffix}"
            data["declarations"][1].update(proof_dependencies=[name], proof_term_hash=owner)
            helper = declaration(name, "thm", constant("True"))
            helper.update(home_module=owner, visibility="private", proof_dependencies=["True.intro"], proof_term_hash="123")
            data["declarations"].append(helper)
            return data

        library, worker = loaded("Zcash.One"), loaded("Zcash.Two")
        merged = integrity.merge_selected_environment(library, [("Zcash.Worker", worker)])
        occurrence = merged["worker_proof_occurrences"]["Zcash.Worker"]["Zcash.Proofs.acceptance"]
        self.assertEqual(occurrence["proof_dependencies"], worker["declarations"][1]["proof_dependencies"])
        self.assertEqual(occurrence["proof_term_hash"], worker["declarations"][1]["proof_term_hash"])

        for field, unequal in (("proof_term_hash", "456"), ("type", constant("False")), ("axioms", ["otherAxiom"])):
            with self.subTest(field=field):
                other = loaded("Zcash.Two")
                other["declarations"][-1][field] = unequal
                with self.assertRaisesRegex(integrity.IntegrityError, "contradictory duplicate"):
                    integrity.merge_selected_environment(library, [("Zcash.Worker", other)])

        library, worker = loaded("Zcash.One", "f.unrelated"), loaded("Zcash.Two", "f.unrelated")
        with self.assertRaisesRegex(integrity.IntegrityError, "contradictory duplicate"):
            integrity.merge_selected_environment(library, [("Zcash.Worker", worker)])

    def test_generated_splitter_requires_matching_nested_sparse_matchers(self):
        def loaded(owner):
            data = export()
            data["axiom_modules"] = {}
            splitter = f"_private.{owner}.0.f.match_4.splitter"
            sparse = splitter + "._sparseCasesOn_5"
            data["declarations"][1].update(proof_dependencies=[splitter], proof_term_hash=owner)
            leaf = declaration(sparse, "defn", constant("Prop"), body=constant("True"))
            match = declaration(splitter, "defn", constant("Prop"), body={"const": leaf["name"]}, dependencies=(sparse,))
            for helper in (leaf, match):
                helper.update(home_module=owner, visibility="private")
                data["declarations"].append(helper)
            return data

        library, worker = loaded("Zcash.One"), loaded("Zcash.Two")
        merged = integrity.merge_selected_environment(library, [("Zcash.Worker", worker)])
        occurrence = merged["worker_proof_occurrences"]["Zcash.Worker"]["Zcash.Proofs.acceptance"]
        self.assertEqual(occurrence["proof_dependencies"], worker["declarations"][1]["proof_dependencies"])

        for index in (-2, -1):
            with self.subTest(index=index):
                other = loaded("Zcash.Two")
                other["declarations"][index]["body"] = constant("False")
                with self.assertRaisesRegex(integrity.IntegrityError, "contradictory duplicate"):
                    integrity.merge_selected_environment(library, [("Zcash.Worker", other)])

        # An eq_def can both select a different private splitter and be
        # opaque in a narrower public import. Both checks still apply.
        def equation(owner, exposed):
            value = loaded(owner)
            row = value["declarations"][1]
            changed = declaration("Zcash.Spec.semanticGuard.eq_def", "thm", constant("Prop"),
                                  dependencies=("Zcash.Spec.semanticGuard",))
            changed.update(exported=True, exposed_body=exposed, meta=False,
                           proof_dependencies=row["proof_dependencies"], proof_term_hash=row["proof_term_hash"])
            value["declarations"][1] = changed
            return value

        narrower = equation("Zcash.Two", False)
        library = equation("Zcash.One", True)
        merged = integrity.merge_selected_environment(library, [("Zcash.Worker", narrower)])
        saved = merged["worker_proof_occurrences"]["Zcash.Worker"]["Zcash.Spec.semanticGuard.eq_def"]
        self.assertIs(saved["exposed_body"], False)
        self.assertEqual(saved["proof_dependencies"], narrower["declarations"][1]["proof_dependencies"])
        missing = equation("Zcash.Two", False)
        del missing["declarations"][0]
        with self.assertRaisesRegex(integrity.IntegrityError, "contradictory duplicate"):
            integrity.merge_selected_environment(library, [("Zcash.Worker", missing)])
        for index in (-2, -1):
            with self.subTest(index=index):
                other = equation("Zcash.Two", False)
                other["declarations"][index]["body"] = constant("False")
                with self.assertRaisesRegex(integrity.IntegrityError, "contradictory duplicate"):
                    integrity.merge_selected_environment(library, [("Zcash.Worker", other)])

    def test_unexplained_same_owner_proof_substitution_is_not_load_order(self):
        first, second = export(), export()
        for data, proof in ((first, "1"), (second, "2")):
            data["axiom_modules"] = {}
            data["declarations"][1].update(proof_dependencies=["True.intro"], proof_term_hash=proof)
        with self.assertRaisesRegex(integrity.IntegrityError, "contradictory duplicate"):
            integrity.merge_selected_environment(first, [("Zcash.Worker", second)])

    def proposed(self, document: dict, environment: dict) -> dict:
        return integrity.propose(ROOT, document, environment)

    def test_compact_selection_preserves_semantics_and_independent_rows(self):
        environment = export()
        environment["declarations"].append(declaration("Zcash.Proofs.another", "thm", constant("True")))
        environment["declarations"][-1]["home_module"] = "Zcash.Other"
        environment["modules"].append({"module": "Zcash.Other", "imports": []})
        environment["declarations"].append(declaration("Zcash.Spec.hidden", "opaque", constant("Prop"),
                                                       body=constant("False")))
        policy = integrity.selected_import_policy(["Zcash.Spec", "Zcash.Proofs", "Zcash.Exec"], [])
        policy["forbidden"].append({"id": "layer:custom", "from_prefix": "A", "to_prefix": "B"})
        document = catalog(import_policy=policy)
        candidate = self.proposed(document, environment)
        original = integrity.canonical_json(candidate)
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "contract.json"
            path.write_bytes(original)
            integrity.apply(path, integrity.read_contract(path))
            compact = path.read_bytes()
            self.assertLess(len(compact), len(original))
            decoded = integrity.read_contract(path)
            self.assertEqual(integrity.canonical_json(decoded), original)
            integrity.apply(path, decoded)
            self.assertEqual(path.read_bytes(), compact)
            self.assertTrue(integrity.check(ROOT, document, environment, path, candidate["digest"]).ok)
            self.assertFalse(integrity.check(ROOT, document, environment, path, "0" * 64).ok)
            self.assertEqual(path.read_bytes(), compact)
            first, second = decoded["declarations"][:2]
            first["compiler"]["unsafe"] = True
            first["axioms"].append("extra")
            self.assertFalse(second["compiler"]["unsafe"])
            self.assertEqual(second["axioms"], [])

    def test_archived_compact_contract_migrates_without_changing_identity(self):
        policy = {"forbidden": [{"id": "layer:A->B", "from_prefix": "A", "to_prefix": "B"}]}
        candidate = self.proposed(catalog(import_policy=policy), export())
        metadata = [{k: v for k, v in row.items() if k not in ("name_text", "type_digest")}
                    for row in candidate["declarations"]]
        rows = [[i, row["type_digest"]] for i, row in enumerate(candidate["declarations"])]
        archive = {**candidate, "schema": "zpoon.integrity.contract.compact.v1",
                   "declarations": {"metadata": metadata, "rows": rows},
                   "import_policy": {"layer": {"A": ["B"]}, "spec": {}, "explicit": []}}
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "contract.json"
            path.write_bytes(integrity.canonical_json(archive))
            decoded = integrity.read_contract(path)
            self.assertEqual(decoded, candidate)
            integrity.apply(path, decoded)
            self.assertEqual(integrity.read_contract(path), candidate)

    def test_compact_selection_rejects_ambiguous_or_unbound_metadata(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "contract.json"
            integrity.apply(path, self.proposed(catalog(), export()))
            original = path.read_bytes()
            for column, label in enumerate(("metadata", "module")):
                for bad in (-1, False, 0.0, 1, 2):
                    value = json.loads(original)
                    value["declarations"]["rows"][0][column] = bad
                    path.write_bytes(integrity.canonical_json(value))
                    with self.subTest(column=column, index=bad), self.assertRaisesRegex(
                            integrity.IntegrityError, f"{label} index"):
                        integrity.read_contract(path)
            for change in (
                lambda t: t["modules"].append("Unused"),
                lambda t: t["modules"].append(t["modules"][0]),
                lambda t: t["metadata"].append({**t["metadata"][0], "kind": "unused"}),
                lambda t: t["metadata"][0].update(home_module="shadow"),
                lambda t: t["metadata"].append(t["metadata"][0]),
                lambda t: t["metadata"][0].update(name_text="shadow"),
                lambda t: t["rows"].pop(),
                lambda t: t["rows"].reverse(),
            ):
                value = json.loads(original)
                change(value["declarations"])
                path.write_bytes(integrity.canonical_json(value))
                with self.assertRaises(integrity.IntegrityError):
                    integrity.read_contract(path)

    def test_compact_selection_authenticates_metadata_and_exact_import_edges(self):
        policy = integrity.selected_import_policy(["Zcash.Spec", "Zcash.Proofs", "Zcash.Exec", "Zcash.MoreExec"], [])
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "contract.json"
            integrity.apply(path, self.proposed(catalog(import_policy=policy), export()))
            original = path.read_bytes()
            for change in (
                lambda v: v["declarations"]["metadata"][0]["compiler"].update(unsafe=True),
                lambda v: v["import_policy"]["layer"].pop("Zcash.Proofs"),
                lambda v: v["import_policy"]["targets"][v["import_policy"]["spec"]["Zcash.Spec"]].remove("Zcash.Exec"),
                lambda v: v["definitions"][0].reverse(),
                lambda v: v["import_policy"]["explicit"][0].update(to_prefix="Zcash.Other"),
            ):
                value = json.loads(original)
                change(value)
                path.write_bytes(integrity.canonical_json(value))
                with self.assertRaisesRegex(integrity.IntegrityError, "digest is corrupt"):
                    integrity.read_contract(path)
            for change in (
                lambda v: v["import_policy"]["layer"].update({"Zcash.Proofs": False}),
                lambda v: v["import_policy"]["spec"].update({"Zcash.Spec": -1}),
                lambda v: v["import_policy"]["targets"].append(["Unused"]),
                lambda v: v["import_policy"]["targets"][v["import_policy"]["layer"]["Zcash.Proofs"]].append("Zcash.Runtime"),
                lambda v: v["definitions"].pop(),
                lambda v: v["definitions"].append(v["definitions"][0]),
                lambda v: v["definitions"][0].pop(),
            ):
                value = json.loads(original)
                change(value)
                path.write_bytes(integrity.canonical_json(value))
                with self.assertRaises(integrity.IntegrityError):
                    integrity.read_contract(path)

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
        delta = integrity.differences(before, after)
        self.assertIn("claim claim.acceptance: elaborated statement changed", delta)
        self.assertTrue(any(line.startswith("claim claim.acceptance: premise 1: <absent> -> instImplicit Prop")
                            for line in delta))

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
        self.assertIn("claim removed: claim.acceptance (Zcash.Proofs.acceptance, rule.acceptance, soundness)", differences)

    def test_ironwood_certificate_trust_is_exact_and_owned(self):
        axiom = 'Zcash.Snark.Keygen.certificate._native.native_decide.ax_1_1'
        endpoint = 'Zcash.Primitives.Ironwood.Deployment.key'
        environment = export()
        theorem = declaration(endpoint, 'thm', constant('Prop'), axioms=(axiom,))
        theorem['home_module'] = 'Zcash.Primitives.Ironwood.Deployment'
        environment['declarations'].append(theorem)
        environment['axiom_modules'] = {axiom: 'Ironwood.Snark.Keygen.Certificate'}
        selected = {**catalog(), 'ironwood_certificate_axioms': {endpoint: [axiom]}}
        self.assertEqual(self.proposed(selected, environment)['integrity']['violations'], [])
        environment['axiom_modules'][axiom] = 'Zcash.Other'
        self.assertTrue(any('unapproved module' in problem
                            for problem in self.proposed(selected, environment)['integrity']['violations']))
        environment['axiom_modules'][axiom] = 'Ironwood.Snark.Keygen.Certificate'
        theorem['axioms'] = []
        self.assertTrue(any('allowance differs' in problem
                            for problem in self.proposed(selected, environment)['integrity']['violations']))
        theorem['axioms'] = [axiom, 'sorryAx']
        self.assertTrue(any('unallowed axiom sorryAx' in problem
                            for problem in self.proposed(selected, environment)['integrity']['violations']))
        theorem['axioms'] = [axiom]
        theorem['home_module'] = 'Zcash.Other'
        self.assertTrue(any('allowance differs' in problem
                            for problem in self.proposed(selected, environment)['integrity']['violations']))

    def test_bridge_certificate_trust_does_not_follow_reassigned_claims(self):
        from zpoon import _certificate_claims
        axiom = 'Zcash.Snark.Keygen.certificate._native.native_decide.ax_1_1'
        owner = 'Zcash.Validation.Historical.Ironwood.FormalUse'
        endpoints = [owner + '.poseidonAlternatives', owner + '.alternatives']
        document, environment = catalog(), export()
        certificates = {name: [axiom] for name in endpoints}
        document['ironwood_certificate_axioms'] = certificates
        environment['axiom_modules'] = {axiom: 'Ironwood.Snark.Keygen.Certificate'}
        for name in endpoints:
            theorem = declaration(name, 'thm', constant('Prop'), axioms=(axiom,))
            theorem['home_module'] = 'Zcash.Validation.Historical.Ironwood.Formal'
            environment['declarations'].append(theorem)
        claim = document['rules'][0]['claims'][0]

        def violations(identifier, endpoint):
            claim.update(id=identifier, declaration=endpoint)
            document['allowed_axioms']['claims'] = _certificate_claims(document['rules'], certificates)
            return self.proposed(document, environment)['integrity']['violations']

        bridge = 'claim:orchard:accepted-concrete-nullifier'
        self.assertEqual(violations(bridge, endpoints[0]), [])
        for identifier, endpoint in [(bridge, endpoints[1]), ('claim:orchard:poseidon-schedule', endpoints[0])]:
            self.assertIn(f'claim {identifier} uses unallowed axioms: {axiom}', violations(identifier, endpoint))

    def test_pasta_order_cannot_reenter_the_native_certificate_policy(self):
        for owner in ('Pallas.q_nsmul_Gpt', 'Vesta.p_nsmul_Gpt'):
            axiom = 'CompElliptic.Curves.Pasta.' + owner + '._native.native_decide.ax_1_1'
            selected = {**catalog(), 'ironwood_certificate_axioms': {'Zcash.Primitives.Ironwood.Input.check_iff': [axiom]}}
            with self.assertRaisesRegex(integrity.IntegrityError, 'invalid Ironwood native certificate allowance'):
                self.proposed(selected, export())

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

    def test_application_owner_neither_replaces_pure_rule_nor_authorizes_a_facade_bypass(self):
        environment = export()
        facade = "Zcash.Validator.Historical"
        terminal = "Zcash.Runtime.Historical.TypedSelection"
        actor = declaration(facade + ".Handle", "induct", constant("Type"))
        actor.update(home_module=facade, exported=True)
        environment["declarations"].append(actor)
        edge = {"module": terminal}
        environment["modules"].extend([{"module": facade, "imports": [edge]},
                                       {"module": terminal, "imports": []}])
        settings = catalog(import_policy=integrity.selected_import_policy(
            [m["module"] for m in environment["modules"]], []))
        owner = {"kind": "lean", "declaration": actor["name_text"], "application_module": facade}
        settings["operations"][0].update(rule="rule.acceptance", definition=owner)

        def errors():
            return self.proposed(settings, environment)["integrity"]["violations"]

        self.assertEqual(errors(), [])
        owner["application_module"] = terminal
        self.assertTrue(any("is not owned by" in message for message in errors()))
        owner["application_module"] = facade
        actor["exported"] = False
        self.assertTrue(any("public runtime-phase" in message for message in errors()))
        actor["exported"] = True
        edge["import_all"] = True
        self.assertTrue(any("unreviewed facade crossing" in message for message in errors()))
        edge["import_all"] = False
        environment["modules"][0]["imports"] = [{"module": facade}]
        self.assertTrue(any("Zcash.Spec -> " + facade + " -> " + terminal in message for message in errors()))
        settings["rules"][0]["spec"] = [actor["name_text"]]
        self.assertTrue(any("spec:" + facade + "->Zcash.Runtime" in message for message in errors()))

    def test_internal_circuit_contract_cannot_import_a_checker_directly(self):
        environment = export()
        module = "Zcash.Pools.Sprout.Circuit.JoinSplitNewSpec"
        entries = [{"module": "Zcash.Pools.Sprout.Circuit." + name} for name in ("Projection", "LayoutProofs")]
        environment["modules"].append({"module": module, "imports": entries})
        settings = catalog(import_policy=integrity.selected_import_policy(["Zcash.Spec", module], []))
        self.assertEqual(self.proposed(settings, environment)["integrity"]["violations"], [])
        entries.append({"module": "Zcash.Validation.Historical.Exec"})
        self.assertIn(f"unexpected circuit projection imports for {module}",
                      self.proposed(settings, environment)["integrity"]["violations"])

    def test_offline_sprout_externs_require_exact_isolated_compiler_reports(self):
        from zpoon import contract_model

        worker = "Zcash.Pools.Sprout.Circuit.HistoricalSetupMain"
        prefix = f"_private.{worker}.0.Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline."
        names = [prefix + "abiControls", prefix + "nativePair"]
        current = contract_model(catalog(), ["Zcash.Spec", "Zcash.Proofs"], [worker], {},
                                 {"checking": {"permitted_axioms": [], "runtime_partial_loops": []}})
        document = {**catalog(), "configuration_inputs": current["configuration_inputs"]}

        def extern(name):
            row = declaration(name, "defn", constant("Bool"), body=constant("Bool.false"))
            row.update(home_module=worker, visibility="private", exported=False, exposed_body=False, meta=False)
            row["compiler"]["extern"] = True
            row["integrity_violations"] = [{"code": "extern", "detail": name}]
            return row

        def evidence():
            data = export()
            data["modules"].append({"module": worker, "is_module": True, "imports": []})
            for name in names:
                row = extern(name)
                data["declarations"].append(row)
                data["integrity_violations"].append({"declaration": name, "violation": row["integrity_violations"][0]})
            return data

        def violations(environment):
            return self.proposed(document, environment)["integrity"]["violations"]

        selected = self.proposed(document, evidence())
        self.assertEqual(selected["integrity"]["violations"], [])
        self.assertIn("policy/offline-sprout-externs", selected["configuration"]["inputs"])

        missing = f"missing approved offline Sprout extern: {names[1]}"
        self.assertIn(missing, violations(export()))
        changed = evidence()
        changed["integrity_violations"].pop()
        self.assertIn(missing, violations(changed))

        changed = evidence()
        changed["declarations"][-1]["home_module"] = "Zcash.Runtime.Other"
        self.assertIn(missing, violations(changed))
        changed = evidence()
        changed["declarations"][-1]["compiler"]["implemented_by"] = "Zcash.Other.pair"
        self.assertIn(missing, violations(changed))

        changed = evidence()
        renamed = extern(prefix + "differentPair")
        changed["declarations"][-1] = renamed
        changed["integrity_violations"][-1] = {
            "declaration": renamed["name_text"], "violation": renamed["integrity_violations"][0]}
        errors = violations(changed)
        self.assertIn(missing, errors)
        self.assertIn(f"declaration {prefix}differentPair: extern: {prefix}differentPair", errors)

        changed = evidence()
        changed["declarations"].append(extern(prefix + "extra"))
        self.assertIn("unapproved offline Sprout extern declaration or compiler metadata: " + prefix + "extra",
                      violations(changed))
        changed = evidence()
        changed["modules"] += [
            {"module": "Zcash.Runtime.Validator", "imports": [{"module": "Zcash.Other"}]},
            {"module": "Zcash.Other", "is_module": True,
             "imports": [{"module": worker, "exported": False, "meta": True, "import_all": False}]},
        ]
        self.assertIn(f"offline Sprout extern worker must not be imported: Zcash.Other -> {worker}", violations(changed))

        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "contract.json"
            integrity.apply(path, selected)
            self.assertTrue(integrity.consistency(document, path).ok)
            document["configuration_inputs"] = {**document["configuration_inputs"], "policy/offline-sprout-externs": "0" * 64}
            drift = integrity.consistency(document, path)
            self.assertFalse(drift.ok)
            self.assertTrue(any("configuration input policy/offline-sprout-externs" in delta for delta in drift.differences))
            self.assertIn("offline Sprout extern policy lacks its exact approved source identities", violations(evidence()))

    def test_offline_sprout_source_changes_cannot_be_self_approved(self):
        from unittest.mock import patch
        import zpoon

        worker = "Zcash.Pools.Sprout.Circuit.HistoricalSetupMain"
        lean = {"checking": {"permitted_axioms": [], "runtime_partial_loops": []}}
        document = {**catalog(), "route_scope": {"routes": [{"id": "offline-setup"}]}}
        live = zpoon.contract_model(document, [], [worker], {}, lean)["configuration_inputs"]
        with tempfile.TemporaryDirectory() as work:
            root = Path(work).resolve()
            for name in live.keys() - {"policy/offline-sprout-externs"}:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes((ROOT / name).read_bytes())
            with patch.object(zpoon, "ROOT", root):
                self.assertIn("policy/offline-sprout-externs",
                              zpoon.contract_model(document, [], [worker], {}, lean)["configuration_inputs"])
                for name in ("lean/Zcash/Pools/Sprout/Circuit/HistoricalSetupMain.lean",
                             "tools/sapling-setup/lean_sprout.c", "tools/sapling-setup/build-sprout-certificate"):
                    with self.subTest(path=name):
                        path = root / name
                        original = path.read_bytes()
                        path.write_bytes(original + b"\n")
                        with self.assertRaisesRegex(integrity.IntegrityError, "unapproved offline Sprout extern source " + name):
                            zpoon.contract_model(document, [], [worker], {}, lean)
                        path.write_bytes(original)

                (root / "lean/lakefile.toml").write_text('name = "fixture"\n')
                with self.assertRaisesRegex(integrity.IntegrityError, "exact sprout_setup_certificate Lake target"):
                    zpoon.contract_model(document, [], [], {}, lean)
                (root / "tools/sapling-setup/lean_sprout.c").unlink()
                self.assertNotIn("policy/offline-sprout-externs",
                                 zpoon.contract_model(catalog(), [], [], {}, lean)["configuration_inputs"])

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

    def test_module_public_reachability_does_not_hide_private_meta_dependencies(self):
        environment = export()
        spec = environment["modules"][0]
        spec["is_module"] = True
        spec["imports"] = [
            {"module": "Zcash.Relation", "exported": False, "meta": False, "import_all": False},
            {"module": "Zcash.Intermediate", "exported": False, "meta": True, "import_all": False},
        ]
        environment["modules"] += [
            {"module": "Zcash.Relation", "is_module": True, "imports": []},
            {"module": "Zcash.Intermediate", "is_module": True, "imports": [
                {"module": "Zcash.Runtime.Actor", "exported": False, "meta": False, "import_all": False},
            ]},
        ]
        relation = environment["declarations"][0]
        relation.update(home_module="Zcash.Relation", exported=True, exposed_body=True, meta=False)
        policy = integrity.selected_import_policy([row["module"] for row in environment["modules"]], [])
        candidate = self.proposed(catalog(import_policy=policy), environment)
        self.assertIn("registered specification Zcash.Spec.semanticGuard in Zcash.Relation "
                      "is not reachable from Zcash.Spec", candidate["integrity"]["violations"])
        self.assertIn("import policy layer:Zcash.Spec->Zcash.Runtime forbids "
                      "Zcash.Spec -> Zcash.Intermediate -> Zcash.Runtime.Actor",
                      candidate["integrity"]["violations"])
        spec["imports"][0]["exported"] = True
        relation["exported"] = False
        candidate = self.proposed(catalog(import_policy=policy), environment)
        self.assertIn("registered specification Zcash.Spec.semanticGuard in Zcash.Relation "
                      "is not publicly exported", candidate["integrity"]["violations"])
        relation["exported"] = True
        relation["meta"] = True
        candidate = self.proposed(catalog(import_policy=policy), environment)
        self.assertIn("registered specification Zcash.Spec.semanticGuard in Zcash.Relation "
                      "is meta-only", candidate["integrity"]["violations"])

    def test_module_labels_and_public_metadata_cannot_be_omitted(self):
        environment = export()
        environment["modules"][0]["is_module"] = True
        with self.assertRaisesRegex(integrity.IntegrityError, "lacks boolean exported"):
            self.proposed(catalog(), environment)
        environment["declarations"][0].update(exported=True, exposed_body=False, meta=False)
        environment["modules"][0]["imports"] = [{"module": "Zcash.Relation"}]
        with self.assertRaisesRegex(integrity.IntegrityError, "lacks exported"):
            self.proposed(catalog(), environment)

    def test_missing_private_theorem_body_is_incomplete(self):
        environment = export()
        environment["modules"][1]["is_module"] = True
        environment["declarations"][1].update(exported=True, exposed_body=False, meta=False)
        with self.assertRaisesRegex(integrity.IntegrityError, "has no private proof body"):
            self.proposed(catalog(), environment)

    def test_source_header_disagrees_with_compiled_imports(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-header-control-") as directory:
            package = Path(directory).resolve()
            (package / "Zcash").mkdir()
            source = package / "Zcash/Spec.lean"
            source.write_text("module\npublic import Zcash.Relation\n")
            environment = {"modules": [{
                "module": "Zcash.Spec", "is_module": True,
                "imports": [
                    {"module": "Init", "exported": True, "meta": False, "import_all": False},
                    {"module": "Init", "exported": True, "meta": True, "import_all": False},
                    {"module": "Zcash.Relation", "exported": False, "meta": False, "import_all": False},
                ],
            }]}
            with self.assertRaisesRegex(integrity.IntegrityError, "source and compiled imports differ"):
                integrity._check_source_headers(package, environment)
            source.write_text("module\n")
            with self.assertRaisesRegex(integrity.IntegrityError, "compiled-only"):
                integrity._check_source_headers(package, environment)

    def test_concrete_worker_cannot_bypass_realization_for_proofs(self):
        self.check_proof_path("Zcash.Runtime.Pallas.Arithmetic", "Zcash.Validation.Historical.Pallas.Realization")

    def test_worker_mixed_proof_ingress_binds_all_paths_and_semantic_uses(self):
        from unittest.mock import patch

        root = "Zcash.Runtime.Historical.BranchMain"
        producer = "Zcash.Runtime.Historical.LocalStartup"
        proof = "Zcash.Validation.Historical.LocalHeaderGenesisProofs"
        # Even with an approved producer, the same nested proof reached
        # privately, via a second path, or as a new body dependency is not
        # covered by the original review.
        call = declaration("Zcash.open", "defn", constant("Prop"), body=constant("True"))
        call["home_module"] = producer
        theorem = declaration("Zcash.startupSource", "thm", constant("Prop"))
        theorem["home_module"] = proof
        crossing = {"module": proof}
        modules = [{"module": root, "imports": [{"module": producer}]},
                   {"module": producer, "imports": [crossing]}, {"module": proof, "imports": []}]
        env = {"modules": modules, "declarations": [call, theorem]}
        policy = {"forbidden": []}
        surface = integrity._mixed_proof_surfaces(env, integrity._module_graph(env))[root]
        self.assertTrue(integrity.check_import_graph(env, policy))
        with patch.dict(integrity._MIXED_PROOF_SURFACES, {root: integrity.digest(surface)}):
            self.assertEqual(integrity.check_import_graph(env, policy), [])
            for flag in ("meta", "import_all"):
                crossing[flag] = True
                self.assertTrue(integrity.check_import_graph(env, policy))
                del crossing[flag]
            modules[0]["imports"].append({"module": proof})
            self.assertTrue(integrity.check_import_graph(env, policy))
            modules[0]["imports"].pop()
            call["dependencies"]["owned"].append(theorem["name_text"])
            self.assertTrue(integrity.check_import_graph(env, policy))

    def test_concrete_worker_orchard_recovery_only_admits_reviewed_proof_paths(self):
        worker = "Zcash.Validation.Historical.LocalStateExec"
        dispatch = "Zcash.Validation.Historical.LocalOrchardRecovery"
        orchard = "Zcash.Pools.Orchard.Recovery."
        sinsemilla = "Zcash.Primitives.Sinsemilla.Concrete"
        proof = "Zcash.Pools.Orchard.NoteTree.CompressionProofs"
        graph = {
            worker: [dispatch], dispatch: [orchard + "V2"], orchard + "V2": [orchard + "LocalExec"],
            orchard + "LocalExec": [orchard + "Local"], orchard + "Local": [orchard + "Commitment"],
            orchard + "Commitment": [sinsemilla], sinsemilla: [proof], proof: [],
        }
        self.assertEqual(self.concrete_worker_import_violations(worker, graph), [])
        graph[orchard + "Commitment"].append(proof)
        self.assertIn(f"{worker} imports {proof} outside its concrete entry points",
                      self.concrete_worker_import_violations(worker, graph))

    def test_concrete_worker_transport_preserves_wire_proofs_not_evidence_imports(self):
        runtime = "Zcash.Runtime.Historical."
        worker, probe = runtime + "MixedBlockMain", runtime + "MixedBlockProbe"
        transport = runtime + "JoinSplitProofs"
        note_tree, sapling_tree = runtime + "NoteTree", runtime + "SaplingTree"
        fields, arithmetic = "Zcash.Encoding.Fields.Proofs", "Zcash.Accounting.ArithmeticProofs"
        proof = "Zcash.Block.Supported.Proofs"
        child = proof + ".Internal"
        graph = {
            worker: [probe], probe: [transport, sapling_tree],
            transport: [], sapling_tree: [note_tree, fields], note_tree: [fields],
            fields: [arithmetic], arithmetic: [], proof: [], child: [],
        }
        self.assertEqual(self.concrete_worker_import_violations(worker, graph), [])
        # An alternative private route to the same arithmetic proof is invalid
        # even though its immediate Fields.Proofs importer has been approved.
        graph[transport] = [fields, child]
        errors = self.concrete_worker_import_violations(worker, graph)
        for target in (fields, arithmetic, child):
            self.assertIn(f"{worker} imports {target} outside its concrete entry points", errors)

    def test_concrete_worker_sprout_path_accepts_hash_model_not_source_evidence(self):
        circuit = "Zcash.Pools.Sprout.Circuit."
        worker, encoding, packing = circuit + "PathExec", circuit + "NoteEncoding", circuit + "Packing"
        model, proof = circuit + "HashModel", "Zcash.Primitives.Sha256.Proofs"
        evidence = "Zcash.Validation.Historical.JoinSplitPlan.BytesProofs"
        graph = {worker: [encoding], encoding: [model, packing], model: [proof], packing: [], proof: [], evidence: []}
        self.assertEqual(self.concrete_worker_import_violations(worker, graph), [])
        graph[packing] = [evidence]
        self.assertIn(f"{worker} imports {evidence} outside its concrete entry points",
                      self.concrete_worker_import_violations(worker, graph))

    def test_concrete_worker_offline_setup_admits_certification_not_loader_fan_in(self):
        circuit = "Zcash.Pools.Sprout.Circuit."
        offline, certificate = circuit + "HistoricalSetupOffline", circuit + "HistoricalSetupCertificate"
        loader = "Zcash.Validation.Historical.JoinSplitPlan.CertifiedCircuitLoader"
        setup = circuit + "HistoricalSetup"
        proof = "Zcash.Primitives.Sha256.Proofs"
        for name in ("HistoricalSetupMain", "HistoricalSetupReference"):
            worker = circuit + name
            with self.subTest(worker=worker):
                graph = {
                    worker: [offline], offline: [loader], loader: [certificate],
                    certificate: [setup], setup: [proof], proof: [],
                }
                self.assertEqual(self.concrete_worker_import_violations(worker, graph), [])
                graph[loader].append(proof)
                self.assertIn(f"{worker} imports {proof} outside its concrete entry points",
                              self.concrete_worker_import_violations(worker, graph))

    def concrete_worker_import_violations(self, worker, graph):
        modules = [{
            "module": origin,
            "imports": [{"module": target, "exported": False, "meta": True} for target in targets],
        } for origin, targets in graph.items()]
        policy = integrity.selected_import_policy(list(graph), [worker])
        return integrity.check_import_graph({"modules": modules}, {"forbidden": policy["forbidden"]})

    def test_grouphash_worker_cannot_bypass_the_byte_api_or_generator_ledger(self):
        for entry in ("GroupHash", "Generators"):
            self.check_proof_path("Zcash.Runtime.Pallas.GroupHash", "Zcash.Primitives.Pallas." + entry)

    def test_action_plan_checker_does_not_authorize_an_alternate_proof_path(self):
        worker = "Zcash.Chain.Historical.BranchExec"
        plan = "Zcash.Validation.Historical.RedPallas.PlanCheck"
        primitive = "Zcash.Primitives.RedPallas.Exec"
        codec = "Zcash.Primitives.Pallas.Concrete"
        words = "Zcash.Encoding.Words.Proofs"
        sdk = "Zcash.Validation.Historical.Pallas.Proofs"
        graph = {worker: [plan], plan: [primitive], primitive: [codec], codec: [words], words: [], sdk: []}
        policy = integrity.selected_import_policy(list(graph), [])

        def violations():
            modules = [{"module": origin, "imports": [{"module": target} for target in targets]}
                       for origin, targets in graph.items()]
            return integrity.check_import_graph({"modules": modules}, {"forbidden": policy["forbidden"]})

        self.assertEqual(violations(), [])
        graph[plan].extend([words, sdk])
        errors = violations()
        for proof in (words, sdk):
            self.assertIn(f"{worker} imports {proof} outside its concrete entry points", errors)

    def test_redpallas_cannot_bypass_reviewed_entry_points_for_proofs(self):
        self.check_proof_path("Zcash.Primitives.RedPallas.Exec", "Zcash.Primitives.Pallas.Concrete")
        self.check_proof_path("Zcash.Runtime.Historical.RedPallas.Main", "Zcash.Validation.Historical.RedPallas.Route")
        self.check_proof_path("Zcash.Runtime.Historical.RedPallas.Main", "Zcash.Validation.Historical.Pallas.Plan")
        self.check_proof_path("Zcash.Runtime.Historical.RedPallas.Main", "Zcash.Validation.Historical.ConcreteSinsemilla")

    def test_redjubjub_cannot_bypass_signature_and_tree_proof_boundaries(self):
        for entry in ("RedJubjub.Route", "RedPallas.Route", "Pallas.Plan", "ConcreteSinsemilla"):
            self.check_proof_path("Zcash.Runtime.Historical.RedJubjub.Main", "Zcash.Validation.Historical." + entry)

    def test_comparator_cannot_enter_adoption_through_the_local_checker(self):
        root = "Zcash.Runtime.Ironwood.Main"
        base = "Zcash.Validation.Historical.Ironwood."
        local, replay = base + "Local", base + "Replay"
        for extra in (base + "LocalDecision", base + "Local.Extra", base + "LocalFinish",
                      "Zcash.Chain.Historical.Ironwood.LocalAcceptance"):
            with self.subTest(extra=extra):
                modules = [{"module": root, "imports": [{"module": replay}]},
                           {"module": replay, "imports": [{"module": local}]},
                           {"module": local, "imports": []}, {"module": extra, "imports": []}]
                policy = integrity.selected_import_policy(["Zcash.Primitives.Ironwood", replay, local, extra], [root])
                rules = {"forbidden": policy["forbidden"]}
                self.assertEqual(integrity.check_import_graph({"modules": modules}, rules), [])
                modules[2]["imports"].append({"module": extra})
                self.assertTrue(any(f"{local} -> {extra}" in e
                                    for e in integrity.check_import_graph({"modules": modules}, rules)))

    def test_sapling_signature_proofs_require_the_primitive(self):
        for root in ("Zcash.Exec", "Zcash.Chain.Historical.BranchExec",
                     "Zcash.Runtime.Historical.BranchMain", "Zcash.Runtime.Historical.PedersenBranch",
                     "Zcash.Runtime.Historical.RedJubjub.Main"):
            with self.subTest(root=root):
                self.check_proof_path(root, "Zcash.Primitives.RedJubjub")
        # Unlike codec readback, block-source correspondence never belongs
        # in a pure executable, even behind the checked primitive.
        proof = "Zcash.Block.Supported.Proofs"
        api = "Zcash.Primitives.RedJubjub"
        modules = [{"module": "Zcash.Exec", "imports": [{"module": api}]},
                   {"module": api, "imports": [{"module": proof}]}, {"module": proof, "imports": []}]
        policy = integrity.selected_import_policy(["Zcash.Exec", api, proof], [])
        self.assertTrue(any("forbids Zcash.Exec -> " + api + " -> " + proof in e
                            for e in integrity.check_import_graph({"modules": modules}, {"forbidden": policy["forbidden"]})))

    def test_pedersen_proofs_must_enter_through_the_local_validation_api(self):
        for root in ("RedPallas.Main", "RedJubjub.Main", "PedersenBranch"):
            with self.subTest(root=root):
                self.check_proof_path("Zcash.Runtime.Historical." + root, "Zcash.Validation.Historical.ConcretePedersen")

    def test_recovery_proofs_must_enter_through_the_local_validation_api(self):
        for root in ("RedPallas.Main", "RedJubjub.Main", "PedersenBranch"):
            with self.subTest(root=root):
                self.check_proof_path("Zcash.Runtime.Historical." + root, "Zcash.Validation.Historical.RecoveryKeys")
                self.check_proof_path("Zcash.Runtime.Historical." + root, "Zcash.Validation.Historical.RecoveryLocal")

    def test_comparator_cannot_bypass_pallas_decoder_for_proofs(self):
        self.check_proof_path("Zcash.Runtime.Ironwood.Main", "Zcash.Primitives.Pallas.Decode")

    def check_proof_path(self, worker, api):
        proof = "Zcash.Encoding.Words.Proofs"
        modules = [{"module": worker, "imports": [{"module": api}]},
                   {"module": api, "imports": [{"module": proof}]},
                   {"module": proof, "imports": []}]
        policy = integrity.selected_import_policy([api, proof], [worker])
        rules = {"forbidden": policy["forbidden"]}
        self.assertEqual(integrity.check_import_graph({"modules": modules}, rules), [])
        modules[0]["imports"].append({"module": proof, "exported": False, "meta": True})
        self.assertIn(f"{worker} imports {proof} outside its concrete entry points",
                      integrity.check_import_graph({"modules": modules}, rules))

    def test_locked_external_bridge_does_not_hide_forbidden_imports(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-external-graph-") as directory:
            package = Path(directory).resolve()
            local = package / ".lake/build/lib/lean"
            roots = {name: package / ".lake/packages" / name / ".lake/build/lib/lean"
                     for name in ("mathlib", "batteries")}
            primitive, port, external = ("Zcash.Primitives.Pallas", "CompElliptic.Curve",
                                         "Mathlib.Algebra.Group.Defs")
            policy = integrity.selected_import_policy([primitive, port], [])
            modules = [
                {"module": primitive, "imports": [{"module": port}]},
                {"module": port, "imports": [{"module": external}]},
                {"module": external, "imports": []},
            ]
            selection = {"modules": modules, "toolchain_lib": str(package / "toolchain")}
            artifacts = {}
            for module, owner in ((primitive, local), (port, local), (external, roots["mathlib"])):
                path = owner / integrity._module_path(module)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
                artifacts[module] = str(path)
            prefixes = ("Zcash", "CompElliptic")
            self.assertEqual(integrity._resolved_module_owners(
                package, dict(selection, resolved_artifacts=artifacts), prefixes, roots),
                ({external}, set()))
            self.assertEqual(integrity.check_import_graph(selection, {"forbidden": policy["forbidden"]}), [])

            shadow = roots["batteries"] / integrity._module_path(external)
            shadow.parent.mkdir(parents=True)
            shadow.touch()
            with self.assertRaisesRegex(integrity.IntegrityError, "unapproved resolved Lean artifact owner"):
                integrity._resolved_module_owners(package, dict(selection, resolved_artifacts={
                    **artifacts, external: str(shadow)}), prefixes, roots)

            modules[-1]["imports"] = [
                {"module": "Zcash.Validation.Hidden", "meta": True, "exported": False, "import_all": False},
                {"module": "Tests.Hidden"},
            ]
            with self.assertRaisesRegex(integrity.IntegrityError, "missing imported module"):
                integrity._resolved_module_owners(
                    package, dict(selection, resolved_artifacts=artifacts), prefixes, roots)
            violations = integrity.check_import_graph(selection, {"forbidden": policy["forbidden"]})
            self.assertIn(f"import policy primitive:no-composed-validation forbids {primitive} -> "
                          f"{port} -> {external} -> Zcash.Validation.Hidden", violations)
            self.assertIn(f"import policy layer:Zcash->Tests forbids {primitive} -> "
                          f"{port} -> {external} -> Tests.Hidden", violations)

    def test_public_body_exposure_and_phase_are_contract_evidence(self):
        environment = export()
        environment["modules"][0]["is_module"] = True
        environment["declarations"][0].update(exported=True, exposed_body=True, meta=False)
        baseline = self.proposed(catalog(), environment)
        environment["declarations"][0]["exposed_body"] = False
        changed = self.proposed(catalog(), environment)
        self.assertIn("declaration Zcash.Spec.semanticGuard: public visibility, body exposure or phase changed",
                      integrity.differences(baseline, changed))

    def test_scope_rejects_nonexistent_lean_operation_owner(self):
        document = catalog()
        document["operations"][0]["executors"][0]["declaration"] = "Zcash.NoSuchOwner"
        result = self.proposed(document, export())
        self.assertIn("operation operation.coinbase references missing Lean owner Zcash.NoSuchOwner",
                      result["integrity"]["violations"])

    def test_privileged_export_cannot_supply_a_hidden_or_meta_only_claim(self):
        for exported, meta in ((False, False), (True, True)):
            environment = export()
            environment["declarations"][1].update(exported=exported, exposed_body=False, meta=meta)
            proposed = self.proposed(catalog(), environment)
            self.assertIn("claim claim.acceptance requires a public runtime-phase theorem: "
                          "Zcash.Proofs.acceptance", proposed["integrity"]["violations"])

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
        delta = integrity.differences(baseline, changed)
        self.assertTrue(any(line.startswith("theorem role operation.coinbase / claim.acceptance:")
                            and '["Zcash.Spec.semanticGuard"]' in line and '["Zcash.Proofs.acceptance"]' in line
                            for line in delta))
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
        self.assertIn(f'configuration input tools/config_generator.py: "{"0" * 64}" -> "{"1" * 64}"',
                      integrity.differences(baseline, changed))

        invalid = catalog()
        invalid["configuration_inputs"] = {"../generated.py": "0" * 64}
        with self.assertRaisesRegex(integrity.IntegrityError, "unsafe path"):
            self.proposed(invalid, export())

    def test_consistency_rejects_registration_and_pin_drift_without_reselection(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "contract.json"
            matched = catalog()
            pin = "lean/lakefile.toml"
            matched["configuration_inputs"] = {pin: "a" * 64}
            selected = self.proposed(matched, export())
            integrity.apply(path, selected)
            original = path.read_bytes()
            self.assertTrue(integrity.consistency(matched, path, selected["digest"]).ok)
            result = integrity.consistency(matched, path, "f" * 64)
            self.assertFalse(result.ok)
            self.assertTrue(any("external expected digest" in line for line in result.violations))

            current_registration = dict(matched["rules"][0]["claims"][0])
            matched["rules"][0]["claims"] = []
            result = integrity.consistency(matched, path)
            self.assertFalse(result.ok)
            self.assertIn("claim removed: claim.acceptance (Zcash.Proofs.acceptance, rule.acceptance, soundness)",
                          result.differences)

            matched["rules"][0]["claims"] = [dict(current_registration, id="claim.additional"), current_registration]
            result = integrity.consistency(matched, path)
            self.assertFalse(result.ok)
            self.assertIn("claim added: claim.additional (Zcash.Proofs.acceptance, rule.acceptance, soundness)",
                          result.differences)

            matched["rules"][0]["claims"] = [current_registration]
            matched["configuration_inputs"][pin] = "b" * 64
            result = integrity.consistency(matched, path)
            self.assertFalse(result.ok)
            self.assertIn(f'configuration input {pin}: "{"a" * 64}" -> "{"b" * 64}"', result.differences)
            self.assertEqual(original, path.read_bytes())

    def test_route_policy_detects_single_hybrid_use_change_with_same_aggregate(self):
        document = catalog()
        document["operations"].append({**document["operations"][0], "id": "operation.followup"})

        def use(operation):
            return {"route": "hybrid", "operations": [operation], "formal_link": "component-only",
                    "scope": "Original PHGR sites only.",
                    "choices": [{"entrypoints": [0], "selector": "--hybrid-validator", "external_jobs": ["job:phgr"]}]}

        def jobs(scope):
            return {job for use in scope["uses"] for choice in use["choices"] for job in choice["external_jobs"]}

        scope = {"milestone": "Original-byte binding.",
                 "routes": [{"id": "hybrid", "host": "Truthful original PHGR replies."}],
                 "uses": [use("operation.coinbase"), use("operation.followup")], "obligation_reasons": {},
                 "job_upgrades": {"job:phgr": ["Sprout", "Overwinter"]}}
        document["route_scope"] = scope
        environment = export()
        selected = self.proposed(document, environment)
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "contract.json"
            integrity.apply(path, selected)
            self.assertTrue(integrity.consistency(document, path, selected["digest"]).ok)
            original = path.read_bytes()

            aggregate = jobs(scope)
            scope["uses"][0]["choices"][0]["external_jobs"] = []
            self.assertEqual(jobs(scope), aggregate)
            current = self.proposed(document, environment)
            self.assertNotEqual(current["digest"], selected["digest"])
            delta = 'route scope.uses[0].choices[0].external_jobs: ["job:phgr"] -> []'
            self.assertEqual(integrity.differences(selected, current), [delta])
            static = integrity.consistency(document, path, selected["digest"])
            self.assertFalse(static.ok)
            self.assertEqual(static.differences, [delta])
            self.assertEqual(path.read_bytes(), original)

    def test_route_policy_first_adoption_does_not_authenticate_an_unbound_selection(self):
        document = catalog()
        environment = export()
        previous = self.proposed(document, environment)
        # Integrity consumes the entire validated object, including new fields,
        # without requiring its schema to be independently registered here.
        document["route_scope"] = {"routes": [], "uses": [], "future_policy": {"boundary": None}}
        current = self.proposed(document, environment)
        adoption = "route scope added (previous contract did not bind it)"
        self.assertEqual(integrity.differences(previous, current), [adoption])
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "contract.json"
            integrity.apply(path, previous)
            self.assertEqual(integrity.read_contract(path)["digest"], previous["digest"])
            missing = integrity.consistency(document, path, previous["digest"])
            self.assertFalse(missing.ok)
            self.assertEqual(missing.differences, [adoption])
            self.assertEqual(missing.violations, [])

            integrity.apply(path, current)
            self.assertTrue(integrity.consistency(document, path, current["digest"]).ok)
            old_expected = integrity.consistency(document, path, previous["digest"])
            self.assertFalse(old_expected.ok)
            self.assertEqual(old_expected.differences, [])
            self.assertIn(
                f"external expected digest {previous['digest']} does not match selected contract {current['digest']}",
                old_expected.violations,
            )

            document["route_scope"]["future_policy"].clear()
            drift = integrity.consistency(document, path, current["digest"])
            self.assertFalse(drift.ok)
            self.assertEqual(drift.differences, ["route scope.future_policy.boundary: null -> <absent>"])

    def test_consistency_rejects_relabelled_claim_and_direction(self):
        document = catalog()
        environment = export(theorem_type=constant("Zcash.Spec.semanticGuard"))
        environment["declarations"][-1]["dependencies"]["type"] = ["Zcash.Spec.semanticGuard"]
        document["theorem_roles"] = [{
            "operation": "operation.coinbase", "claim": "claim.acceptance",
            "role": "source_to_executable", "direction": "reverse",
            "source_predicates": ["Zcash.Spec.semanticGuard"], "executable_predicates": [],
        }]
        selected = self.proposed(document, environment)
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "contract.json"
            integrity.apply(path, selected)
            document["theorem_roles"][0].update(role="executable_to_source", direction="forward")
            document["rules"][0]["claims"][0].update(declaration="Zcash.Proofs.other", scope="unrestricted")
            result = integrity.consistency(document, path)
            self.assertFalse(result.ok)
            self.assertIn('claim claim.acceptance: catalog declaration: "Zcash.Proofs.acceptance" -> "Zcash.Proofs.other"',
                          result.differences)
            self.assertIn('claim claim.acceptance: catalog scope: "configured" -> "unrestricted"', result.differences)
            self.assertTrue(any(line.startswith("theorem role operation.coinbase / claim.acceptance:")
                                and '"direction":"reverse"' in line and '"direction":"forward"' in line
                                for line in result.differences))

    def test_consistency_rejects_selected_registration_without_elaborated_row(self):
        document = catalog()
        selected = self.proposed(document, export())
        # Leave the selected catalog registration and claim binding intact, but
        # produce an internally hashed selection with no elaborated claim.
        selected["claims"].clear()
        selected["digest"] = integrity.digest({key: value for key, value in selected.items() if key != "digest"})
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "contract.json"
            integrity.apply(path, selected)
            result = integrity.consistency(document, path)
            self.assertFalse(result.ok)
            self.assertIn("selected registration has no elaborated claim: claim.acceptance (Zcash.Proofs.acceptance)",
                          result.violations)


if __name__ == "__main__":
    unittest.main()
