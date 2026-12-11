#!/usr/bin/env python3
"""Exercise the ordinary runner with mocked providers; optionally use compiled probe frames.

The native observer, contextual gate, mutation builds and nested unittest runner
are always stubbed here. With --compiled, the comparison inputs come from fresh
probe/primitive launches; subsequent substitutions reuse their recorded frames.
"""
from contextlib import ExitStack
from copy import deepcopy
from io import BytesIO, StringIO
import hashlib
import json
from pathlib import Path
import shlex
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import cross_pool_accounting_evidence
import cross_pool_mixed_evidence
import historical_mixed_block_commitments as gate
from historical_mutation import isolated_rust
from historical_native_mutation import IRONWOOD_WHOLE_BUNDLE
import mixed_block_cases as fixtures
import mixed_block_common_mode
import mixed_block_context
import mixed_block_fault_backend as backend
import mixed_block_mutations
import mixed_block_review_evidence
import orchard_action_mutation
from observations import identity
from qualification import PartialQualification, QualificationError

COMPILED = None


class MixedBlockRunnerControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.originals = fixtures.cases()
        cls.native = fixtures.native_overlap_cases(ROOT)
        cls.reference = gate._expected(cls.originals, cls.native)
        cls.rows = {row["request"]["id"]: row for row in cls.reference}
        cls.captured = {}
        if COMPILED is not None:
            with tempfile.TemporaryDirectory() as work:
                cls.campaign(Path(work), record=True)

    @staticmethod
    def _transport_frames(rows, command):
        """Model only the received frame, using the real fault backend's reply edit."""
        candidate, _ = rows
        wrapper, = [Path(arg) for arg in command[1:] if arg.endswith(".provider.sh")]
        _, _, _, primitive, job, stage, occurrence, fault = shlex.split(wrapper.read_text().splitlines()[1])
        trace = candidate["trace"]
        target = None if occurrence == "-" else int(occurrence)
        at = next(i for i, batch in enumerate(trace) if any(
            request["stage"] == stage and request.get("occurrence") == target
            for request in batch["requests"]))
        poisoned = StringIO()
        true_reply = SimpleNamespace(stdout=json.dumps(trace[at]["replies"]).encode())
        with patch.object(sys, "stdin", SimpleNamespace(buffer=BytesIO(json.dumps(trace[at]["requests"]).encode()))), \
             patch.object(sys, "stdout", poisoned), patch.object(backend.subprocess, "run", return_value=true_reply):
            backend.main(primitive, job, stage, occurrence, fault)
        trace[at]["replies"] = json.loads(poisoned.getvalue())
        algorithm = "sha" if occurrence == "-" else "blake"
        if fault == "false-digest":
            root = "authorizationRoot" if stage == "blockAuthParent" else "transactionRoot"
            candidate[root] = "00" * 32
        else:
            code = {"missing": "cardinality", "width": "width"}.get(fault, "echo")
            rows[0] = {"request": candidate["request"], "provider": "lean-staged", "status": "refused",
                       "kind": "association", "code": f"{algorithm}-{code}", "trace": trace[:at + 1]}

    @classmethod
    def campaign(cls, output, *, record=False, originals=None, wrong_ordinal=False, tests_ran=None, omit_prepared=False, omit_omission=False):
        staged_process = gate.run_process
        executable = Path(sys.executable)
        args = dict(zip(("mixed_probe", "sha_backend", "blake_backend"), COMPILED or (executable,) * 3))
        args.update(mixed_native=executable, pool_accounting_source=executable, pool_accounting_probe=executable,
                    action_witness=executable, action_primitives=executable, action_context_generator=executable,
                    note_tree_backend=executable,
                    inputs=None, partial_qualification=PartialQualification())
        args.update({f"{era}_observation": executable for era in ("nu5", "nu6", "nu63", "nu7")})

        def process(root, directory, label, command, launches, *, timeout, stdin):
            requests = gate._read_frames(stdin, label)
            if record and label != "mixed-native-overlap":
                result = staged_process(root, directory, label, command, launches, timeout=timeout, stdin=stdin)
                cls.captured[label] = (requests, Path(result[1]).read_text())
                return result
            if label in cls.captured:
                bound, wire = cls.captured[label]
                gate._strict_equal(requests, bound, f"{label}.compiled-input")
                rows = [json.loads(line) for line in wire.splitlines()]
            else:
                rows = [deepcopy(cls.rows[row["id"]]) for row in requests]
                if label == "mixed-native-overlap":
                    row, = rows
                    block = {**row["block"], "transactions": [
                        {"consensusBranchId": None, "authDigest": None, "orchard": None, "ironwood": None, **tx}
                        for tx in row["block"]["transactions"]]}
                    rows = [{"request": row["request"], "provider": "zebra-production", "status": "ok",
                             **{field: row[field] for field in gate.NATIVE_FIELDS}, "block": block}]
                elif label != "mixed-staged":
                    cls._transport_frames(rows, command)
            if wrong_ordinal and label == "mixed-staged":
                next(row for row in rows if row["request"]["id"] == "mixed-v6-ironwood-dto-refusal")["ordinal"] = 0
            stdout, stderr = (directory / f"{label}.{stream}.log" for stream in ("stdout", "stderr"))
            with stdout.open("x") as out:
                for row in rows:
                    out.write(json.dumps(row, separators=(",", ":")) + "\n")
            stderr.touch(exist_ok=False)
            launches.append({"label": label, "command": command, "exitCode": 0, "timedOut": False,
                             **{stream: identity(path) for stream, path in (("stdin", stdin), ("stdout", stdout), ("stderr", stderr))}})
            return "", str(stdout), 0

        def tests(*_args, family, **_kwargs):
            if tests_ran is not None:
                tests_ran.append(family)
            return {family: 1}, [{"label": family + "-stand-in", "executions": 1}], []

        context = SimpleNamespace(cases=[{"id": label} for label in sorted(gate.CONTEXT_CASES)],
                                  families={"mixed-block-policy": 1, "mixed-block-admission": 1,
                                            "mixed-block-v6-context": 1, "mixed-block-v6-zebra": 1,
                                            "mixed-block-v6-controls": 1, "mixed-block-v6-continuation": 1,
                                            "mixed-block-v6-continuation-reset-control": 1,
                                            "mixed-block-continuation": 1, "mixed-block-continuation-reset-control": 1,
                                            "mixed-block-received-at": 1, "mixed-block-v5-orchard-admission": 2,
                                            "mixed-block-verified-note-installation": 4,
                                            "mixed-block-note-comparison-continuations": 2,
                                            gate.NOTE_PREFLIGHT_FAMILY: len(gate.NOTE_PREFLIGHT_CASES),
                                            gate.SHIELDED_HISTORY_FAMILY: 7,
                                            "mixed-block-full-checked-shielded-history": 21,
                                            "mixed-block-shielded-history-adequacy": 3,
                                            "mixed-block-history-receipts": 2, "mixed-block-history-stream-recovery": 3},
                                  artifacts=[], launches=[])
        mutations = [{"id": label, "outcome": "accepted" if label == "mixed-mutation-literals-positive" else "semantic-mismatch"}
                     for label in sorted(gate.MUTATION_CASES - {mixed_block_common_mode.ID, orchard_action_mutation.ID})]
        prepared = gate.action_prepared.FAMILIES
        if omit_prepared:
            prepared = prepared - {gate.action_prepared.FAMILY}
        omission_families = gate.action_omission.FAMILIES
        if omit_omission:
            omission_families = omission_families - {gate.action_omission.FAMILY}
        with ExitStack() as stack:
            for module, name, value in ((gate, "run_process", process), (gate, "source_closure", lambda _: "runner-control"),
                                        (gate, "run_unittest_controls", tests), (mixed_block_context, "contexts", lambda *_: context),
                                        (gate, "_require_v6_contexts", lambda *_: None),
                                        (gate, "_audit_pool_consumers", lambda *_: (
                                            {"id": gate.POOL_DEPENDENCIES, "declarations": sorted(gate.POOL_CONSUMERS)}, [])),
                                        (gate, "_action_component_evidence", lambda *_: (
                                            dict.fromkeys((gate.ACTION_DEPENDENCIES, gate.ACTION_PROOF_MODELS,
                                                gate.ACTION_GENERATION, gate.ACTION_SPEND_SLOTS, gate.ACTION_SLOT_CONTROLS,
                                                *prepared, *omission_families,
                                                *gate.action_relation.FAMILIES, gate.action_relation.MUTATION_ID), 1),
                                            [{"id": "stand-in-action-components"}], [])),
                                        (gate.action_wiring, "run_clause", lambda *_: (
                                            {"id": gate.action_wiring.CLAUSE_ID, "executions": 1}, [])),
                                        (gate.action_balance, "run", lambda *_: (
                                            dict.fromkeys((*gate.action_balance.REQUIRED_FAMILIES,
                                                           gate.action_balance.OMISSION_ID), 1),
                                            [{"id": "stand-in-action-balance"}], [])),
                                        (gate.action_balance, "validate_families", lambda *_: None),
                                        (gate, "run_action_source_refusal", lambda *args: (
                                            {"id": args[-2], "executions": 1, "outcome": "refused", "stage": "source-plan"}, [])),
                                        (gate, "_exercise_v6_header_bypass", lambda *_: None),
                                        (mixed_block_review_evidence, "require_review_contexts", lambda *_: None),
                                        (mixed_block_review_evidence, "challenge_context_evidence", lambda *_: [
                                            {"id": "review-evidence-control", "executions": 1}]),
                                        (mixed_block_review_evidence, "exercise_history_bypass", lambda *_, **_kw: None),
                                        (mixed_block_common_mode, "run", lambda *_: (
                                            {"id": mixed_block_common_mode.ID, "outcome": "semantic-mismatch"}, [])),
                                        (orchard_action_mutation, "run", lambda *_: (
                                            {"id": orchard_action_mutation.ID, "outcome": "semantic-mismatch"}, [])),
                                        (mixed_block_mutations, "run", lambda *_: (mutations, [])),
                                        (cross_pool_accounting_evidence, "run", lambda *_, **_kw: (
                                            dict.fromkeys(gate.POOL_ACCOUNTING_FAMILIES, 1),
                                            [{"id": "stand-in-arithmetic"}], [])),
                                        (cross_pool_mixed_evidence, "run", lambda *_: SimpleNamespace(
                                            families=dict.fromkeys(gate.POOL_MIXED_FAMILIES, 1),
                                            cases=[{"id": "stand-in-route"}], artifacts=[], launches=[], action_stage=None)),
                                        (fixtures, "cases", lambda: originals if originals is not None else cls.originals),
                                        (fixtures, "native_overlap_cases", lambda _: cls.native)):
                stack.enter_context(patch.object(module, name, value))
            if originals is None:
                stack.enter_context(patch.object(gate, "_expected", return_value=cls.reference))
            stack.enter_context(patch.object(gate, "bind_inputs", return_value={
                "contract": gate.read_contract(ROOT / "requirements/current-contract.json")["digest"],
                "source": "runner-control", "inputs": [], "executables": []}))
            return gate.run(ROOT, output, SimpleNamespace(**args))

    def test_intact_ordinary_runner_credits_separate_control_executions(self):
        with tempfile.TemporaryDirectory() as work:
            counts, cases, _ = self.campaign(Path(work))
        by_id = {row["id"]: row for row in cases}
        self.assertEqual(counts["mixed-block-transport"], 20)
        self.assertEqual(counts["mixed-block-observation-poisons"], 14)
        self.assertEqual(counts["mixed-block-omission-controls"], 1)
        self.assertEqual(by_id["mixed-sha-missing"]["target"]["stage"], "transactions:second")
        self.assertEqual(by_id["mixed-blake-width"]["target"]["occurrence"], 0)
        self.assertEqual(by_id["mixed-sha-false-digest"]["kind"], "independent-comparison")
        echo = by_id["mixed-zip229-v5-echo"]
        self.assertEqual(echo["kind"], "checked-association")
        self.assertEqual({key: echo["target"][key] for key in ("stage", "occurrence", "version")},
                         {"stage": "v5Header", "occurrence": 3, "version": 6})
        self.assertEqual(by_id["mixed-zip229-false-digest"]["kind"], "independent-comparison")
        self.assertEqual(counts[gate.ACTION_SOURCE_REFUSAL], 1)
        self.assertEqual(by_id[gate.ACTION_SOURCE_REFUSAL]["stage"], "source-plan")
        self.assertEqual(counts[orchard_action_mutation.ID], 1)
        self.assertEqual(by_id[orchard_action_mutation.ID]["outcome"], "semantic-mismatch")

    def test_action_audit_rejects_same_count_replacements_and_duplicates(self):
        declarations = sorted(gate.ACTION_CONSUMERS | gate.ACTION_MODELS)
        gate._require_action_audit(declarations)
        for replacement in ("Tests.Unrelated.consumer", declarations[1]):
            with self.subTest(replacement=replacement), self.assertRaisesRegex(
                    QualificationError, "Action audit declaration inventory differs"):
                gate._require_action_audit([replacement, *declarations[1:]])

    def test_action_generation_refuses_wrong_stage_or_receipt_type(self):
        rows = [
            {"case": f"{fixture}/{control}", "pool": pool, "version": version,
             "itemAccepted": stage is None, **({"directRejected": stage} if stage is not None else {})}
            for fixture, pool, version in (("orchard-v5", "orchard", 5), ("ironwood-v6", "ironwood", 6),
                                           ("ironwood-output-only", "ironwood", 6))
            for control, stage in (("original", None), ("wrong-spend-signature", "spend-authorization"),
                                   ("wrong-spend-signature-1", "spend-authorization"),
                                   ("wrong-binding-signature", "binding-authorization"),
                                   ("wrong-anchor", "aggregate-proof"), ("wrong-message", "binding-authorization"))
        ]
        gate._require_action_generation(rows)
        for index, key, wrong in ((0, "itemAccepted", 1), (4, "directRejected", "binding-authorization"),
                                  (6, "pool", "orchard")):
            altered = deepcopy(rows)
            altered[index][key] = wrong
            with self.subTest(key=key), self.assertRaisesRegex(QualificationError, "known-generation exact case"):
                gate._require_action_generation(altered)

    def test_native_action_edits_compose_in_one_isolated_source(self):
        experiment = IRONWOOD_WHOLE_BUNDLE
        edited = Path(experiment.edit.path)
        with tempfile.TemporaryDirectory() as work:
            receipt = {}
            with isolated_rust(ROOT, Path(work), (experiment.edit, experiment.consumer_edit), receipt,
                               (edited,)) as (candidate, _):
                source = (candidate / edited).read_text()
                self.assertIn(experiment.edit.after, source)
                self.assertIn(experiment.consumer_edit.after, source)
            self.assertEqual([row["path"] for row in receipt["changes"]], [edited.as_posix()])

    def test_action_mutation_rejects_an_error_in_the_wrong_declaration(self):
        error = {"severity": "error", "fileName": str(orchard_action_mutation.WITNESS),
                 "pos": {"line": 25},
                 "data": "Tactic `decide` proved that the proposition\n  inputs.instanceValues = expected\nis false"}
        with tempfile.TemporaryDirectory() as work:
            stdout = Path(work) / "lean.stdout"
            for record, status, permitted in ((error, 1, True), (error, 0, False),
                                             ({**error, "pos": {"line": 30}}, 1, False),
                                             ({**error, "data": "unexpected token"}, 1, False)):
                stdout.write_text(json.dumps(record) + "\n")
                if permitted:
                    orchard_action_mutation.require_separation(stdout, status, 20, 30)
                else:
                    with self.assertRaisesRegex(QualificationError, "instanceOrderAndArity"):
                        orchard_action_mutation.require_separation(stdout, status, 20, 30)

    def test_runner_rejects_missing_or_count_preserving_transport_launches(self):
        real, dispatch = gate._exercise_transport, gate._dispatch
        ids = frozenset(gate.TRANSPORT_CONTROLS)
        first = "mixed-sha-missing"
        for selected, copies, missing in ((set(), 0, "mixed-blake-duplicate"),
                                          ({first}, 1, "mixed-blake-duplicate"),
                                          ({first}, len(ids), "mixed-blake-duplicate"),
                                          (ids - {"mixed-sha-width"}, 1, "mixed-sha-width"),
                                          (ids - {"mixed-blake-width"}, 1, "mixed-blake-width"),
                                          (ids - {"mixed-zip229-v5-echo"}, 1, "mixed-zip229-v5-echo")):
            def selective(root, out, label, *args):
                if label in selected:
                    dispatch(root, out, label, *args)

            def altered(root, out, command, rows, launches, artifacts):
                start = len(launches)
                with patch.object(gate, "_dispatch", selective):
                    real(root, out, command, rows, launches, artifacts)
                if copies == len(ids):
                    launches[start:] = launches[start:] * copies

            with self.subTest(selected=len(selected), copies=copies, missing=missing), tempfile.TemporaryDirectory() as work, \
                 patch.object(gate, "_exercise_transport", altered), self.assertRaisesRegex(
                     QualificationError, r"mixed-block transport executions differ: missing=.*" + missing
                     + (r".*duplicate=.*mixed-sha-missing" if copies == len(ids) else "")):
                self.campaign(Path(work))

    def test_runner_rejects_a_summary_or_stale_transcript_in_place_of_launch(self):
        real, dispatch = gate._exercise_transport, gate._dispatch
        for change, diagnostic in (("no-launch", "transport executions differ"), ("foreign-log", "stdout identity"),
                                   ("foreign-command", "command"), ("wrong-fault", "poisoned replies")):
            def altered(root, out, command, rows, launches, artifacts):
                skipped = "mixed-sha-duplicate"
                if change == "no-launch":
                    def selective(root, out, label, *args):
                        if label != skipped:
                            dispatch(root, out, label, *args)
                    with patch.object(gate, "_dispatch", selective):
                        real(root, out, command, rows, launches, artifacts)
                    return [{"id": skipped, "outcome": "refused", "executions": 1}]
                real(root, out, command, rows, launches, artifacts)
                launch = next(row for row in launches if row["label"] == skipped)
                foreign = next(row for row in launches if row["label"] == "mixed-sha-reordered")
                if change == "foreign-log":
                    launch["stdout"] = foreign["stdout"]
                elif change == "foreign-command":
                    launch["command"] = foreign["command"]
                else:
                    path = Path(launch["stdout"]["path"])
                    path.write_bytes(Path(foreign["stdout"]["path"]).read_bytes())
                    launch["stdout"] = identity(path)
                return None
            with self.subTest(change=change), tempfile.TemporaryDirectory() as work, \
                 patch.object(gate, "_exercise_transport", altered), self.assertRaisesRegex(QualificationError, diagnostic):
                self.campaign(Path(work))

    def test_runner_rejects_missing_live_poisons_even_with_executed_unit_tests(self):
        real = gate.challenge_observations
        for change, diagnostic in ((lambda poisons: [], "missing=.*mixed-omitted-case"),
                                   (lambda poisons: poisons[:-1], "missing=.*mixed-transaction-root"),
                                   (lambda poisons: [*poisons[:-1], poisons[0]], "duplicate=.*mixed-omitted-case"),
                                   (lambda poisons: [*poisons[:-1], (poisons[-1][0], poisons[-2][1])], "mixed-transaction-root")):
            tests_ran = []
            with self.subTest(diagnostic=diagnostic), tempfile.TemporaryDirectory() as work, \
                 patch.object(gate, "challenge_observations", lambda *a: change(list(real(*a)))), \
                 self.assertRaisesRegex(QualificationError, diagnostic):
                self.campaign(Path(work), tests_ran=tests_ran)
            self.assertEqual(tests_ran, ["mixed-block-omission-controls"])

    def test_direct_slot_evidence_cannot_cover_a_missing_prepared_family(self):
        with tempfile.TemporaryDirectory() as work, self.assertRaisesRegex(
                QualificationError, "mandatory mixed-block families missing"):
            self.campaign(Path(work), omit_prepared=True)

    def test_missing_omission_family_cannot_pass_gate(self):
        with tempfile.TemporaryDirectory() as work, self.assertRaisesRegex(
                QualificationError, "mandatory mixed-block families missing"):
            self.campaign(Path(work), omit_omission=True)

    def test_runner_rejects_early_site_and_count_preserving_negative_substitutions(self):
        for name, change, reason in (
                ("mixed-late-malformed-refusal", "header-only", "original bytes do not refuse at the reviewed occurrence"),
                ("mixed-v6-malformed-refusal", "first",
                 "valid prefix differs|failing ordinal differs|original bytes do not refuse at the reviewed occurrence"),
                ("mixed-v5-dto-refusal", "first", "valid prefix differs|failing ordinal differs"),
                ("mixed-v5-dto-refusal", "duplicate", "failed field or classification differs")):
            cases = deepcopy(self.originals)
            case = next(row for row in cases if row["id"] == name)
            raw = bytes.fromhex(case["request"]["sourceHex"])
            if change == "header-only":
                raw = b"\x04"
            elif change == "first":
                raw = raw[:145] + raw[155:] + raw[145:155]
            else:
                raw = bytes.fromhex(next(row for row in cases if row["id"] == "mixed-late-malformed-refusal")["request"]["sourceHex"])
            case["request"].update(sourceHex=raw.hex(), limit=len(raw))
            case["rawSha256"] = hashlib.sha256(raw).hexdigest()
            with self.subTest(case=name, change=change), tempfile.TemporaryDirectory() as work, \
                 self.assertRaisesRegex(QualificationError, f"{name}: (?:{reason})"):
                self.campaign(Path(work), originals=cases)

    def test_runner_rejects_the_right_refusal_at_the_wrong_occurrence(self):
        with tempfile.TemporaryDirectory() as work, self.assertRaisesRegex(
                QualificationError, r"mixed-v6-ironwood-dto-refusal\.ordinal: JSON value differs"):
            self.campaign(Path(work), wrong_ordinal=True)

    def test_count_preserving_v5_only_inputs_cannot_replace_multi_v6(self):
        cases = deepcopy(self.originals)
        victim = next(i for i, case in enumerate(cases) if case["id"] == "mixed-legacy-v5-v6")
        donor = self.rows["mixed-count-1-v5"]
        old = cases[victim]
        cases[victim] = {**old, "rawSha256": donor["block"]["rawSha256"], "expected": {"formats": ["v5"]},
                         "request": {**donor["request"], "id": old["id"], "job": old["request"]["job"]}}
        with tempfile.TemporaryDirectory() as work, self.assertRaisesRegex(
                QualificationError, "mixed V5/V6 structural formats changed"):
            self.campaign(Path(work), originals=cases)

    def test_genuine_scope_requires_bound_completion_and_nu7(self):
        all_cases = [{"id": name, "scope": "completion", "status": "ok"} for name in gate.V6_COMPLETIONS]
        label = "configured-regtest-nu63-h420-v6-ironwood"
        executable = Path(sys.executable).resolve()
        command = [str(executable)] * 3
        header_probe = {**deepcopy(self.rows["mixed-count-1-v6"]), "scope": "header-component"}
        header_probe["request"]["id"] = label
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            for altered, reason in (([case for case in all_cases if "nu7" not in case["id"]], "NU7 completion"),
                                    (all_cases, "missing or duplicate genuine execution")):
                with self.assertRaisesRegex(QualificationError, reason):
                    gate._require_v6_contexts(output, altered, [], command, executable, executable)
            stdout = output / f"{label}.stdout.log"
            stdout.write_text(json.dumps(header_probe) + "\n")
            note_args = ["--note-tree", str(executable)]
            launch = {"label": label, "command": command + ["prefix", "2", "finalize", *note_args],
                      "noteTreeBackend": identity(executable, executable=True),
                      "exitCode": 0, "timedOut": False, "stdout": identity(stdout)}
            with self.assertRaisesRegex(QualificationError, "actual invocation did not install"):
                gate._require_v6_contexts(output, all_cases, [launch], command, executable, executable)
            launch["command"] = command + ["prefix", "2"]
            with self.assertRaisesRegex(QualificationError, "wrong genuine execution scope"):
                gate._require_v6_contexts(output, all_cases, [launch], command, executable, executable)
            launch["command"] = [str(output / "unselected-worker"), *command[1:], "prefix", "2", "finalize", *note_args]
            with self.assertRaisesRegex(QualificationError, "wrong genuine execution scope or executable"):
                gate._require_v6_contexts(output, all_cases, [launch], command, executable, executable)
            launch["command"] = command + ["prefix", "2", "finalize", *note_args]
            launch["command"][-1] = str(output / "unselected-note-provider")
            with self.assertRaisesRegex(QualificationError, "wrong note-tree backend binding"):
                gate._require_v6_contexts(output, all_cases, [launch], command, executable, executable)
            launch["command"][-1] = str(executable)
            stdout.write_text(json.dumps(header_probe) + " \n")
            with self.assertRaisesRegex(QualificationError, "genuine stdout identity changed"):
                gate._require_v6_contexts(output, all_cases, [launch], command, executable, executable)

    def test_exact_sha256d_inventory_rejects_the_executed_single_sha_role(self):
        with tempfile.TemporaryDirectory() as work:
            _, _, frozen = mixed_block_mutations._freeze_sha_witness(Path(work))
        one_sha = {**frozen["projection"], "txid": frozen["display"]["singleSha"]}
        mixed_block_mutations._require_sha_identity(one_sha, frozen, "singleSha")
        with self.assertRaisesRegex(QualificationError, "V6 identity sha256d"):
            mixed_block_mutations._require_sha_identity(one_sha, frozen, "sha256d")

    def test_mixed_accounting_does_not_count_overlapping_families_or_unsent_results_as_commands(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work)
            stdin, stdout = (path / name for name in ("sent.jsonl", "seen.jsonl"))
            stdin.write_text('{"job":1}\n{"job":2}\n{"job":3}\n')
            stdout.write_text('{"request":{"job":1}}\n{"request":{"job":2}}\n')
            ledger = path / "provider.jsonl"
            ledger.write_text('{"event":"start","pid":11}\n{"event":"fault"}\n{"event":"start","pid":12}\n')
            native = Path(sys.executable).resolve()
            commands = [
                {"label": "refuse-second", "command": ["probe", "sha", "blake", "--continuation"],
                 "stdin": identity(stdin), "stdout": identity(stdout), "historyProvider": {"ledger": identity(ledger)}},
                {"label": "observed-native", "command": [str(native)]},
            ]
            accounting = gate._execution_accounting({"source": 2, "recovery": 2}, [{"executions": 3}],
                                                    commands, [], [], native)
            self.assertEqual(accounting["semanticFamilyHits"], 4)
            self.assertEqual(accounting["logicalCaseRows"], 1)
            self.assertEqual(accounting["directCommands"]["total"], 2)
            self.assertEqual(accounting["mixedSessionRequests"], {"sessions": 1, "submitted": 3, "observed": 2})
            self.assertEqual(accounting["recordedHistoryFaultProviderStarts"], 2)
            stdout.write_text('{"request":{"job":3}}\n')
            with self.assertRaisesRegex(QualificationError, "session stdout changed"):
                gate._execution_accounting({"source": 2, "recovery": 2}, [], commands, [], [], native)


if __name__ == "__main__":
    if len(sys.argv) >= 5 and sys.argv[1] == "--compiled":
        COMPILED = tuple(Path(arg).resolve(strict=True) for arg in sys.argv[2:5])
        del sys.argv[1:5]
        print("Compiled probe and primitive frames; mocked native, contextual, mutation and nested unittest boundaries.", flush=True)
    else:
        print("Mocked process boundaries; ordinary source and control consumers.", flush=True)
    unittest.main()
