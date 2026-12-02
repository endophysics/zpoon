"""Python consumer regressions; the native gate separately executes the real worker."""
from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import historical_v5_digests as gate
from observations import identity
from qualification import QualificationError
import zip244_cases as fixtures
import zip244_fault_backend as backend
import zip244_transport_controls as transport

BACKEND = ROOT / "tools/zip244_fault_backend.py"
FAULT = "ZPOON_ZIP244_TRANSPORT_FAULT"


def backend_replies(requests: list, env: dict) -> list:
    stdout = StringIO()
    with patch.dict(os.environ, env, clear=True), patch.object(sys, "stdin", StringIO(json.dumps(requests))), redirect_stdout(stdout):
        backend.main()
    return json.loads(stdout.getvalue())


def observation(request: dict, expected: dict, env: dict | None) -> dict:
    """Replay source-bound batches through the actual provider, not the consumer's fault oracle."""
    if env is None:
        return {**gate._refused(request, "lean-staged", ("resource", "input-limit")), "layers": []}
    tree = expected["tree"]
    rounds = gate._layers(tree, request)
    observed = []
    digests = {}
    for number, batch in enumerate(rounds):
        requests = batch["requests"]
        if number == len(rounds) - 1:
            requests = [{**requests[0], "input": "".join(digests[child["stage"]] for child in tree["children"])}]
        replies = backend_replies(requests, env)
        observed.append({"requests": requests, "replies": replies})
        code = None
        if len(replies) != len(requests):
            code = "wrong-cardinality"
        elif [{key: value for key, value in reply.items() if key != "digest"} for reply in replies] != requests:
            code = "request-mismatch"
        elif any(len(reply["digest"]) != 64 for reply in replies):
            code = "digest-width"
        if code:
            return {**gate._refused(request, "lean-staged", ("transport", code)), "layers": observed}
        digests.update((reply["stage"], reply["digest"]) for reply in replies)
    return {"request": request, "provider": "lean-staged", "status": "ok", "source": expected["source"],
            "classification": expected["classification"], "tree": gate._shape(tree),
            "digest": digests[tree["stage"]], "layers": observed}


class TransportControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.cases = {
            case["id"]: {**case, "request": {**case["request"], "job": job}}
            for job, case in enumerate(fixtures.qualification_cases(ROOT))
            if case["id"] in ("zip244-mode-nonzero-sighash-all", "zip244-literal-00-sighash-all")
        }
        cls.expected = {label: gate._reference(case) for label, case in cls.cases.items()}
        with tempfile.TemporaryDirectory() as output:
            cls.commands = []
            cls.controls = cls.campaign(Path(output), cls.commands)

    @classmethod
    def replay(cls, root, output, label, argv, requests, commands, artifacts, *, env=None):
        returned = []
        for request in requests:
            source = "zip244-literal-00-sighash-all" if request["id"] == "transport-replay-same-original" else request["id"]
            returned.append(observation(request, cls.expected[source], env))
        stdin = output / f"{label}.requests.jsonl"
        stdout = output / f"{label}.stdout.log"
        stderr = output / f"{label}.stderr.log"
        stdin.write_text("".join(json.dumps(row) + "\n" for row in requests))
        stdout.write_text("".join(json.dumps(row) + "\n" for row in returned))
        stderr.touch()
        commands.append({"label": label, "exitCode": 0, "executions": len(returned),
                         "stdin": identity(stdin), "stdout": identity(stdout), "stderr": identity(stderr)})
        return returned

    @classmethod
    def campaign(cls, output: Path, commands: list) -> list:
        with patch.object(gate, "_jsonl", cls.replay), patch.dict(os.environ, {FAULT: "truthful"}):
            return gate._transport_campaign(ROOT, output, BACKEND, BACKEND, cls.cases, cls.expected, commands, [])

    def sample(self, identifier: str) -> tuple:
        control = next(row for row in transport.MANDATORY_CONTROLS if row.id == identifier)
        source = ("zip244-mode-nonzero-sighash-all" if control.target.layer == 0 else "zip244-literal-00-sighash-all")
        request = self.cases[source]["request"]
        expected = self.expected[source]
        return control, request, expected, gate._layers(expected["tree"], request)

    def test_complete_campaign_pairs_obligations_to_invocations(self) -> None:
        by_id = {row["id"]: row for row in self.controls}
        self.assertEqual((len(by_id), len(self.commands)), (27, 25))
        leaf = by_id["wrong-width"]
        self.assertEqual(leaf["outcome"], {"kind": "transport", "code": "digest-width"})
        self.assertEqual(len(bytes.fromhex(leaf["poisonedReplies"][0]["digest"])), 31)
        self.assertIs(leaf["noDependentDispatch"], True)
        self.assertEqual(by_id["exact-echo-wrong-digest"]["intendedPath"], ".layers[0].replies[0].digest")
        self.assertEqual(by_id["intermediate-exact-echo-wrong-digest"]["intendedPath"], ".layers[1].replies[3].digest")
        self.assertEqual(by_id["staged-positive-multilayer"]["outcome"], "independent-comparison-agrees")
        primitive = [row for row in by_id.values() if row["command"] == "primitive-parameters"]
        self.assertEqual(len({row["distinguishedFrom"] for row in primitive}), 3)

    def test_gate_rejects_omitted_original_campaign_after_later_checks(self) -> None:
        commands = []
        with tempfile.TemporaryDirectory() as output, patch.object(transport, "run_original", return_value=[]):
            with self.assertRaisesRegex(QualificationError, r"transport obligations differ: missing=.*'message-budget'.*'wrong-width'"):
                self.campaign(Path(output), commands)
        self.assertEqual(len(commands), 10)
        self.assertEqual(commands[0]["label"], "transport-staged-truthful")
        self.assertEqual(commands[-1]["label"], "transport-final-exact-echo-wrong-digest")

    def test_one_leaf_or_primitive_obligation_cannot_disappear(self) -> None:
        for plan, identifier in (("_LEAF", "wrong-width"), ("_PRIMITIVES", "display-order")):
            with self.subTest(identifier=identifier), tempfile.TemporaryDirectory() as output:
                reduced = tuple(row for row in getattr(transport, plan) if row.id != identifier)
                with patch.object(transport, plan, reduced), self.assertRaisesRegex(
                        QualificationError, rf"missing=\['{identifier}'\], duplicate=\[\], unexpected=\[\]"):
                    self.campaign(Path(output), [])

    def test_duplicate_and_count_preserving_substitution_are_rejected(self) -> None:
        controls = [row for row in self.controls if row["id"] != "wrong-width"]
        job = next(row for row in controls if row["id"] == "job")
        for replacement, diagnostic in ((job, r"duplicate=\['job'\]"),
                                        ({**job, "id": "unreviewed"}, r"unexpected=\['unreviewed'\]")):
            with self.subTest(replacement=replacement["id"]), self.assertRaisesRegex(
                    QualificationError, r"missing=\['wrong-width'\].*" + diagnostic):
                transport.validate_coverage([*controls, replacement], self.commands)

    def test_id_does_not_cover_foreign_selector_outcome_or_command(self) -> None:
        for field, value in (("target", {"layer": 0, "ordinal": 1, "stage": "v5Header"}),
                             ("outcome", {"kind": "protocol", "code": "request-mismatch"}),
                             ("command", "transport-index")):
            records = [{**row, field: value} if row["id"] == "job" else row for row in self.controls]
            with self.subTest(field=field), self.assertRaisesRegex(QualificationError, rf"job\.transport-obligation\.{field}"):
                transport.validate_coverage(records, self.commands)

    def test_missing_command_is_not_completion(self) -> None:
        commands = [step for step in self.commands if step["label"] != "primitive-parameters"]
        with self.assertRaisesRegex(QualificationError, r"transport command evidence differs: missing=\['primitive-parameters'\]"):
            transport.validate_coverage(self.controls, commands)

    def test_job_trace_cannot_earn_other_same_code_credits(self) -> None:
        job, request, expected, layers = self.sample("job")
        trace = observation(request, expected, {FAULT: "job"})
        transport._check_association(job, request, trace, layers, None)
        for identifier in ("occurrence", "request", "index", "stage", "personalization", "input", "reordered", "duplicate"):
            control, _, _, _ = self.sample(identifier)
            with self.subTest(identifier=identifier), self.assertRaisesRegex(
                    QualificationError, rf"{identifier}\.fault-evidence\.layers\[0\]\.replies"):
                transport._check_association(control, request, trace, layers, None)

    def test_earlier_sibling_cannot_mask_targeted_association(self) -> None:
        identifier = "intermediate-wrong-association"
        control, request, expected, layers = self.sample(identifier)
        trace = observation(request, expected, {
            FAULT: "wrong-association", "ZPOON_ZIP244_TRANSPORT_STAGE": "v5Orchard", "ZPOON_ZIP244_TRANSPORT_ORDINAL": "3",
        })
        transport._check_association(control, request, trace, layers, None)
        for layer in (0, 1):
            masked = deepcopy(trace)
            masked["layers"][layer]["replies"][0]["job"] += 1
            with self.subTest(layer=layer), self.assertRaisesRegex(
                    QualificationError, rf"{identifier}\.fault-evidence\.layers\[{layer}\]\.replies\[0\]\.job"):
                transport._check_association(control, request, masked, layers, None)
        with self.assertRaisesRegex(QualificationError, "fault-evidence must end at the poisoned layer"):
            transport._check_association(control, request, {**trace, "layers": trace["layers"] + layers[2:3]}, layers, None)

    def test_exact_echo_must_isolate_one_false_digest(self) -> None:
        control, request, expected, layers = self.sample("exact-echo-wrong-digest")
        trace = observation(request, expected, {FAULT: "exact-echo-wrong-digest"})
        transport._check_false_digest(control, request, trace, expected, layers, gate.compare_lean)
        for layer, ordinal in ((0, 1), (len(trace["layers"]) - 1, 0)):
            corrupted = deepcopy(trace)
            reply = corrupted["layers"][layer]["replies"][ordinal]
            reply["digest"] = bytes(digit ^ 1 for digit in bytes.fromhex(reply["digest"])).hex()
            with self.assertRaisesRegex(QualificationError, re.escape(".layers[0].replies[0].digest")):
                gate.compare_lean(request, corrupted, expected)
            with self.subTest(layer=layer), self.assertRaisesRegex(
                    QualificationError, rf"fault-evidence:.*\.layers\[{layer}\]\.replies\[{ordinal}\]\.digest"):
                transport._check_false_digest(control, request, corrupted, expected, layers, gate.compare_lean)


if __name__ == "__main__":
    unittest.main()
