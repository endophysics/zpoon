"""Consumer regressions using compact observations from the retained native run.

Set ZPOON_NOTE_TREE_ARCHIVE to the pinned linux-remediated.tar.gz
to include the relocated-capsule control.
"""
import copy
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

from historical_note_tree_qualification import check_native_lean, check_trace
from historical_note_tree_reference import compression_request
from note_tree_wire_controls import verify_exchange
from qualification import QualificationError

ARCHIVE_SHA = "4ed0b3981b5599f1e3d436dd03691d933cf860547fbf72e30564b34669abb4f1"
MANIFEST_SHA = "b294497b6a372ac2601277e730f26ada2a14dab8e58068fe0d47e6341ac53226"
JOBS = {4: 5, 18: 19, 20: 21, 22: 23, 24: 24, 26: 25, 32: 29, 34: 31}


def unpack(packed, tuples, job):
    observation = copy.deepcopy(packed)
    observation["trace"] = []
    for round_, index in enumerate(packed["trace"]):
        pool, phase, position, level, left, right, result = tuples[index]
        message = compression_request(
            31 - level, int.from_bytes(bytes.fromhex(left), "little"),
            int.from_bytes(bytes.fromhex(right), "little"), job=job, round=round_,
            candidate=f"{1:064x}", parent=f"{2:064x}", raw_sha256=f"{3:064x}",
            pool=pool, phase=phase, position=position)
        observation["trace"].append({"request": message, "replies": [{"request": copy.deepcopy(message), "result": result}]})
    return observation


def reframe(row, left, right):
    old = row["request"]
    message = compression_request(31 - old["level"], left, right, job=old["job"], round=old["round"],
                                  candidate=old["candidate"], parent=old["parent"], raw_sha256=old["rawSha256"],
                                  pool=old["pool"], phase=old["phase"], position=old["position"])
    row["request"] = message
    row["replies"][0]["request"] = copy.deepcopy(message)


class NoteTreeTraceRegressions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with gzip.open(ROOT / "fixtures/historical/note-tree-traces.json.gz", "rt", encoding="utf-8") as stream:
            cls.fixture = json.load(stream)

    def case(self, index, job=None):
        case = self.fixture["cases"][str(index)]
        return copy.deepcopy(case["request"]), unpack(case["observation"], self.fixture["tuples"],
                                                       job if job is not None else JOBS[index])

    def validate(self, request, observed, job, result=True):
        return check_trace(request, observed["trace"], job=job,
                           result=observed["result"] if result else None, label="regression")

    def test_retained_successes_and_parent_refusal(self):
        # Includes both pools, repeated leaves, multilevel carries, empty append,
        # last valid leaf and a full tree with no append.
        for index in (4, 18, 20, 22, 26, 32, 34):
            with self.subTest(case=index):
                request, observed = self.case(index)
                self.assertIsNone(self.validate(request, observed, JOBS[index]))
        request, observed = self.case(24)
        self.assertIsNone(self.validate(request, observed, JOBS[24], result=False))

    def test_four_original_poisons(self):
        request, clean = self.case(22)
        for kind, diagnostic in (("children", "schedule occurrence"), ("root", "schedule installed root differs"),
                                 ("detached", "schedule occurrence"), ("extra", "compression request schema")):
            with self.subTest(poison=kind):
                observed = copy.deepcopy(clean)
                trace = observed["trace"]
                if kind == "children":
                    reframe(trace[32], 42, 777)
                elif kind == "root":
                    trace[-1]["replies"][0]["result"] = "7b" + "00" * 31
                elif kind == "detached":
                    for row in trace[32:]:
                        reframe(row, 42, 777)
                        row["replies"][0]["result"] = "7b" + "00" * 31
                else:
                    trace[32]["request"]["extra"] = 1
                    trace[32]["replies"][0]["request"]["extra"] = 1
                with self.assertRaisesRegex(QualificationError, diagnostic):
                    self.validate(request, observed, JOBS[22])

    def test_same_count_foreign_observation_with_corrected_context(self):
        request, observed = self.case(4)
        _, donor = self.case(18, job=JOBS[4])
        # Both inputs append two leaves to the empty parent, and have identical
        # roles and round counts. Only the actual payload/causality differs.
        observed["trace"] = donor["trace"]
        with self.assertRaisesRegex(QualificationError, "schedule occurrence"):
            self.validate(request, observed, JOBS[4])

    def test_nested_schema_and_serialized_types(self):
        request, clean = self.case(22)
        for field, value in (("round", True), ("position", True), ("level", False)):
            with self.subTest(field=field):
                observed = copy.deepcopy(clean)
                row = observed["trace"][0]
                row["request"][field] = value
                row["replies"][0]["request"][field] = value
                with self.assertRaisesRegex(QualificationError, "compression request schema"):
                    self.validate(request, observed, JOBS[22])
        for where in ("row", "reply"):
            with self.subTest(where=where):
                observed = copy.deepcopy(clean)
                row = observed["trace"][0]
                (row if where == "row" else row["replies"][0])["extra"] = 1
                with self.assertRaisesRegex(QualificationError, "schema"):
                    self.validate(request, observed, JOBS[22])

    def test_native_lean_checks_causality_not_only_expected_result(self):
        request, observed = self.case(22, job=1)
        plan = [(request, "frozen", "result", copy.deepcopy(observed["result"]))]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "stdout.jsonl"
            def consume():
                path.write_text(json.dumps(observed) + "\n", encoding="utf-8")
                return check_native_lean(plan, path)
            self.assertEqual(len(consume()), 1)
            observed["trace"][-1]["replies"][0]["result"] = "7b" + "00" * 31
            with self.assertRaisesRegex(QualificationError, "schedule installed root differs"):
                consume()

    def test_native_lean_early_and_hashed_refusals(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "stdout.jsonl"
            for index, stage, diagnostic in ((23, "early", "parent count"),
                                              (24, "parent", "parentRoot")):
                with self.subTest(stage=stage):
                    request, observed = self.case(index, job=1)
                    path.write_text(json.dumps(observed) + "\n", encoding="utf-8")
                    planned = [(request, "refusal", stage, diagnostic)]
                    self.assertEqual(len(check_native_lean(planned, path)), 1)

    def test_hash_refusal_requires_actual_parent_root_disagreement(self):
        request, observed = self.case(24)
        honest, _ = self.case(22)
        request["parentRoot"] = honest["parentRoot"]
        with self.assertRaisesRegex(QualificationError, "schedule does not justify parentRoot refusal"):
            self.validate(request, observed, JOBS[24], result=False)

    def test_real_wire_restart_and_exceptional_zero(self):
        request = self.fixture["wire_request"]
        for fault, outcome in (("eof", "transportFailure/restart"), ("exceptional", "exceptional-zero")):
            with self.subTest(fault=fault):
                witness = self.fixture["wire"][fault]
                poisoned = unpack(witness["poisoned"], self.fixture["tuples"], 1)
                healthy = unpack(witness["healthy"], self.fixture["tuples"], 2)
                events = copy.deepcopy(witness["events"])
                expected = healthy["result"]
                self.assertEqual(verify_exchange(fault, request, poisoned, healthy, events, expected, check_trace), outcome)
                foreign = copy.deepcopy(events)
                foreign[1]["sent"]["message"] = "00" * 65
                foreign[1]["original"][0]["request"] = foreign[1]["sent"].copy()
                with self.assertRaisesRegex(QualificationError, "injection differs from final healthy round"):
                    verify_exchange(fault, request, poisoned, healthy, foreign, expected, check_trace)
                healthy["trace"][-1]["replies"][0]["result"] = "7b" + "00" * 31
                with self.assertRaisesRegex(QualificationError, "schedule installed root differs"):
                    verify_exchange(fault, request, poisoned, healthy, events, expected, check_trace)


class NoteTreePortableReplay(unittest.TestCase):
    def test_resealed_portable_packet_reaches_semantic_replay(self):
        archive = Path(os.environ["ZPOON_NOTE_TREE_ARCHIVE"])
        with archive.open("rb") as stream:
            self.assertEqual(hashlib.file_digest(stream, "sha256").hexdigest(), ARCHIVE_SHA)
        with tempfile.TemporaryDirectory() as directory:
            target = Path(directory)
            with tarfile.open(archive) as source:
                members = [m for m in source.getmembers() if m.name.startswith("normal-portable/")]
                source.extractall(target, members=members, filter="data")
            capsule = target / "normal-portable"
            manifest_path = capsule / "manifest.json"
            self.assertEqual(hashlib.sha256(manifest_path.read_bytes()).hexdigest(), MANIFEST_SHA)
            def cli(digest):
                return subprocess.run([sys.executable, str(ROOT / "tools/historical_review_capsule.py"),
                                       "verify-note-tree", str(capsule), "--expected-manifest-sha256", digest],
                                      text=True, capture_output=True, check=False)
            clean = cli(MANIFEST_SHA)
            self.assertEqual(clean.returncode, 0, clean.stderr)
            output = capsule / "component/native-lean.stdout.log"
            lines = output.read_text(encoding="utf-8").splitlines()
            row = json.loads(lines[22])
            row["trace"][-1]["replies"][0]["result"] = "7b" + "00" * 31
            lines[22] = json.dumps(row, separators=(",", ":"), sort_keys=True)
            output.write_text("\n".join(lines) + "\n", encoding="utf-8")
            def identity(path):
                data = path.read_bytes()
                return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
            binding_path = capsule / "component/bindings.json"
            bindings = json.loads(binding_path.read_bytes())
            launch, = (r for r in bindings["launches"] if r["label"] == "native-lean")
            launch["stdout"].update(identity(output))
            binding_path.write_text(json.dumps(bindings, separators=(",", ":"), sort_keys=True) + "\n")
            receipt_path = capsule / "component/receipt.json"
            receipt = json.loads(receipt_path.read_text())
            for path in (binding_path, output):
                descriptor, = (r for r in receipt["artifacts"] if r["path"].endswith("/" + path.name))
                descriptor.update(identity(path))
            receipt_path.write_text(json.dumps(receipt, separators=(",", ":"), sort_keys=True) + "\n")
            manifest = json.loads(manifest_path.read_text())
            for path in (binding_path, output, receipt_path):
                manifest["files"][f"component/{path.name}"].update(identity(path))
            manifest_path.write_text(json.dumps(manifest, separators=(",", ":"), sort_keys=True) + "\n")
            rejected = cli(identity(manifest_path)["sha256"])
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("schedule installed root differs", rejected.stderr)


def load_tests(loader, standard_tests, _pattern):
    # The ordinary catalog gate requires zero skips and does not ship the review archive.
    if os.environ.get("ZPOON_NOTE_TREE_ARCHIVE"):
        return standard_tests
    return loader.loadTestsFromTestCase(NoteTreeTraceRegressions)


if __name__ == "__main__":
    unittest.main()
