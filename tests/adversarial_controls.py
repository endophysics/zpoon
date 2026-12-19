"""Selected work and decoded component transport are semantic evidence, not labels."""
from __future__ import annotations

import copy
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from itertools import repeat
import json
import os
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import catalog
from historical_mutation import apply_edit, classify_error, Edit, InvalidMutation
from historical_adversarial import command, settings
from historical_cases import campaign_requirements, planned_inventory, received, require_inventory, select_cases
from integrity import read_contract
import transition_cases
from qualification import ProcessSupervisionError, QualificationError, run_process
from qualification_concurrency import mutation_jobs, ordered_mutation_map


_PAIRED_CHILD = """
from pathlib import Path
import sys
import time

work, name = Path(sys.argv[1]), sys.argv[2]
(work / f"{name}.started").touch()
other = "second.recorded" if name == "first" else "first.started"
deadline = time.monotonic() + 5
while not (work / other).is_file():
    if time.monotonic() >= deadline:
        raise SystemExit(f"{name} never saw {other}")
    time.sleep(0.01)
print(name)
"""


def _supervised_mutation_probe(work: Path, name: str) -> dict:
    rows = []
    run_process(ROOT, work, name, [sys.executable, "-B", "-c", _PAIRED_CHILD, str(work), name],
                rows, timeout=8, resource_limit=(1024**3, 1))
    (work / f"{name}.recorded").touch()
    return rows[0]


def _wait_for(marker: Path) -> None:
    deadline = time.monotonic() + 8
    while not marker.exists():
        if time.monotonic() >= deadline:
            raise AssertionError(f"missing worker marker: {marker}")
        time.sleep(0.01)


def _monitor_refusal_probe(work: Path, role: str) -> None:
    pid = os.getpid()
    (work / f"{role}.pid").write_text(str(pid))
    if role == "sibling":
        _wait_for(work / "stopped")
        (work / "sibling.done").touch()
        return

    children = Path(f"/proc/{pid}/task/{pid}/children")
    read_text = Path.read_text

    def read(path, *args, **kwargs):
        if path != children:
            return read_text(path, *args, **kwargs)
        _wait_for(work / "child.ready")
        if role == "parallel":
            _wait_for(work / "sibling.pid")
        raise PermissionError("deliberate children denial")

    child = ("import os, pathlib, sys, time; print(os.getpid(), flush=True); "
             "pathlib.Path(sys.argv[1]).touch(); time.sleep(30)")
    try:
        # Exercise the actual run_path monitor even on non-Linux development hosts.
        with patch.object(sys, "platform", "linux"), patch.object(Path, "read_text", read):
            run_process(ROOT, work, "denied", [sys.executable, "-B", "-c", child, str(work / "child.ready")],
                        [], timeout=10, resource_limit=(1024**3, 1), check=False)
    finally:
        (work / "stopped").touch()


class AdversarialControls(unittest.TestCase):
    def test_edit_cannot_escape_into_an_attributed_or_meta_declaration(self):
        edit = Edit('Probe.lean', 'def f ', '23', '25')
        for modifier in ('@[expose] public ', 'private meta ', 'public unsafe ', '@[no_expose] '):
            with self.subTest(modifier=modifier), self.assertRaises(InvalidMutation):
                apply_edit(f'module\npublic def f := 10\n{modifier}def g := 23\n', edit)

    def test_same_verdict_does_not_hide_changed_decoded_input(self):
        name = "transparent-output-index-over-unspendable"
        cases = select_cases(seed=17717, generated=0, case_id=name)
        original = {"id": name, "decoded": cases[name]["decodedInput"], "observed": cases[name]["expected"]}
        profile = {"sha256": "selected-profile"}
        report = {"schemaVersion": 1, "profileSha256": profile["sha256"], "observations": [original]}
        received(report, cases, profile)
        trial = copy.deepcopy(report)
        trial["observations"][0]["decoded"]["transaction"]["outputs"][1]["script"] = [0x51]
        with self.assertRaisesRegex(QualificationError, "changed decoded input"):
            received(trial, cases, profile)

    def test_changed_operator_commitment_refuses_to_run(self):
        selected = json.loads((ROOT / "profiles/execution.json").read_text())
        with tempfile.TemporaryDirectory(prefix="zpoon-adversarial-test-") as work:
            root = Path(work)
            path = root / "profiles" / "execution.json"
            path.parent.mkdir()
            path.write_text(json.dumps(selected))
            settings(root, "mandatory")
            selected["adversarial"]["operatorSetSha256"] = "0" * 64
            path.write_text(json.dumps(selected))
            with self.assertRaisesRegex(QualificationError, "operator inventory changed"):
                settings(root, "mandatory")

    def test_omitted_required_positive_blocks_fast_command_before_build(self):
        name = "upgrade-context-before-nu6"
        original = transition_cases.iter_cases

        def omitted(**options):
            return (case for case in original(**options) if case["id"] != name)

        digest = read_contract(ROOT / "requirements/current-contract.json")["digest"]
        with tempfile.TemporaryDirectory(prefix="zpoon-adversarial-test-") as work:
            target = Path(work) / "missing"
            with patch.object(transition_cases, "iter_cases", omitted), \
                    redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                result = command(ROOT, target, digest=digest, tier="fast")
            self.assertEqual(result["status"], "failed")
            self.assertIn(f"missing=['{name}']", result["failure"]["diagnostic"])
            self.assertFalse((target / "experiments").exists())
            self.assertTrue((target / "adversarial.json").is_file())

    def test_unreviewed_fast_operator_removal_cannot_redefine_the_gate(self):
        digest = read_contract(ROOT / "requirements/current-contract.json")["digest"]
        changed = catalog.load(ROOT)
        campaign, = [row["neutral_campaign"] for row in changed["scenarios"] if row["id"] == catalog.ADVERSARIAL_SCENARIO]
        campaign["fast_operators"].remove("receipt-ignore-rawsha256")
        with tempfile.TemporaryDirectory(prefix="zpoon-adversarial-test-") as work:
            target = Path(work) / "unreviewed"
            with patch.object(catalog, "load", return_value=changed), \
                    redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                result = command(ROOT, target, digest=digest, tier="fast")
            self.assertEqual(result["status"], "failed")
            self.assertIn("neutral campaign inventory differs from the selected contract", result["failure"]["diagnostic"])
            self.assertFalse((target / "experiments").exists())

    def test_same_count_substitution_and_generated_shortfall_fail(self):
        seed, generated = 17717, 2
        requirements = campaign_requirements(ROOT)
        planned = planned_inventory(select_cases(seed=seed, generated=generated))
        require_inventory(requirements, planned, seed=seed, generated=generated)
        altered = [
            {**row, "id": "unrelated-preserves-aggregate-count"} if row["id"] == "upgrade-context-before-nu6" else row
            for row in planned
        ]
        with self.assertRaisesRegex(QualificationError, "missing=.*upgrade-context-before-nu6.*unexpected=.*unrelated"):
            require_inventory(requirements, altered, seed=seed, generated=generated)
        index = next(index for index, row in enumerate(planned) if row["domain"] == "funding" and row["generator"])
        with self.assertRaisesRegex(QualificationError, "funding/funding-multiset-v1"):
            require_inventory(requirements, planned[:index] + planned[index + 1:], seed=seed, generated=generated)
        families = [row for row in planned if row["domain"] == "transition" and row["generator"]]
        missing = next(row for row in families if row["generator"]["name"] == "nullifier-ironwood-lcg-v1")
        substitute = next(row for row in families if row["generator"]["name"] == "transition-cases-lcg-v1")
        replacement = {**substitute, "id": "unrelated-generated-case",
                       "generator": {**substitute["generator"], "ordinal": 99}}
        # A second family in the same domain cannot make up this first family's missing work.
        with self.assertRaisesRegex(QualificationError, "transition/nullifier-ironwood-lcg-v1"):
            require_inventory(requirements, [replacement if row is missing else row for row in planned],
                              seed=seed, generated=generated)

    def test_parallel_mutations_preserve_receipt_order_and_resource_scope(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-parallel-controls-") as work, \
                patch.dict(os.environ, {"ZPOON_QUALIFICATION_JOBS": "2"}):
            rows = ordered_mutation_map(_supervised_mutation_probe, repeat(Path(work)),
                                        ("first", "second"), jobs=mutation_jobs())
            self.assertEqual([row["label"] for row in rows], ["first", "second"])
            for row in rows:
                self.assertEqual(Path(row["stdout"]["path"]).read_text().strip(), row["label"])
            if sys.platform == "linux":
                self.assertEqual(rows[0]["sampledProcesses"], 1)

    def test_monitor_refusal_survives_serial_and_spawned_workers(self):
        for jobs, roles in ((1, ("serial",)), (2, ("parallel", "sibling"))):
            with self.subTest(jobs=jobs), tempfile.TemporaryDirectory() as directory:
                work = Path(directory)
                with self.assertRaises(ProcessSupervisionError) as caught:
                    ordered_mutation_map(_monitor_refusal_probe, repeat(work), roles, jobs=jobs)
                pid = int((work / f"{roles[0]}.pid").read_text())
                self.assertEqual(str(caught.exception),
                                 f"denied: supervision failed: cannot read owned-child enumeration "
                                 f"/proc/{pid}/task/{pid}/children: deliberate children denial; "
                                 "use a Linux host with the readable procfs task children interface")
                self.assertEqual(classify_error(caught.exception), "infrastructure-failure-or-timeout")
                with self.assertRaises(ProcessLookupError):
                    os.kill(int((work / "denied.stdout.log").read_text()), 0)
                if jobs == 1:
                    self.assertEqual(pid, os.getpid())
                else:
                    self.assertTrue((work / "sibling.done").is_file())
                    sibling = int((work / "sibling.pid").read_text())
                    self.assertNotEqual(pid, sibling)
                    for worker in (pid, sibling):
                        with self.assertRaises(ProcessLookupError):
                            os.kill(worker, 0)

    def test_bad_mutation_job_setting_is_refused(self):
        with patch.dict(os.environ, {"ZPOON_QUALIFICATION_JOBS": "0"}), \
                self.assertRaisesRegex(ValueError, "must be 1 or 2"):
            mutation_jobs()


if __name__ == "__main__":
    unittest.main()
