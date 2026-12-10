#!/usr/bin/env python3
"""Exercise durable capture with a protocol stub, never cryptographic verdicts."""
from contextlib import ExitStack, redirect_stderr
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
from shutil import copyfile, copytree
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import historical_mixed_block_commitments as gate
import historical_native_mutation
from observations import identity
import orchard_action_prepared as prepared
import orchard_action_witness
import qualification

_PROFILE = b"{}\n"
_PROFILE_SHA = sha256(_PROFILE).hexdigest()
_PIN = "noncryptographic-stub"
_RAW = b"\xaa"
_FACTS = {"id": "transport-only", "format": 5, "transactionIndex": 0,
          "source": {"txid": "stub-tx", "transactionSpan": [0, len(_RAW)]}}
_CANDIDATE = prepared._Candidate(_RAW, [], [{"blockHash": "aa", "parentHash": "parent",
                                            "rawSha256": sha256(_RAW).hexdigest()}])
_PEER = """
import hashlib,json,sys
lane, profile, pin, block = sys.argv[1:]
print('noncryptographic protocol stub', file=sys.stderr)
for line in sys.stdin:
    request = json.loads(line)
    command = request['command']
    if command == 'hello':
        reply = {'outcome':'ok','profileId':lane,'profileSha256':profile,'sourcePin':pin}
    elif command == 'project':
        raw = bytes.fromhex(request['rawBlock'])
        reply = {'outcome':'ok','block':{'hash':block,'parentHash':'parent',
                 'rawSize':len(raw),'rawSha256':hashlib.sha256(raw).hexdigest(),
                 'transactions':[{'hash':'stub-tx','version':5,'rawSize':len(raw)}]}}
    elif command == 'close':
        reply = {'outcome':'closed'}
    else:
        raise SystemExit('unexpected stub request')
    print(json.dumps({'schemaVersion':2, **reply}), flush=True)
    if command == 'close':
        break
"""


def _argv(block="aa"):
    return [sys.executable, "-B", "-c", _PEER, prepared.LANE, _PROFILE_SHA, _PIN, block]


def _reseal(output, key):
    path = output / prepared._MANIFEST
    report = json.loads(path.read_bytes())
    report["streams"][key].update(prepared._file_fields(identity(output / prepared._FILES[key])))
    path.write_text(json.dumps(report), encoding="utf-8")
    return prepared._file_fields(identity(path))


class PreparedCaptureTests(unittest.TestCase):
    def _fixture(self, root, output, partial, later_failure=False):
        profile = root / "profiles" / f"{prepared.LANE}.json"
        profile.parent.mkdir()
        profile.write_bytes(_PROFILE)
        prefix = root / "inputs/corpus/prefix.index.jsonl"
        prefix.parent.mkdir(parents=True)
        prefix.write_text("stub prefix\n", encoding="utf-8")
        stage = SimpleNamespace(runtime=root, corpus=prefix.parent)
        witness = identity(Path(sys.executable), executable=True)
        authority = {"executables": {"canopy": witness}, "profile": identity(profile), "zebraRevision": _PIN,
                     "contractSha256": "test-contract", "stageSourceSha256": "test-source", "sdkLock": {"sha256": "test-lock"}}
        report = {"cases": [{"case": name, "ordinal": 0} for name in prepared.DIRECT_IDS], "retainedCases": [],
                  "omissionControls": [{"case": "stub"}], "generatorSha256": "test-generator"}
        arguments = SimpleNamespace(action_primitives=None, partial_qualification=partial)

        def generate(_root, _out, _label, argv, _commands, *, timeout):
            fixture = Path(argv[1])
            fixture.mkdir(mode=0o700)
            with (fixture / "secret.witness.json").open("x", encoding="utf-8") as file:
                file.write("private fixture sentinel")

        def later(_root, _out, fixture, _primitive, *, mutant_root):
            self.assertTrue((fixture / "secret.witness.json").is_file())
            if later_failure:
                raise qualification.QualificationError("downstream replay failed")
            return ()

        # Stub fixture production and the Lean/proof inputs; use the actual
        # temporary owner, native logger, artifact collector and wire reader.
        with ExitStack() as stack:
            for module, name, substitute in (
                (gate, "run_process", generate), (orchard_action_witness, "run", lambda *_: report),
                (prepared, "_sealed", lambda *_: ([], authority)), (prepared, "_trials", lambda *_: []),
                (historical_native_mutation, "_provider_argv", lambda *_: _argv()),
                (gate.action_relation, "run", later),
            ):
                stack.enter_context(patch.object(module, name, substitute))
            return gate._action_fixture_evidence(root, output, arguments, stage, witness, prefix.parent, None, [])

    def _check_retained(self, output, artifacts):
        self.assertEqual(list(output.glob("known-action-*")), [])
        self.assertEqual(list(output.rglob("*.witness.json")), [])
        by_name = {Path(item["path"]).name: item for item in artifacts}
        self.assertEqual(set(by_name), {prepared._MANIFEST, *prepared._FILES.values()})
        for item in by_name.values():
            self.assertEqual(identity(Path(item["path"])), item)
        folder = output / prepared.FAMILY
        manifest, replay = prepared._open_capture(folder, prepared._file_fields(by_name[prepared._MANIFEST]))
        prepared._hello(replay, _PROFILE_SHA, _PIN)
        replay.close(manifest)
        self.assertEqual((folder / prepared._FILES["stderr"]).read_bytes(), b"noncryptographic protocol stub\n")

    def test_public_capture_survives_private_fixture_cleanup(self):
        with TemporaryDirectory() as work:
            root = Path(work)
            output = root / "qualification"
            output.mkdir()
            partial = qualification.PartialQualification()
            _, captured, _ = self._fixture(root, output, partial)
            self._check_retained(output, partial.artifacts)
            self.assertEqual(captured.seal, prepared._file_fields(identity(captured.output / prepared._MANIFEST)))

    def test_later_failure_retains_the_closed_public_capture(self):
        with TemporaryDirectory() as work:
            root = Path(work)
            output = root / "qualification"

            def component(root, output, args):
                partial = args.partial_qualification
                partial.report = lambda: {"completed": []}
                return self._fixture(root, output, partial, later_failure=True)

            def arguments(parser):
                parser.set_defaults(root=root, output=output, gate=gate.GATE, run_component=component)

            with (patch.object(qualification, "command_arguments", arguments), patch.object(sys, "argv", ["qualification"]),
                  redirect_stderr(StringIO())):
                self.assertEqual(qualification.main(), 1)
            receipt = json.loads((output / "receipt.json").read_bytes())
            self.assertEqual((receipt["status"], receipt["failure"], receipt["families"]),
                             ("failed", "downstream replay failed", {}))
            self._check_retained(output, receipt["artifacts"])

    def _record(self, root, name, block="aa"):
        path = root / name

        def exercise(peer):
            prepared._hello(peer, _PROFILE_SHA, _PIN)
            peer.call({**prepared._SCHEMA, "command": "project", "rawBlock": _RAW.hex()})

        return path, prepared._record(root, path, _argv(block), {}, [], exercise)

    def _replay(self, path, seal):
        invocation, replay = prepared._open_capture(path, seal)
        prepared._hello(replay, _PROFILE_SHA, _PIN)
        prepared._project(replay, _CANDIDATE, _FACTS)
        replay.close(invocation)

    def test_missing_truncated_changed_and_summary_only_streams_are_refused(self):
        with TemporaryDirectory() as work:
            root = Path(work)
            captured, seal = self._record(root, "recorded")
            self._replay(captured, seal)
            for name in ("missing", "truncated", "changed", "summary-only", "rehashed-truncation", "rehashed-index"):
                with self.subTest(name=name):
                    trial = root / name
                    copytree(captured, trial)
                    wanted = seal
                    stdout = trial / prepared._FILES["stdout"]
                    if name in ("missing", "summary-only"):
                        (trial / prepared._FILES["stdin"]).unlink()
                        if name == "summary-only":
                            stdout.unlink()
                        diagnostic = "missing regular file:.*stdin"
                    elif name == "rehashed-index":
                        index = trial / prepared._FILES["frames"]
                        frames = [json.loads(line) for line in index.read_text().splitlines()]
                        frames[2]["offset"] -= 1
                        index.write_text("".join(json.dumps(frame) + "\n" for frame in frames), encoding="utf-8")
                        wanted = _reseal(trial, "frames")
                        diagnostic = "non-contiguous frame"
                    elif name in ("truncated", "rehashed-truncation"):
                        stdout.write_bytes(stdout.read_bytes()[:-1])
                        diagnostic = "capture file.*stdout.*bytes"
                        if name == "rehashed-truncation":
                            wanted = _reseal(trial, "stdout")
                            diagnostic = "complete protocol streams"
                    else:
                        data = stdout.read_bytes().replace(b'"aa"', b'"bb"', 1)
                        self.assertNotEqual(data, stdout.read_bytes())
                        stdout.write_bytes(data)
                        diagnostic = "capture file.*stdout.*sha256"
                    with self.assertRaisesRegex(ValueError, diagnostic):
                        self._replay(trial, wanted)

    def test_different_session_cannot_replace_the_original(self):
        with TemporaryDirectory() as work:
            root = Path(work)
            original, seal = self._record(root, "original")
            donor, _ = self._record(root, "donor", "bb")
            self._replay(original, seal)
            for name in prepared._FILES.values():
                copyfile(donor / name, original / name)
            with self.assertRaisesRegex(qualification.QualificationError, "capture file.*stdout.*sha256"):
                self._replay(original, seal)

    def test_omission_misattribution_is_refused_without_native_executions(self):
        # Protocol stubs only: freeze production-shaped rows and perturb one
        # binding per control. No native execution occurs here.
        from orchard_action_omission import (
            CONTROLS as OMISSION_CONTROLS, OMITTED_TIER, RETAINED_TIER, FAMILY as OMISSION_FAMILY,
            _misattribution_controls, _weak_checker_detector,
        )

        def row(index, *, tier, ok, corrupted, omitted, operator):
            return {"id": f"omission/{operator}/{prepared.CASE_IDS[index]}",
                    "families": [OMISSION_FAMILY], "receiptLevel": tier, "executions": 1,
                    "operator": operator, "omittedSlot": omitted, "corruptedOrdinal": corrupted,
                    "pool": "orchard", "height": 422 + index, "transactionIndex": index % 2,
                    "programSha256": {"omission-baseline": "baseline-sha", f"omission-mutant-{operator}": "mutant-sha"},
                    "negativeBlockSha256": f"{index:064x}",
                    "baselineOutcome": {"ok": False, "code": "orchard"},
                    "mutantOutcome": {"ok": ok, "code": "ok" if ok else "orchard"},
                    "mutantActionInputSha256": f"{index + 1:064x}",
                    "independentSignatures": {"proofVerified": True, "bindingVerified": True}}

        complete = []
        # Operator "first": one executed row per case; the frozen corrupted
        # ordinal decides accept (slot 0) or reject (slot 1).
        for case_index in range(len(prepared.CASE_IDS)):
            corrupted = case_index % 2
            complete.append(row(case_index, tier=OMITTED_TIER if corrupted == 0 else RETAINED_TIER,
                                ok=corrupted == 0, corrupted=corrupted, omitted=0, operator="first"))
        # Operator "final" over the four multi-Action cases: slot-1 corruption
        # is its omitted-check cell; the slot-0 sibling demonstrates retention.
        for case_index in range(4):
            complete.append(row(case_index, tier=OMITTED_TIER, ok=True, corrupted=1, omitted=1, operator="final"))
        self.assertEqual(len(complete), 14)
        self.assertEqual(sum(1 for r in complete if r["receiptLevel"] == OMITTED_TIER), 9)
        self.assertEqual(sum(1 for r in complete if r["receiptLevel"] == RETAINED_TIER), 5)
        self.assertEqual(len({r["id"] for r in complete}), len(complete))
        programs = {"baseline": "baseline-sha", "mutant": "mutant-sha"}
        controls = _misattribution_controls(complete, programs)
        self.assertEqual({row["case"] for row in controls[:7]}, set((
            "wrong-pool", "wrong-corrupted-ordinal", "wrong-omitted-slot", "wrong-tier-renamed-refusal",
            "wrong-accepted-tier", "wrong-program", "wrong-operator")))
        self.assertEqual({row["case"] for row in controls[7:]}, {"duplicate", "missing"})
        self.assertTrue(all(row["rejected"] for row in controls))
        self.assertTrue(all(row["tier"] == "evidence-consumer" for row in controls[:7]))
        self.assertTrue(all(row["tier"] == "inventory" for row in controls[7:]))
        weak = _weak_checker_detector(complete)
        self.assertTrue(all(item["mutationPassedWeakChecker"] for item in weak))
        families = {OMISSION_FAMILY: len(complete), OMISSION_CONTROLS: len(controls) + len(weak)}

    def test_omission_inventory_rejects_duplicates_and_missing_ids(self):
        from orchard_action_omission import OMITTED_TIER, _omission_inventory

        def rows(count):
            return [{"id": f"omission/{name}", "receiptLevel": OMITTED_TIER, "omittedSlot": 0,
                     "operator": "first", "corruptedOrdinal": 0}
                    for index, name in enumerate(prepared.CASE_IDS[:count])]

        complete = rows(len(prepared.CASE_IDS))
        _omission_inventory(complete, {row["id"]: row for row in complete})  # unchanged useful positive
        for change, diagnostic in ((rows(len(prepared.CASE_IDS) - 1), r"omission case inventory.*length differs \(9"),
                                   ([*rows(len(prepared.CASE_IDS)), rows(1)[0]],
                                    r"omission case inventory.*length differs \(11"),
                                   ([{**complete[0], "omittedSlot": 9}, *complete[1:]],
                                    r"frozen omission binding\.omittedSlot")):
            with self.assertRaisesRegex(qualification.QualificationError, diagnostic):
                _omission_inventory(change, {row["id"]: row for row in complete})

    def test_same_count_resealed_foreign_exchange_is_refused(self):
        with TemporaryDirectory() as work:
            root = Path(work)
            original, seal = self._record(root, "original")
            donor, donor_seal = self._record(root, "donor", "bb")
            self._replay(original, seal)
            first, _ = prepared._open_capture(original, seal)
            second, _ = prepared._open_capture(donor, donor_seal)
            self.assertEqual(first["replies"], second["replies"])
            # Even a complete, self-consistent session fails the frozen
            # projection expectation when its observed source is foreign.
            with self.assertRaisesRegex(qualification.QualificationError, "original projection.hash"):
                self._replay(donor, donor_seal)


if __name__ == "__main__":
    unittest.main()
