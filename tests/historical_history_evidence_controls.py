#!/usr/bin/env python3
"""Synthetic omission/substitution controls for the historical evidence consumer."""
from copy import deepcopy
from dataclasses import replace
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from historical_history_evidence import (MODE, Witness, _bound_jobs, _check_commitment, _check_stage,
                                         _require_cases, _root_calls, check_history_backend)
from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, HistoryNode
from observations import identity

OLD = HistoryEpoch(2, 0x5437f330)
NEW = HistoryEpoch(3, 0x37a5165b)
NU7 = HistoryEpoch(3, 0x77190ad9)
CONTEXT = {"height": 420, "blockHash": "01" * 32, "parentHash": "02" * 32,
           "rawSha256": "03" * 32, "profileSha256": "04" * 32}
BACKEND = "/isolated/components/blake2b256-batch"
JOB = 173


def _leaf(epoch, ordinal, *, ironwood_count=0):
    root = tuple(bytes([17 * k + ordinal]) * 32 for k in range(epoch.format))
    header = ordinal.to_bytes(4, "little") + bytes.fromhex("ffff0720")
    counts = (0,) * (epoch.format - 1) + (ironwood_count,)
    return HistoryNode(bytes([ordinal]) * 32, ordinal, ordinal, header, header, root, root, 22, counts)


def _round(call):
    request = {"job": JOB, "occurrence": call.phase, "stage": call.role,
               "index": call.start * 2**32 + call.leaves, "input": call.message.hex(),
               "personalization": (b"ZcashHistory" + call.epoch.branch.to_bytes(4, "little")).hex()}
    return {"format": call.epoch.format, "branchId": call.epoch.branch, "request": request,
            "replies": [{**request, "digest": call.epoch.digest(call.message).hex()}]}


def _response(calls):
    return {"outcome": "accepted", "height": CONTEXT["height"], "blockHash": CONTEXT["blockHash"],
            "historyStage": {**CONTEXT, "mode": MODE, "backend": BACKEND, "job": JOB,
                             "rounds": [_round(call) for call in calls]}}


class StageEvidenceControls(unittest.TestCase):
    def setUp(self):
        parent = HistoryFrontier(OLD)
        for ordinal in (3, 4, 5):
            parent = parent.append(_leaf(OLD, ordinal))
        next_ = HistoryFrontier(NEW).append(_leaf(NEW, 6, ironwood_count=2))
        self.calls = [*_root_calls(parent, 0), *_root_calls(next_, 1)]
        self.response = _response(self.calls)
        self.assertEqual(self.check(self.response), JOB)

    def check(self, response):
        return _check_stage(CONTEXT, response, deepcopy(response), self.calls, BACKEND, JOB - 1)

    def test_finalize_omission_and_substitution(self):
        with self.assertRaisesRegex(ValueError, "omitted staged history"):
            self.check({key: value for key, value in self.response.items() if key != "historyStage"})
        with self.assertRaisesRegex(ValueError, "retained accepted finalize frame"):
            _check_stage(CONTEXT, self.response, self.response | {"height": 419}, self.calls, BACKEND, JOB - 1)

    def test_same_total_rounds_wrong_branch_or_preimage(self):
        parent = self.calls[0]
        wrong_epoch = replace(parent, epoch=HistoryEpoch(2, NEW.branch))
        with self.assertRaisesRegex(ValueError, "epoch.*preimage"):
            self.check(_response([wrong_epoch, *self.calls[1:]]))
        # Last byte is the single-byte CompactSize Ironwood transaction count.
        last = self.calls[-1]
        wrong_count = replace(last, message=last.message[:-1] + b"\x03")
        with self.assertRaisesRegex(ValueError, "source-derived preimage"):
            self.check(_response([*self.calls[:-1], wrong_count]))
        with self.assertRaisesRegex(ValueError, "phase.*preimage"):
            self.check(_response(list(reversed(self.calls))))

    def test_stale_identity_and_exact_echo_wrong_digest(self):
        for key, value in (("backend", "/older/backend"), ("profileSha256", "05" * 32),
                           ("rawSha256", "06" * 32), ("job", JOB - 1)):
            changed = deepcopy(self.response)
            changed["historyStage"][key] = value
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "foreign or stale"):
                self.check(changed)
        changed = deepcopy(self.response)
        changed["historyStage"]["rounds"][0]["replies"][0]["digest"] = "00" * 32
        with self.assertRaisesRegex(ValueError, "independent BLAKE2b"):
            self.check(changed)

    def test_native_backend_identity_must_close(self):
        executable = identity(Path(sys.executable), executable=True)
        expected = {key: executable[key] for key in ("bytes", "sha256")}
        with TemporaryDirectory() as directory:
            path = Path(directory)
            for name in ("identities.json", "identities-after.json"):
                (path / name).write_text(json.dumps({"binaries": {"historyBlake2b": expected}}))
            check_history_backend(path, executable)
            for foreign in ({}, {"historyBlake2b": expected | {"sha256": "0" * 64}}):
                (path / "identities-after.json").write_text(json.dumps({"binaries": foreign}))
                with self.assertRaisesRegex(ValueError, "identities-after.json: omitted or foreign"):
                    check_history_backend(path, executable)

    def test_pool_result_bound_to_genuine_job_and_retained_old_history(self):
        job = {**CONTEXT, "kind": 13, "txIndex": 0, "joinSplitIndex": 0}
        old = {"root": "aa" * 32, "branchId": OLD.branch}
        new = {"root": "bb" * 32, "branchId": NEW.branch}
        header = "cc" * 32
        commitment = {"ok": True, "job": job | {"history": old}, "blockCommitment": header}
        orchard = {"ok": True, "job": job | {"kind": 12}, "orchardRoot": "dd" * 32}
        genuine = [orchard, commitment]
        jobs = _bound_jobs(CONTEXT, genuine, deepcopy(genuine), {12, 13})
        _check_commitment(420, header, old, NEW, jobs)
        with self.assertRaisesRegex(ValueError, "retained predecessor"):
            wrong = commitment | {"job": job | {"history": new}}
            _check_commitment(420, header, old, NEW, jobs | {13: wrong})
        with self.assertRaisesRegex(ValueError, "non-native"):
            _bound_jobs(CONTEXT, [orchard | {"orchardRoot": "ee" * 32}, commitment], genuine, {12, 13})


class SemanticInventoryControls(unittest.TestCase):
    def setUp(self):
        heartwood, canopy = HistoryEpoch(1, 0xf5b9230b), HistoryEpoch(1, 0xe9ff75a6)
        self.epochs = [(8, "heartwood", heartwood), (106, "canopy", canopy),
                       (108, "nu5", HistoryEpoch(2, 0xc2d6d0b4)), (412, "nu6_2", OLD),
                       (420, "nu6_3", NEW), (480, "nu7", NU7)]
        self.witnesses = {}
        previous = None
        for height, _, epoch in self.epochs:
            self.witnesses.setdefault(height - 1, Witness(previous))
            self.witnesses[height] = Witness(epoch, previous, 1, (0,), roles=("historyRoot",))
            self.witnesses[height + 1] = Witness(epoch, epoch, 2, (2,), roles=("historyCarry", "historyRoot"))
            previous = epoch
        self.witnesses[420] = replace(self.witnesses[420], changed_pools=frozenset({"ironwood"}))
        self.witnesses[424] = Witness(NEW, NEW, changed_pools=frozenset({"orchard", "ironwood"}))
        self.witnesses[428] = Witness(NEW, NEW, 9, (14, 15), ironwood_txs=2, ironwood_actions=3)
        self.witnesses[430] = Witness(NEW, NEW, 11, (14, 17, 18), roles=("historyBag", "historyBag", "historyRoot"))
        self.witnesses[482] = Witness(NU7, NU7, 3, (2, 3))
        self.witnesses[483] = Witness(NU7, NU7, 4, (6,))
        cases = self.check(self.witnesses)
        self.assertEqual((cases["canopy-reset"], cases["three-peak-bagging"], cases["nu7-healthy-continuation"]),
                         (106, 430, 483))

    def check(self, witnesses):
        return _require_cases("configured-regtest-nu7", self.epochs, 483, witnesses)

    def test_missing_v1_v3_or_same_format_reset(self):
        for height, name in ((8, "heartwood"), (106, "canopy"), (420, "nu6_3"), (480, "nu7")):
            changed = self.witnesses.copy()
            changed[484] = changed.pop(height)
            with self.subTest(height=height), self.assertRaisesRegex(ValueError, f"{name} predecessor/reset"):
                self.check(changed)

    def test_structural_substitutions_keep_same_cardinality(self):
        wrong = ((430, self.witnesses[420], "three-peak"),
                 (428, replace(self.witnesses[428], ironwood_txs=3), "transaction/action"),
                 (424, replace(self.witnesses[424], changed_pools=frozenset({"ironwood"})), "post-block-root changes"),
                 (480, replace(self.witnesses[480], old_epoch=NU7), "nu7 predecessor/reset"),
                 (483, self.witnesses[482], "healthy NU7 history continuation"))
        for height, substituted, error in wrong:
            with self.subTest(height=height), self.assertRaisesRegex(ValueError, error):
                self.check(self.witnesses | {height: substituted})


if __name__ == "__main__":
    unittest.main()
