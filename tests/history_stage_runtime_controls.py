"""Exercise the bounded lane's retained-history receipt consumer."""
from copy import deepcopy
from hashlib import blake2b
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from execution import InvalidObservation, _history_stage


class HistoricalStageControls(unittest.TestCase):
    def setUp(self):
        # Eleven NU6.2 leaves, three peaks; the next block resets to V3.
        self.epochs = [(31, 2, 0x5437f330), (42, 3, 0x37a5165b)]
        self.backend = {"path": "/selected/blake2b256-batch"}
        self.profile_hash = "ab" * 32
        self.context = {"height": 42, "blockHash": "bc" * 32,
                        "parentHash": "cd" * 32, "rawSha256": "de" * 32}
        rounds = [
            self.round(0, 2, 0x5437f330, "historyBag", 10, 424, 0x11),
            self.round(0, 2, 0x5437f330, "historyBag", 11, 424, 0x22),
            self.round(0, 2, 0x5437f330, "historyRoot", 11, 212, 0x33),
            self.round(1, 3, 0x37a5165b, "historyRoot", 1, 277, 0x44),
        ]
        self.parent_root = self.display_root(rounds[2])
        self.root = self.display_root(rounds[3])
        self.response = {"outcome": "accepted", "historyStage": {
            **self.context, "mode": "zip221-checked-v1", "backend": self.backend["path"],
            "job": 111, "profileSha256": self.profile_hash, "rounds": rounds,
        }}
        self.receipts = [{"ok": True, "job": {**self.context, "profileSha256": self.profile_hash},
                          "history": {"root": self.root, "branchId": 0x37a5165b, "leafCount": 1}}]

    @staticmethod
    def round(phase, version, branch, role, index, length, byte):
        preimage = bytes([byte]) * length
        person = b"ZcashHistory" + branch.to_bytes(4, "little")
        request = {"job": 111, "occurrence": phase, "stage": role, "index": index,
                   "personalization": person.hex(), "input": preimage.hex()}
        return {"format": version, "branchId": branch, "request": request,
                "replies": [{**request, "digest": blake2b(preimage, digest_size=32, person=person).hexdigest()}]}

    @staticmethod
    def display_root(round_):
        return bytes.fromhex(round_["replies"][0]["digest"])[::-1].hex()

    def check(self, response=None, *, captured=None, previous_job=110):
        response = self.response if response is None else response
        event = {**self.context, "candidate": {"response": response}}
        return _history_stage(event, (response if captured is None else captured, self.receipts),
                              self.profile_hash, self.backend, self.epochs, previous_job, self.parent_root)

    def test_exact_old_and_new_epoch_trace(self):
        self.assertEqual(self.check(), (111, self.root, 4))

    def test_rejects_omitted_round_and_stale_job(self):
        missing_stage = {"outcome": "accepted"}
        with self.assertRaisesRegex(InvalidObservation, "lacks checked history evidence"):
            self.check(missing_stage)
        omitted = deepcopy(self.response)
        del omitted["historyStage"]["rounds"][0]
        with self.assertRaisesRegex(InvalidObservation, "omitted, extra, or reordered"):
            self.check(omitted)
        with self.assertRaisesRegex(InvalidObservation, "missing or foreign"):
            self.check(previous_job=111)

    def test_rejects_same_width_lies_and_foreign_epoch(self):
        wrong_reply = deepcopy(self.response)
        wrong_reply["historyStage"]["rounds"][0]["replies"][0]["digest"] = "00" * 32
        with self.assertRaisesRegex(InvalidObservation, "incorrect staged history primitive reply"):
            self.check(wrong_reply)
        reversed_epoch = deepcopy(self.response)
        reversed_epoch["historyStage"]["rounds"][0] = self.round(0, 3, 0x37a5165b, "historyBag", 10, 554, 0x11)
        with self.assertRaisesRegex(InvalidObservation, "epoch"):
            self.check(reversed_epoch)

    def test_rejects_different_raw_capture_or_executable(self):
        foreign = deepcopy(self.response)
        foreign["historyStage"]["backend"] = "/stale/blake2b256-batch"
        with self.assertRaisesRegex(InvalidObservation, "retained worker finalize frame"):
            self.check(self.response, captured=foreign)
        with self.assertRaisesRegex(InvalidObservation, "missing or foreign"):
            self.check(foreign)


if __name__ == "__main__":
    unittest.main()
