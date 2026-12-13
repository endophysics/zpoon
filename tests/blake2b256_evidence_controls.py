#!/usr/bin/env python3
"""Exercise the BLAKE2b-256 host checker without building or trusting a smoke executable."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

from blake2b256_controls import EXPECTATIONS, load_expected, observations
from qualification import QualificationError


# Actual bytes that differed in the reviewed controls/*/execute.stdout.log records.
# Both offset mutants produced the same observations. These are not oracle inputs.
ALIASED = "dc4481a5a31491244a36804cd91c7f9b25a1d2a776b1e1945cd2792d3a9f2b9d"
OFFSET = {
    "offset-257": ALIASED,
    "batch-offset": ALIASED,
    "pattern-383": "fe5b9aba1f56959c958cd60f2cfe70e7b31ef37f3d64c352ceb2599e7ab6a935",
    "pattern-384": "d3dd2135a063d41981b89da9a2ca8e1e313190ec85b215f5c73f4245a6fd1182",
    "pattern-385": "b2570474abddb2e91d92511d0920b44b87c05da7e9985cd88b2f4cb1f70c2209",
    "pattern-511": "9abd3c7c568d07c5bf8b88380dfc266df1f2ee2790949404cdc9d45a50005c6a",
    "pattern-512": "247741a072d55aa14771d3325286b6cd0917c0b36f2893ecfff3fbf0f975df5c",
    "pattern-513": "091c4c81fddef5d28d89e76af761e3fd3045cdc8381e24d994ed777bb20d70e5",
    "pattern-65537": "d2f7ed56bc817e5c6c5e2e87a47ce8d0577f0da9d7af90a6bfc7ab8dd8405224",
    "v5-0": "0ccd89e4d315642f9a9e8ed647b004ea1e2e9870ec3774375b0cd6a952904ded",
}
DROPPED = ("7eee4741a283167e6e17830ef0f291e9a5680677eff571f873c6615fa457eb23"
           "23a31863b0c53f3716942e53114cfe1c810a55a3a0da5e51a702fea215b47b9c")
HIGH = {
    "high-word-0": "1f6c3e2b8c68059b",
    "high-word-12": DROPPED,
    "counter-carry": DROPPED,
    "counter-plus": "d881d7c165fa51c000ab6db75787037d55f3d2f6f74b95451f7dba455df4f13f"
                    "6f7e2ef729195f1650646c0609b617c56f76e041ff07381d1ad4f245f6fc7dab",
    "counter-max": "93e857e6a2ac4a4ee9a0dc43cdb5503b349751369cb04b229f375f146faffb14"
                   "45badaaaf1c7fe504ed7711672a5eb85d00c07e08e986c42ab30287637d637b5",
}
RECORDS = {"baseline": {}, "offset-exec": OFFSET, "offset-coupled": OFFSET, "high-coupled": HIGH}


class Blake2b256Evidence(unittest.TestCase):
    def setUp(self):
        self.host = load_expected(ROOT / EXPECTATIONS)

    def rows(self, name="baseline"):
        return [{"id": key, "expected": value, "actual": RECORDS[name].get(key, value)}
                for key, value in self.host.items()]

    def test_retained_results(self):
        for name, changes in RECORDS.items():
            with self.subTest(name=name):
                result = observations(name, self.rows(name), int(bool(changes)), self.host)
                self.assertEqual(result["executions"], 34)
                self.assertEqual(result["mismatches"], sorted(changes))

    def test_matching_wrong_answers(self):
        for key in ("pattern-1", "eip152-5"):
            rows = self.rows()
            row = next(r for r in rows if r["id"] == key)
            row["actual"] = row["expected"] = "0" * len(self.host[key])
            with self.subTest(key=key), self.assertRaisesRegex(QualificationError, key):
                observations("baseline", rows, 0, self.host)

    def test_consistent_campaign_forgery(self):
        for name, changes in RECORDS.items():
            rows = self.rows(name)
            row = next(r for r in rows if r["id"] == "pattern-1")
            row["expected"] = row["actual"] = "00" * 32
            with self.subTest(name=name), self.assertRaisesRegex(QualificationError, "pattern-1"):
                observations(name, rows, int(bool(changes)), self.host)

    def test_work_inventory(self):
        rows = self.rows()
        foreign = dict(rows[0], id="pattern-2")
        for label, bad in (("empty", []), ("missing", rows[1:]), ("surplus", [*rows, foreign]),
                           ("duplicate", [rows[1], *rows[1:]]), ("substitution", [foreign, *rows[1:]])):
            with self.subTest(label=label), self.assertRaises(QualificationError):
                observations("baseline", bad, 0, self.host)

    def test_malformed_rows(self):
        rows = self.rows()
        head = rows[0]
        for bad in (None, {}, dict(head, id=[]), dict(head, extra=0), dict(head, actual=None),
                    dict(head, actual="AA" * 32), dict(head, actual="xx" * 32), dict(head, actual="00" * 31)):
            with self.subTest(row=bad), self.assertRaises(QualificationError):
                observations("baseline", [bad, *rows[1:]], 0, self.host)
        # Even a mismatch at the right position must be a complete, well-formed state.
        rows = self.rows("high-coupled")
        next(r for r in rows if r["id"] == "counter-max")["actual"] = "00" * 32
        with self.assertRaisesRegex(QualificationError, "malformed output"):
            observations("high-coupled", rows, 1, self.host)

    def test_answers_and_status(self):
        for field in ("actual", "expected"):
            rows = self.rows()
            rows[0][field] = "00" * 32
            with self.subTest(field=field), self.assertRaises(QualificationError):
                observations("baseline", rows, 0, self.host)
        for name, changes in RECORDS.items():
            with self.subTest(name=name), self.assertRaises(QualificationError):
                observations(name, self.rows(name), int(not changes), self.host)

    def test_host_authority(self):
        with self.assertRaises(QualificationError):
            observations("baseline", self.rows(), 0, None)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "answers.json"
            for broken in ({}, {**self.host, "pattern-1": "not a digest"}, {**self.host, "pattern-2": "00" * 32}):
                path.write_text(json.dumps({"expected": broken}))
                with self.assertRaises(QualificationError):
                    load_expected(path)


if __name__ == "__main__":
    unittest.main()
