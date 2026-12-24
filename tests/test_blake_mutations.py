"""Synthetic records challenge the reader only; they are not Lean execution evidence."""

from copy import deepcopy
import hashlib
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import blake_mutations as m


def stage(argv, stdout, rc=0):
    return dict(argv=argv, stdout=stdout, stderr="", returncode=rc)


def fixture(family, base):
    expected = m.expectations(family)
    if family == m.B:
        output = "".join(f"{k}:{v}\n" for k, v in expected.items() if not k.startswith(("facade:", "parse:")))
    else:
        output = "".join(f"{k[8:]} {v}\n" for k, v in expected.items() if k.startswith("counter:"))
    raw = {
        "schema": "blake-functional-stages-v1",
        "family": family,
        "reference": {"inputs": {}, "compile": stage(m.CC, ""), "run": stage(["./reference"], output)},
        "sources": {k: hashlib.sha256(v.encode()).hexdigest() for k, v in base.items()},
        "runs": [],
    }
    for i, item in enumerate([None, *m.mutations(family)]):
        rows = expected.copy()
        name = "baseline"
        changed = base
        if item:
            name, _, _, _, key, _ = item
            rows[key] = f"{i:02x}" * (len(rows[key]) // 2)
            changed = m.changed(family, base, item)
        wire = "".join(f"{k}:{v}\n" for k, v in rows.items())
        commands = dict(m.commands(family, name))
        run = dict(
            id=name,
            sourceSha256=m.canonical_hash(changed),
            build=stage(commands["build"], "Build completed successfully (21 jobs).\n"),
            probe=stage(commands["probe"], wire),
        )
        if "proof" in commands:
            if family == m.B:
                run["proof"] = stage(commands["proof"], "Build completed successfully (16 jobs).\n")
            else:
                run["proof"] = stage(
                    commands["proof"],
                    "error: Zcash/Primitives/Blake2s256/Proofs.lean:25:4: Tactic `rfl` failed\n"
                    "Model.parameterByte p (24 + 0)\n",
                    1,
                )
        raw["runs"].append(run)
    return raw


class MutationControls(unittest.TestCase):
    def test_selected_expectations_and_witnesses(self):
        for family in m.FAMILIES:
            base = m.sources(m.LEAN, family)
            wanted = m.summarize(family, fixture(family, base), base, {})
            records = wanted[m.FIELD[family]]
            width = m.WIDTH[family]
            self.assertEqual(len([r for r in records if r.get(width) == 20]), 1)
            short = next(r for r in records if r.get(width) == 20)
            self.assertEqual(len(short["actual"]), 40)
            self.assertGreater(len(wanted["expectations"][short["witness"]]), 40)
            for field, value in [
                ("expected", "00" * 32),
                ("witness", "hash:0"),
                (width, 20),
                (width, True),
                ("id", records[2]["id"]),
                ("actual", "11" * 32),
            ]:
                report = deepcopy(wanted)
                report[m.FIELD[family]][1][field] = value
                with (
                    self.subTest(family=family, field=field),
                    self.assertRaisesRegex(ValueError, "comparison:"),
                ):
                    m.verify_report(family, report, wanted)
            report = deepcopy(wanted)
            report["expectations"][records[1]["witness"]] = "00" * 32
            with self.assertRaisesRegex(ValueError, "expectation table"):
                m.verify_report(family, report, wanted)

    def test_raw_stages_and_coupled_results(self):
        with self.assertRaisesRegex(ValueError, "proof status"):
            m.checked_proof(m.B, False, "Build completed successfully")
        with self.assertRaisesRegex(ValueError, "parameter lemma"):
            m.checked_proof(m.S, 1, "error: Zcash/Primitives/Blake2s256/Proofs.lean:1:0\n"
                                  "Model.parameterByte p (24 + 0)")
        for family in m.FAMILIES:
            base = m.sources(m.LEAN, family)
            raw = fixture(family, base)
            wanted = m.summarize(family, raw, base, {})
            for change, error in [
                ("missing", "stage count"),
                ("duplicate", "stage identity"),
                ("source", "source mutation"),
                ("probe", "stage outcome"),
                ("failed-build", "stage outcome"),
                ("missing-build", "missing successful build"),
                ("substitute", "comparison:"),
                ("stale-baseline", "baseline raw"),
                ("missing-output", "probe framing"),
                ("extra-output", "probe inventory"),
                ("proof", "stage outcome"),
                ("proof-log", "successful build|parameter lemma"),
            ]:
                altered = deepcopy(raw)
                runs = altered["runs"]
                proof = next(row["proof"] for row in runs if "proof" in row)
                if change == "missing":
                    runs.pop(1)
                if change == "duplicate":
                    runs[2] = runs[1]
                if change == "source":
                    runs[1]["sourceSha256"] = runs[0]["sourceSha256"]
                if change == "probe":
                    runs[1]["probe"]["returncode"] = False
                if change == "failed-build":
                    runs[1]["build"]["returncode"] = 1
                if change == "missing-build":
                    runs[1]["build"]["stdout"] = ""
                if change == "substitute":
                    runs[1]["probe"] = runs[2]["probe"]
                if change == "stale-baseline":
                    runs[0]["probe"] = runs[1]["probe"]
                if change == "missing-output":
                    runs[1]["probe"]["stdout"] = ""
                if change == "extra-output":
                    runs[1]["probe"]["stdout"] *= 2
                if change == "proof":
                    proof["returncode"] = 1 - proof["returncode"]
                if change == "proof-log":
                    proof["stdout"] = "unrelated build error"
                with self.subTest(family=family, change=change), self.assertRaisesRegex(ValueError, error):
                    m.verify_report(family, wanted, m.summarize(family, altered, base, {}))

    def test_strict_json(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            folder = root / "primitives/blake2s"
            folder.mkdir(parents=True)
            (folder / "mutation-results.json").write_text('{"cases": [], "cases": []}')
            with self.assertRaisesRegex(ValueError, "duplicate"):
                m.verify_family(root, "blake2s", False)


if __name__ == "__main__":
    unittest.main()
