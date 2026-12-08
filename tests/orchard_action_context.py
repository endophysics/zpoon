#!/usr/bin/env python3
"""Exercise the contextual reference inputs and the fixture occurrence manifest."""

from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import orchard_action_context as context
from qualification import QualificationError


class ContextControls(unittest.TestCase):
    def test_context_controls_change_the_named_ordered_fields(self):
        same = {"value": 81_000, "scriptPubKey": "76a914" + "11" * 20 + "88ac"}
        parent = {"value": 78_125_000, "scriptPubKey": "76a914" + "22" * 20 + "88ac"}
        other_parent = {"value": 112_000, "scriptPubKey": "76a914" + "33" * 20 + "88ac"}
        previous = [same.copy(), parent.copy()]
        variants = context._variants(previous, other_parent, 2_100_000_000_000_000)
        self.assertEqual(variants, {
            "amount": [{"value": 81_001, "scriptPubKey": same["scriptPubKey"]}, parent],
            "script": [{"value": 81_000, "scriptPubKey": parent["scriptPubKey"]}, parent],
            "order": [parent, same],
            "duplicate": [same, same],
            "same-block-to-parent": [other_parent, parent],
        })
        self.assertEqual(previous, [same, parent])

    def test_context_manifest_cannot_relabel_a_different_block(self):
        with TemporaryDirectory() as work:
            directory = Path(work)
            (directory / "blocks").mkdir()
            entries = []
            for fixture, raw in zip(context._FIXTURES, (bytes.fromhex("cafefeed"), bytes.fromhex("deadbeef")), strict=True):
                (directory / fixture.relative).write_bytes(raw)
                entries.append({"height": fixture.height, "file": fixture.relative, "rawSha256": sha256(raw).hexdigest()})
            index = directory / "context.json"
            manifest = {"schemaVersion": 1, "parentHeight": 421, "blocks": entries}
            index.write_text(json.dumps(manifest))
            _, candidates = context._generated(directory)
            self.assertEqual([sha256(candidate.raw).hexdigest() for candidate in candidates],
                             [entry["rawSha256"] for entry in entries])
            entries[0]["rawSha256"], entries[1]["rawSha256"] = entries[1]["rawSha256"], entries[0]["rawSha256"]
            index.write_text(json.dumps(manifest))
            with self.assertRaisesRegex(QualificationError, "rawSha256"):
                context._generated(directory)


if __name__ == "__main__":
    unittest.main()
