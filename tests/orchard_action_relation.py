#!/usr/bin/env python3
"""Focused controls for the replay observation boundary; no proving required."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import orchard_action_relation as relation

ZERO = "00" * 32
ONE = "01" + "00" * 31
G = "63c975b884721a8d0ca1707be30c7f0c5f445f3e7c188d3b06d6f128b32355b7"


def response(*rows):
    return json.dumps([{"key": key, "result": result} for key, result in rows]).encode()


def trace(case, key):
    return b"action-replay-request:" + case.encode() + b":" + json.dumps(key).encode() + b"\n"


class ReplayControls(unittest.TestCase):
    def test_exact_echo_not_just_output_or_count(self):
        expected = ("groupHash", "z.cash:Orchard", "G")
        wrong_domain = ("groupHash", "z.cash:Orchard-mutation", "G")
        with self.assertRaisesRegex(relation.ReplayError, "key or order"):
            relation._native_responses([expected], response((wrong_domain, G)))
        with self.assertRaisesRegex(relation.ReplayError, "key or order"):
            relation._native_responses([expected, wrong_domain], response((expected, G), (expected, G)))
        with self.assertRaisesRegex(relation.ReplayError, "key or order"):
            relation._native_responses([expected, wrong_domain], response((wrong_domain, G), (expected, G)))

    def test_null_is_not_a_missing_result_or_identity(self):
        key = ("sinsemillaCommit", "z.cash:Orchard-CommitIvk", ZERO, "0" * 510)
        self.assertIsNone(relation._native_responses([key], response((key, None)))[key].replay)
        identity = relation._native_responses([key], response((key, ZERO)))[key]
        self.assertEqual(identity.replay, [ZERO, ZERO])
        with self.assertRaisesRegex(relation.ReplayError, "cardinality"):
            relation._native_responses([key], b"[]")
        with self.assertRaisesRegex(relation.ReplayError, "key or order"):
            relation._native_responses([key], json.dumps([{"key": key}]).encode())
        hash_key = ("sinsemillaHashToPoint", "z.cash:Orchard-MerkleCRH", "0" * 520)
        with self.assertRaisesRegex(ValueError, "identity"):
            relation._native_responses([hash_key], response((hash_key, ZERO)))

    def test_total_primitive_canonical_field_result(self):
        key = ("poseidon", ZERO, ONE)
        for value in (None, "AA" * 32, relation.reference._field_hex(relation.Q), "0" * 63, True):
            with self.subTest(value=value), self.assertRaises(relation.ReplayError):
                relation._native_responses([key], response((key, value)))
        # Duplicate members are not silently interpreted as last-write-wins.
        duplicate = b'[{"key":' + json.dumps(key).encode() + b',"result":null,"result":"' + ONE.encode() + b'"}]'
        with self.assertRaisesRegex(relation.ReplayError, "malformed JSON"):
            relation._native_responses([key], duplicate)

    def test_traces_distinguish_case_domain_and_bit_order(self):
        case, other = "case-1", "case-2"
        bits = "1" + "0" * 519
        key = ("sinsemillaHashToPoint", "z.cash:Orchard-MerkleCRH", bits)
        observed, diagnostic = relation._traces(trace(case, key) * 2 + trace(other, key), [case, other])
        self.assertEqual(observed, {case: {key}, other: {key}})
        self.assertEqual(diagnostic, [])
        with self.assertRaisesRegex(relation.ReplayError, "1 missing, 1 unexpected"):
            relation._exact_inventory(case, {key}, {(key[0], key[1], bits[::-1])})
        with self.assertRaisesRegex(relation.ReplayError, "unexpected trace case"):
            relation._traces(trace(other, key), [case])
        with self.assertRaisesRegex(relation.ReplayError, "1 missing, 0 unexpected"):
            relation._exact_inventory(case, {key, relation._NULLIFIER_BASE}, observed[case])


if __name__ == "__main__":
    unittest.main()
