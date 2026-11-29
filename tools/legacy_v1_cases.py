"""Independently fixed V1 wire cases shared by the neutral and native component gates."""
from __future__ import annotations

import hashlib


GENESIS_BLOCK_SHA = "91d9f78dea1598d6c30486a55ee6af0f9255e97f525a37f7c113cb9c472bb382"
GENESIS_SLICE_SHA = "c24f6bc1e5e70602e9460f33e586ba5f864dd78f72cd0569e8a71063a4d94af2"
GENESIS_TXID = "c4eaa58879081de3c24a7b117ed2b28300e7ec4c4c1dff1d3f1268b7857a4ddb"
GENESIS_START, GENESIS_STOP = 1488, 1692
GENESIS_INPUTS = [{
    "prevHash": "0" * 64, "index": 0xFFFFFFFF, "sequence": 0xFFFFFFFF,
    "scriptSig": "04ffff071f0104455a636173683062396334656566386237636334313765653530303165333530"
                 "3039383462366665613335363833613763616331343161303433633432303634383335643334",
}]
GENESIS_OUTPUTS = [{
    "value": 0, "scriptPubKey": "4104678afdb0fe5548271967f1a67130b7105cd6a828e03909a67962e0ea1f61deb649"
                               "f6bc3f4cef38c4f35504e51ec112de5c384df7ba0b8d578a4c702b6bf11d5fac",
}]
GENESIS_INPUT_SPANS = [[1530, 1607]]
GENESIS_OUTPUT_SPANS = [[1621, 1688]]

# The bytes, numeric expectations and half-open script extents are authored
# separately from both Lean and the native serializer. Signed values here are
# representable i64s, not amounts admissible in an ordinary transaction.
ASYMMETRIC_BYTES = bytes.fromhex(
    "01000000 02 "
    "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f 12345678 03 006afe efcdab89 "
    "fffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0 98badcfe 04 4c002000 ffffffff "
    "02 f8f8f9fafbfcfdfe 03 00ff00 0706050403020100 04 51525354 efcdab89"
)
ASYMMETRIC_TXID = "86efaeeccc3ec02305efdd9ddd38320d835d26207a5972c6b521806d157c889c"
ASYMMETRIC_INPUTS = [
    {"prevHash": "1f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100",
     "index": 0x78563412, "sequence": 0x89ABCDEF, "scriptSig": "006afe"},
    {"prevHash": "e0e1e2e3e4e5e6e7e8e9eaebecedeeeff0f1f2f3f4f5f6f7f8f9fafbfcfdfeff",
     "index": 0xFEDCBA98, "sequence": 0xFFFFFFFF, "scriptSig": "4c002000"},
]
ASYMMETRIC_OUTPUTS = [
    {"value": -72_623_859_790_382_856, "scriptPubKey": "00ff00"},
    {"value": 283_686_952_306_183, "scriptPubKey": "51525354"},
]
ASYMMETRIC_INPUT_SPANS = [[42, 45], [86, 90]]
ASYMMETRIC_OUTPUT_SPANS = [[104, 107], [116, 120]]
ASYMMETRIC_LOCK = 0x89ABCDEF


def txid(original: bytes) -> str:
    return hashlib.sha256(hashlib.sha256(original).digest()).digest()[::-1].hex()


def projection(digest: str, size: int, lock: int, inputs: list, outputs: list) -> dict:
    # These are the exact fields emitted by the pinned legacy DTO. The four
    # modern options are absent on that transport; Lean checks the typed Nones.
    return {"hash": digest, "version": 1, "overwintered": False, "versionGroupId": 0, "expiryHeight": 0,
            "rawSize": size, "lockTime": lock, "inputs": inputs, "outputs": outputs,
            "joinSplits": [], "saplingBalance": 0, "saplingSpends": [], "saplingCommitments": []}


def offset_spans(spans: list[list[int]], offset: int) -> list[list[int]]:
    return [[start + offset, stop + offset] for start, stop in spans]


def _case(name, raw, expected, *, start=0, framing="exact", input_budget=8, output_budget=8):
    decoded = {"bytes": list(raw), "start": start, "limit": len(raw), "framing": framing,
               "inputBudget": input_budget, "outputBudget": output_budget}
    return {"id": "legacy-v1-wire-" + name, "domain": "transparent",
            "obligation": "obligation:transaction:legacy-v1-body", "level": "component",
            "origin": {"independentDerivation": "Fixed field bytes, ordered values, and exact half-open extents",
                       "scope": "V1 wire representation before monetary, Script, or contextual checks"},
            "input": {"op": "legacy-v1-wire", **decoded}, "decodedInput": decoded, "expected": expected}


def _success(offset):
    return {"outcome": "accepted", "versionWord": 1, "lockTime": ASYMMETRIC_LOCK,
            "start": offset, "stop": offset + 124, "inputs": ASYMMETRIC_INPUTS, "outputs": ASYMMETRIC_OUTPUTS,
            "inputSpans": offset_spans(ASYMMETRIC_INPUT_SPANS, offset),
            "outputSpans": offset_spans(ASYMMETRIC_OUTPUT_SPANS, offset), "original": ASYMMETRIC_BYTES.hex()}


def iter_cases(*, seed: int, generated: int):
    del seed, generated  # Fixed cases only; the existing transparent generator is separate.
    raw = ASYMMETRIC_BYTES
    suffix = b"\x00\xa5"
    yield _case("asymmetric", raw, _success(0))
    yield _case("prefix-tail", b"\x5a" + raw + suffix, _success(1), start=1, framing="prefix")
    yield _case("trailing", raw + suffix, {"outcome": "rejected", "reason": "trailing-bytes"})
    yield _case("nonminimal-count", raw[:4] + b"\xfd\x02\0" + raw[5:],
                {"outcome": "rejected", "reason": "noncanonical"})
    yield _case("impossible-count", raw[:4] + b"\xff" * 9 + raw[5:],
                {"outcome": "rejected", "reason": "truncated"}, input_budget=0)
    yield _case("input-budget", raw, {"outcome": "resource-refused", "reason": "operational-budget"}, input_budget=1)
    yield _case("output-budget", raw, {"outcome": "resource-refused", "reason": "operational-budget"}, output_budget=1)
    yield _case("flagged", bytes.fromhex("02000080") + raw[4:],
                {"outcome": "unsupported", "versionWord": 0x80000002})
