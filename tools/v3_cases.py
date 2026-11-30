"""Independent V3/Overwinter byte expectations for the native component.

This parser is deliberately direct.  It does not use a production encoder, Lean
codec, or expected spans to find transaction boundaries.
"""
from __future__ import annotations

from copy import deepcopy
import hashlib
import json
from pathlib import Path

from sprout_cases import (
    AUTHORIZATION_BYTES, JOIN_SPLIT_BYTES, Json, NATIVE_PIN, V3_GROUP_ID, V3_RAW_WORD,
    _authorization, _compact, _sha256d_display, _span, _v2_joinsplits, case_record, parse_block,
)


V4_GROUP_ID = 0x892F2085
V3_347500 = Path("vendor/zebra/zebra-test/src/vectors/block-main-0-347-500.txt")
V3_347501 = Path("vendor/zebra/zebra-test/src/vectors/block-main-0-347-501.txt")
ZEBRA_PIN = "534549fe6b4c851b4785515fd03380cbea9e1a23"
PROFILE = Path("profiles/zcash-historical-mainnet-v2.json")


def _fail(detail: str) -> None:
    raise ValueError(f"V3 fixture: {detail}")


def _original(root: Path, path: Path, *, text_sha256: str, raw_sha256: str, decoded_bytes: int,
              transaction_count: int, focus_index: int, focus_span: list[int], inputs: int, outputs: int,
              joinsplits: int, expiry_height: int, transaction_id: str) -> Json:
    encoded = (root / path).read_text(encoding="utf-8")
    raw = bytes.fromhex(encoded)
    parsed = parse_block(raw, overwinter=True)
    focus = parsed["transactions"][focus_index]
    expected = (text_sha256, raw_sha256, decoded_bytes, 1487, transaction_count, *focus_span,
                inputs, outputs, joinsplits, expiry_height, transaction_id)
    observed = (hashlib.sha256(encoded.encode()).hexdigest(), hashlib.sha256(raw).hexdigest(), len(raw),
                parsed["headerStop"], len(parsed["transactions"]), focus["start"], focus["stop"],
                len(focus["projection"]["inputs"]), len(focus["projection"]["outputs"]),
                len(focus["projection"]["joinSplits"]), focus["projection"]["expiryHeight"],
                focus["projection"]["hash"])
    if observed != expected:
        _fail(f"original {path.name} differs from the pinned independent anchor")
    if {(item["projection"]["version"], item["projection"]["overwintered"],
         item["projection"]["versionGroupId"]) for item in parsed["transactions"]} != {(3, True, V3_GROUP_ID)}:
        _fail(f"original {path.name} is not entirely tagged V3")
    return {"raw": raw, "parsed": parsed, "provenance": {
        "kind": "original-zebra-overwinter-v3",
        "distribution": {"repository": "https://github.com/ZcashFoundation/zebra", "revision": ZEBRA_PIN,
                         "path": str(path), "textSha256": text_sha256},
        "nativeAuthority": {"sourcePin": NATIVE_PIN, "source": "zcash/zcash"},
        "parentBlock": {"blockHashDisplay": parsed["projection"]["hash"], "rawSha256": raw_sha256,
                        "decodedBytes": decoded_bytes},
        "extraction": "Full original block retained; transaction index and extent are independently parsed from count/order.",
        "expectation": {"headerBytes": 1487, "transactions": transaction_count,
                        "transactionIndex": focus_index, "span": focus_span, "inputs": inputs,
                        "outputs": outputs, "joinSplits": joinsplits, "expiryHeight": expiry_height,
                        "transactionIdDisplay": transaction_id},
    }}


def _block_from_transactions(header: bytes, transactions: list[bytes]) -> bytes:
    return header + _compact(len(transactions)) + b"".join(transactions)


def _v1_empty(lock_time: int = 0) -> bytes:
    return (1).to_bytes(4, "little") + _compact(0) + _compact(0) + lock_time.to_bytes(4, "little")


def _v3_empty(lock_time: int = 0, expiry_height: int = 0) -> bytes:
    if not 0 <= lock_time <= 0xFFFFFFFF or not 0 <= expiry_height <= 0xFFFFFFFF:
        _fail("V3 UInt32 field outside range")
    return (V3_RAW_WORD.to_bytes(4, "little") + V3_GROUP_ID.to_bytes(4, "little")
            + _compact(0) + _compact(0) + lock_time.to_bytes(4, "little")
            + expiry_height.to_bytes(4, "little") + _compact(0))


def _v3_joinsplits(lock_time: int, expiry_height: int, joinsplits: list[bytes], authorization: bytes) -> bytes:
    if not 0 <= lock_time <= 0xFFFFFFFF or not 0 <= expiry_height <= 0xFFFFFFFF:
        _fail("V3 UInt32 field outside range")
    if any(len(item) != JOIN_SPLIT_BYTES for item in joinsplits):
        _fail("synthetic JoinSplit width differs")
    if len(authorization) != AUTHORIZATION_BYTES:
        _fail("synthetic JoinSplit authorization width differs")
    return (V3_RAW_WORD.to_bytes(4, "little") + V3_GROUP_ID.to_bytes(4, "little")
            + _compact(0) + _compact(0) + lock_time.to_bytes(4, "little")
            + expiry_height.to_bytes(4, "little") + _compact(len(joinsplits))
            + b"".join(joinsplits) + authorization)


def _source_joinsplit(parent: Json, transaction_index: int) -> Json:
    transaction = parent["parsed"]["transactions"][transaction_index]
    raw_sprout = transaction["rawSprout"]
    if raw_sprout is None or len(raw_sprout["joinSplits"]) != 1:
        _fail("source transaction does not have exactly one reusable JoinSplit")
    authorization = _authorization(raw_sprout)
    joinsplit = bytes.fromhex(raw_sprout["joinSplits"][0]["wireHex"])
    return {
        "distribution": parent["provenance"]["distribution"],
        "parentBlock": parent["provenance"]["parentBlock"],
        "transactionIndex": transaction_index,
        "transactionSpan": _span(transaction["start"], transaction["stop"]),
        "transactionSha256": hashlib.sha256(parent["raw"][transaction["start"]:transaction["stop"]]).hexdigest(),
        "joinSplitIndex": 0,
        "joinSplitWireSha256": hashlib.sha256(joinsplit).hexdigest(),
        "authorizationWireSha256": hashlib.sha256(authorization).hexdigest(),
        "extraction": "Independent parser selected the original transaction by canonical block count/order before reusing its serialized JoinSplit and authorization.",
    }




def _synthetic(first: Json, second: Json) -> list[Json]:
    header = first["raw"][:first["parsed"]["headerStop"]]
    second_with_joinsplit = second["parsed"]["transactions"][2]["rawSprout"]
    third_with_joinsplit = second["parsed"]["transactions"][3]["rawSprout"]
    if second_with_joinsplit is None or third_with_joinsplit is None:
        _fail("pinned V3 source lacks required nonempty JoinSplit records")
    second_joinsplit, = [bytes.fromhex(item["wireHex"]) for item in second_with_joinsplit["joinSplits"]]
    third_joinsplit, = [bytes.fromhex(item["wireHex"]) for item in third_with_joinsplit["joinSplits"]]
    second_authorization = _authorization(second_with_joinsplit)
    third_authorization = _authorization(third_with_joinsplit)
    second_source = _source_joinsplit(second, 2)
    third_source = _source_joinsplit(second, 3)
    minimal = _v3_empty()
    if len(minimal) != 19:
        _fail("empty V3 representation is not 19 bytes")
    asymmetric = _v3_joinsplits(0x10203040, 0xA1B2C3D4, [second_joinsplit], second_authorization)
    if len(asymmetric) != 1917:
        _fail("one-JoinSplit V3 representation is not 1,917 bytes")
    mixed = _block_from_transactions(header, [
        _v1_empty(0x01020304),
        _v2_joinsplits(3, 0x11223344, [second_joinsplit], second_authorization),
        _v3_joinsplits(0x55667788, 0x99AABBCC, [third_joinsplit], third_authorization),
    ])
    return [
        {"id": "v3-minimal-19-byte", "family": "minimal-v3-empty",
         "raw": _block_from_transactions(header, [minimal]), "focus": 0,
         "provenance": {"kind": "synthetic-v3-minimal", "rawVersionWord": V3_RAW_WORD,
                        "groupId": V3_GROUP_ID, "expectation": "19-byte V3 body with empty transparent and JoinSplit vectors."}},
        {"id": "v3-asymmetric-lock-expiry", "family": "asymmetric-v3-lock-expiry",
         "raw": _block_from_transactions(header, [asymmetric]), "focus": 0,
         "provenance": {"kind": "synthetic-v3-asymmetric", "rawVersionWord": V3_RAW_WORD,
                        "groupId": V3_GROUP_ID, "lockTime": 0x10203040, "expiryHeight": 0xA1B2C3D4,
                        "sourceJoinSplit": second_source,
                        "proofDisposition": "Native project parsing only; reuses an original serialized proof representation without proof verification."}},
        {"id": "v3-expiry-uint32-max", "family": "v3-raw-expiry-boundaries",
         "raw": _block_from_transactions(header, [_v3_empty(0x01020304, 0xFFFFFFFF)]), "focus": 0,
         "provenance": {"kind": "synthetic-v3-expiry-boundary", "rawVersionWord": V3_RAW_WORD,
                        "groupId": V3_GROUP_ID, "expiryHeight": 0xFFFFFFFF,
                        "expectation": "Raw UInt32 expiry is structural data; project parsing does not make expiry admission claims."}},
        {"id": "mixed-v1-raw3-v3", "family": "mixed-v1-effective-v2-v3",
         "raw": mixed, "focus": 2,
         "provenance": {"kind": "synthetic-supported-mixed", "rawVersionWords": [1, 3, V3_RAW_WORD],
                        "groupId": V3_GROUP_ID, "sourceJoinSplits": [second_source, third_source],
                        "expectation": "Structural V1/effective-V2/V3 union; unflagged raw 3 remains the effective-V2 layout.",
                        "proofDisposition": "Native project parsing only; V2 and V3 tails reuse original serialized proof representations without proof verification."}},
    ]


def dispatch_matrix() -> list[Json]:
    """Literal envelope cases for the current supported union; no native body parsing."""
    def record(identifier: str, envelope: bytes, outcome: str) -> Json:
        return {"id": identifier, "envelopeHex": envelope.hex(), "expected": outcome}

    return [
        record("truncated-version", b"\x03\x00\x00", "version-truncated"),
        record("unflagged-zero", (0).to_bytes(4, "little"), "unsupported"),
        record("unflagged-v1", (1).to_bytes(4, "little"), "legacy-v1"),
        record("unflagged-v2", (2).to_bytes(4, "little"), "effective-v2"),
        record("unflagged-v3", (3).to_bytes(4, "little"), "effective-v2"),
        record("unflagged-v4", (4).to_bytes(4, "little"), "effective-v2"),
        record("unflagged-max", (0x7FFFFFFF).to_bytes(4, "little"), "effective-v2"),
        record("flagged-v3-missing-group", V3_RAW_WORD.to_bytes(4, "little"), "group-truncated"),
        record("flagged-v3-partial-group", V3_RAW_WORD.to_bytes(4, "little") + b"\x70\x82", "group-truncated"),
        record("flagged-v3", V3_RAW_WORD.to_bytes(4, "little") + V3_GROUP_ID.to_bytes(4, "little"), "v3"),
        record("flagged-v3-wrong-group", V3_RAW_WORD.to_bytes(4, "little") + (V3_GROUP_ID ^ 1).to_bytes(4, "little"), "unsupported"),
        record("flagged-v3-zero-group", V3_RAW_WORD.to_bytes(4, "little") + (0).to_bytes(4, "little"), "unsupported"),
        record("flagged-v1", (0x80000001).to_bytes(4, "little") + V3_GROUP_ID.to_bytes(4, "little"), "unsupported"),
        record("flagged-v4", (0x80000004).to_bytes(4, "little") + V4_GROUP_ID.to_bytes(4, "little"), "v4"),
        record("flagged-v4-zero-group", bytes.fromhex("0400008000000000"), "unsupported"),
        record("flagged-v4-wrong-group", bytes.fromhex("0400008084202f89"), "unsupported"),
        record("flagged-v4-v3-group", bytes.fromhex("040000807082c403"), "unsupported"),
        record("flagged-v3-v4-group", bytes.fromhex("0300008085202f89"), "unsupported"),
        record("flagged-v4-missing-group", bytes.fromhex("04000080"), "group-truncated"),
        record("flagged-v4-partial-group", bytes.fromhex("0400008085202f"), "group-truncated"),
        record("flagged-v5", bytes.fromhex("050000800a27a726"), "unsupported"),
        record("flagged-v6", bytes.fromhex("0600008098b684d8"), "unsupported"),
    ]


def _negative_records(expected: Json, post_checks: Json, focus: Json) -> list[Json]:
    """Independent typed, raw-observation, extent, and digest disagreement records."""
    tx_index = focus["index"]
    raw_focus, = [item for item in expected["rawSproutTransactions"] if item["txIndex"] == tx_index]
    transaction = expected["block"]["transactions"][tx_index]
    if not raw_focus["version"]["overwintered"]:
        _fail("V3 negative focus is not tagged")
    records: list[Json] = []

    def typed(identifier: str, mutate) -> None:
        candidate = deepcopy(expected["block"])
        mutate(candidate)
        if candidate == expected["block"]:
            _fail(f"{identifier} did not alter the complete block record")
        records.append({"id": identifier, "kind": "full-projection-disagreement",
                        "record": candidate, "expectedOutcome": "nativeMismatch"})

    typed("full-projection-raw-size", lambda candidate: candidate["transactions"][tx_index].__setitem__(
        "rawSize", candidate["transactions"][tx_index]["rawSize"] + 1))
    typed("full-projection-version", lambda candidate: candidate["transactions"][tx_index].__setitem__(
        "version", candidate["transactions"][tx_index]["version"] + 1))
    typed("full-projection-overwintered", lambda candidate: candidate["transactions"][tx_index].__setitem__(
        "overwintered", False))
    typed("full-projection-group", lambda candidate: candidate["transactions"][tx_index].__setitem__(
        "versionGroupId", candidate["transactions"][tx_index]["versionGroupId"] ^ 1))
    typed("full-projection-expiry", lambda candidate: candidate["transactions"][tx_index].__setitem__(
        "expiryHeight", candidate["transactions"][tx_index]["expiryHeight"] ^ 1))
    if transaction["lockTime"] != transaction["expiryHeight"]:
        def swap_lock_expiry(candidate: Json) -> None:
            item = candidate["transactions"][tx_index]
            item["lockTime"], item["expiryHeight"] = item["expiryHeight"], item["lockTime"]
        typed("full-projection-lock-expiry-association", swap_lock_expiry)
    if transaction["joinSplits"]:
        typed("full-projection-joinsplit-vpub", lambda candidate: candidate["transactions"][tx_index]["joinSplits"][0].__setitem__(
            "vpubOld", candidate["transactions"][tx_index]["joinSplits"][0]["vpubOld"] + 1))
        typed("full-projection-joinsplit-anchor", lambda candidate: candidate["transactions"][tx_index]["joinSplits"][0].__setitem__(
            "anchor", ("0" if candidate["transactions"][tx_index]["joinSplits"][0]["anchor"][0] != "0" else "1")
            + candidate["transactions"][tx_index]["joinSplits"][0]["anchor"][1:]))

    raw_position, = [position for position, item in enumerate(expected["rawSproutTransactions"])
                     if item["txIndex"] == tx_index]
    for identifier, path, mutate in [
        ("raw-observation-original-word", ("version", "rawWord"), lambda value: value ^ 1),
        ("raw-observation-overwintered-flag", ("version", "overwintered"), lambda value: not value),
        ("raw-observation-group-id", ("groupId", "value"), lambda value: value ^ 1),
        ("raw-observation-expiry-height", ("expiryHeight", "value"), lambda value: value ^ 1),
        ("raw-observation-serialized-size", ("nativeSerialized", "rawSize"), lambda value: value + 1),
    ]:
        raw_sprout = deepcopy(expected["rawSproutTransactions"])
        target = raw_sprout[raw_position]
        for name in path[:-1]:
            target = target[name]
        target[path[-1]] = mutate(target[path[-1]])
        if raw_sprout == expected["rawSproutTransactions"]:
            _fail(f"{identifier} did not alter the complete V3 raw observation")
        records.append({"id": identifier, "kind": "raw-observation-disagreement",
                        "record": raw_sprout, "expectedOutcome": "nativeMismatch"})

    changed_checks = deepcopy(post_checks)
    changed_checks["transaction"]["span"][1] += 1
    if changed_checks == post_checks:
        _fail("transaction-extent post-check negative did not alter the record")
    records.append({"id": "post-check-transaction-extent", "kind": "post-check-transaction-extent",
                    "record": changed_checks, "expectedOutcome": "postChecksMismatch"})
    def shortened_domain(identifier: str, kind: str, original: Json, *, from_start: bool) -> None:
        altered = deepcopy(original)
        preimage = bytes.fromhex(altered["preimageHex"])
        if len(preimage) < 2:
            _fail(f"{identifier} has no meaningful source range to alter")
        if from_start:
            altered["span"][0] += 1
            preimage = preimage[1:]
        else:
            altered["span"][1] -= 1
            preimage = preimage[:-1]
        altered["preimageHex"] = preimage.hex()
        if altered["algorithm"] == "sha256":
            altered["digest"] = hashlib.sha256(preimage).hexdigest()
        elif altered["algorithm"] == "sha256d-display":
            altered["digest"] = _sha256d_display(preimage)
        else:
            _fail(f"{identifier} has an unknown digest algorithm")
        if altered == original:
            _fail(f"{identifier} did not alter its source digest domain")
        records.append({"id": identifier, "kind": kind, "record": altered,
                        "expectedOutcome": "digestDomainMismatch"})

    shortened_domain("digest-domain-block", "digest-domain-block",
                     post_checks["digestDomains"]["rawBlock"], from_start=True)
    shortened_domain("digest-domain-header", "digest-domain-header",
                     post_checks["digestDomains"]["header"], from_start=False)

    transaction_digests = deepcopy(post_checks["digestDomains"]["transactions"])
    supplied = bytearray.fromhex(transaction_digests[tx_index]["preimageHex"])
    if not supplied:
        _fail("digest-domain negative has an empty transaction preimage")
    supplied[0] ^= 1
    transaction_digests[tx_index]["preimageHex"] = bytes(supplied).hex()
    if transaction_digests == post_checks["digestDomains"]["transactions"]:
        _fail("digest-domain negative did not alter the ordered digest inventory")
    records.append({"id": "digest-domain-transaction", "kind": "digest-domain-transaction",
                    "record": transaction_digests, "expectedOutcome": "digestDomainMismatch"})
    return records


def _case(identifier: str, family: str, raw: bytes, focus_index: int, provenance: Json) -> Json:
    case = case_record(identifier, family, raw, focus_index, provenance, overwinter=True)
    case["negativeRecords"] = _negative_records(case["expected"], case["postChecks"], {"index": focus_index})
    return case


def cases(root: Path) -> list[Json]:
    first = _original(root, V3_347500,
                      text_sha256="4799d730d2609c441df31591e2e7a3f58acece1a723cd90e6e879420d03ecd77",
                      raw_sha256="a870d79bb365519745fbbc80f3ed74243e7f8c77884f6cfb81a91382f9315095",
                      decoded_bytes=1619, transaction_count=1, focus_index=0, focus_span=[1488, 1619],
                      inputs=1, outputs=2, joinsplits=0, expiry_height=0,
                      transaction_id="7f603e458980cb902d0953472a08e29f6e83d482b390c9ad484ff0d55da0d20b")
    second = _original(root, V3_347501,
                       text_sha256="ecaec5f1b5a725793e6a5886eb8be0289842359ad0e9671301ed3cb93e8da655",
                       raw_sha256="6d25e7be962ba7d882280849ac2ef39b04b0bfac5944231a4a942fc123c54625",
                       decoded_bytes=5749, transaction_count=4, focus_index=2, focus_span=[1881, 3798],
                       inputs=0, outputs=0, joinsplits=1, expiry_height=347521,
                       transaction_id="49dbcbb65ff1ed00bbd6bf18e92a188eef143112b8ebd09dae5c3bdb13e98122")
    last = second["parsed"]["transactions"][3]
    fields = last["projection"]
    if (last["start"], last["stop"], len(fields["outputs"]), len(fields["joinSplits"]),
            fields["expiryHeight"]) != (3798, 5749, 1, 1, 347520):
        _fail("original Overwinter transaction 3 differs from its independent source anchor")
    original = [
        _case("original-overwinter-347500", "original-zebra-overwinter-v3", first["raw"], 0, first["provenance"]),
        _case("original-overwinter-347501", "original-zebra-overwinter-v3", second["raw"], 2, second["provenance"]),
    ]
    return [*original, *(_case(item["id"], item["family"], item["raw"], item["focus"], item["provenance"])
                         for item in _synthetic(first, second))]


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[Json]:
    if assets is None or archives is None:
        raise FileNotFoundError("V3 component requires --inputs and original --source-archives")
    from observations import identity

    profile_path = root / PROFILE
    profile = json.loads(profile_path.read_bytes())
    phgr, = [source for source in profile["sources"] if source["role"] == "phgr"]
    archive = identity(archives / f"zcash-{phgr['revision']}.tar.gz")
    if archive["sha256"] != phgr["archiveSha256"]:
        _fail("native zcashd source archive pin differs")
    parameters = []
    for parameter in profile["parameters"]:
        pinned = identity(assets / "parameters" / parameter["name"])
        if (pinned["sha256"], pinned["bytes"]) != (parameter["sha256"], parameter["bytes"]):
            _fail(f"parameter pin differs: {parameter['name']}")
        parameters.append(pinned)
    return [identity(profile_path), archive, *parameters, identity(root / V3_347500), identity(root / V3_347501)]
