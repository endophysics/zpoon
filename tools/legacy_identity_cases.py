"""Independent supported-block identity and transaction-Merkle fixtures.

The parser ownership stays with the accepted V1/V2/V3/V4 fixture owners.  This
module only combines their independently discovered transaction intervals and
computes SHA-256d/tree expectations with :mod:`hashlib`; it never imports Lean
or either native adapter.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

import legacy_v1_cases
import sprout_cases
import v4_cases
from observations import identity
from qualification import require

Json = dict[str, Any]
ZEBRA_PIN = "534549fe6b4c851b4785515fd03380cbea9e1a23"
ZCASHD_PIN = "0512e9eb00f97172346e0fac854625d59771e4f7"
PROFILE = Path("profiles/zcash-historical-mainnet-v2.json")
ZEBRA_VECTORS = {
    "genesis": Path("vendor/zebra/zebra-test/src/vectors/block-main-0-000-000.txt"),
    "mainnet-347499": Path("vendor/zebra/zebra-test/src/vectors/block-main-0-347-499.txt"),
    "mainnet-347500": Path("vendor/zebra/zebra-test/src/vectors/block-main-0-347-500.txt"),
    "mainnet-347501": Path("vendor/zebra/zebra-test/src/vectors/block-main-0-347-501.txt"),
    "mainnet-419200": Path("vendor/zebra/zebra-test/src/vectors/block-main-0-419-200.txt"),
    "mainnet-419201": Path("vendor/zebra/zebra-test/src/vectors/block-main-0-419-201.txt"),
    "mainnet-419202": Path("vendor/zebra/zebra-test/src/vectors/block-main-0-419-202.txt"),
}

# Exact independently discovered coordinates protect this corpus against a
# fixture-owner/parser drift.  They are half-open offsets in the original block.
ORIGINAL_ANCHORS: dict[str, tuple[int, str, str, int, tuple[tuple[int, int], ...]]] = {
    "genesis": (1692, legacy_v1_cases.GENESIS_BLOCK_SHA,
                 "00040fe8ec8471911baa1db1266ea15dd06b4a8a5c453883c000b031973dce08", 1487,
                 ((1488, 1692),)),
    "mainnet-347499": (47626, "858097f1d446f7536a93ecc04f4a578c09f2b2aac4cc2e0ed8894889d0989f08",
                         "000000000c4e12f913c1d5f75ca55928653398d6ffde9eff11d2ea3d364fb502", 1487,
                         ((1488, 1610), (1610, 1983), (1983, 2356), (2356, 3137), (3137, 3951),
                          (3951, 5860), (5860, 11303), (11303, 23408), (23408, 35517), (35517, 47626))),
    "mainnet-347500": (1619, "a870d79bb365519745fbbc80f3ed74243e7f8c77884f6cfb81a91382f9315095",
                         "0000000003761c0d0c3974b54bdb425613bbb1eaadd6e70b764de82f195ea243", 1487,
                         ((1488, 1619),)),
    "mainnet-347501": (5749, "6d25e7be962ba7d882280849ac2ef39b04b0bfac5944231a4a942fc123c54625",
                         "000000000a915a2d1d0d438469dfb0c9a7acaee2dd98e41e521e06a9d02458d3", 1487,
                         ((1488, 1646), (1646, 1881), (1881, 3798), (3798, 5749))),
    "mainnet-419200": (1629, "fb3df01be07541070f084369cba454c469f2eaf78da820af28c4580825bcb4a3",
                         "00000000025a57200d898ac7f21e26bf29028bbe96ec46e05b2c17cc9db9e4f3", 1487,
                         ((1488, 1629),)),
    "mainnet-419201": (33078, "82b541417299de7064ddbcdfe6ea23a3dd68e79d2f72ada59e7d3462acdd0300",
                         "00000000014d117faa2ea701b24261d364a6c6a62e5bc4bc27335eb9b3c1e2a8", 1487,
                         ((1488, 1652), (1652, 2840), (2840, 20041), (20041, 24361), (24361, 25550),
                          (25550, 26772), (26772, 27994), (27994, 29217), (29217, 31108), (31108, 33078))),
    "mainnet-419202": (12590, "bbb445f421f8d8102efd66d6564a2ce3db8187d31bcbee8d7f959393cec5685d",
                         "000000000259e0c1db3ae6e90142bb997185f3b359c70ad4e04c4afdc1293889", 1487,
                         ((1488, 1666), (1666, 2500), (2500, 10217), (10217, 12590))),
}


def _fail(detail: str) -> None:
    raise ValueError(f"legacy identity fixture: {detail}")


def _compact(value: int) -> bytes:
    if value < 253:
        return bytes((value,))
    if value <= 0xffff:
        return b"\xfd" + value.to_bytes(2, "little")
    if value <= 0xffffffff:
        return b"\xfe" + value.to_bytes(4, "little")
    return b"\xff" + value.to_bytes(8, "little")


def single(message: bytes) -> bytes:
    return hashlib.sha256(message).digest()


def double(message: bytes) -> bytes:
    return single(single(message))


def _hash(value: bytes) -> Json:
    if len(value) != 32:
        _fail("Hash32 width differs")
    return {"wireHex": value.hex(), "displayHex": value[::-1].hex()}


def _tree(leaves: list[bytes]) -> Json:
    """Independent ordered SHA256d tree and historical tail-mutation oracle."""
    if any(len(leaf) != 32 for leaf in leaves):
        _fail("tree leaf is not 32 bytes")
    nodes = list(leaves)
    levels: list[Json] = []
    mutated = False
    level = 0
    while len(nodes) > 1:
        real = list(nodes)
        tail_equal = len(real) >= 2 and len(real) % 2 == 0 and real[-2] == real[-1]
        mutated = mutated or tail_equal
        padded = real if len(real) % 2 == 0 else [*real, real[-1]]
        pairs = [padded[index:index + 2] for index in range(0, len(padded), 2)]
        messages = [left + right for left, right in pairs]
        first = [single(message) for message in messages]
        parents = [single(value) for value in first]
        levels.append({"level": level, "real": [_hash(value) for value in real],
                       "padded": [_hash(value) for value in padded], "messages": [value.hex() for value in messages],
                       "first": [value.hex() for value in first], "parents": [_hash(value) for value in parents],
                       "tailMutation": tail_equal})
        nodes = parents
        level += 1
    root = nodes[0] if nodes else b"\x00" * 32
    return {"root": _hash(root), "mutated": mutated,
            "duplicateIds": len({leaf for leaf in leaves}) != len(leaves), "levels": levels}


def _stage_entries(job: int, stage: str, values: list[bytes], digests: list[bytes] | None = None) -> list[Json]:
    if digests is not None and len(values) != len(digests):
        _fail("request/reply cardinality differs")
    return [{"job": job, "stage": stage, "index": index, "input": value.hex(),
             **({"digest": digests[index].hex()} if digests is not None else {})}
            for index, value in enumerate(values)]


def trace(job: int, transactions: list[bytes]) -> list[Json]:
    """Expected complete staged narrow-backend transcript for a block."""
    if not transactions:
        return []
    transaction_first = [single(value) for value in transactions]
    transaction_second = [single(value) for value in transaction_first]
    result = [{"requests": _stage_entries(job, "transactions:first", transactions),
               "replies": _stage_entries(job, "transactions:first", transactions, transaction_first)},
              {"requests": _stage_entries(job, "transactions:second", transaction_first),
               "replies": _stage_entries(job, "transactions:second", transaction_first, transaction_second)}]
    for level in _tree(transaction_second)["levels"]:
        messages = [bytes.fromhex(value) for value in level["messages"]]
        first = [bytes.fromhex(value) for value in level["first"]]
        parents = [bytes.fromhex(value["wireHex"]) for value in level["parents"]]
        stage = f"merkle:{level['level']}"
        result.extend((
            {"requests": _stage_entries(job, stage + ":first", messages),
             "replies": _stage_entries(job, stage + ":first", messages, first)},
            {"requests": _stage_entries(job, stage + ":second", first),
             "replies": _stage_entries(job, stage + ":second", first, parents)},
        ))
    return result


def tree_trace(job: int, leaves: list[bytes]) -> list[Json]:
    result: list[Json] = []
    for level in _tree(leaves)["levels"]:
        messages = [bytes.fromhex(value) for value in level["messages"]]
        first = [bytes.fromhex(value) for value in level["first"]]
        parents = [bytes.fromhex(value["wireHex"]) for value in level["parents"]]
        stage = f"merkle:{level['level']}"
        result.extend((
            {"requests": _stage_entries(job, stage + ":first", messages),
             "replies": _stage_entries(job, stage + ":first", messages, first)},
            {"requests": _stage_entries(job, stage + ":second", first),
             "replies": _stage_entries(job, stage + ":second", first, parents)},
        ))
    return result




def _parse(name: str, raw: bytes) -> Json:
    return (v4_cases.parse_block(raw) if name.startswith("mainnet-419")
            else sprout_cases.parse_block(raw, overwinter=True))


def _original(name: str, raw: bytes, path: str) -> Json:
    parsed = _parse(name, raw)
    size, raw_sha, block_hash, header_stop, spans = ORIGINAL_ANCHORS[name]
    observed_spans = tuple((item["start"], item["stop"]) for item in parsed["transactions"])
    require((len(raw), hashlib.sha256(raw).hexdigest(), parsed["projection"]["hash"], parsed["headerStop"], observed_spans)
            == (size, raw_sha, block_hash, header_stop, spans), f"{name}: original source or independently parsed coordinates differ")
    return _case(name, "original-supported-block", raw, parsed, {
        "kind": "original-zebra-vector",
        "distribution": {"repository": "https://github.com/ZcashFoundation/zebra", "revision": ZEBRA_PIN, "path": path},
        "nativeAuthority": {"repository": "https://github.com/zcash/zcash", "revision": ZCASHD_PIN},
        "parentBlock": {"blockHashDisplay": block_hash, "rawSha256": raw_sha, "decodedBytes": size},
        "extraction": "Full original block retained; transaction intervals are independently rediscovered by the accepted fixture parser.",
    })


def _case(identifier: str, family: str, raw: bytes, parsed: Json, provenance: Json, *, prefix: bytes = b"") -> Json:
    transactions = [raw[item["start"]:item["stop"]] for item in parsed["transactions"]]
    leaves = [double(value) for value in transactions]
    tree = _tree(leaves)
    header = raw[:parsed["headerStop"]]
    claimed = header[36:68]
    offset = len(prefix)
    result = {
        "transactions": [{"start": offset + item["start"], "stop": offset + item["stop"],
                          "idWire": leaf.hex(), "idDisplay": leaf[::-1].hex()}
                         for item, leaf in zip(parsed["transactions"], leaves, strict=True)],
        "rootWire": tree["root"]["wireHex"], "rootDisplay": tree["root"]["displayHex"],
        "claimedRootWire": claimed.hex(), "matchesHeader": tree["root"]["wireHex"] == claimed.hex(),
        "mutated": tree["mutated"], "duplicateIds": tree["duplicateIds"],
    }
    return {"id": identifier, "family": family, "raw": raw, "inputPrefix": prefix,
            "provenance": provenance, "headerSpan": [offset, offset + parsed["headerStop"]],
            "transactionSpans": [[offset + item["start"], offset + item["stop"]] for item in parsed["transactions"]],
            "transactions": transactions, "leaves": leaves, "tree": tree, "expected": result}


def _source_transaction(case: Json, index: int) -> tuple[bytes, Json]:
    transaction = case["transactions"][index]
    return transaction, {"parent": case["provenance"]["parentBlock"], "transactionIndex": index,
                         "transactionSpan": case["transactionSpans"][index],
                         "sha256": hashlib.sha256(transaction).hexdigest()}


def _frame(header: bytes, transactions: list[bytes], *, root: bytes | None = None) -> bytes:
    if root is None:
        root = _tree([double(value) for value in transactions])["root"]
        root = bytes.fromhex(root["wireHex"])
    if len(header) < 68 or len(root) != 32:
        _fail("synthetic header/root width differs")
    changed = bytearray(header)
    changed[36:68] = root
    return bytes(changed) + _compact(len(transactions)) + b"".join(transactions)


def _synthetic(originals: dict[str, Json]) -> list[Json]:
    v1, v1_source = _source_transaction(originals["genesis"], 0)
    v2, v2_source = _source_transaction(originals["mainnet-347499"], 5)
    alias = (4).to_bytes(4, "little") + v2[4:]
    v3, v3_source = _source_transaction(originals["mainnet-347501"], 2)
    v4_spend_output, v4_spend_output_source = _source_transaction(originals["mainnet-419202"], 3)
    v4_joinsplit, v4_joinsplit_source = _source_transaction(originals["mainnet-419201"], 8)
    header = originals["mainnet-419202"]["raw"][:1487]
    shared = {
        "kind": "synthetic-supported-representation",
        "effectiveV2Alias": "The unflagged raw word 4 retains the effective-V2 layout and is hashed unchanged.",
        "sourceTransactions": {"v1": v1_source, "effectiveV2": v2_source, "v3JoinSplit": v3_source,
                               "v4SpendOutput": v4_spend_output_source, "v4JoinSplit": v4_joinsplit_source},
        "disposition": "Well-framed representation fixtures only; no proof verification, PoW, admission, or ancestry claim.",
    }
    representations = [v1, alias, v3, v4_spend_output, v4_joinsplit]
    ordered = _frame(header, representations)
    changed_header = bytearray(ordered)
    changed_header[36] ^= 1
    changed_transactions = bytearray(ordered)
    parsed = v4_cases.parse_block(ordered)["transactions"]
    sapling, joinsplit = parsed[3]["spans"], parsed[4]["spans"]
    changed_offsets = {
        "saplingProof": sapling["spendSpans"][0]["fields"]["proof"][0],
        "saplingCiphertext": sapling["saplingOutputSpans"][0]["fields"]["encryptedCiphertext"][0],
        "bindingSignature": sapling["bindingSigSpan"][1] - 1,
        "joinSplitSignature": joinsplit["authorizationSpan"][1] - 1,
    }
    for offset in changed_offsets.values():
        changed_transactions[offset] ^= 1
    candidates = [
        ("synthetic-representations", "synthetic-supported-representations", ordered, shared, b"\xa5\x5a"),
        ("synthetic-header-only", "synthetic-header-only", bytes(changed_header),
         {**shared, "mutation": "Claimed header transaction-root byte changed; transaction bytes remain identical."}, b""),
        ("synthetic-ordering", "synthetic-transaction-ordering", _frame(header, list(reversed(representations))),
         {**shared, "mutation": "Transaction occurrence order reversed before root construction."}, b""),
        ("synthetic-changed-transactions", "synthetic-supported-representations", bytes(changed_transactions),
         {**shared, "mutation": "Change opaque transaction bytes, retaining the original claimed root.",
          "changedOffsets": changed_offsets}, b""),
        ("synthetic-empty-frame", "synthetic-mutation-shape", _frame(header, []),
         {**shared, "mutation": "Empty structural framing, not block admission."}, b""),
    ]
    # These names correspond directly to the historical final-real-pair rule.
    for identifier, leaves, description in (
        ("synthetic-odd-padding", [v1, alias, v3], "odd padding is synthetic and is not a historical tail mutation"),
        ("synthetic-final-real-pair", [v1, alias, v3, v3], "equal final real pair sets historical mutation"),
        ("synthetic-early-equal-siblings", [v1, v1, alias, v3], "equal early siblings do not set the historical tail flag"),
        ("synthetic-nonadjacent-duplicate", [v1, alias, v1], "nonadjacent duplicate IDs are distinct from historical mutation"),
        ("synthetic-upper-level-tail", [v1, alias, v1, alias], "an equal final real pair at the upper level sets historical mutation"),
    ):
        candidates.append((identifier, "synthetic-mutation-shape", _frame(header, leaves),
                           {**shared, "mutation": description}, b""))
    result = []
    for identifier, family, raw, provenance, prefix in candidates:
        parsed = v4_cases.parse_block(raw)
        words = [int.from_bytes(raw[item["start"]:item["start"] + 4], "little") for item in parsed["transactions"]]
        result.append(_case(identifier, family, raw, parsed, {**provenance, "rawVersionWords": words}, prefix=prefix))
    return result


def originals_and_synthetics(root: Path) -> list[Json]:
    originals = {
        name: _original(name, bytes.fromhex((root / path).read_text(encoding="utf-8")), str(path))
        for name, path in ZEBRA_VECTORS.items()
    }
    total_bytes = sum(len(item["raw"]) for item in originals.values())
    total_transactions = sum(len(item["transactions"]) for item in originals.values())
    require((total_bytes, total_transactions) == (103983, 31), "seven original blocks do not retain the required 103,983/31 coverage")
    return [*originals.values(), *_synthetic(originals)]


def tree_cases(originals: list[Json]) -> list[Json]:
    """Explicit pure tree vectors, including every adversarial shape in the brief."""
    asymmetric = [bytes((offset + index) % 256 for index in range(32)) for offset in (1, 67, 149, 211, 239)]
    source_odd = next(item for item in originals if item["id"] == "mainnet-347499")
    records = [
        ("empty", []), ("singleton", asymmetric[:1]), ("two", asymmetric[:2]), ("odd-padding", asymmetric[:3]),
        ("five", asymmetric), ("original-347499-odd-intermediate", source_odd["leaves"]),
        ("final-real-pair", [asymmetric[0], asymmetric[1], asymmetric[2], asymmetric[2]]),
        ("early-equal-siblings", [asymmetric[0], asymmetric[0], asymmetric[1], asymmetric[2]]),
        ("nonadjacent-duplicate", [asymmetric[0], asymmetric[1], asymmetric[0]]),
        ("upper-level-tail", [asymmetric[0], asymmetric[1], asymmetric[0], asymmetric[1]]),
    ]
    results = {name: _tree(leaves) for name, leaves in records}
    odd, even = results["odd-padding"], results["final-real-pair"]
    require(odd["root"] == even["root"] and not odd["mutated"] and even["mutated"],
            "the selected padding shapes do not distinguish mutation at the same root")
    for name in ("early-equal-siblings", "nonadjacent-duplicate"):
        require(results[name]["duplicateIds"] and not results[name]["mutated"],
                f"{name}: selected intermediates must distinguish duplicates from historical mutation")
    require([level["tailMutation"] for level in results["upper-level-tail"]["levels"]] == [False, True],
            "upper-level-tail: mutation must appear only in the second real level")
    return [{"id": "tree-" + name, "leaves": leaves,
             "expected": {key: results[name][key] for key in ("root", "mutated", "duplicateIds")}}
            for name, leaves in records]


def primitive_cases() -> list[Json]:
    messages = [b"", b"abc", *(bytes(range(size)) for size in (32, 55, 56, 63, 64, 65, 128))]
    expected = [single(message).hex() for message in messages]
    require(expected[:2] == [
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
    ], "independent SHA-256 oracle disagrees with known-answer vectors")
    return [{"id": "single-sha-known-and-padding", "messages": messages, "expected": expected}]


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[Json]:
    if assets is None or archives is None:
        raise FileNotFoundError("historical legacy identity requires --inputs and --source-archives")
    profile = json.loads((root / PROFILE).read_bytes())
    phgr, = [item for item in profile["sources"] if item["role"] == "phgr"]
    archive = identity(archives / f"zcash-{phgr['revision']}.tar.gz")
    require(archive["sha256"] == phgr["archiveSha256"], "native zcashd archive pin differs")
    parameters = []
    for parameter in profile["parameters"]:
        current = identity(assets / "parameters" / parameter["name"])
        require((current["sha256"], current["bytes"]) == (parameter["sha256"], parameter["bytes"]),
                f"native parameter pin differs: {parameter['name']}")
        parameters.append(current)
    paths = [root / PROFILE, root / "Cargo.lock", *(root / value for value in ZEBRA_VECTORS.values())]
    return [identity(path) for path in paths] + [archive, *parameters]
