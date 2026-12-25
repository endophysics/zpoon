"""Selected campaign and common validators for live and retained observations.

These checks associate evidence; they do not execute the native workers or
prove reachability or correctness of their reported verification results.
"""

import copy
import hashlib
import json
from dataclasses import dataclass


PREFIX = b"IRONWOOD_BOUNDARY "
PALLAS_BASE = int("40000000000000000000000000000000224698fc094cf91b992d30ed00000001", 16)
PALLAS_SCALAR = int("40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001", 16)
PARAMS = "773ee1d3dcc65a13e97e4d88119d1d20fb12a8db4443361f370c75bdc2c91382"
REVISION = "PostNu6_3"
RESULT = "zpoon-ironwood-native-qualification-v1"


@dataclass(frozen=True)
class Historical:
    height: int
    ordinal: int
    kind: int
    format: int
    flags: int
    count: int
    stage: str = "accept"
    formal: str | None = "formalAccept"
    corpus_control: bool = False

    @property
    def pool(self):
        return "orchard" if self.kind == 11 else "ironwood"


@dataclass(frozen=True)
class Split:
    height: int
    ordinal: int
    pool: str
    format: int
    flags: int
    campaign: str
    block: str
    formal: str = "formalAccept"


@dataclass(frozen=True)
class Control:
    formal: str | None = None
    proof_accepts: bool = False
    failure: tuple[str, str, int | None] | None = None
    bad_signatures: tuple[int, ...] = ()  # Positions after the aggregate proof call.
    instrumentation: str | None = None


# Each entry is an independent expectation, not a discovery rule over submitted
# files. Historical/Split positives own an occurrence; controls never do.
HISTORICAL = {
    "h420-ironwood-one-coinbase": Historical(420, 0, 15, 6, 6, 1),
    "h421-ironwood-one": Historical(421, 1, 15, 6, 7, 1),
    "h422-v5-orchard-multi": Historical(422, 1, 11, 5, 3, 2),
    "h424-v6-orchard-multi": Historical(424, 1, 11, 6, 3, 2),
    "h424-v6-ironwood-one": Historical(424, 1, 15, 6, 7, 1),
    "h428-v6-ironwood-multi": Historical(428, 2, 15, 6, 7, 2),
    "h422-wrong-pool": Historical(422, 1, 15, 5, 3, 2, "dispatch", None),
    "nu63-mixed-ironwood-proof-invalid": Historical(424, 1, 15, 6, 7, 1, "proof", "formalReject", True),
    "nu63-fixed-circuit-v5-orchard": Historical(422, 1, 11, 5, 3, 1, "proof", "formalReject", True),
    "nu63-ironwood-proof-short": Historical(420, 0, 15, 6, 6, 1, "parse", None, True),
    "nu63-ironwood-proof-long": Historical(420, 0, 15, 6, 6, 1, "parse", None, True),
    "h424-bad-binding": Historical(424, 1, 15, 6, 7, 1, "signature", None),
}
SPLIT = {
    "v7-h601-ironwood": Split(601, 3, "ironwood", 7, 7, "expired-09-h601", "h601"),
    "v7-h602-ironwood-disabled-spends": Split(602, 0, "ironwood", 7, 6, "expired-14-h602", "h602"),
    "split-h603-v5-orchard": Split(603, 1, "orchard", 5, 3, "expired-16-h603", "h603"),
    "v7-h603-orchard": Split(603, 1, "orchard", 7, 3, "modern-spends-05-h603-v7", "h603-v7"),
}
CONTROLS = {
    "truncated": Control(failure=("proof-length", "proof", None)),
    "trailing": Control(failure=("proof-length", "proof", None)),
    "noncanonical-field": Control(failure=("field-encoding", "actions.nf", 0)),
    "swapped-columns": Control("formalReject"),
    "tampered-column": Control("formalReject"),
    "equal-columns-distinct-ordinals": Control("formalReject", bad_signatures=(1, 2)),
    "wrong-pool": Control(failure=("flags", "flags", None)),
    "wrong-pool-with-legal-flags": Control("formalReject"),
    "wrong-count": Control(failure=("proof-length", "proof", None)),
    "wrong-count-with-valid-length-proof": Control("formalReject", bad_signatures=(1,)),
    "substituted-valid-proof": Control("formalReject"),
    "signature-only-failure": Control("formalAccept", True, bad_signatures=(0,)),
    "wrong-selected-key": Control("keyMismatch", instrumentation="wrong-key"),
    "raw-truncated": Control("unsupported", instrumentation="raw-length"),
    "raw-trailing": Control("unsupported", True, instrumentation="raw-length"),
}
CASES = {**HISTORICAL, **SPLIT, **CONTROLS}
PROOF_CASES: dict[str, str] = {name: case.formal for name, case in CASES.items() if case.formal is not None}
ADAPTER_FAILURES = {
    "wrong-field": "key-description/transcript representative difference",
    "omitted-restriction-cell": "ordered Action instance difference",
    "substituted-proof": "proof payload difference",
    "key-description-mismatch": "key-description/transcript representative difference",
    "copied-valid-result": "ordered Action instance difference",
}
HISTORICAL_ROOT_FILES = {"manifest.json", "prefix.index.jsonl", "controls.index.jsonl"}
EXECUTABLE_ROLES = ("historical_original", "historical_capture", "v7_original", "v7_capture", "v7_control")


def require(condition, label):
    if not condition:
        raise ValueError(label)


def unique_fields(items):
    result = dict(items)
    require(len(result) == len(items), "duplicate JSON field")
    return result


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique_fields)


def read_json(path):
    return decode(path.read_bytes())


def same_json(actual, expected):
    """JSON booleans are not integer counters, indices or receipt flags."""
    if type(actual) is not type(expected):
        return False
    if isinstance(expected, dict):
        return actual.keys() == expected.keys() and all(same_json(actual[k], v) for k, v in expected.items())
    if isinstance(expected, (list, tuple)):
        return len(actual) == len(expected) and all(same_json(a, b) for a, b in zip(actual, expected))
    return actual == expected


def naturals(record, label, *fields):
    """JSON numbers representing Nat, not truth values, decimals or strings."""
    for field in fields:
        value = record.get(field)
        require(type(value) is int and value >= 0, f"{label}.{field}: expected a natural number")


def proof_numbers(capture):
    naturals(capture, "proof", "count", "proofBytes", "items", "item", "k", "paramsBytes")


def reader_numbers(read):
    naturals(read, "proofRead", "item", "supplied", "read", "remaining")


def lines(raw):
    return list(map(decode, raw.splitlines()))


def read_exchange(path, count):
    raw = path.read_bytes()
    return [decode(raw)] if count == 1 else lines(raw)


def encode(value):
    return (json.dumps(value, separators=(",", ":"), sort_keys=True) + "\n").encode()


def write_json(path, value):
    path.write_bytes(encode(value))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def hex_bytes(text, length=None):
    raw = bytes.fromhex(text)
    require(raw.hex() == text and (length is None or len(raw) == length), "noncanonical hex")
    return raw


def span(raw, bounds):
    start, stop = bounds
    require(0 <= start < stop <= len(raw), "source span outside original bytes")
    return raw[start:stop]


def event(events, name):
    found = [e for e in events if e["event"] == name]
    require(len(found) == 1, f"expected one native {name} event, got {len(found)}")
    return found[0]


def event_order(events, *names):
    require([e["event"] for e in events] == list(names), "wrong native event inventory/order")


def compact(value):
    if value < 253:
        return bytes([value])
    for width, tag in [(2, 253), (4, 254), (8, 255)]:
        if value < 1 << (8 * width):
            return bytes([tag]) + value.to_bytes(width, "little")
    raise ValueError("CompactSize value too large")


def compact_at(raw, start, limit):
    require(start < limit <= len(raw), "truncated CompactSize")
    tag = raw[start]
    if tag < 253:
        return tag, start + 1
    stop = start + 1 + (2 << (tag - 253))
    require(stop <= limit, "truncated CompactSize")
    value = int.from_bytes(raw[start + 1:stop], "little")
    require(raw[start:stop] == compact(value), "noncanonical CompactSize")
    return value, stop


def block_header(raw):
    size, start = compact_at(raw, 140, len(raw))
    header = span(raw, [0, start + size])
    return header, hashlib.sha256(hashlib.sha256(header).digest()).digest()


def compare_input(proof, rows, capture, *, modulus=PALLAS_BASE):
    proof_numbers(capture)
    require(capture["count"] == len(rows) == len(capture["instances"]), "Action count difference")
    require(capture["instances"] == [[row] for row in rows], "ordered Action instance difference")
    require(capture["proof"] == proof, "proof payload difference")
    require(capture["proofBytes"] == len(hex_bytes(proof)), "proof byte count difference")
    require(capture["items"] == 1 and capture["item"] == 0, "not one proof-bundle invocation")
    for row in rows:
        require(len(row) == 10, "wrong instance arity")
        require(all(int.from_bytes(hex_bytes(cell, 32), "little") < modulus for cell in row), "invalid Vesta scalar")
    require((capture["k"], capture["paramsBytes"], capture["paramsBlake2b256"]) == (11, 131140, PARAMS),
            "native parameter identity difference")
    pin = hex_bytes(capture["vkPinned"])
    digest = hashlib.blake2b(len(pin).to_bytes(8, "little") + pin, digest_size=64,
                             person=b"Halo2-Verify-Key").digest()
    require((int.from_bytes(digest, "little") % modulus).to_bytes(32, "little").hex()
            == capture["vkTranscript"], "key-description/transcript representative difference")
    require((capture["keyPersonalization"], capture["transcriptPersonalization"], capture["challenge"])
            == ("Halo2-Verify-Key", "Halo2-Transcript", "Challenge255"), "transcript construction difference")


def qualified_proof(events, path, proof, rows, *, accepted, revision=REVISION, remaining=0):
    capture = event(events, "proof")
    require(capture["path"] == path, "wrong native invocation")
    compare_input(proof, rows, capture)
    read = event(events, "proofRead")
    reader_numbers(read)
    require((read["path"], read["item"], read["supplied"]) == (path, 0, capture["proofBytes"]), "different proof reader")
    require(read["read"] > 0 and read["read"] + read["remaining"] == read["supplied"], "inconsistent reader counters")
    require(type(read["returnedOk"]) is bool and (read["errorHex"] is None) is read["returnedOk"],
            "inconsistent reader status")
    if not read["returnedOk"]:
        require(hex_bytes(read["errorHex"]), "missing reader error")
    require(event(events, "keySelection")["revision"] == revision, "wrong selected circuit revision")
    if path == "singletonBatch":
        verdict = event(events, "batchVerdict")
        naturals(verdict, "batchVerdict", "items")
        require(verdict["items"] == 1 and verdict["accepted"] is accepted, "unexpected singleton batch verdict")
    else:
        require(read["returnedOk"] is accepted, "unexpected single verification verdict")
    if read["returnedOk"]:
        require(read["remaining"] == remaining, "successful reader had unexpected proof consumption")
    require(not accepted or read["returnedOk"], "proof acceptance after a reader error")
    return {**capture, "revision": revision, "read": read, "accepted": accepted}


def point_encoding(x, y):
    # Instance cells are canonical; match both wire coordinates, including the
    # exceptional identity representation, without invoking a verifier.
    if not (x or y):
        return "00" * 32
    require((y * y - x * x * x - 5) % PALLAS_BASE == 0, "invalid Action instance point")
    return (x | ((y & 1) << 255)).to_bytes(32, "little").hex()


def compare_rows(pool, flags, anchor, actions, rows):
    require(len(rows) == len(actions), "wrong Action row count")
    expected_bits = [int(flag).to_bytes(32, "little").hex()
                     for flag in (flags & 1 != 0, flags & 2 != 0, pool == "orchard" or flags & 4 == 0)]
    for a, row in zip(actions, rows):
        require((row[0], row[3], row[6]) == (anchor, a["nf"], a["cmx"]) and row[7:] == expected_bits,
                "Action instance field/pool/flag readback differs")
        _, cvx, cvy, _, rkx, rky, *_ = (int.from_bytes(hex_bytes(cell, 32), "little") for cell in row)
        require(point_encoding(cvx, cvy) == a["cv"] and point_encoding(rkx, rky) == a["rk"],
                "Action instance point readback differs")


def compare_wire_effects(raw, actions):
    require(len(raw) == 820 * len(actions), "original Action widths differ")
    for i, action in enumerate(actions):
        start = i * 820
        fields = b"".join(hex_bytes(action[name], 32) for name in ("cv", "nf", "rk", "cmx", "epk"))
        require(raw[start:start + 160] == fields, f"original Action {i} fields differ")


def check_legacy_bundle(raw, end, actions, flags, balance, anchor, proof, sigs):
    count, frame = compact(len(actions)), compact(len(proof))
    tail = bytes([flags]) + balance.to_bytes(8, "little", signed=True) + anchor + frame + proof + b"".join(sigs)
    start = end - len(tail) - 820 * len(actions) - len(count)
    fields = start + len(count)
    effect_end = end - len(tail)
    require(raw[start:fields] == count and raw[effect_end:end] == tail, "original Action authorization frame differs")
    compare_wire_effects(raw[fields:effect_end], actions)
    proof_stop = end - 64 * len(sigs)
    return [start, end], [proof_stop - len(proof), proof_stop]


def historical_project(raw):
    return {"schemaVersion": 2, "command": "project", "rawBlock": raw.hex()}


def historical_job(spec, block, profile_sha):
    return dict(blockHash=block["hash"], parentHash=block["parentHash"], rawSha256=block["rawSha256"],
                profileSha256=profile_sha, height=spec.height, txIndex=spec.ordinal, joinSplitIndex=0, kind=spec.kind,
                previousOutputs=[], saplingFrontier="", sproutFrontier="", orchardFrontier="", ironwoodFrontier="",
                sproutAnchorTrees=[], history=None)


def historical_execute(job):
    return {"schemaVersion": 2, "command": "execute", "jobs": [job]}


def historical_context(evidence):
    manifest = read_json(evidence / "historical-manifest.json")
    profile = (evidence / "historical-profile.json").read_bytes()
    prefix = (evidence / "historical-prefix.index.jsonl").read_bytes()
    controls = (evidence / "historical-controls.index.jsonl").read_bytes()
    profile_sha = sha(profile)
    require((manifest["profileSha256"], manifest["indexSha256"], manifest["controlsSha256"])
            == (profile_sha, sha(prefix), sha(controls)), "historical corpus index/profile identity differs")
    profile = decode(profile)
    require(profile["profileId"] == manifest["profileId"], "historical corpus profile differs")
    activations = profile["consensus"]["activations"]
    require(same_json((activations["nu6_3"], activations["nu7"]), (420, 480)), "wrong historical parent-policy revision schedule")
    index = lines(prefix)
    naturals(manifest, "historical manifest", "firstHeight", "lastHeight")
    require(same_json([e["height"] for e in index], list(range(manifest["firstHeight"], manifest["lastHeight"] + 1))),
            "historical prefix heights are missing, repeated or reordered")
    entries = {e["height"]: e for e in index}
    index = lines(controls)
    negative = {e["name"]: e for e in index}
    require(len(negative) == len(index), "repeated historical control in corpus index")
    return profile_sha, entries, negative


def validate_historical(name, spec, raw, request, replies, projection, events, context, original=None):
    profile_sha, index, negatives = context
    entry = negatives[name] if spec.corpus_control else index[spec.height]
    header, block_hash = block_header(raw)
    parent = raw[4:36][::-1].hex()
    raw_sha = sha(raw)
    require(parent == index[spec.height - 1]["blockHash"], "wrong historical parent block")
    if spec.corpus_control:
        require(same_json((entry["parentHash"], entry["parentHeight"], entry["witnessHeight"], entry["targetedNativeKind"]),
                          (parent, spec.height - 1, spec.height, None if spec.stage == "parse" else spec.kind)),
                "wrong historical control index/stage identity")
    else:
        require(entry["blockHash"] == block_hash[::-1].hex(), "wrong historical source block")
    if spec.stage == "signature":
        original_raw, original_proof = original
        end = original_proof["bundleSpan"][1]
        require(raw == original_raw[:end - 64] + bytes(64) + original_raw[end:], "wrong historical binding signature mutation")
    else:
        require(raw_sha == entry["rawSha256"], "historical original block/index identity differs")
    project = historical_project(raw)
    require(same_json(replies[0], projection) and same_json(projection["schemaVersion"], 2), "historical projection response differs")
    if spec.stage == "parse":
        size = 4991 if name.endswith("short") else 4993
        require(same_json(request, [project]) and len(replies) == 1, "unexpected historical parse request inventory")
        require((projection["outcome"], projection["stage"], projection["reasonCode"]) == ("rejected", "parse", "non_canonical_block")
                and f"non-canonical length {size}; expected 4992 bytes" in projection["reason"],
                "wrong historical proof-length rejection stage")
        original_raw, original_proof = original
        lo, hi = original_proof["proofSpan"]
        proof = hex_bytes(original_proof["proof"])
        changed = proof[:-1] if size < len(proof) else proof + bytes(1)
        require(raw == original_raw[:lo - len(compact(len(proof)))] + compact(size) + changed + original_raw[hi:],
                "wrong historical proof-length mutation")
        event_order(events)
        return None

    require(projection["outcome"] == "ok", "historical projection did not succeed")
    block = projection["block"]
    require(same_json((block["hash"], block["parentHash"], block["rawSha256"], block["rawSize"]),
                      (block_hash[::-1].hex(), parent, raw_sha, len(raw))), "historical projected block identity differs")
    job = historical_job(spec, block, profile_sha)
    require(same_json(request, [project, historical_execute(job)]) and len(replies) == 2, "wrong historical dispatch request/job identity")
    count, first_tx = compact_at(raw, len(header), len(raw))
    txs = block["transactions"]
    require(count == len(txs) and 0 <= spec.ordinal < count, "wrong historical transaction inventory")
    sizes = [item["rawSize"] for item in txs]
    require(all(type(s) is int and s > 0 for s in sizes) and first_tx + sum(sizes) == len(raw), "wrong historical transaction framing")
    tx_start = first_tx + sum(sizes[:spec.ordinal])
    tx_end = tx_start + sizes[spec.ordinal]
    tx = txs[spec.ordinal]
    require(same_json(tx["version"], spec.format) and tx["overwintered"] is True
            and raw[tx_start:tx_start + 4] == (0x80000000 | spec.format).to_bytes(4, "little"), "wrong historical source format")
    require(all(same_json(i["index"], 4294967295) for i in tx["inputs"]), "historical dispatch needs transparent prevouts")
    reply = replies[1]
    require(same_json(reply["schemaVersion"], 2), "wrong historical reply schema")
    if spec.stage == "dispatch":
        require((reply["outcome"], reply["stage"], reply["code"])
                == ("operational", "execute", "Ironwood primitive targets an unsupported transaction version")
                and "receipts" not in reply and tx[spec.pool] is None,
                "wrong historical pool not separated at dispatch")
        event_order(events)
        return None

    require(reply["outcome"] == "ok", "historical execution did not return a receipt")
    receipt, = reply["receipts"]
    accepted = spec.stage == "accept"
    require(same_json(receipt["job"], job) and receipt["ok"] is accepted
            and receipt["code"] == ("ok" if accepted else spec.pool), "unexpected historical receipt identity/verdict")
    require(same_json((receipt["proofs"], receipt["spendSignatures"], receipt["bindingSignatures"]),
                      (1, spec.count, 1) if accepted else (0, 0, 0)), "historical receipt work inventory differs")
    leaf = receipt["actionAuthorization"]
    require(type(leaf["balance"]) is int and
            same_json((leaf["pool"], leaf["format"], leaf["revision"], leaf["source"], leaf["flags"]),
                      (spec.pool, spec.format, "postNu63", "zebra-halo2-item-input", spec.flags)),
            "wrong historical source pool/format/revision/flags")
    actions = [{**a, "nf": a["nullifier"], "epk": a["ephemeralKey"]} for a in leaf["actions"]]
    require(same_json([a["ordinal"] for a in actions], list(range(spec.count))),
            "wrong historical Action inventory/order")
    proj = tx[spec.pool]
    anchor = hex_bytes(leaf["anchor"], 32)
    proof = hex_bytes(leaf["proof"], 2720 + 2272 * spec.count)
    require(same_json((proj["anchor"], proj["valueBalance"], proj["proofLength"], proj["enableSpends"],
                       proj["enableOutputs"], proj["enableCrossAddress"]),
                      (anchor[::-1].hex(), leaf["balance"], len(proof), bool(spec.flags & 1), bool(spec.flags & 2), bool(spec.flags & 4)))
            and proj["actions"] == [{"nullifier": hex_bytes(a["nf"], 32)[::-1].hex(),
                                     "commitment": hex_bytes(a["cmx"], 32)[::-1].hex()} for a in actions],
            "historical projected Action bundle differs")
    signatures = [e for e in events if e["event"] == "signature"]
    targets = [("actionSignature", i, a["rk"], a["signature"]) for i, a in enumerate(actions)]
    targets.append(("binding", None, leaf["bindingKey"], leaf["bindingSignature"]))
    hex_bytes(leaf["sighash"], 32)
    require(len(signatures) == len(targets), "historical signature inventory differs")
    for sig, (role, i, key, signature) in zip(signatures, targets):
        hex_bytes(key, 32)
        require(same_json(sig, dict(event="signature", role=role, index=i, key=key, signature=signature, message=leaf["sighash"])),
                "historical signature role/index/key/message/bytes differ")
    # In V6 the Ironwood component follows Orchard. Locate the selected
    # component from the projected transaction boundary and source framing.
    following = tx["ironwood"] if spec.pool == "orchard" and spec.format == 6 else None
    bundle_end = tx_end
    if spec.pool == "orchard" and spec.format == 6:
        bundle_end -= 1 if following is None else (
            len(compact(len(following["actions"]))) + 820 * len(following["actions"]) + 41
            + len(compact(following["proofLength"])) + following["proofLength"] + 64 * (len(following["actions"]) + 1))
    bundle, proof_span = check_legacy_bundle(raw, bundle_end, actions, spec.flags, leaf["balance"], anchor, proof,
                                             [hex_bytes(v[3], 64) for v in targets])
    require(tx_start < bundle[0], "historical bundle outside selected transaction")
    occurrence = dict(event="occurrence", flags=spec.flags, pool=spec.pool, format=spec.format,
                      transaction=[tx_start, tx_end], bundle=bundle, proof=proof_span, rawSha256=raw_sha,
                      blockHash=job["blockHash"], parentHash=parent, height=spec.height, txIndex=spec.ordinal, upgrade="Nu6_3")
    require(same_json(event(events, "occurrence"), occurrence), "historical occurrence identity/spans differ")
    require(event(events, "keySelection")["revision"] == REVISION, "wrong selected historical circuit revision")
    batch = event(events, "signatureBatchVerdict")
    naturals(batch, "signatureBatchVerdict", "count")
    require(batch["count"] == len(targets) and batch["accepted"] is (spec.stage != "signature"),
            "wrong historical signature batch verdict/inventory")
    prefix = ["occurrence", "keySelection", *(["signature"] * len(targets)), "signatureBatchVerdict"]
    rows = [a["instance"] for a in actions]
    if spec.stage == "signature":
        event_order(events, *prefix)
        require(leaf["proof"] == original_proof["proof"] and leaf["bindingSignature"] == "00" * 64
                and signatures[:-1] == original_proof["signatureCalls"][:-1]
                and signatures[-1] == {**original_proof["signatureCalls"][-1], "signature": "00" * 64},
                "historical signature-only case changed proof or signature inputs")
        return None
    event_order(events, *prefix, "proof", "proofRead", "batchVerdict")
    captured = qualified_proof(events, "singletonBatch", leaf["proof"], rows, accepted=accepted)
    require(captured["read"]["returnedOk"] is (name != "nu63-mixed-ironwood-proof-invalid"),
            "wrong historical proof-reader versus batch failure stage")
    compare_rows(spec.pool, spec.flags, leaf["anchor"], actions, rows)
    return {**captured, "sourceSha256": raw_sha, "blockHash": job["blockHash"], "parentHash": parent,
            "pool": spec.pool, "ordinal": spec.ordinal, "format": spec.format, "transaction": [tx_start, tx_end],
            "bundleSpan": bundle, "proofSpan": proof_span, "flags": spec.flags, "signatureCalls": signatures}


def retained_historical_acceptance(record, proof, profile_sha):
    mixed = record["cases"]["mixed-repair"]
    candidate, reference = mixed["candidate"], mixed["reference"]
    require(candidate["outcome"] == reference["outcome"] == "accepted" and candidate["failedNativeKind"] is None
            and same_json(candidate["response"], {"schemaVersion": 2, "outcome": "accepted", "height": 424,
                                                  "blockHash": proof["blockHash"]})
            and reference["stage"] == "commit" and reference["reasonCode"] == "ok",
            "retained historical h424 acceptance differs from the original occurrence")
    comparison = mixed["comparison"]["accepted"]
    state = comparison["state"]
    require(same_json((state["tip"], state["height"], state["profileSha256"], state["era"]),
                      (proof["blockHash"], 424, profile_sha, "nu6_3")), "retained historical acceptance state differs")
    snapshots = comparison["snapshots"]
    require([entry["source"] for entry in snapshots] == ["candidate", "canopy-reference"]
            and all(same_json((entry["snapshot"]["identity"]["tip"], entry["snapshot"]["identity"]["height"]),
                              (proof["blockHash"], 424)) for entry in snapshots), "retained historical acceptance snapshots differ")


def v7_frame(raw, start, stop):
    """Read only the three outer maps and their indexed frame locations."""
    cursor = start + 16
    maps = []
    for variable in (False, True, True):
        count, cursor = compact_at(raw, cursor, stop)
        require(count <= (stop - cursor) // (3 if variable else 10), "truncated V7 map")
        entries = []
        for _ in range(count):
            entry = cursor
            tag, cursor = compact_at(raw, cursor, stop)
            variant, cursor = compact_at(raw, cursor, stop)
            if variable:
                width, cursor = compact_at(raw, cursor, stop)
                body = [cursor, cursor + width]
            else:
                width = 8
                body = [entry, int.from_bytes(raw[cursor:cursor + width], "little", signed=True)]
            cursor += width
            require(cursor <= stop, "V7 map field outside transaction")
            entries.append(([tag, variant], body))
        keys = [tuple(k) for k, _ in entries]
        require(keys == sorted(set(keys)), "wrong V7 map key inventory/order")
        maps.append(entries)
    require(cursor == stop, "unread V7 frame bytes")
    return maps


def split_auth(bundle):
    return [a["auth"] for a in bundle["actions"]] + [bundle["binding"]]


def v7_offset(text):
    # V7 scope positions are decimal JSON strings, unlike V5's JSON numbers.
    require(type(text) is str and text.isascii() and text.isdecimal(), "invalid V7 offset string")
    return int(text)


def check_split_source(raw, request, row, spec):
    scope, bundle = request["scope"], request["bundle"]
    actions = bundle["actions"]
    auths = split_auth(bundle)
    sigs = [hex_bytes(auth["signature"], 64) for auth in auths]
    anchor = hex_bytes(bundle["anchor"], 32)
    proof = hex_bytes(bundle["proof"], 7264)
    require(type(bundle["balance"]) is int and
            same_json((request["pool"], request["revision"], bundle["flags"], len(actions)),
                      (spec.pool, REVISION, spec.flags, 2)), "wrong split source pool/revision/flags/count")
    ordinal = spec.ordinal if spec.format == 5 else str(spec.ordinal)
    require(same_json(scope["ordinal"], ordinal) and row["ordinal"] == str(spec.ordinal) and row["version"] == str(spec.format),
            "wrong split transaction ordinal/format")
    if spec.format == 5:
        naturals(scope, "legacy scope", "start", "stop")
        start, stop = scope["start"], scope["stop"]
        tx = span(raw, [start, stop])
        require(tx == hex_bytes(scope["source"]) and tx[:4] == bytes.fromhex("05000080"),
                "legacy transaction span disagreement")
        frame, _ = check_legacy_bundle(raw, stop, actions, spec.flags, bundle["balance"], anchor, proof, sigs)
        require(start < frame[0] and not scope["previous"] and not row["spent"] and row["signing"] is None,
                "wrong legacy scope or prevouts")
        require(all(a["message"] == row["txid"] for a in auths), "legacy split signature message differs")
        return [start, stop]

    start, stop = map(v7_offset, scope["source"])
    tx = span(raw, [start, stop])
    epoch = int.from_bytes(tx[8:12], "little")
    require(tx[:8] == bytes.fromhex("0700008020a38787") and str(epoch) == scope["epoch"],
            "wrong original V7 header/epoch")
    tag = 3 if spec.pool == "orchard" else 4
    require(scope["key"] == [str(tag), "0"], "V7 type key and pool disagree")
    key = [tag, 0]
    maps = v7_frame(raw, start, stop)
    for entries, field in zip(maps, ("delta", "effect", "authorization")):
        idx = v7_offset(scope[field][0])
        require(idx < len(entries) and entries[idx][0] == key, f"wrong V7 {field} map occurrence")
        body = list(map(str, entries[idx][1]))
        expected = [str(idx), *body] if field == "delta" else [str(idx), body]
        require(scope[field] == expected, f"wrong V7 {field} map location")
    require(scope["delta"][2] == str(bundle["balance"]), "V7 original balance differs")
    effects = span(raw, list(map(v7_offset, scope["effect"][1])))
    count = compact(len(actions))
    require(effects.startswith(count) and effects[-1] == spec.flags, "V7 original flags or Action count differs")
    compare_wire_effects(effects[len(count):-1], actions)
    auth_start, auth_stop = map(v7_offset, scope["authorization"][1])
    frame = anchor + compact(len(proof)) + proof
    cursor = auth_start + len(frame)
    require(raw[auth_start:cursor] == frame and scope["proofs"] == [[str(cursor - len(proof)), str(cursor)]],
            "V7 original anchor or proof frame differs")
    require(len(scope["records"]) == len(sigs), "wrong V7 signature span inventory")
    sign = row["signing"]
    require(same_json((sign["start"], sign["limit"], sign["occurrence"], sign["txid"], sign["auth"], sign["branch"], sign["job"]),
                      (start, stop, spec.ordinal, row["txid"], scope["auth"], epoch, v7_offset(scope["job"])))
            and row["txid"] == scope["txid"] and hex_bytes(sign["reconstructed"]) == tx
            and sign["contextual"] is True and sign["status"] == "ok" and sign["route"] == "concrete",
            "V7 retained signing scope differs from selected transaction")
    sites = []
    digests = []
    for i, ((info, sig), expected) in enumerate(zip(scope["records"], sigs)):
        info_raw = span(raw, list(map(v7_offset, info)))
        framed = compact(len(info_raw)) + info_raw
        require(raw[cursor:cursor + len(framed)] == framed and info ==
                [str(cursor + len(framed) - len(info_raw)), str(cursor + len(framed))], "V7 original signature record header differs")
        cursor += len(framed)
        require(sig == [str(cursor), str(cursor + 64)] and raw[cursor:cursor + 64] == expected,
                "V7 original signature span differs")
        cursor += 64
        binding = i == len(actions)
        site = dict(kind="binding" if binding else "action", index=None if binding else i, type=tag,
                    variant=0, info=info_raw.hex())
        sites.append(site)
        digests.append({**site, "context": "" if binding else i.to_bytes(2, "little").hex(), "digest": auths[i]["message"]})
    require(cursor == auth_stop, "unread V7 authorization suffix")
    require(same_json([s for s in sign["sites"] if s["type"] == tag], sites)
            and same_json([s for s in sign["signatures"] if s["type"] == tag], digests)
            and len({d["digest"] for d in digests}) == len(digests), "V7 signature site/message differs from retained signing record")
    return scope["source"]


def split_acceptance(raw, submitted, campaign, spec):
    block, = submitted["blocks"]
    attempt, = campaign["attempts"]
    header, block_id = block_header(raw)
    require(submitted["op"] == "switch" and submitted["detach"] == [] and hex_bytes(block["sourceHex"]) == raw,
            "original block not submitted in preserved acceptance request")
    resolution = attempt["resolution"]
    scope = attempt["scope"]
    cut = resolution["parent"]["context"]
    require(campaign["status"] == attempt["status"] == "ok" and campaign["phase"] == "modern"
            and attempt["stages"] == ["admitted", "prepared", "planned", "collected", "authorized", "built", "constructed"],
            "not a retained acceptance observation")
    naturals(campaign, "campaign", "height", "progress", "session", "generation")
    naturals(attempt, "attempt", "height", "generation", "receivedAt")
    naturals(submitted, "submission", "session", "generation")
    naturals(scope, "attempt scope", "session", "generation")
    naturals(block, "block", "receivedAt")
    require(campaign["height"] == attempt["height"] == spec.height and campaign["progress"] == 1
            and campaign["session"] == submitted["session"] == scope["session"]
            and attempt["generation"] == submitted["generation"] == scope["generation"]
            and campaign["generation"] == submitted["generation"] + 1
            and block["receivedAt"] == attempt["receivedAt"], "retained acceptance attempt identity differs")
    require(scope["block"] == block_id[::-1].hex() and scope["fingerprint"] == sha(raw)
            and attempt["parent"] == header[4:36][::-1].hex() and cut["parentId"] == header[4:36].hex()
            and cut["parent"] == str(spec.height - 1) and cut["height"] == str(spec.height)
            and cut["activation"] == "600" and cut["profile"] == attempt["profile"],
            "retained acceptance block/parent/policy association differs")
    count, first_tx = compact_at(raw, len(header), len(raw))
    require([row["ordinal"] for row in resolution["rows"]] == [str(i) for i in range(count)],
            "retained acceptance transaction inventory/order differs")
    occurrence, = [leaf for leaf in attempt["shielded"] if leaf["request"]["pool"] in ("orchard", "ironwood")]
    request = occurrence["request"]
    job = attempt["equihash"]["request"]["job"]
    require(type(job) is int and job >= 0 and same_json(request["scope"]["cut"], cut)
            and same_json(request["scope"]["job"], job if spec.format == 5 else str(job))
            and hex_bytes(attempt["equihash"]["request"]["raw"]) == header and attempt["equihash"]["valid"] is True,
            "retained acceptance dispatch scope differs")
    if spec.format == 5:
        require(request["scope"]["header"] == block_id.hex() and request["scope"]["fingerprint"] == bytes.fromhex(scope["fingerprint"])[::-1].hex(),
                "legacy split request block association differs")
    tx = check_split_source(raw, request, resolution["rows"][spec.ordinal], spec)
    start, stop = tx if spec.format == 5 else map(v7_offset, tx)
    require(first_tx <= start and (spec.ordinal != 0 or start == first_tx)
            and (spec.ordinal != count - 1 or stop == len(raw)), "split original transaction boundary differs")
    return request, occurrence["response"], tx, scope["fingerprint"]


def split_reply(request, reply, events, *, accepts, bad_signatures=(), revision=REVISION, remaining=0):
    require(set(reply) == {"calls", "derived", "request"}, "wrong split proof reply/stage")
    event_order(events, "keySelection", "proof", "proofRead")
    bundle = request["bundle"]
    actions, proof = bundle["actions"], bundle["proof"]
    calls = reply["calls"]
    require(len(calls) == len(actions) + 2, "wrong split proof/signature inventory")
    aggregate, *signatures = calls
    rows = aggregate["args"]["instances"]
    require(aggregate["accepted"] is accepts and aggregate == dict(role="aggregateProof", index=None, accepted=accepts,
            args=dict(kind="proof", proof=proof, instances=rows)), "wrong split proof call/argument/verdict")
    captured = qualified_proof(events, "single", proof, rows, accepted=accepts, revision=revision, remaining=remaining)
    compare_rows(request["pool"], bundle["flags"], bundle["anchor"], actions, rows)
    hex_bytes(reply["derived"], 32)
    for i, (call, auth) in enumerate(zip(signatures, split_auth(bundle))):
        binding = i == len(actions)
        key = reply["derived"] if binding else actions[i]["rk"]
        hex_bytes(auth["message"], 32)
        hex_bytes(auth["signature"], 64)
        require(same_json(call, dict(role="binding" if binding else "actionSignature", index=None if binding else i,
                                     args={**auth, "key": key, "kind": "signature"}, accepted=i not in bad_signatures)),
                "split signature role/index/key/message/bytes/verdict differs")
    return captured, signatures


def validate_split(spec, raw, request, reply, events, submitted, campaign):
    expected, retained, transaction, raw_sha = split_acceptance(raw, submitted, campaign, spec)
    require(same_json(request, expected) and same_json(reply, retained), "retained, release and instrumented responses differ")
    proof, signatures = split_reply(request, reply, events, accepts=True)
    return {**proof, "sourceSha256": raw_sha, "pool": spec.pool, "ordinal": spec.ordinal,
            "transaction": transaction, "format": spec.format, "signatureCalls": signatures}


def control_request(name, baseline, other, one):
    request = copy.deepcopy(baseline)
    bundle = request["bundle"]
    actions = bundle["actions"]
    if name in ("truncated", "raw-truncated"):
        bundle["proof"] = bundle["proof"][:-2]
    elif name in ("trailing", "raw-trailing"):
        bundle["proof"] += "00"
    elif name == "noncanonical-field":
        actions[0]["nf"] = PALLAS_BASE.to_bytes(32, "little").hex()
    elif name == "swapped-columns":
        actions.reverse()
    elif name == "tampered-column":
        nf = int.from_bytes(hex_bytes(actions[0]["nf"], 32), "little")
        actions[0]["nf"] = ((nf + 1) % PALLAS_BASE).to_bytes(32, "little").hex()
    elif name == "equal-columns-distinct-ordinals":
        for key in ("cv", "nf", "rk", "cmx"):
            actions[1][key] = actions[0][key]
    elif name in ("wrong-pool", "wrong-pool-with-legal-flags"):
        request["pool"] = "orchard"
        if name == "wrong-pool-with-legal-flags":
            bundle["flags"] &= 3
    elif name in ("wrong-count", "wrong-count-with-valid-length-proof"):
        actions.pop()
        if name == "wrong-count-with-valid-length-proof":
            bundle["proof"] = one["proof"]
    elif name == "substituted-valid-proof":
        require(len(other["proof"]) == len(bundle["proof"]) and other["proof"] != bundle["proof"],
                "not a different same-size proof substitution")
        bundle["proof"] = other["proof"]
    elif name == "signature-only-failure":
        actions[0]["auth"]["signature"] = "00" * 64
    else:
        require(name == "wrong-selected-key", "unknown split control")
    return request


def validate_control(name, spec, request, reply, events, baseline, good, other, one):
    require(same_json(request, control_request(name, baseline, other, one)), "wrong split control input mutation")
    if spec.failure is not None:
        code, site, idx = spec.failure
        require(set(reply) == {"request", "failure"}
                and same_json(reply["failure"], dict(code=code, site=site, index=idx, kind="invalid", detail="")) and not events,
                "wrong split pre-verifier failure stage/site or unexpected dispatch")
        return None
    proof, _ = split_reply(request, reply, events, accepts=spec.proof_accepts, bad_signatures=spec.bad_signatures,
                           revision="FixedPostNu6_2" if spec.instrumentation == "wrong-key" else REVISION,
                           remaining=1 if name == "raw-trailing" else 0)
    if name == "raw-truncated":
        require(proof["read"]["remaining"] == 0, "raw truncation did not reach the SDK reader's end")
    # The control's intended relation to the original rows must also hold.
    rows = good["instances"]
    actual = proof["instances"]
    if name == "swapped-columns":
        require(actual == rows[::-1] and actual != rows, "Control did not swap distinct Action rows")
    elif name == "equal-columns-distinct-ordinals":
        require(actual == [rows[0], rows[0]], "Control did not reach equal rows at distinct ordinals")
    elif name == "wrong-count-with-valid-length-proof":
        require(actual == rows[:1], "Control did not reach the one-Action verifier")
    elif name not in ("tampered-column", "wrong-pool-with-legal-flags"):
        require(actual == rows, "Control changed the original Action rows")
    return proof


def adapter_results(good, other):
    proof = good["proof"]
    rows = [row for (row,) in good["instances"]]
    for name, mutate in {
        "wrong-field": lambda: compare_input(proof, rows, good, modulus=PALLAS_SCALAR),
        "omitted-restriction-cell": lambda: compare_input(proof, [r[:9] for r in rows], good),
        "substituted-proof": lambda: compare_input(other["proof"], rows, good),
        "key-description-mismatch": lambda: compare_input(proof, rows, {**good, "vkPinned": good["vkPinned"] + "20"}),
        "copied-valid-result": lambda: compare_input(proof, rows, other),
    }.items():
        try:
            mutate()
        except ValueError as exc:
            require(str(exc) == ADAPTER_FAILURES[name], f"wrong runtime comparator failure: {name}")
            yield name, {"class": "runtime comparator control", "failure": str(exc)}
        else:
            raise ValueError(f"runtime comparator accepted {name}")


def expected_files(spec):
    files = {"captured.boundary.jsonl", "captured.request.jsonl", "captured.reply.jsonl", "captured.stderr"}
    if not (isinstance(spec, Historical) and spec.stage == "parse" or isinstance(spec, Control) and spec.instrumentation):
        files.update({"unmodified.request.jsonl", "unmodified.reply.jsonl", "unmodified.stderr"})
    if isinstance(spec, Historical):
        files.update({"block.raw", "projection.request.jsonl", "projection.reply.jsonl", "projection.stderr"})
    elif isinstance(spec, Split):
        files.update({"block.raw", "acceptance.request.json", "acceptance.json"})
    return files


def check_files(path, expected):
    missing = expected - {p.name for p in path.iterdir() if p.is_file()}
    extra = {p.name for p in path.iterdir()} - expected
    require(not (missing or extra), f"required files differ (missing: {', '.join(sorted(missing))}; extra: {', '.join(sorted(extra))})")


def read_observation(case, spec):
    count = 2 if isinstance(spec, Historical) and spec.stage != "parse" else 1
    request = read_exchange(case / "captured.request.jsonl", count)
    replies = read_exchange(case / "captured.reply.jsonl", count)
    if "unmodified.request.jsonl" in expected_files(spec):
        require(same_json(request, read_exchange(case / "unmodified.request.jsonl", count)),
                "release and instrumented requests differ")
        require(same_json(replies, read_exchange(case / "unmodified.reply.jsonl", count)),
                "release and instrumented responses differ (proof/signature or failure stage)")
    if not isinstance(spec, Historical):
        require(same_json(replies[0]["request"], request[0]), "split request echo differs")
    return request, replies, lines((case / "captured.boundary.jsonl").read_bytes())


def campaign_result():
    return {"schema": RESULT, "verdict": "passed", "cases": sorted(CASES)}


def campaign_records(evidence, *, produce=False):
    """Read the same actual records for live production, sealing and review.

    acceptedOriginalOccurrences counts native-authorized original occurrences:
    positive historical receipts with their signature batch and proof, or a
    retained split/V7 construction with matching successful calls. Only h424
    also has a separately retained historical block-acceptance response here.
    Proof/size counters include all tapped controls, including proof acceptance
    separated from signature failure and the raw SDK trailing-byte behavior.
    Supplied/read sizes are byte counts, not work or timing measurements.
    """
    entries = list(evidence.iterdir())
    actual = {p.name for p in entries if p.is_dir()}
    require(actual == CASES.keys(), f"required campaign case membership differs (missing: {', '.join(sorted(CASES.keys() - actual))}; extra: {', '.join(sorted(actual - CASES.keys()))})")
    required = {f"historical-{name}" for name in HISTORICAL_ROOT_FILES}
    required.update({"executables.json", "historical-profile.json", "historical-acceptance.json"})
    if not produce:
        required.add("result.json")
        required.update(f"adapter-{name}.json" for name in ADAPTER_FAILURES)
    files = {p.name for p in entries if p.is_file()}
    require(files == required, f"required campaign records differ (missing: {', '.join(sorted(required - files))}; extra: {', '.join(sorted(files - required))})")
    if not produce:
        require(read_json(evidence / "result.json") == campaign_result(), "required campaign result inventory/order differs")
    executables = read_json(evidence / "executables.json")
    require(executables.keys() == set(EXECUTABLE_ROLES), "native executable roles differ")
    for identity in executables.values():
        require(set(identity) == {"file", "sha256"} and bool(identity["file"]), "missing native executable identity")
        hex_bytes(identity["sha256"], 32)
    historical = historical_context(evidence)
    accepted = read_json(evidence / "historical-acceptance.json")
    originals = {}
    baselines = {}
    owners = set()
    key = None
    proofs = instance_cells = supplied_bytes = read_bytes = 0
    for name, spec in CASES.items():
        case = evidence / name
        try:
            files = expected_files(spec)
            if spec.formal is not None and not produce:
                files.add("proof.json")
            check_files(case, files)
            requests, replies, events = read_observation(case, spec)
            if isinstance(spec, Historical):
                raw = (case / "block.raw").read_bytes()
                require(same_json(read_exchange(case / "projection.request.jsonl", 1), requests[:1]), "historical projection request differs")
                parent_case = {"parse": "h420-ironwood-one-coinbase", "signature": "h424-v6-ironwood-one"}.get(spec.stage)
                proof = validate_historical(name, spec, raw, requests, replies, read_json(case / "projection.reply.jsonl"),
                                            events, historical, originals.get(parent_case))
                if name == "h424-v6-ironwood-one":
                    retained_historical_acceptance(accepted, proof, historical[0])
                if name in ("h420-ironwood-one-coinbase", "h424-v6-ironwood-one"):
                    originals[name] = raw, proof
            elif isinstance(spec, Split):
                proof = validate_split(spec, (case / "block.raw").read_bytes(), requests[0], replies[0], events,
                                       read_json(case / "acceptance.request.json"), read_json(case / "acceptance.json"))
                if name == "v7-h601-ironwood":
                    v7_baseline = requests[0]
            else:
                proof = validate_control(name, spec, requests[0], replies[0], events, v7_baseline,
                                         baselines["v7-h601-ironwood"], baselines["v7-h602-ironwood-disabled-spends"],
                                         originals["h420-ironwood-one-coinbase"][1])
            require(same_json(events, [decode(line[len(PREFIX):]) for line in (case / "captured.stderr").read_bytes().splitlines()
                                       if line.startswith(PREFIX)]), "retained tap events differ from instrumented stderr")
            require((proof is not None) is (spec.formal is not None), "wrong proof dispatch stage")
            if proof is not None:
                if produce:
                    write_json(case / "proof.json", proof)
                else:
                    require(same_json(read_json(case / "proof.json"), proof), "retained proof/source/signature association differs")
                if name in ("v7-h601-ironwood", "v7-h602-ironwood-disabled-spends"):
                    baselines[name] = proof
                proofs += 1
                instance_cells += sum(len(column) for item in proof["instances"] for column in item)
                supplied_bytes += proof["proofBytes"]
                read_bytes += proof["read"]["read"]
                current_key = proof["vkPinned"], proof["vkTranscript"]
                if key is None:
                    key = current_key
                require((current_key == key) is (name != "wrong-selected-key"), "native selected key differs across routes")
            if isinstance(spec, Split) or (isinstance(spec, Historical) and spec.stage == "accept"):
                owner = proof["sourceSha256"], proof["ordinal"], proof["pool"]
                require(owner not in owners, "repeated original occurrence")
                owners.add(owner)
        except (ValueError, KeyError, TypeError, IndexError) as exc:
            raise ValueError(f"{name}: {exc}") from exc
    for name, record in adapter_results(baselines["v7-h601-ironwood"], baselines["v7-h602-ironwood-disabled-spends"]):
        path = evidence / f"adapter-{name}.json"
        if produce:
            write_json(path, record)
        else:
            require(path.is_file() and read_json(path) == record, f"missing or inconsistent runtime comparator control: {name}")
    return {"cases": len(CASES), "proofInvocations": proofs, "acceptedOriginalOccurrences": len(owners),
            "verifierInputScalarCells": instance_cells, "suppliedProofBytes": supplied_bytes, "readProofBytes": read_bytes}
