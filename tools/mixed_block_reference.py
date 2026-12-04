"""Independent exact bounded V1--V5 block framing and commitment reference.

This module reads original bytes itself. It uses only ``zip244_reference`` for the
already independent ZIP-244 V5 effect and authorization digest trees.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
from typing import Any

import zip244_reference

Json = dict[str, Any]
V3_WORD, V3_GROUP = 0x80000003, 0x03C48270
V4_WORD, V4_GROUP = 0x80000004, 0x892F2085
V5_WORD, V5_GROUP, V6_WORD = 0x80000005, 0x26A7270A, 0x80000006
HEADER_FIXED_BYTES = 140
BCTV14_JOINSPLIT_BYTES, GROTH16_JOINSPLIT_BYTES = 1802, 1698
SAPLING_V4_SPEND_BYTES, SAPLING_V4_OUTPUT_BYTES = 384, 948
ZERO32, PRE_V5_AUTHORIZATION_LEAF = b"\0" * 32, b"\xff" * 32
AUTH_PERSONALIZATION, COMMITMENT_PERSONALIZATION = b"ZcashAuthDatHash", b"ZcashBlockCommit"


class ReferenceError(ValueError):
    """Stable source/request refusal; no result or primitive trace is fabricated."""
    def __init__(self, kind: str, code: str, detail: str | None = None) -> None:
        self.kind, self.code = kind, code
        super().__init__(detail or f"{kind}:{code}")


@dataclass
class _Reader:
    source: bytes
    at: int
    limit: int

    def take(self, width: int, label: str) -> bytes:
        if width < 0 or self.at > self.limit - width:
            raise ReferenceError("source", "truncated", f"truncated {label}")
        answer = self.source[self.at:self.at + width]
        self.at += width
        return answer

    def compact(self, label: str) -> tuple[int, int, int]:
        start = self.at
        lead = self.take(1, f"{label} CompactSize")[0]
        if lead < 253:
            return lead, start, self.at
        width = {253: 2, 254: 4, 255: 8}[lead]
        value = int.from_bytes(self.take(width, f"{label} CompactSize payload"), "little")
        if value < {2: 253, 4: 65536, 8: 4294967296}[width]:
            raise ReferenceError("source", "noncanonical-compact", f"noncanonical {label} CompactSize")
        return value, start, self.at

    def count(self, label: str, minimum_width: int) -> tuple[int, int, int]:
        count, start, stop = self.compact(label)
        if count > (self.limit - self.at) // minimum_width:
            raise ReferenceError("source", "count-overflow", f"{label} count cannot fit")
        return count, start, stop


def _display(raw: bytes) -> str:
    if len(raw) != 32:
        raise AssertionError("Hash32 width")
    return raw[::-1].hex()


def _sha256d(raw: bytes) -> bytes:
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()


def _blake(personalization: bytes, raw: bytes) -> bytes:
    if len(personalization) != 16:
        raise AssertionError("BLAKE personalization width")
    return hashlib.blake2b(raw, digest_size=32, person=personalization).digest()


def _from_display(value: object, field: str) -> bytes:
    if not isinstance(value, str) or not value.isascii() or len(value) != 64 or value.lower() != value:
        raise ReferenceError("request", field)
    try:
        out = bytes.fromhex(value)
    except ValueError as error:
        raise ReferenceError("request", field) from error
    if out.hex() != value:
        raise ReferenceError("request", field)
    return out[::-1]


def _input(reader: _Reader) -> Json:
    previous = reader.take(32, "transparent previous hash")
    index = int.from_bytes(reader.take(4, "transparent previous index"), "little")
    length, _, _ = reader.compact("transparent input script")
    script = reader.take(length, "transparent input script")
    sequence = int.from_bytes(reader.take(4, "transparent input sequence"), "little")
    return {"prevHash": _display(previous), "index": index, "sequence": sequence, "scriptSig": script.hex()}


def _output(reader: _Reader) -> Json:
    value = int.from_bytes(reader.take(8, "transparent output value"), "little", signed=True)
    length, _, _ = reader.compact("transparent output script")
    return {"value": value, "scriptPubKey": reader.take(length, "transparent output script").hex()}


def _joinsplit(reader: _Reader, width: int, name: str, amounts: list[Json]) -> Json:
    raw = reader.take(width, name)
    old, new = raw[:8], raw[8:16]
    amounts.append({"vpubOldUnsigned": int.from_bytes(old, "little"), "vpubNewUnsigned": int.from_bytes(new, "little")})
    return {"vpubOld": int.from_bytes(old, "little", signed=True), "vpubNew": int.from_bytes(new, "little", signed=True),
            "anchor": _display(raw[16:48]), "nullifiers": [_display(raw[48:80]), _display(raw[80:112])],
            "commitments": [_display(raw[112:144]), _display(raw[144:176])]}


def _dto(*, version: int, overwintered: bool, group: int, expiry: int, size: int, lock: int,
         inputs: list[Json], outputs: list[Json], joinsplits: list[Json], balance: int = 0,
         spends: list[Json] | None = None, commitments: list[str] | None = None, branch: int | None = None,
         orchard: Json | None = None) -> Json:
    answer = {"hash": _display(ZERO32), "version": version, "overwintered": overwintered,
              "versionGroupId": group, "expiryHeight": expiry, "rawSize": size, "lockTime": lock,
              "inputs": inputs, "outputs": outputs, "joinSplits": joinsplits, "saplingBalance": balance,
              "saplingSpends": [] if spends is None else spends,
              "saplingCommitments": [] if commitments is None else commitments}
    # Match Protocol.blockJson's sparse optional spelling: pre-V5 has no optional keys.
    if branch is not None:
        answer.update(consensusBranchId=branch, authDigest=None)
    if orchard is not None:
        answer["orchard"] = orchard
    return answer


def _parse_old(source: bytes, start: int, limit: int) -> tuple[str, int, Json, list[Json]]:
    reader = _Reader(source, start, limit)
    word = int.from_bytes(reader.take(4, "transaction version"), "little")
    if word == V6_WORD:
        raise ReferenceError("source", "unsupported-v6")
    flagged, version, amounts = bool(word >> 31), word & 0x7fffffff, []
    if flagged:
        group = int.from_bytes(reader.take(4, "version group ID"), "little")
        if (word, group) == (V3_WORD, V3_GROUP):
            format_ = "v3"
        elif (word, group) == (V4_WORD, V4_GROUP):
            format_ = "v4"
        else:
            raise ReferenceError("source", "unsupported-version")
    else:
        if version == 0:
            raise ReferenceError("source", "unsupported-version")
        group, format_ = 0, "v1" if version == 1 else "effective-v2"
    count, _, _ = reader.count("transparent input", 41)
    inputs = [_input(reader) for _ in range(count)]
    count, _, _ = reader.count("transparent output", 9)
    outputs = [_output(reader) for _ in range(count)]
    lock = int.from_bytes(reader.take(4, "lock time"), "little")
    if format_ == "v1":
        return format_, reader.at, _dto(version=version, overwintered=False, group=0, expiry=0, size=reader.at-start,
                                         lock=lock, inputs=inputs, outputs=outputs, joinsplits=[]), amounts
    expiry = int.from_bytes(reader.take(4, "expiry height"), "little") if format_ in {"v3", "v4"} else 0
    if format_ != "v4":
        count, _, _ = reader.count("BCTV14 JoinSplit", BCTV14_JOINSPLIT_BYTES)
        joinsplits = [_joinsplit(reader, BCTV14_JOINSPLIT_BYTES, "BCTV14 JoinSplit", amounts) for _ in range(count)]
        if count:
            reader.take(96, "JoinSplit authorization")
        return format_, reader.at, _dto(version=version, overwintered=format_ == "v3", group=group, expiry=expiry,
                                         size=reader.at-start, lock=lock, inputs=inputs, outputs=outputs,
                                         joinsplits=joinsplits), amounts
    balance = int.from_bytes(reader.take(8, "Sapling value balance"), "little", signed=True)
    count, _, _ = reader.count("V4 Sapling spend", SAPLING_V4_SPEND_BYTES)
    spends = []
    for _ in range(count):
        raw = reader.take(SAPLING_V4_SPEND_BYTES, "V4 Sapling spend")
        spends.append({"anchor": _display(raw[32:64]), "nullifier": _display(raw[64:96])})
    count, _, _ = reader.count("V4 Sapling output", SAPLING_V4_OUTPUT_BYTES)
    commitments = [_display(reader.take(SAPLING_V4_OUTPUT_BYTES, "V4 Sapling output")[32:64]) for _ in range(count)]
    count, _, _ = reader.count("Groth16 JoinSplit", GROTH16_JOINSPLIT_BYTES)
    joinsplits = [_joinsplit(reader, GROTH16_JOINSPLIT_BYTES, "Groth16 JoinSplit", amounts) for _ in range(count)]
    if count:
        reader.take(96, "V4 JoinSplit authorization")
    if spends or commitments:
        reader.take(64, "V4 Sapling binding signature")
    return format_, reader.at, _dto(version=4, overwintered=True, group=group, expiry=expiry, size=reader.at-start,
                                     lock=lock, inputs=inputs, outputs=outputs, joinsplits=joinsplits, balance=balance,
                                     spends=spends, commitments=commitments), amounts


def _parse_v5(source: bytes, start: int, limit: int) -> tuple[int, Json]:
    try:
        tx = zip244_reference.parse(source, start, limit)
    except zip244_reference.ReferenceError as error:
        raise ReferenceError(error.kind, error.code, str(error)) from error
    if tx.orchard_flags is not None and tx.orchard_flags[0] & ~0x03:
        raise ReferenceError("dto", "orchard-flags")
    inputs = [{"prevHash": _display(row.outpoint[:32]), "index": int.from_bytes(row.outpoint[32:], "little"),
               "sequence": int.from_bytes(row.sequence, "little"), "scriptSig": row.script_sig.hex()} for row in tx.inputs]
    outputs = [{"value": int.from_bytes(row.value, "little", signed=True), "scriptPubKey": row.script_pub_key.hex()}
               for row in tx.outputs]
    spends = [] if tx.sapling_anchor is None else [{"anchor": _display(tx.sapling_anchor), "nullifier": _display(row.nullifier)} for row in tx.sapling_spends]
    orchard = None
    if tx.orchard_actions:
        assert tx.orchard_flags and tx.orchard_value_balance and tx.orchard_anchor and tx.orchard_proof is not None
        orchard = {"enableSpends": bool(tx.orchard_flags[0] & 1), "enableOutputs": bool(tx.orchard_flags[0] & 2),
                   "enableCrossAddress": bool(tx.orchard_flags[0] & 4),
                   "valueBalance": int.from_bytes(tx.orchard_value_balance, "little", signed=True),
                   "anchor": _display(tx.orchard_anchor),
                   "actions": [{"nullifier": _display(row.nullifier), "commitment": _display(row.cmx)} for row in tx.orchard_actions],
                   "proofLength": len(tx.orchard_proof)}
    balance = 0 if tx.sapling_value_balance is None else int.from_bytes(tx.sapling_value_balance, "little", signed=True)
    return tx.stop, _dto(version=5, overwintered=True, group=V5_GROUP, expiry=int.from_bytes(tx.expiry_height, "little"),
                         size=tx.stop-start, lock=int.from_bytes(tx.lock_time, "little"), inputs=inputs, outputs=outputs,
                         joinsplits=[], balance=balance, spends=spends, commitments=[_display(x.cmu) for x in tx.sapling_outputs],
                         branch=int.from_bytes(tx.branch, "little"), orchard=orchard)


def _transaction(source: bytes, start: int, limit: int) -> tuple[str, int, Json, list[Json]]:
    if start > limit - 4:
        raise ReferenceError("source", "truncated")
    word = int.from_bytes(source[start:start+4], "little")
    if word == V5_WORD:
        if start > limit - 8:
            raise ReferenceError("source", "truncated")
        if int.from_bytes(source[start+4:start+8], "little") != V5_GROUP:
            raise ReferenceError("source", "unsupported-version")
        stop, dto = _parse_v5(source, start, limit)
        return "v5", stop, dto, []
    return _parse_old(source, start, limit)


def _header(source: bytes, start: int, limit: int) -> tuple[int, Json]:
    reader = _Reader(source, start, limit)
    fixed = reader.take(HEADER_FIXED_BYTES, "block header")
    length, _, _ = reader.compact("Equihash solution")
    reader.take(length, "Equihash solution")
    return reader.at, {"hash": _display(ZERO32), "parentHash": _display(fixed[4:36]),
                       "version": int.from_bytes(fixed[:4], "little", signed=True),
                       "time": int.from_bytes(fixed[100:104], "little"), "nBits": int.from_bytes(fixed[104:108], "little"),
                       "merkleRoot": _display(fixed[36:68]), "commitment": _display(fixed[68:100])}


def _transaction_tree(leaves: list[bytes]) -> tuple[bytes, bool, list[Json]]:
    if not leaves:
        raise ReferenceError("transaction", "empty-leaves")
    current, level, transcript, mutated = leaves[:], 0, [], False
    while len(current) > 1:
        real = len(current)
        values = current if real % 2 == 0 else current + [current[-1]]
        mutated |= real % 2 == 0 and current[-1] == current[-2]
        nodes, following = [], []
        for index in range(0, len(values), 2):
            left, right = values[index:index+2]
            digest = _sha256d(left + right)
            following.append(digest)
            nodes.append({"level": level, "index": index//2, "left": _display(left), "right": _display(right),
                          "input": (left+right).hex(), "digest": _display(digest), "oddDuplicate": index+1 >= real})
        transcript.append({"level": level, "nodes": nodes})
        current, level = following, level+1
    return current[0], mutated, transcript


def _authorization_tree(leaves: list[bytes]) -> tuple[bytes, list[bytes], list[Json]]:
    if not leaves:
        raise ReferenceError("authorization", "empty-leaves")
    padded = leaves + [ZERO32] * ((1 << (len(leaves)-1).bit_length()) - len(leaves))
    current, level, transcript = padded[:], 0, []
    while len(current) > 1:
        nodes, following = [], []
        for index in range(0, len(current), 2):
            left, right = current[index:index+2]
            digest = _blake(AUTH_PERSONALIZATION, left+right)
            following.append(digest)
            nodes.append({"level": level, "index": index//2, "left": _display(left), "right": _display(right),
                          "input": (left+right).hex(), "personalization": AUTH_PERSONALIZATION.decode(), "digest": _display(digest)})
        transcript.append({"level": level, "nodes": nodes})
        current, level = following, level+1
    return current[0], padded, transcript


def _request(request: dict) -> tuple[str, int, bytes, int, int, bytes | None]:
    if not isinstance(request, dict) or set(request) != {"id", "job", "sourceHex", "start", "limit", "parentHistoryRoot"}:
        raise ReferenceError("request", "shape")
    identifier, job, text = request["id"], request["job"], request["sourceHex"]
    if not isinstance(identifier, str) or type(job) is not int or job < 0:
        raise ReferenceError("request", "id-job")
    if not isinstance(text, str) or not text.isascii() or len(text) % 2 or text.lower() != text:
        raise ReferenceError("request", "source-hex")
    try:
        source = bytes.fromhex(text)
    except ValueError as error:
        raise ReferenceError("request", "source-hex") from error
    if source.hex() != text:
        raise ReferenceError("request", "source-hex")
    start, limit = request["start"], request["limit"]
    if type(start) is not int or type(limit) is not int or start < 0 or limit < start or limit > len(source):
        raise ReferenceError("request", "interval")
    parent = None if request["parentHistoryRoot"] is None else _from_display(request["parentHistoryRoot"], "parent-history-root")
    return identifier, job, source, start, limit, parent


def _zip_layers(tree: Json, occurrence: int, batch: str, out: list[Json]) -> None:
    """Emit ready-frontier batches without scheduling a dependent parent early."""
    completed: set[int] = set()
    frontier = 0
    while id(tree) not in completed:
        ready: list[Json] = []

        def visit(node: Json) -> None:
            if id(node) in completed:
                return
            children = node.get("children", [])
            if all(id(child) in completed for child in children):
                ready.append(node)
            else:
                for child in children:
                    visit(child)

        visit(tree)
        if not ready:
            raise AssertionError("ZIP-244 tree has no ready frontier")
        for node in ready:
            out.append({"batch": f"{batch}:{frontier}", "stage": node["stage"], "algorithm": "blake2b256",
                        "occurrence": occurrence, "index": 0, "level": None,
                        "personalization": node["personalization"], "input": node["input"],
                        "digest": bytes.fromhex(node["digest"]).hex()})
            completed.add(id(node))
        frontier += 1


def _primitive_events(source: bytes, block: bytes, header: bytes, job: int, occurrences: list[Json], txids: list[bytes],
                      tx_parents: list[Json], auth_parents: list[Json], combined: Json | None) -> list[Json]:
    events = [
        {"batch": "fingerprint", "stage": "blockFingerprint", "algorithm": "sha256", "occurrence": None, "index": 0, "level": None, "personalization": None, "input": block.hex(), "digest": hashlib.sha256(block).hexdigest()},
        {"batch": "header:first", "stage": "blockHeader:first", "algorithm": "sha256", "occurrence": None, "index": 0, "level": None, "personalization": None, "input": header.hex(), "digest": hashlib.sha256(header).hexdigest()},
        {"batch": "header:second", "stage": "blockHeader:second", "algorithm": "sha256", "occurrence": None, "index": 0, "level": None, "personalization": None, "input": hashlib.sha256(header).hexdigest(), "digest": _sha256d(header).hex()},
    ]
    old = [(ordinal, item, txids[ordinal]) for ordinal, item in enumerate(occurrences) if item["format"] != "v5"]
    for ordinal, item, _ in old:
        raw = source[item["span"][0]:item["span"][1]]
        events.append({"batch": "transactions:first", "stage": "transactions:first", "algorithm": "sha256", "occurrence": ordinal, "index": ordinal, "level": None, "personalization": None, "input": raw.hex(), "digest": hashlib.sha256(raw).hexdigest()})
    for ordinal, _, digest in old:
        start, stop = occurrences[ordinal]["span"]
        raw = source[start:stop]
        events.append({"batch": "transactions:second", "stage": "transactions:second", "algorithm": "sha256", "occurrence": ordinal, "index": ordinal, "level": None, "personalization": None, "input": hashlib.sha256(raw).hexdigest(), "digest": digest.hex()})
    for ordinal, item in enumerate(occurrences):
        if item["format"] == "v5":
            parsed = zip244_reference.parse(source, item["span"][0], item["span"][1])
            _zip_layers(zip244_reference.txid_tree(parsed), ordinal, f"v5:{ordinal}:txid", events)
            _zip_layers(zip244_reference.authorization_tree(parsed), ordinal, f"v5:{ordinal}:authorization", events)
    for layer in tx_parents:
        for phase in ("first", "second"):
            for node in layer["nodes"]:
                message = bytes.fromhex(node["input"])
                inner = hashlib.sha256(message).digest()
                events.append({"batch": f"transaction-merkle:{layer['level']}:{phase}", "stage": f"transactionMerkle:{phase}", "algorithm": "sha256", "occurrence": None, "index": node["index"], "level": node["level"], "personalization": None, "input": message.hex() if phase == "first" else inner.hex(), "digest": inner.hex() if phase == "first" else bytes.fromhex(node["digest"])[::-1].hex()})
    for layer in auth_parents:
        for node in layer["nodes"]:
            events.append({"batch": f"authorization:{layer['level']}", "stage": "blockAuthParent", "algorithm": "blake2b256", "occurrence": node["level"], "index": node["index"], "level": node["level"], "personalization": AUTH_PERSONALIZATION.hex(), "input": node["input"], "digest": bytes.fromhex(node["digest"])[::-1].hex()})
    if combined is not None:
        events.append({"batch": "combined", "stage": "blockCommitment", "algorithm": "blake2b256", "occurrence": 0, "index": 0, "level": None, "personalization": COMMITMENT_PERSONALIZATION.hex(), "input": combined["input"], "digest": bytes.fromhex(combined["digest"])[::-1].hex()})
    for event in events:
        event["job"] = job
    return events


def evaluate(request: dict) -> Json:
    """Return the agreed source-bound observation record or raise ``ReferenceError``.

    All framing and V5 DTO checks happen before the first call to any hash helper.
    ``parentHistoryRoot`` only enables a structural parent-combination observation;
    it is not an admission claim.
    """
    identifier, job, source, start, limit, parent = _request(request)
    header_stop, header_fields = _header(source, start, limit)
    counter = _Reader(source, header_stop, limit)
    count, count_start, count_stop = counter.count("block transaction", 4)
    parsed, at = [], count_stop
    for ordinal in range(count):
        tx_start = at
        format_, at, dto, amounts = _transaction(source, at, limit)
        parsed.append((ordinal, format_, tx_start, at, dto, amounts))
    if at != limit:
        raise ReferenceError("source", "trailing-bytes")
    if not parsed:
        raise ReferenceError("authorization", "empty-leaves")
    block, header, txids, auths, occurrences, transactions, raw_fields = source[start:limit], source[start:header_stop], [], [], [], [], []
    # Exact framing succeeded: now construct every digest role from its original occurrence.
    for ordinal, format_, tx_start, tx_stop, dto, amounts in parsed:
        if format_ == "v5":
            native = zip244_reference.parse(source, tx_start, tx_stop)
            txid = bytes.fromhex(zip244_reference.txid_tree(native)["digest"])
            auth = bytes.fromhex(zip244_reference.authorization_tree(native)["digest"])
            dto["hash"], dto["authDigest"] = _display(txid), _display(auth)
        else:
            txid, auth = _sha256d(source[tx_start:tx_stop]), PRE_V5_AUTHORIZATION_LEAF
            dto["hash"] = _display(txid)
        txids.append(txid); auths.append(auth); transactions.append(dto)
        occurrences.append({"ordinal": ordinal, "format": format_, "span": [tx_start, tx_stop], "txid": _display(txid),
                            "authorizationLeaf": _display(auth)})
        raw_fields.append({"ordinal": ordinal, "rawVersionWord": int.from_bytes(source[tx_start:tx_start+4], "little"), "sproutAmounts": amounts})
    transaction_root, mutated, tx_parents = _transaction_tree(txids)
    authorization_root, padded_auths, auth_parents = _authorization_tree(auths)
    combined = None
    if parent is not None:
        message = parent + authorization_root + ZERO32
        combined = {"parentHistoryRoot": _display(parent), "authorizationRoot": _display(authorization_root), "terminator": ZERO32.hex(), "personalization": COMMITMENT_PERSONALIZATION.decode(), "input": message.hex(), "digest": _display(_blake(COMMITMENT_PERSONALIZATION, message))}
    header_fields["hash"] = _display(_sha256d(header))
    block_dto = {"rawSha256": hashlib.sha256(block).hexdigest(), **header_fields, "rawSize": len(block), "transactions": transactions}
    events = _primitive_events(source, block, header, job, occurrences, txids, tx_parents, auth_parents, combined)
    return {"id": identifier, "job": job, "block": block_dto, "span": [start, limit], "headerSpan": [start, header_stop], "countSpan": [count_start, count_stop], "occurrences": occurrences, "transactionRoot": _display(transaction_root), "authorizationRoot": _display(authorization_root), "legacyTailMutated": mutated, "duplicateTxids": len(set(txids)) != len(txids), "combinedCommitment": None if combined is None else combined["digest"], "referenceLayers": {"fingerprint": {"algorithm": "sha256", "input": block.hex(), "digest": hashlib.sha256(block).hexdigest()}, "headerIdentity": {"algorithm": "sha256d", "input": header.hex(), "digest": _display(_sha256d(header))}, "rawTransactionFields": raw_fields, "transactionMerkle": {"leaves": [_display(x) for x in txids], "parents": tx_parents}, "authorizationTree": {"leaves": [_display(x) for x in auths], "paddedLeaves": [_display(x) for x in padded_auths], "parents": auth_parents}, "combinedCommitment": combined, "primitiveRequests": events}}


def primitive_requests(request: dict) -> list[Json]:
    """Ordered source-sensitive primitive operations, with explicit batch labels."""
    return evaluate(request)["referenceLayers"]["primitiveRequests"]


def trace_from_events(events: list[Json]) -> list[Json]:
    """Group already-computed raw primitive events into exact exchange batches."""
    trace: list[Json] = []
    for event in events:
        if not trace or trace[-1]["batch"] != event["batch"]:
            trace.append({"batch": event["batch"], "requests": [], "replies": []})
        request_fields = {key: event[key] for key in ("job", "stage", "index", "input")}
        if event["algorithm"] == "sha256" and event["level"] is not None:
            request_fields["stage"] = f"merkle:{event['level']}:{event['stage'].split(':')[-1]}"
        if event["personalization"] is not None:
            request_fields["personalization"] = event["personalization"]
        if event["algorithm"] == "blake2b256":
            request_fields["occurrence"] = event["occurrence"]
        trace[-1]["requests"].append(request_fields)
        trace[-1]["replies"].append({**request_fields, "digest": event["digest"]})
    for batch in trace:
        del batch["batch"]
    return trace


def expected_trace(request: dict, computed: Json | None = None) -> list[Json]:
    """Return grouped raw primitive exchanges, reusing a source-bound evaluation when supplied."""
    identifier, job, source, start, limit, parent = _request(request)
    if computed is None:
        computed = evaluate(request)
    if (not isinstance(computed, dict) or computed.get("id") != identifier or computed.get("job") != job
            or computed.get("span") != [start, limit]
            or computed.get("block", {}).get("rawSha256") != hashlib.sha256(source[start:limit]).hexdigest()):
        raise ReferenceError("request", "computed-association")
    try:
        events = computed["referenceLayers"]["primitiveRequests"]
        combined = computed["referenceLayers"]["combinedCommitment"]
        expected_parent = None if parent is None else _display(parent)
        if (None if combined is None else combined["parentHistoryRoot"]) != expected_parent:
            raise ReferenceError("request", "computed-association")
    except (KeyError, TypeError) as error:
        raise ReferenceError("request", "computed-association") from error
    return trace_from_events(events)


def combined_trace(request: dict, computed: Json | None = None) -> list[Json]:
    """The parent-combination phase only; null-parent structural controls return ``[]``."""
    return [batch for batch in expected_trace(request, computed)
            if any(item["stage"] == "blockCommitment" for item in batch["requests"])]
