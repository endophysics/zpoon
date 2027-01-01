"""Independent exact bounded V1--V6 block framing and commitment reference.

Block framing, ordered tree construction and parent combination are local to
this reference. Modern transaction decoding and digest trees share the
independently authored `zip244_reference` and `zip229_reference` modules.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
from typing import Any

import zip229_reference
import zip244_reference

Json = dict[str, Any]
V3_WORD, V3_GROUP = 0x80000003, 0x03C48270
V4_WORD, V4_GROUP = 0x80000004, 0x892F2085
V5_WORD, V5_GROUP, V6_WORD, V6_GROUP = 0x80000005, 0x26A7270A, 0x80000006, 0xD884B698
HEADER_FIXED_BYTES = 140
BCTV14_JOINSPLIT_BYTES, GROTH16_JOINSPLIT_BYTES = 1802, 1698
SAPLING_V4_SPEND_BYTES, SAPLING_V4_OUTPUT_BYTES = 384, 948
ZERO32, PRE_V5_AUTHORIZATION_LEAF = b"\0" * 32, b"\xff" * 32
AUTH_PERSONALIZATION, COMMITMENT_PERSONALIZATION = b"ZcashAuthDatHash", b"ZcashBlockCommit"


class ReferenceError(ValueError):
    """Stable source/request refusal; no result or primitive trace is fabricated."""
    def __init__(self, kind: str, code: str, detail: str | None = None, *,
                 ordinal: int | None = None, witness: Json | None = None) -> None:
        self.kind, self.code, self.ordinal, self.witness = kind, code, ordinal, witness
        super().__init__(detail or f"{kind}:{code}")


@dataclass
class _ParsedTransaction:
    ordinal: int
    format: str
    start: int
    stop: int
    dto: Json
    amounts: list[Json]
    v5: zip244_reference.V5Transaction | None
    v6: zip229_reference.V6Transaction | None

@dataclass
class _SourcePlan:
    identifier: str
    job: int
    source: bytes
    start: int
    limit: int
    parent: bytes | None
    header_stop: int
    header_fields: Json
    count_start: int
    count_stop: int
    count: int
    parsed: list[_ParsedTransaction]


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
            raise ReferenceError("source", "truncated", f"{label} count cannot fit")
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


def _v5_dto(tx: zip244_reference.V5Transaction) -> Json:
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
    return _dto(version=5, overwintered=True, group=V5_GROUP, expiry=int.from_bytes(tx.expiry_height, "little"),
                size=tx.stop-tx.start, lock=int.from_bytes(tx.lock_time, "little"), inputs=inputs, outputs=outputs,
                joinsplits=[], balance=balance, spends=spends, commitments=[_display(x.cmu) for x in tx.sapling_outputs],
                branch=int.from_bytes(tx.branch, "little"), orchard=orchard)


def _v5_fixed_fields(source: bytes, start: int, limit: int) -> None:
    for field, relative in (("consensus branch", 8), ("lock time", 12), ("expiry height", 16)):
        at = start + relative
        if at > limit - 4:
            raise ReferenceError("source", "truncated", f"truncated V5 {field}")


def _parse_v5(source: bytes, start: int, limit: int) -> tuple[int, Json, zip244_reference.V5Transaction]:
    try:
        tx = zip244_reference.parse(source, start, limit)
    except zip244_reference.ReferenceError as error:
        code = "truncated" if error.kind == "source" and error.code == "count-overflow" else error.code
        raise ReferenceError(error.kind, code, str(error)) from error
    return tx.stop, _v5_dto(tx), tx


def _compact_payload(field: bytes, label: str) -> bytes:
    reader = _Reader(field, 0, len(field))
    length, _, _ = reader.compact(label)
    payload = reader.take(length, label)
    if reader.at != reader.limit:
        raise AssertionError(f"{label} field boundary")
    return payload


def _v6_component_dto(component: zip229_reference.Component) -> Json | None:
    if not component.actions:
        return None
    assert component.flags is not None and component.value_balance is not None
    assert component.anchor is not None and component.proof is not None
    return {
        "enableSpends": bool(component.flags[0] & 1),
        "enableOutputs": bool(component.flags[0] & 2),
        "enableCrossAddress": bool(component.flags[0] & 4),
        "valueBalance": int.from_bytes(component.value_balance, "little", signed=True),
        "anchor": _display(component.anchor),
        "actions": [{"nullifier": _display(row.nullifier), "commitment": _display(row.cmx)}
                    for row in component.actions],
        "proofLength": len(component.proof),
    }


def _v6_dto(tx: zip229_reference.V6Transaction) -> Json:
    inputs = [{"prevHash": _display(row.outpoint[:32]), "index": int.from_bytes(row.outpoint[32:], "little"),
               "sequence": int.from_bytes(row.sequence, "little"),
               "scriptSig": _compact_payload(row.script_sig_field, "V6 transparent input script").hex()}
              for row in tx.inputs]
    outputs = [{"value": int.from_bytes(row.value, "little", signed=True), "scriptPubKey": row.script_pub_key.hex()}
               for row in tx.outputs]
    spends = [] if tx.sapling_anchor is None else [
        {"anchor": _display(tx.sapling_anchor), "nullifier": _display(row.nullifier)} for row in tx.sapling_spends]
    balance = 0 if tx.sapling_value_balance is None else int.from_bytes(tx.sapling_value_balance, "little", signed=True)
    result = _dto(version=6, overwintered=True, group=V6_GROUP, expiry=int.from_bytes(tx.expiry_height, "little"),
                  size=tx.stop-tx.start, lock=int.from_bytes(tx.lock_time, "little"), inputs=inputs, outputs=outputs,
                  joinsplits=[], balance=balance, spends=spends,
                  commitments=[_display(x.cmu) for x in tx.sapling_outputs],
                  branch=int.from_bytes(tx.branch, "little"), orchard=_v6_component_dto(tx.orchard))
    if ironwood := _v6_component_dto(tx.ironwood):
        result["ironwood"] = ironwood
    return result


def _v6_fixed_fields(source: bytes, start: int, limit: int) -> None:
    for field, relative in (("consensus branch", 8), ("lock time", 12), ("expiry height", 16)):
        at = start + relative
        if at > limit - 4:
            raise ReferenceError("source", "truncated", f"truncated V6 {field}")


def _parse_v6(source: bytes, start: int, limit: int) -> tuple[int, Json, zip229_reference.V6Transaction]:
    try:
        tx = zip229_reference.parse(source, start, limit)
    except zip229_reference.ReferenceError as error:
        code = "truncated" if error.kind == "source" and error.code == "count-overflow" else error.code
        code = {"not-v6": "unsupported-version"}.get(code, code)
        raise ReferenceError(error.kind, code, str(error)) from error
    return tx.stop, _v6_dto(tx), tx


def _skip_v6_component(reader: _Reader, component: zip229_reference.Component, label: str) -> int | None:
    reader.compact(f"{label} action")
    reader.take(820 * len(component.actions), f"{label} actions")
    if not component.actions:
        return None
    flags_at = reader.at
    reader.take(1, f"{label} flags")
    reader.take(8 + 32, f"{label} balance and anchor")
    proof_length, _, _ = reader.compact(f"{label} proof")
    reader.take(proof_length, f"{label} proof")
    reader.take(64 * (len(component.actions) + 1), f"{label} signatures")
    return flags_at


def _modern_outputs(source: bytes, tx: zip244_reference.V5Transaction | zip229_reference.V6Transaction) -> _Reader:
    """Locate the original Sapling output vector in an already parsed V5/V6 interval."""
    reader = _Reader(source, tx.start + 20, tx.stop)
    reader.compact("transparent input")
    for _ in tx.inputs:
        reader.at += 36
        size, _, _ = reader.compact("transparent input script")
        reader.at += size + 4
    reader.compact("transparent output")
    for output in tx.outputs:
        reader.at += len(output.wire)
    reader.compact("Sapling spend")
    reader.at += 96 * len(tx.sapling_spends)
    reader.compact("Sapling output")
    return reader


def _v6_component_flags_offset(source: bytes, tx: zip229_reference.V6Transaction, pool: str) -> int:
    reader = _modern_outputs(source, tx)
    reader.take(756 * len(tx.sapling_outputs), "V6 Sapling outputs")
    if tx.sapling_spends or tx.sapling_outputs:
        reader.take(8 + (32 if tx.sapling_spends else 0), "V6 Sapling balance and anchor")
        reader.take(192 * len(tx.sapling_spends), "V6 Sapling spend proofs")
        reader.take(64 * len(tx.sapling_spends), "V6 Sapling spend signatures")
        reader.take(192 * len(tx.sapling_outputs) + 64, "V6 Sapling output proofs and binding")
    orchard = _skip_v6_component(reader, tx.orchard, "Orchard")
    if pool == "orchard":
        assert orchard is not None
        return orchard
    ironwood = _skip_v6_component(reader, tx.ironwood, "Ironwood")
    assert ironwood is not None
    return ironwood


def _admit_v6(tx: zip229_reference.V6Transaction) -> None:
    for name, component in (("orchard", tx.orchard), ("ironwood", tx.ironwood)):
        if component.flags is not None and component.flags[0] >= 8:
            raise ReferenceError("dto", f"{name}-flags")


def _orchard_flags_offset(source: bytes, tx: zip244_reference.V5Transaction) -> int:
    """Rewalk a parsed V5 prefix solely to identify the admitted flag byte."""
    reader = _modern_outputs(source, tx)
    reader.take(756 * len(tx.sapling_outputs), "Sapling outputs")
    if tx.sapling_spends or tx.sapling_outputs:
        reader.take(8, "Sapling value balance")
        if tx.sapling_spends:
            reader.take(32, "Sapling anchor")
        reader.take(192 * len(tx.sapling_spends), "Sapling spend proofs")
        reader.take(64 * len(tx.sapling_spends), "Sapling spend signatures")
        reader.take(192 * len(tx.sapling_outputs), "Sapling output proofs")
        reader.take(64, "Sapling binding signature")
    reader.compact("Orchard action")
    reader.take(820 * len(tx.orchard_actions), "Orchard actions")
    return reader.at


def _admit_v5(tx: zip244_reference.V5Transaction) -> None:
    if tx.orchard_flags is not None and tx.orchard_flags[0] & ~0x03:
        raise ReferenceError("dto", "orchard-flags")


def _transaction(source: bytes, start: int, limit: int) -> tuple[
        str, int, Json, list[Json], zip244_reference.V5Transaction | None, zip229_reference.V6Transaction | None]:
    if start > limit - 4:
        raise ReferenceError("source", "truncated")
    word = int.from_bytes(source[start:start+4], "little")
    if word == V5_WORD:
        if start > limit - 8:
            raise ReferenceError("source", "truncated")
        if int.from_bytes(source[start+4:start+8], "little") != V5_GROUP:
            raise ReferenceError("source", "unsupported-version")
        _v5_fixed_fields(source, start, limit)
        stop, dto, tx = _parse_v5(source, start, limit)
        return "v5", stop, dto, [], tx, None
    if word == V6_WORD:
        if start > limit - 8:
            raise ReferenceError("source", "truncated")
        if int.from_bytes(source[start+4:start+8], "little") != V6_GROUP:
            raise ReferenceError("source", "unsupported-version")
        _v6_fixed_fields(source, start, limit)
        stop, dto, tx = _parse_v6(source, start, limit)
        return "v6", stop, dto, [], None, tx
    format_, stop, dto, amounts = _parse_old(source, start, limit)
    return format_, stop, dto, amounts, None, None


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


def _zip_layers(tree: Json, occurrence: int, batch: str, out: list[Json], *, version: int | None = None) -> None:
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
            raise AssertionError("ZIP digest tree has no ready frontier")
        for node in ready:
            event = {"batch": f"{batch}:{frontier}", "stage": node["stage"], "algorithm": "blake2b256",
                     "occurrence": occurrence, "index": 0, "level": None,
                     "personalization": node["personalization"], "input": node["input"],
                     "digest": bytes.fromhex(node["digest"]).hex()}
            if version is not None:
                event["version"] = version
            out.append(event)
            completed.add(id(node))
        frontier += 1


def _primitive_events(source: bytes, block: bytes, header: bytes, job: int, occurrences: list[Json], txids: list[bytes],
                      tx_parents: list[Json], auth_parents: list[Json], combined: Json | None) -> list[Json]:
    events = [
        {"batch": "fingerprint", "stage": "blockFingerprint", "algorithm": "sha256", "occurrence": None, "index": 0, "level": None, "personalization": None, "input": block.hex(), "digest": hashlib.sha256(block).hexdigest()},
        {"batch": "header:first", "stage": "blockHeader:first", "algorithm": "sha256", "occurrence": None, "index": 0, "level": None, "personalization": None, "input": header.hex(), "digest": hashlib.sha256(header).hexdigest()},
        {"batch": "header:second", "stage": "blockHeader:second", "algorithm": "sha256", "occurrence": None, "index": 0, "level": None, "personalization": None, "input": hashlib.sha256(header).hexdigest(), "digest": _sha256d(header).hex()},
    ]
    old = [(ordinal, item, txids[ordinal]) for ordinal, item in enumerate(occurrences)
           if item["format"] not in {"v5", "v6"}]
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
        elif item["format"] == "v6":
            parsed = zip229_reference.parse(source, item["span"][0], item["span"][1])
            _zip_layers(zip229_reference.txid_tree(parsed), ordinal, f"v6:{ordinal}:txid", events, version=6)
            _zip_layers(zip229_reference.authorization_tree(parsed), ordinal, f"v6:{ordinal}:authorization", events,
                        version=6)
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


def _format_and_envelope(source: bytes, start: int, limit: int) -> tuple[str, Json | None]:
    if start > limit - 4:
        return "unknown", None
    word = int.from_bytes(source[start:start+4], "little")
    group = (int.from_bytes(source[start+4:start+8], "little")
             if start <= limit - 8 else None)
    if word == V5_WORD:
        return "v5", None if group is None else {"versionWord": word, "groupId": group}
    if word == V6_WORD:
        return "v6", None if group is None else {"versionWord": word, "groupId": group}
    if word & (1 << 31):
        if (word, group) == (V3_WORD, V3_GROUP):
            return "v3", {"versionWord": word, "groupId": group}
        if (word, group) == (V4_WORD, V4_GROUP):
            return "v4", {"versionWord": word, "groupId": group}
        return "unsupported", None if group is None else {"versionWord": word, "groupId": group}
    return ("v1" if word == 1 else "effective-v2"), None


def _failure_site(source: bytes, start: int, limit: int, error: ReferenceError,
                  tx: zip244_reference.V5Transaction | zip229_reference.V6Transaction | None = None) -> Json:
    format_, envelope = _format_and_envelope(source, start, limit)
    if error.kind == "dto" and error.code == "orchard-flags":
        if isinstance(tx, zip244_reference.V5Transaction):
            assert tx.orchard_flags is not None
            offset, raw = _orchard_flags_offset(source, tx), tx.orchard_flags.hex()
        else:
            assert isinstance(tx, zip229_reference.V6Transaction) and tx.orchard.flags is not None
            offset, raw = _v6_component_flags_offset(source, tx, "orchard"), tx.orchard.flags.hex()
        return {"format": format_, "envelope": envelope, "field": "orchardFlags", "offset": offset, "raw": raw}
    if error.kind == "dto" and error.code == "ironwood-flags":
        assert isinstance(tx, zip229_reference.V6Transaction) and tx.ironwood.flags is not None
        return {"format": format_, "envelope": envelope, "field": "ironwoodFlags",
                "offset": _v6_component_flags_offset(source, tx, "ironwood"), "raw": tx.ironwood.flags.hex()}
    if format_ in ("v5", "v6") and error.kind == "source" and error.code == "truncated":
        for field, relative in (("consensusBranchId", 8), ("lockTime", 12), ("expiryHeight", 16)):
            offset = start + relative
            available = max(0, limit - offset)
            if available < 4:
                return {"format": format_, "envelope": envelope, "field": field, "offset": offset,
                        "available": available, "required": 4}
    if format_ == "v1" and error.kind == "source" and error.code == "noncanonical-compact":
        offset = start + 4
        return {"format": format_, "field": "transparentInputCount", "offset": offset,
                "raw": source[offset:min(limit, offset + 3)].hex()}
    site: Json = {"format": format_, "field": "transaction", "offset": start}
    if envelope is not None:
        site["envelope"] = envelope
    return site


def _occurrence_failure(plan: _SourcePlan, ordinal: int, start: int, error: ReferenceError,
                        tx: zip244_reference.V5Transaction | zip229_reference.V6Transaction | None = None,
                        prefix: list[_ParsedTransaction] | None = None) -> ReferenceError:
    witness = {
        "kind": error.kind, "code": error.code, "ordinal": ordinal,
        "headerSpan": [plan.start, plan.header_stop], "countSpan": [plan.count_start, plan.count_stop],
        "count": plan.count,
        "validOccurrences": [{"ordinal": item.ordinal, "format": item.format, "span": [item.start, item.stop]}
                             for item in (plan.parsed if prefix is None else prefix)],
        "failure": _failure_site(plan.source, start, plan.limit, error, tx),
    }
    return ReferenceError(error.kind, error.code, str(error), ordinal=ordinal, witness=witness)


def original_transactions(source: bytes):
    """Project each transaction with its original Action words, without running digests."""
    stop, _ = _header(source, 0, len(source))
    count, _, at = _Reader(source, stop, len(source)).count("block transaction", 10)
    if not count:
        raise ReferenceError("authorization", "empty-leaves")
    for index in range(count):
        start = at
        layout, at, dto, _, v5, v6 = _transaction(source, at, len(source))
        dto['scriptVersion'] = 2 if layout == 'effective-v2' else dto['version']
        if dto['joinSplits']:
            dto['joinSplitSpan'] = start, at
        modern = v5 or v6
        if index == 0 and modern is not None and modern.sapling_outputs:
            dto['saplingStart'] = _modern_outputs(source, modern).at
        # The public block DTO has only display-order nullifiers and commitments.
        # Keep the parsed wire views here, not in evaluate()'s response.
        if v5 is not None and v5.orchard_actions:
            dto['orchard']['wireActions'] = v5.orchard_actions
        if v6 is not None:
            for pool, component in (('orchard', v6.orchard), ('ironwood', v6.ironwood)):
                if component.actions:
                    dto[pool]['wireActions'] = component.actions
            if index == 0 and v6.ironwood.actions:
                end = _v6_component_flags_offset(source, v6, 'ironwood')
                dto['ironwood']['actionsStart'] = end - 820 * len(v6.ironwood.actions)
        yield dto
    if at != len(source):
        raise ReferenceError("source", "trailing-bytes")


def _plan(request: dict) -> _SourcePlan:
    identifier, job, source, start, limit, parent = _request(request)
    header_stop, header_fields = _header(source, start, limit)
    counter = _Reader(source, header_stop, limit)
    # Even the smallest admitted V1 body has a 4-byte word, two count
    # prefixes and a 4-byte lock time. An infeasible block count fails first.
    count, count_start, count_stop = counter.count("block transaction", 10)
    plan = _SourcePlan(identifier, job, source, start, limit, parent, header_stop, header_fields,
                       count_start, count_stop, count, [])
    at = count_stop
    for ordinal in range(count):
        tx_start = at
        try:
            format_, at, dto, amounts, v5, v6 = _transaction(source, at, limit)
        except ReferenceError as error:
            raise _occurrence_failure(plan, ordinal, tx_start, error) from error
        plan.parsed.append(_ParsedTransaction(ordinal, format_, tx_start, at, dto, amounts, v5, v6))
    if at != limit:
        raise ReferenceError("source", "trailing-bytes")
    if not plan.parsed:
        raise ReferenceError("authorization", "empty-leaves")
    for item in plan.parsed:
        try:
            if item.v5 is not None:
                _admit_v5(item.v5)
            elif item.v6 is not None:
                _admit_v6(item.v6)
        except ReferenceError as error:
            tx = item.v5 if item.v5 is not None else item.v6
            raise _occurrence_failure(plan, item.ordinal, item.start, error, tx,
                                      plan.parsed[:item.ordinal]) from error
    return plan


def refusal_witness(request: dict) -> Json:
    """Return an occurrence-attributed original-byte refusal witness without hashing."""
    try:
        _plan(request)
    except ReferenceError as error:
        if error.ordinal is None or error.witness is None:
            raise ValueError("request does not refuse at a transaction occurrence") from error
        return error.witness
    raise ValueError("request did not refuse")


def evaluate(request: dict) -> Json:
    """Return the agreed source-bound observation record or raise ``ReferenceError``.

    Complete source framing and all DTO admission checks happen before the first
    call to any hash helper. ``parentHistoryRoot`` only enables a structural
    parent-combination observation; it is not an admission claim.
    """
    plan = _plan(request)
    source, start, limit, parent = plan.source, plan.start, plan.limit, plan.parent
    block, header, txids, auths, occurrences, transactions, raw_fields = (
        source[start:limit], source[start:plan.header_stop], [], [], [], [], [])
    # Exact framing and DTO admission succeeded: now construct every digest role.
    for item in plan.parsed:
        if item.v5 is not None:
            txid = bytes.fromhex(zip244_reference.txid_tree(item.v5)["digest"])
            auth = bytes.fromhex(zip244_reference.authorization_tree(item.v5)["digest"])
            item.dto["hash"], item.dto["authDigest"] = _display(txid), _display(auth)
        elif item.v6 is not None:
            txid = bytes.fromhex(zip229_reference.txid_tree(item.v6)["digest"])
            auth = bytes.fromhex(zip229_reference.authorization_tree(item.v6)["digest"])
            item.dto["hash"], item.dto["authDigest"] = _display(txid), _display(auth)
        else:
            txid, auth = _sha256d(source[item.start:item.stop]), PRE_V5_AUTHORIZATION_LEAF
            item.dto["hash"] = _display(txid)
        txids.append(txid); auths.append(auth); transactions.append(item.dto)
        occurrences.append({"ordinal": item.ordinal, "format": item.format, "span": [item.start, item.stop],
                            "txid": _display(txid), "authorizationLeaf": _display(auth)})
        raw_fields.append({"ordinal": item.ordinal,
                           "rawVersionWord": int.from_bytes(source[item.start:item.start+4], "little"),
                           "sproutAmounts": item.amounts})
    transaction_root, mutated, tx_parents = _transaction_tree(txids)
    authorization_root, padded_auths, auth_parents = _authorization_tree(auths)
    combined = None
    if parent is not None:
        message = parent + authorization_root + ZERO32
        combined = {"parentHistoryRoot": _display(parent), "authorizationRoot": _display(authorization_root),
                    "terminator": ZERO32.hex(), "personalization": COMMITMENT_PERSONALIZATION.decode(),
                    "input": message.hex(), "digest": _display(_blake(COMMITMENT_PERSONALIZATION, message))}
    plan.header_fields["hash"] = _display(_sha256d(header))
    block_dto = {"rawSha256": hashlib.sha256(block).hexdigest(), **plan.header_fields, "rawSize": len(block),
                 "transactions": transactions}
    events = _primitive_events(source, block, header, plan.job, occurrences, txids, tx_parents, auth_parents, combined)
    return {"id": plan.identifier, "job": plan.job, "block": block_dto, "span": [start, limit],
            "headerSpan": [start, plan.header_stop], "countSpan": [plan.count_start, plan.count_stop],
            "occurrences": occurrences, "transactionRoot": _display(transaction_root),
            "authorizationRoot": _display(authorization_root), "legacyTailMutated": mutated,
            "duplicateTxids": len(set(txids)) != len(txids),
            "combinedCommitment": None if combined is None else combined["digest"],
            "referenceLayers": {
                "fingerprint": {"algorithm": "sha256", "input": block.hex(), "digest": hashlib.sha256(block).hexdigest()},
                "headerIdentity": {"algorithm": "sha256d", "input": header.hex(), "digest": _display(_sha256d(header))},
                "rawTransactionFields": raw_fields,
                "transactionMerkle": {"leaves": [_display(x) for x in txids], "parents": tx_parents},
                "authorizationTree": {"leaves": [_display(x) for x in auths],
                                      "paddedLeaves": [_display(x) for x in padded_auths], "parents": auth_parents},
                "combinedCommitment": combined, "primitiveRequests": events}}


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
            if "version" in event:
                request_fields["version"] = event["version"]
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
