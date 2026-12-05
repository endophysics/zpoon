"""Independent bounded original-byte reference for ZIP 229 V6 transactions.

This module is deliberately a source reader, not a typed reader or an encoder
oracle.  It retains every physical V6 field and its absolute source interval,
and is also the only source of expected observations for ``v6_cases``.
"""
from __future__ import annotations
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from typing import Any

from sprout_cases import _compact as _encode_compact
from v5_cases import (
    ORCHARD_ACTION_BYTES,
    ORCHARD_SIGNATURE_BYTES,
    SAPLING_OUTPUT_EFFECT_BYTES,
    SAPLING_PROOF_BYTES,
    SAPLING_SIGNATURE_BYTES,
    SAPLING_SPEND_EFFECT_BYTES,
    V3_GROUP_ID,
    V3_VERSION_WORD,
    V4_GROUP_ID,
    V4_VERSION_WORD,
    V5_GROUP_ID,
    V5_VERSION_WORD,
    _parse_input,
    _parse_output,
    _parse_orchard_action,
    _parse_sapling_output,
    _parse_sapling_spend,
    parse_v5,
)

Json = dict[str, Any]
V6_VERSION_WORD = 0x80000006
V6_GROUP_ID = 0xD884B698
HEADER_FIXED_BYTES = 140
BUDGET_KEYS = (
    "inputs", "outputs", "spends", "saplingOutputs", "actions", "orchardProofBytes",
    "ironwoodActions", "ironwoodProofBytes",
)

# Refusal precedence mirrors the production reader rather than choosing a
# semantic budget error over a missing physical field: a flagged envelope owns
# its full group word before format selection; every canonical list count is
# feasible in the bounded interval before its count budget; a present pool tail
# consumes its declared proof payload before its proof budget; and a block
# transaction count is feasible before the loop can assign an ordinal.
# The original retained NU6.3 manifest is a controlled input, not an inferred source.
NU63_MANIFEST_SHA256 = "adb0058bcb62d54745d1971e4033b09a87eae1700c8378c01d6146d983210665"
NU63_INDEX_SHA256 = "a36723c2b93738aad13cc188eaafa899df49577c8b8008139506267adac4d0cf"
RETAINED = {
    420: ("v6-retained-h420-ironwood-only", "blocks/0000000420.raw",
          "33b3f6e8ea20de9817c8eb839060be17e2a8d8bd52421e06b4db04dbe631c9ff", 0, [1488, 7576],
          "c67da422b5a9f56df29b0b532f90418cf40f42a6168ec15223a35626929dbeec"),
    424: ("v6-retained-h424-dual", "blocks/0000000424.raw",
          "2a620505b86d0f805c9a51d3688c31b0fa9b9e6d11b43d7eaf17e1996da957dc", 1, [1592, 16742],
          "8211bb0757e3efccf2b402650412dfecbe7d1c28de384e7f2960442cb695a1b1"),
    425: ("v6-retained-h425-sapling-output", "blocks/0000000425.raw",
          "20a2cb4e93f44288ae20867427c820854c4b0bf59aa68556dc01bd3f7b3eee3e", 1, [1592, 3767],
          "2809b2cba8945c0d1b6702745c422efaf74d1206931f0f90b8a2729fcc0b31b8"),
    429: ("v6-retained-h429-sapling-spend", "blocks/0000000429.raw",
          "1630bc2ade481891e8044bf38704d25dc9641853c10de395a131425bccc6fe12", 1, [1592, 4004],
          "897bc40cf886f0fce44960f70f5ef470dc7e8e9fc5a18d4c05c3571cffdcdfdb"),
}


class ReferenceError(ValueError):
    """A stable source refusal that never carries a fabricated endpoint."""

    def __init__(self, kind: str, code: str, *, index: int | None = None) -> None:
        self.kind, self.code, self.index = kind, code, index
        super().__init__(f"{kind}:{code}")


def _span(start: int, stop: int) -> list[int]:
    return [start, stop]


def _opaque(source: bytes, start: int, stop: int) -> Json:
    return {"location": _span(start, stop), "wireHex": source[start:stop].hex()}


def _fail(code: str) -> None:
    raise ReferenceError("malformed", code)


def _take(source: bytes, start: int, limit: int, width: int) -> tuple[bytes, int]:
    if width < 0 or start < 0 or limit < start or limit > len(source):
        raise ReferenceError("malformed", "invalidCursor")
    stop = start + width
    if stop > limit:
        _fail("truncated")
    return source[start:stop], stop


def _word(source: bytes, start: int, limit: int, *, signed: bool = False) -> tuple[Json, int]:
    wire, stop = _take(source, start, limit, 4)
    return {"location": _span(start, stop), "wireHex": wire.hex(),
            "value": int.from_bytes(wire, "little", signed=signed)}, stop


def _int64(source: bytes, start: int, limit: int) -> tuple[Json, int]:
    wire, stop = _take(source, start, limit, 8)
    return {"location": _span(start, stop), "wireHex": wire.hex(),
            "value": int.from_bytes(wire, "little", signed=True)}, stop


def _read_compact(source: bytes, start: int, limit: int) -> tuple[Json, int]:
    lead, stop = _take(source, start, limit, 1)
    marker = lead[0]
    if marker < 253:
        return {"location": _span(start, stop), "wireHex": lead.hex(), "value": marker}, stop
    width = {253: 2, 254: 4, 255: 8}[marker]
    payload, stop = _take(source, stop, limit, width)
    value = int.from_bytes(payload, "little")
    if value < {2: 253, 4: 0x10000, 8: 0x100000000}[width]:
        _fail("nonCanonical")
    return {"location": _span(start, stop), "wireHex": source[start:stop].hex(), "value": value}, stop


def _feasible(count: int, remaining: int, minimum: int) -> None:
    if count > remaining // minimum:
        # A canonical count remains representable; the bounded interval is
        # missing the advertised elements.
        _fail("truncated")


def _budget(budget: Json | None, key: str, value: int) -> None:
    if budget is not None and value > budget[key]:
        raise ReferenceError("resource", "budget")


def _field(source: bytes, start: int, limit: int, width: int) -> tuple[Json, int]:
    _, stop = _take(source, start, limit, width)
    return _opaque(source, start, stop), stop


def _component(source: bytes, start: int, limit: int, budget: Json | None, *, pool: str) -> tuple[Json, int]:
    """Read one independently counted Orchard-protocol component.

    Refusals preserve the production reader's physical-first ordering: canonical
    CompactSize decoding, count feasibility, then count budget; for a present
    tail, the declared proof payload is physically read before its proof budget.
    """
    component_start = start
    action_count, start = _read_compact(source, start, limit)
    budget_key = "actions" if pool == "orchard" else "ironwoodActions"
    proof_budget_key = "orchardProofBytes" if pool == "orchard" else "ironwoodProofBytes"
    _feasible(action_count["value"], limit - start, ORCHARD_ACTION_BYTES)
    _budget(budget, budget_key, action_count["value"])
    actions: list[Json] = []
    for index in range(action_count["value"]):
        try:
            action, start = _parse_orchard_action(source, start, limit, index)
        except ValueError as error:
            _fail("truncated" if "truncated" in str(error) else "malformed")
        actions.append(action)

    flags: Json | None = None
    value_balance: Json | None = None
    anchor: Json | None = None
    proof_length: Json | None = None
    proof: Json | None = None
    binding: Json | None = None
    if actions:
        flag_wire, start = _take(source, start, limit, 1)
        flags = {"location": _span(start - 1, start), "wireHex": flag_wire.hex(), "value": flag_wire[0]}
        value_balance, start = _int64(source, start, limit)
        anchor, start = _field(source, start, limit, 32)
        proof_length, start = _read_compact(source, start, limit)
        proof, start = _field(source, start, limit, proof_length["value"])
        _budget(budget, proof_budget_key, proof_length["value"])
        for index, action in enumerate(actions):
            signature, start = _field(source, start, limit, ORCHARD_SIGNATURE_BYTES)
            action["spendAuthSig"] = {"index": index, **signature}
        binding, start = _field(source, start, limit, ORCHARD_SIGNATURE_BYTES)

    return {
        "location": _span(component_start, start),
        "actionCount": action_count,
        "actions": actions,
        "flags": flags,
        "valueBalance": value_balance,
        "anchor": anchor,
        "proofLength": proof_length,
        "proof": proof,
        "bindingSig": binding,
    }, start


def _native_component(component: Json) -> Json | None:
    if not component["actionCount"]["value"]:
        return None
    return {
        "flags": component["flags"]["value"],
        "valueBalance": component["valueBalance"]["value"],
        "anchor": component["anchor"]["wireHex"],
        "proofLength": component["proofLength"]["value"],
        "actions": [{"nullifier": row["nullifier"]["wireHex"], "cmx": row["cmx"]["wireHex"]}
                    for row in component["actions"]],
    }


def _native_projection(view: Json) -> Json:
    sapling = view["sapling"]
    native_sapling: Json | None = None
    if sapling["spendCount"]["value"] or sapling["outputCount"]["value"]:
        native_sapling = {
            "valueBalance": sapling["valueBalance"]["value"],
            "spends": [{"nullifier": row["nullifier"]["wireHex"],
                        "anchor": sapling["sharedAnchor"]["wireHex"]}
                       for row in sapling["spends"]],
            "outputs": [row["cmu"]["wireHex"] for row in sapling["outputs"]],
        }
    transparent = view["transparent"]
    return {
        "versionWord": view["versionWord"]["value"], "groupId": view["groupId"]["value"],
        "branchId": view["branchId"]["value"], "lockTime": view["lockTime"]["value"],
        "expiryHeight": view["expiryHeight"]["value"],
        "inputs": [row["wireHex"] for row in transparent["inputs"]],
        "outputs": [{"value": row["value"]["value"], "scriptPubKey": row["scriptPubKey"]["wireHex"]}
                    for row in transparent["outputs"]],
        "sapling": native_sapling,
        "orchard": _native_component(view["orchard"]),
        "ironwood": _native_component(view["ironwood"]),
    }


def _materialized(view: Json) -> Json:
    sapling = view["sapling"]
    def component(row: Json) -> Json:
        if not row["actionCount"]["value"]:
            return {"actions": [], "tail": None}
        return {
            "actions": [action["wireHex"] for action in row["actions"]],
            "tail": {"flags": row["flags"]["value"], "valueBalance": row["valueBalance"]["value"],
                     "anchor": row["anchor"]["wireHex"], "proof": row["proof"]["wireHex"],
                     "spendAuthSigs": [action["spendAuthSig"]["wireHex"] for action in row["actions"]],
                     "bindingSig": row["bindingSig"]["wireHex"]},
        }
    return {
        "versionWord": view["versionWord"]["value"], "groupId": view["groupId"]["value"],
        "branchId": view["branchId"]["value"], "lockTime": view["lockTime"]["value"],
        "expiryHeight": view["expiryHeight"]["value"],
        "inputs": [row["wireHex"] for row in view["transparent"]["inputs"]],
        "outputs": [row["wireHex"] for row in view["transparent"]["outputs"]],
        "sapling": {
            "spends": [row["wireHex"] for row in sapling["spends"]],
            "outputs": [row["wireHex"] for row in sapling["outputs"]],
            "valueBalance": None if sapling["valueBalance"] is None else sapling["valueBalance"]["value"],
            "anchor": None if sapling["sharedAnchor"] is None else sapling["sharedAnchor"]["wireHex"],
            "spendProofs": [row["proof"]["wireHex"] for row in sapling["spends"]],
            "spendAuthSigs": [row["spendAuthSig"]["wireHex"] for row in sapling["spends"]],
            "outputProofs": [row["proof"]["wireHex"] for row in sapling["outputs"]],
            "bindingSig": None if sapling["bindingSig"] is None else sapling["bindingSig"]["wireHex"],
        },
        "orchard": component(view["orchard"]),
        "ironwood": component(view["ironwood"]),
    }


def parse_v6(source: bytes, start: int, limit: int, budget: Json | None = None) -> Json:
    """Parse one bounded V6 prefix directly from original bytes.

    A flagged envelope consumes its group word before version/group selection.
    Every counted collection decodes a canonical count, checks its physical
    minimum against the bounded interval, and only then applies its budget.
    """
    if not isinstance(source, bytes) or type(start) is not int or type(limit) is not int:
        raise ReferenceError("malformed", "invalidCursor")
    if not 0 <= start <= limit <= len(source):
        raise ReferenceError("malformed", "invalidCursor")
    if budget is not None and (set(budget) != set(BUDGET_KEYS)
                               or any(type(value) is not int or value < 0 for value in budget.values())):
        raise ReferenceError("resource", "budget")
    transaction_start = start
    if limit - start < 4:
        raise ReferenceError("envelope", "versionTruncated")
    version_word, start = _word(source, start, limit)
    group_id: Json | None = None
    if version_word["value"] & 0x80000000:
        if limit - start < 4:
            raise ReferenceError("envelope", "groupTruncated")
        group_id, start = _word(source, start, limit)
    if version_word["value"] != V6_VERSION_WORD:
        raise ReferenceError("unsupported", "unsupported")
    if group_id is None or group_id["value"] != V6_GROUP_ID:
        raise ReferenceError("unsupported", "unsupported")
    branch_id, start = _word(source, start, limit)
    lock_time, start = _word(source, start, limit)
    expiry_height, start = _word(source, start, limit)

    input_count, start = _read_compact(source, start, limit)
    _feasible(input_count["value"], limit - start, 41)
    _budget(budget, "inputs", input_count["value"])
    inputs: list[Json] = []
    for index in range(input_count["value"]):
        try:
            item, start = _parse_input(source, start, limit, index)
        except ValueError as error:
            _fail("nonCanonical" if "noncanonical" in str(error) else "truncated")
        inputs.append(item)

    output_count, start = _read_compact(source, start, limit)
    _feasible(output_count["value"], limit - start, 9)
    _budget(budget, "outputs", output_count["value"])
    outputs: list[Json] = []
    for index in range(output_count["value"]):
        try:
            item, start = _parse_output(source, start, limit, index)
        except ValueError as error:
            _fail("nonCanonical" if "noncanonical" in str(error) else "truncated")
        outputs.append(item)

    spend_count, start = _read_compact(source, start, limit)
    _feasible(spend_count["value"], limit - start, SAPLING_SPEND_EFFECT_BYTES)
    _budget(budget, "spends", spend_count["value"])
    spends: list[Json] = []
    for index in range(spend_count["value"]):
        try:
            item, start = _parse_sapling_spend(source, start, limit, index)
        except ValueError:
            _fail("truncated")
        spends.append(item)

    sapling_output_count, start = _read_compact(source, start, limit)
    _feasible(sapling_output_count["value"], limit - start, SAPLING_OUTPUT_EFFECT_BYTES)
    _budget(budget, "saplingOutputs", sapling_output_count["value"])
    sapling_outputs: list[Json] = []
    for index in range(sapling_output_count["value"]):
        try:
            item, start = _parse_sapling_output(source, start, limit, index)
        except ValueError:
            _fail("truncated")
        sapling_outputs.append(item)

    value_balance: Json | None = None
    shared_anchor: Json | None = None
    binding_sig: Json | None = None
    if spends or sapling_outputs:
        value_balance, start = _int64(source, start, limit)
        if spends:
            shared_anchor, start = _field(source, start, limit, 32)
        for index, spend in enumerate(spends):
            proof, start = _field(source, start, limit, SAPLING_PROOF_BYTES)
            spend["proof"] = {"index": index, **proof}
        for index, spend in enumerate(spends):
            signature, start = _field(source, start, limit, SAPLING_SIGNATURE_BYTES)
            spend["spendAuthSig"] = {"index": index, **signature}
        for index, output in enumerate(sapling_outputs):
            proof, start = _field(source, start, limit, SAPLING_PROOF_BYTES)
            output["proof"] = {"index": index, **proof}
        binding_sig, start = _field(source, start, limit, SAPLING_SIGNATURE_BYTES)

    orchard, start = _component(source, start, limit, budget, pool="orchard")
    ironwood, start = _component(source, start, limit, budget, pool="ironwood")
    view: Json = {
        "start": transaction_start, "limit": limit, "stop": start,
        "classification": "exact" if start == limit else "prefix",
        "source": _opaque(source, transaction_start, start), "trailing": _opaque(source, start, limit),
        "versionWord": version_word, "groupId": group_id, "branchId": branch_id,
        "lockTime": lock_time, "expiryHeight": expiry_height,
        "transparent": {"inputCount": input_count, "inputs": inputs, "outputCount": output_count, "outputs": outputs},
        "sapling": {"spendCount": spend_count, "spends": spends, "outputCount": sapling_output_count,
                    "outputs": sapling_outputs, "valueBalance": value_balance, "sharedAnchor": shared_anchor,
                    "bindingSig": binding_sig},
        "orchard": orchard, "ironwood": ironwood,
    }
    view["nativeProjection"] = _native_projection(view)
    view["materialized"] = _materialized(view)
    return view


def _plain_error(error: Exception) -> ReferenceError:
    text = str(error).lower()
    if "noncanonical" in text:
        return ReferenceError("malformed", "nonCanonical")
    if "truncated" in text or "remaining" in text:
        return ReferenceError("malformed", "truncated")
    return ReferenceError("malformed", "unsupported")


def _dispatch(source: bytes, start: int, limit: int, budget: Json | None = None) -> tuple[str, int, Json | None]:
    if limit - start < 4:
        raise ReferenceError("envelope", "versionTruncated")
    word = int.from_bytes(source[start:start + 4], "little")
    if word & 0x80000000 and limit - start < 8:
        raise ReferenceError("envelope", "groupTruncated")
    if word == V6_VERSION_WORD:
        if int.from_bytes(source[start + 4:start + 8], "little") != V6_GROUP_ID:
            raise ReferenceError("unsupported", "unsupported")
        view = parse_v6(source, start, limit, budget)
        return "v6", view["stop"], view
    if word == V5_VERSION_WORD:
        if int.from_bytes(source[start + 4:start + 8], "little") != V5_GROUP_ID:
            raise ReferenceError("unsupported", "unsupported")
        try:
            view = parse_v5(source, start, limit)
        except ValueError as error:
            raise _plain_error(error) from error
        return "v5", view["stop"], None
    if word & 0x80000000 and (word, int.from_bytes(source[start + 4:start + 8], "little")) not in {
            (V3_VERSION_WORD, V3_GROUP_ID), (V4_VERSION_WORD, V4_GROUP_ID)}:
        raise ReferenceError("unsupported", "unsupported")
    # The maintained independent legacy reference owns V1–V4/effective-V2 framing.
    from mixed_block_reference import ReferenceError as OlderRefusal, _parse_old

    try:
        classification, stop, _, _ = _parse_old(source, start, limit)
    except OlderRefusal as error:
        raise _plain_error(error) from error
    return classification, stop, None


def _header(source: bytes, start: int, limit: int) -> tuple[Json, int]:
    _, after_fixed = _take(source, start, limit, HEADER_FIXED_BYTES)
    solution_length, at = _read_compact(source, after_fixed, limit)
    _, stop = _take(source, at, limit, solution_length["value"])
    return _opaque(source, start, stop), stop


def _block(source: bytes, start: int, limit: int) -> tuple[Json, int]:
    header, at = _header(source, start, limit)
    count, at = _read_compact(source, at, limit)
    # A structurally framed supported transaction needs at least its ten-byte
    # envelope/front; reject an impossible count before an ordinal exists.
    _feasible(count["value"], limit - at, 10)
    records: list[Json] = []
    for index in range(count["value"]):
        transaction_start = at
        try:
            classification, at, v6 = _dispatch(source, at, limit)
        except ReferenceError as error:
            raise ReferenceError(error.kind, error.code, index=index) from error
        if v6 is not None:
            v6 = deepcopy(v6)
            v6["limit"] = at
            v6["classification"] = "exact"
            v6["trailing"] = _opaque(source, at, at)
        record: Json = {"index": index, "location": _span(transaction_start, at),
                        "wireHex": source[transaction_start:at].hex(), "classification": classification,
                        "v6": v6}
        if v6 is not None and (v6["start"], v6["limit"], v6["stop"], v6["source"]["location"]) != (
                transaction_start, at, at, [transaction_start, at]):
            raise AssertionError("V6 block occurrence does not retain its exact source interval")
        records.append(record)
    if at != limit:
        raise ReferenceError("malformed", "trailing")
    return {"header": header, "count": count, "transactions": records}, at


def _request(request: object) -> tuple[str, str, bytes, int, int, Json | None]:
    if not isinstance(request, dict):
        raise ReferenceError("malformed", "invalidCursor")
    keys = {"id", "mode", "bytes", "start", "limit"}
    has_budget = "budget" in request
    if set(request) != keys | ({"budget"} if has_budget else set()):
        raise ReferenceError("malformed", "invalidCursor")
    identifier, mode, raw = request["id"], request["mode"], request["bytes"]
    start, limit = request["start"], request["limit"]
    if type(identifier) is not str or type(mode) is not str or mode not in {"prefix", "exact", "dispatch", "block"}:
        raise ReferenceError("malformed", "invalidCursor")
    if type(raw) is not str or len(raw) % 2 or any(c not in "0123456789abcdef" for c in raw):
        raise ReferenceError("malformed", "invalidCursor")
    source = bytes.fromhex(raw)
    if type(start) is not int or type(limit) is not int or not 0 <= start <= limit <= len(source):
        raise ReferenceError("malformed", "invalidCursor")
    budget = request.get("budget")
    if has_budget and mode not in {"prefix", "exact"}:
        raise ReferenceError("malformed", "invalidCursor")
    if has_budget and (not isinstance(budget, dict) or set(budget) != set(BUDGET_KEYS)
                       or any(type(value) is not int or value < 0 for value in budget.values())):
        raise ReferenceError("resource", "budget")
    return identifier, mode, source, start, limit, budget


def observe(request: object) -> Json:
    """Return the strict standalone/dispatch/block observation contract."""
    identifier = request.get("id") if isinstance(request, dict) and type(request.get("id")) is str else ""
    start = request.get("start") if isinstance(request, dict) and type(request.get("start")) is int else 0
    limit = request.get("limit") if isinstance(request, dict) and type(request.get("limit")) is int else 0
    try:
        identifier, mode, source, start, limit, budget = _request(request)
        if mode in {"prefix", "exact"}:
            view = parse_v6(source, start, limit, budget)
            if mode == "exact" and view["stop"] != limit:
                raise ReferenceError("malformed", "trailing")
            return {"id": identifier, "status": "ok", "start": start, "limit": limit, "stop": view["stop"],
                    "serialized": source[start:view["stop"]].hex(), "view": view}
        if mode == "dispatch":
            classification, stop, v6 = _dispatch(source, start, limit)
            if stop != limit:
                raise ReferenceError("malformed", "trailing")
            dispatch_view = {"index": 0, "location": _span(start, stop), "wireHex": source[start:stop].hex(),
                             "classification": classification, "v6": v6}
            return {"id": identifier, "status": "ok", "start": start, "limit": limit, "stop": stop,
                    "serialized": source[start:stop].hex(), "view": dispatch_view}
        view, stop = _block(source, start, limit)
        return {"id": identifier, "status": "ok", "start": start, "limit": limit, "stop": stop,
                "serialized": source[start:stop].hex(), "view": view}
    except ReferenceError as error:
        result: Json = {"id": identifier, "status": "refused", "start": start, "limit": limit,
                        "kind": "resource" if error.kind == "resource" else "wire", "code": error.code}
        if error.index is not None:
            result["index"] = error.index
        return result


# ---- Source-authored compact synthetic witnesses ---------------------------------

def _marker(tag: int, width: int) -> bytes:
    return bytes((tag + offset) & 0xff for offset in range(width))


def _input(tag: int) -> bytes:
    return _marker(tag, 32) + (0x10203040 + tag).to_bytes(4, "little") + _encode_compact(3) + _marker(tag + 0x20, 3) + (0x50607080 + tag).to_bytes(4, "little")


def _output(tag: int) -> bytes:
    return (1000 + tag).to_bytes(8, "little", signed=True) + _encode_compact(4) + _marker(tag + 0x30, 4)


def _spend(tag: int) -> bytes:
    return _marker(tag, SAPLING_SPEND_EFFECT_BYTES)


def _sapling_output(tag: int) -> bytes:
    return _marker(tag, SAPLING_OUTPUT_EFFECT_BYTES)


def _action(tag: int) -> bytes:
    return _marker(tag, ORCHARD_ACTION_BYTES)


def _component_bytes(actions: list[bytes], *, tag: int, flags: int = 0, balance: int = 0,
                     proof: bytes = b"") -> bytes:
    if not actions:
        return _encode_compact(0)
    if any(len(action) != ORCHARD_ACTION_BYTES for action in actions):
        raise ValueError("V6 source fixture action width differs")
    return (_encode_compact(len(actions)) + b"".join(actions) + bytes((flags,))
            + balance.to_bytes(8, "little", signed=True) + _marker(tag + 1, 32)
            + _encode_compact(len(proof)) + proof
            + b"".join(_marker(tag + 0x40 + index, ORCHARD_SIGNATURE_BYTES) for index in range(len(actions)))
            + _marker(tag + 0x80, ORCHARD_SIGNATURE_BYTES))


def v6_bytes(*, branch: int = 0x37A5165B, lock_time: int = 0x10203040, expiry_height: int = 0x50607080,
             inputs: list[bytes] | None = None, outputs: list[bytes] | None = None,
             spends: list[bytes] | None = None, sapling_outputs: list[bytes] | None = None,
             sapling_balance: int = 0, sapling_anchor: bytes | None = None,
             spend_proofs: list[bytes] | None = None, spend_signatures: list[bytes] | None = None,
             output_proofs: list[bytes] | None = None, sapling_binding: bytes | None = None,
             orchard_actions: list[bytes] | None = None, orchard_flags: int = 0, orchard_balance: int = 0,
             orchard_proof: bytes = b"", ironwood_actions: list[bytes] | None = None,
             ironwood_flags: int = 0, ironwood_balance: int = 0, ironwood_proof: bytes = b"") -> bytes:
    """Write source-authored V6 fixture bytes; never serializes a parsed candidate value."""
    inputs, outputs = ([] if inputs is None else inputs), ([] if outputs is None else outputs)
    spends, sapling_outputs = ([] if spends is None else spends), ([] if sapling_outputs is None else sapling_outputs)
    orchard_actions, ironwood_actions = ([] if orchard_actions is None else orchard_actions), ([] if ironwood_actions is None else ironwood_actions)
    if not all(0 <= value <= 0xffffffff for value in (branch, lock_time, expiry_height)):
        raise ValueError("V6 source fixture word outside uint32")
    if not -(1 << 63) <= sapling_balance < 1 << 63:
        raise ValueError("V6 source fixture Sapling balance outside int64")
    if any(len(item) != SAPLING_SPEND_EFFECT_BYTES for item in spends) or any(len(item) != SAPLING_OUTPUT_EFFECT_BYTES for item in sapling_outputs):
        raise ValueError("V6 source fixture Sapling effect width differs")
    raw = (V6_VERSION_WORD.to_bytes(4, "little") + V6_GROUP_ID.to_bytes(4, "little")
           + branch.to_bytes(4, "little") + lock_time.to_bytes(4, "little") + expiry_height.to_bytes(4, "little")
           + _encode_compact(len(inputs)) + b"".join(inputs) + _encode_compact(len(outputs)) + b"".join(outputs)
           + _encode_compact(len(spends)) + b"".join(spends) + _encode_compact(len(sapling_outputs)) + b"".join(sapling_outputs))
    if spends or sapling_outputs:
        if sapling_binding is None:
            raise ValueError("V6 source fixture nonempty Sapling tail lacks binding signature")
        spend_proofs = [] if spend_proofs is None else spend_proofs
        spend_signatures = [] if spend_signatures is None else spend_signatures
        output_proofs = [] if output_proofs is None else output_proofs
        if len(spend_proofs) != len(spends) or len(spend_signatures) != len(spends) or len(output_proofs) != len(sapling_outputs):
            raise ValueError("V6 source fixture Sapling authorization cardinality differs")
        if any(len(item) != SAPLING_PROOF_BYTES for item in [*spend_proofs, *output_proofs]) or any(len(item) != SAPLING_SIGNATURE_BYTES for item in [*spend_signatures, sapling_binding]):
            raise ValueError("V6 source fixture Sapling authorization width differs")
        raw += sapling_balance.to_bytes(8, "little", signed=True)
        if spends:
            if sapling_anchor is None or len(sapling_anchor) != 32:
                raise ValueError("V6 source fixture Sapling spends lack shared anchor")
            raw += sapling_anchor
        raw += b"".join(spend_proofs) + b"".join(spend_signatures) + b"".join(output_proofs) + sapling_binding
    return raw + _component_bytes(orchard_actions, tag=0x80, flags=orchard_flags,
                                  balance=orchard_balance, proof=orchard_proof) + _component_bytes(
        ironwood_actions, tag=0xc0, flags=ironwood_flags, balance=ironwood_balance, proof=ironwood_proof)


def source_header() -> bytes:
    fixed = ((4).to_bytes(4, "little", signed=True) + _marker(0x11, 96)
             + (0x11223344).to_bytes(4, "little") + (0x55667788).to_bytes(4, "little") + _marker(0x71, 32))
    if len(fixed) != HEADER_FIXED_BYTES:
        raise AssertionError("synthetic V6 block header width changed")
    return fixed + _encode_compact(3) + b"\xa1\xb2\xc3"


def source_block(transactions: list[bytes]) -> bytes:
    return source_header() + _encode_compact(len(transactions)) + b"".join(transactions)


def legacy_v1(lock_time: int) -> bytes:
    return (1).to_bytes(4, "little") + b"\0\0" + lock_time.to_bytes(4, "little")


def effective_v2(raw_word: int, lock_time: int) -> bytes:
    return raw_word.to_bytes(4, "little") + b"\0\0" + lock_time.to_bytes(4, "little") + b"\0"


def legacy_v3(lock_time: int, expiry: int) -> bytes:
    return (V3_VERSION_WORD.to_bytes(4, "little") + V3_GROUP_ID.to_bytes(4, "little") + b"\0\0"
            + lock_time.to_bytes(4, "little") + expiry.to_bytes(4, "little") + b"\0")


def legacy_v4(lock_time: int, expiry: int) -> bytes:
    return (V4_VERSION_WORD.to_bytes(4, "little") + V4_GROUP_ID.to_bytes(4, "little") + b"\0\0"
            + lock_time.to_bytes(4, "little") + expiry.to_bytes(4, "little")
            + (0).to_bytes(8, "little", signed=True) + b"\0\0\0")


def v5_empty(lock_time: int) -> bytes:
    return (V5_VERSION_WORD.to_bytes(4, "little") + V5_GROUP_ID.to_bytes(4, "little")
            + (0x37A5165B).to_bytes(4, "little") + lock_time.to_bytes(4, "little")
            + (0).to_bytes(4, "little") + b"\0\0\0\0\0")


def default_budget(view: Json) -> Json:
    return {
        "inputs": view["transparent"]["inputCount"]["value"],
        "outputs": view["transparent"]["outputCount"]["value"],
        "spends": view["sapling"]["spendCount"]["value"],
        "saplingOutputs": view["sapling"]["outputCount"]["value"],
        "actions": view["orchard"]["actionCount"]["value"],
        "orchardProofBytes": 0 if view["orchard"]["proofLength"] is None else view["orchard"]["proofLength"]["value"],
        "ironwoodActions": view["ironwood"]["actionCount"]["value"],
        "ironwoodProofBytes": 0 if view["ironwood"]["proofLength"] is None else view["ironwood"]["proofLength"]["value"],
    }


def retained_cases(corpus: Path) -> list[Json]:
    """Bind four immutable NU6.3 originals at frozen source-derived coordinates."""
    manifest_path, index_path = corpus / "manifest.json", corpus / "prefix.index.jsonl"
    if sha256(manifest_path.read_bytes()).hexdigest() != NU63_MANIFEST_SHA256:
        raise ValueError("retained NU6.3 manifest SHA-256 differs")
    index_raw = index_path.read_bytes()
    if sha256(index_raw).hexdigest() != NU63_INDEX_SHA256:
        raise ValueError("retained NU6.3 index SHA-256 differs")
    index: dict[int, Json] = {}
    for line in index_raw.decode("utf-8").splitlines():
        row = json.loads(line)
        if type(row) is not dict or type(row.get("height")) is not int:
            raise ValueError("retained NU6.3 index row differs")
        index[row["height"]] = row
    rows: list[Json] = []
    for height, (identifier, relative, block_sha, ordinal, location, slice_sha) in RETAINED.items():
        indexed = index.get(height)
        if not isinstance(indexed, dict) or indexed.get("rawSha256") != block_sha or indexed.get("path") != relative:
            raise ValueError(f"retained NU6.3 H{height} index binding differs")
        block = (corpus / relative).read_bytes()
        if sha256(block).hexdigest() != block_sha:
            raise ValueError(f"retained NU6.3 H{height} original block SHA-256 differs")
        start, stop = location
        if sha256(block[start:stop]).hexdigest() != slice_sha:
            raise ValueError(f"retained NU6.3 H{height} original transaction SHA-256 differs")
        parsed = parse_v6(block, start, stop)
        if parsed["stop"] != stop:
            raise ValueError(f"retained NU6.3 H{height} transaction slice is not exact V6")
        request = {"id": identifier, "mode": "exact", "bytes": block.hex(), "start": start, "limit": stop}
        rows.append({"id": identifier, "family": "retained", "request": request, "expected": observe(request),
                     "eligibility": {"raw": "positive", "typed": "native-shared-original"},
                     "provenance": {"kind": "immutable-nu63-original", "height": height,
                                    "manifestSha256": NU63_MANIFEST_SHA256, "indexSha256": NU63_INDEX_SHA256,
                                    "blockSha256": block_sha, "transactionIndex": ordinal,
                                    "transactionLocation": location, "transactionSha256": slice_sha}})
    return rows
