"""Independent bounded original-byte reference for ZIP 229 V6 digests.

This reader owns V6 source decoding and the complete ZIP 229 message tree.  It
uses only ``hashlib.blake2b`` for BLAKE2b-256; it neither calls Lean nor a
native digest implementation.  It deliberately retains raw flag and signed
integer wire values instead of imposing consensus or DTO admission rules.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
from typing import Any

Json = dict[str, Any]

V6_VERSION_WORD = 0x80000006
V6_GROUP_ID = 0xD884B698
MIN_I64 = -(1 << 63)
MAX_I64 = (1 << 63) - 1

# ZIP 244 domains retained by V6, followed by the V6-specific domains from
# ZIP 229.  Values are BLAKE2 parameter-block personalizations, not prefixes.
PERSON = {
    "v5Header": b"ZTxIdHeadersHash",
    "v5Prevouts": b"ZTxIdPrevoutHash",
    "v5Sequence": b"ZTxIdSequencHash",
    "v5Outputs": b"ZTxIdOutputsHash",
    "v5Transparent": b"ZTxIdTranspaHash",
    "v5SaplingSpendCompact": b"ZTxIdSSpendCHash",
    "v6SaplingSpendNoncompact": b"ZTxIdSSpendNH_v6",
    "v5SaplingSpends": b"ZTxIdSSpendsHash",
    "v5SaplingOutputCompact": b"ZTxIdSOutC__Hash",
    "v5SaplingOutputMemos": b"ZTxIdSOutM__Hash",
    "v5SaplingOutputNoncompact": b"ZTxIdSOutN__Hash",
    "v5SaplingOutputs": b"ZTxIdSOutputHash",
    "v5Sapling": b"ZTxIdSaplingHash",
    "v5OrchardCompact": b"ZTxIdOrcActCHash",
    "v5OrchardMemos": b"ZTxIdOrcActMHash",
    "v5OrchardNoncompact": b"ZTxIdOrcActNHash",
    "v6Orchard": b"ZTxIdOrchardH_v6",
    "v6IronwoodCompact": b"ZTxIdIrnActCH_v6",
    "v6IronwoodMemos": b"ZTxIdIrnActMH_v6",
    "v6IronwoodNoncompact": b"ZTxIdIrnActNH_v6",
    "v6Ironwood": b"ZTxIdIronwd_H_v6",
    "v5AuthTransparent": b"ZTxAuthTransHash",
    "v6AuthSapling": b"ZTxAuthSapliH_v6",
    "v6AuthOrchard": b"ZTxAuthOrchaH_v6",
    "v6AuthIronwood": b"ZTxAuthIrnwdH_v6",
    "v5Amounts": b"ZTxTrAmountsHash",
    "v5ScriptPubKeys": b"ZTxTrScriptsHash",
    "v5SelectedInput": b"Zcash___TxInHash",
}
TXID_PREFIX = b"ZcashTxHash_"
AUTH_PREFIX = b"ZTxAuthHash_"


class ReferenceError(ValueError):
    """A stable source or request refusal with machine-readable fields."""

    def __init__(self, kind: str, code: str, detail: str | None = None) -> None:
        self.kind = kind
        self.code = code
        super().__init__(detail or f"{kind}:{code}")


class ContextError(ReferenceError):
    """A checked signing context that cannot denote a ZIP 229 digest."""

    def __init__(self, code: str, detail: str | None = None) -> None:
        super().__init__("context", code, detail)


@dataclass(frozen=True)
class TransparentInput:
    outpoint: bytes
    script_sig_field: bytes
    sequence: bytes


@dataclass(frozen=True)
class TransparentOutput:
    wire: bytes
    value: bytes
    script_pub_key: bytes


@dataclass(frozen=True)
class SaplingSpend:
    cv: bytes
    nullifier: bytes
    rk: bytes
    proof: bytes
    spend_auth_sig: bytes


@dataclass(frozen=True)
class SaplingOutput:
    cv: bytes
    cmu: bytes
    ephemeral_key: bytes
    encrypted_ciphertext: bytes
    out_ciphertext: bytes
    proof: bytes


@dataclass(frozen=True)
class Action:
    cv: bytes
    nullifier: bytes
    rk: bytes
    cmx: bytes
    ephemeral_key: bytes
    encrypted_ciphertext: bytes
    out_ciphertext: bytes
    spend_auth_sig: bytes


@dataclass(frozen=True)
class Component:
    actions: tuple[Action, ...]
    flags: bytes | None
    value_balance: bytes | None
    anchor: bytes | None
    proof: bytes | None
    binding_sig: bytes | None


@dataclass(frozen=True)
class V6Transaction:
    start: int
    stop: int
    version: bytes
    group: bytes
    branch: bytes
    lock_time: bytes
    expiry_height: bytes
    inputs: tuple[TransparentInput, ...]
    outputs: tuple[TransparentOutput, ...]
    sapling_spends: tuple[SaplingSpend, ...]
    sapling_outputs: tuple[SaplingOutput, ...]
    sapling_value_balance: bytes | None
    sapling_anchor: bytes | None
    sapling_binding_sig: bytes | None
    orchard: Component
    ironwood: Component


class _Reader:
    """Strict bounded reader used only by this independent reference."""

    def __init__(self, source: bytes, start: int, limit: int) -> None:
        self.source = source
        self.at = start
        self.limit = limit

    def take(self, width: int, label: str) -> bytes:
        if width < 0 or self.at > self.limit - width:
            raise ReferenceError("source", "truncated", f"truncated {label}")
        result = self.source[self.at:self.at + width]
        self.at += width
        return result

    def compact(self, label: str) -> tuple[int, bytes]:
        lead = self.take(1, f"{label} CompactSize")
        marker = lead[0]
        if marker < 253:
            return marker, lead
        width = {253: 2, 254: 4, 255: 8}[marker]
        tail = self.take(width, f"{label} CompactSize")
        value = int.from_bytes(tail, "little")
        if value < {2: 253, 4: 65_536, 8: 4_294_967_296}[width]:
            raise ReferenceError("source", "noncanonical-compact", f"noncanonical {label} CompactSize")
        return value, lead + tail

    def count(self, label: str, minimum_width: int) -> int:
        count, _ = self.compact(label)
        if count > (self.limit - self.at) // minimum_width:
            raise ReferenceError("source", "count-overflow", f"{label} count cannot fit")
        return count


def _parse_input(reader: _Reader) -> TransparentInput:
    outpoint = reader.take(36, "transparent outpoint")
    length, compact = reader.compact("transparent input script")
    script = reader.take(length, "transparent input script")
    return TransparentInput(outpoint, compact + script, reader.take(4, "transparent input sequence"))


def _parse_output(reader: _Reader) -> TransparentOutput:
    value = reader.take(8, "transparent output value")
    length, compact = reader.compact("transparent output script")
    script = reader.take(length, "transparent output script")
    return TransparentOutput(value + compact + script, value, script)


def _parse_sapling_spend(reader: _Reader) -> SaplingSpend:
    return SaplingSpend(reader.take(32, "Sapling spend cv"), reader.take(32, "Sapling spend nullifier"),
                        reader.take(32, "Sapling spend rk"), b"", b"")


def _parse_sapling_output(reader: _Reader) -> SaplingOutput:
    return SaplingOutput(reader.take(32, "Sapling output cv"), reader.take(32, "Sapling output cmu"),
                         reader.take(32, "Sapling output ephemeral key"),
                         reader.take(580, "Sapling output ciphertext"),
                         reader.take(80, "Sapling output out ciphertext"), b"")


def _parse_action(reader: _Reader, label: str) -> Action:
    return Action(reader.take(32, f"{label} action cv"), reader.take(32, f"{label} action nullifier"),
                  reader.take(32, f"{label} action rk"), reader.take(32, f"{label} action cmx"),
                  reader.take(32, f"{label} action ephemeral key"),
                  reader.take(580, f"{label} action ciphertext"),
                  reader.take(80, f"{label} action out ciphertext"), b"")


def _parse_component(reader: _Reader, label: str) -> Component:
    actions = tuple(_parse_action(reader, label) for _ in range(reader.count(f"{label} action", 820)))
    if not actions:
        return Component(actions, None, None, None, None, None)
    flags = reader.take(1, f"{label} flags")
    balance = reader.take(8, f"{label} value balance")
    anchor = reader.take(32, f"{label} anchor")
    proof_length, _ = reader.compact(f"{label} proof length")
    proof = reader.take(proof_length, f"{label} proof")
    signatures = [reader.take(64, f"{label} action authorization signature") for _ in actions]
    actions = tuple(Action(item.cv, item.nullifier, item.rk, item.cmx, item.ephemeral_key,
                           item.encrypted_ciphertext, item.out_ciphertext, signature)
                    for item, signature in zip(actions, signatures, strict=True))
    return Component(actions, flags, balance, anchor, proof, reader.take(64, f"{label} binding signature"))


def _parse_v6(source: bytes, start: int, limit: int) -> V6Transaction:
    reader = _Reader(source, start, limit)
    version = reader.take(4, "V6 version")
    group = reader.take(4, "V6 group")
    if int.from_bytes(version, "little") != V6_VERSION_WORD:
        raise ReferenceError("source", "not-v6", "V6 version word required")
    if int.from_bytes(group, "little") != V6_GROUP_ID:
        raise ReferenceError("source", "not-v6", "V6 group identifier required")
    branch = reader.take(4, "consensus branch")
    lock_time = reader.take(4, "lock time")
    expiry_height = reader.take(4, "expiry height")
    inputs = tuple(_parse_input(reader) for _ in range(reader.count("transparent input", 41)))
    outputs = tuple(_parse_output(reader) for _ in range(reader.count("transparent output", 9)))
    spends = tuple(_parse_sapling_spend(reader) for _ in range(reader.count("Sapling spend", 96)))
    sapling_outputs = tuple(_parse_sapling_output(reader)
                            for _ in range(reader.count("Sapling output", 756)))
    value_balance = anchor = binding = None
    if spends or sapling_outputs:
        value_balance = reader.take(8, "Sapling value balance")
        anchor = reader.take(32, "Sapling shared anchor") if spends else None
        proofs = [reader.take(192, "Sapling spend proof") for _ in spends]
        signatures = [reader.take(64, "Sapling spend authorization signature") for _ in spends]
        output_proofs = [reader.take(192, "Sapling output proof") for _ in sapling_outputs]
        spends = tuple(SaplingSpend(item.cv, item.nullifier, item.rk, proof, signature)
                       for item, proof, signature in zip(spends, proofs, signatures, strict=True))
        sapling_outputs = tuple(SaplingOutput(item.cv, item.cmu, item.ephemeral_key,
                                              item.encrypted_ciphertext, item.out_ciphertext, proof)
                                for item, proof in zip(sapling_outputs, output_proofs, strict=True))
        binding = reader.take(64, "Sapling binding signature")
    orchard = _parse_component(reader, "Orchard")
    ironwood = _parse_component(reader, "Ironwood")
    return V6Transaction(start, reader.at, version, group, branch, lock_time, expiry_height, inputs, outputs,
                         spends, sapling_outputs, value_balance, anchor, binding, orchard, ironwood)


def parse(source: bytes, start: int = 0, limit: int | None = None) -> V6Transaction:
    """Decode exactly one bounded V6 source interval, retaining raw field bytes."""
    if not isinstance(source, bytes):
        raise ReferenceError("source", "bytes")
    limit = len(source) if limit is None else limit
    if type(start) is not int or type(limit) is not int or not 0 <= start <= limit <= len(source):
        raise ReferenceError("source", "interval")
    return _parse_v6(source, start, limit)


def classification(tx: V6Transaction) -> str:
    """Classify transparent wire shape without treating it as consensus admission."""
    if not tx.inputs:
        return "no-inputs"
    if len(tx.inputs) == 1 and tx.inputs[0].outpoint[:32] == b"\0" * 32 and tx.inputs[0].outpoint[32:] == b"\xff" * 4:
        return "coinbase"
    return "ordinary"


def _hash(personalization: bytes, message: bytes) -> bytes:
    if len(personalization) != 16:
        raise AssertionError("ZIP 229 personalization width")
    return hashlib.blake2b(message, digest_size=32, person=personalization).digest()


def _top_personalization(prefix: bytes, branch: bytes) -> bytes:
    result = prefix + branch
    if len(result) != 16:
        raise AssertionError("ZIP 229 top personalization width")
    return result


def _node(stage: str, personalization: bytes, message: bytes,
          children: list[Json] | tuple[Json, ...] = ()) -> Json:
    digest = _hash(personalization, message)
    return {"stage": stage, "personalization": personalization.hex(), "input": message.hex(),
            "digest": digest.hex(), "children": list(children)}


def _digest(node: Json) -> bytes:
    return bytes.fromhex(node["digest"])


def _compact(value: int) -> bytes:
    if value < 0 or value > (1 << 64) - 1:
        raise ContextError("compact-size")
    if value < 253:
        return bytes((value,))
    if value <= 0xffff:
        return b"\xfd" + value.to_bytes(2, "little")
    if value <= 0xffffffff:
        return b"\xfe" + value.to_bytes(4, "little")
    return b"\xff" + value.to_bytes(8, "little")


def _header(tx: V6Transaction) -> Json:
    return _node("v5Header", PERSON["v5Header"], tx.version + tx.group + tx.branch + tx.lock_time + tx.expiry_height)


def _transparent_effect(tx: V6Transaction) -> Json:
    if not tx.inputs and not tx.outputs:
        return _node("v5Transparent", PERSON["v5Transparent"], b"")
    prevouts = _node("v5Prevouts", PERSON["v5Prevouts"], b"".join(item.outpoint for item in tx.inputs))
    sequence = _node("v5Sequence", PERSON["v5Sequence"], b"".join(item.sequence for item in tx.inputs))
    outputs = _node("v5Outputs", PERSON["v5Outputs"], b"".join(item.wire for item in tx.outputs))
    children = [prevouts, sequence, outputs]
    return _node("v5Transparent", PERSON["v5Transparent"], b"".join(_digest(item) for item in children), children)


def _sapling(tx: V6Transaction) -> Json:
    if not tx.sapling_spends and not tx.sapling_outputs:
        return _node("v5Sapling", PERSON["v5Sapling"], b"")
    if tx.sapling_spends:
        compact = _node("v5SaplingSpendCompact", PERSON["v5SaplingSpendCompact"],
                        b"".join(item.nullifier for item in tx.sapling_spends))
        # ZIP 229 moves the shared anchor out of effects.
        noncompact = _node("v6SaplingSpendNoncompact", PERSON["v6SaplingSpendNoncompact"],
                           b"".join(item.cv + item.rk for item in tx.sapling_spends))
        spend_children = [compact, noncompact]
        spends = _node("v5SaplingSpends", PERSON["v5SaplingSpends"],
                       b"".join(_digest(item) for item in spend_children), spend_children)
    else:
        spends = _node("v5SaplingSpends", PERSON["v5SaplingSpends"], b"")
    if tx.sapling_outputs:
        compact = _node("v5SaplingOutputCompact", PERSON["v5SaplingOutputCompact"],
                        b"".join(item.cmu + item.ephemeral_key + item.encrypted_ciphertext[:52]
                                  for item in tx.sapling_outputs))
        memos = _node("v5SaplingOutputMemos", PERSON["v5SaplingOutputMemos"],
                      b"".join(item.encrypted_ciphertext[52:564] for item in tx.sapling_outputs))
        noncompact = _node("v5SaplingOutputNoncompact", PERSON["v5SaplingOutputNoncompact"],
                           b"".join(item.cv + item.encrypted_ciphertext[564:] + item.out_ciphertext
                                     for item in tx.sapling_outputs))
        output_children = [compact, memos, noncompact]
        outputs = _node("v5SaplingOutputs", PERSON["v5SaplingOutputs"],
                        b"".join(_digest(item) for item in output_children), output_children)
    else:
        outputs = _node("v5SaplingOutputs", PERSON["v5SaplingOutputs"], b"")
    if tx.sapling_value_balance is None:
        raise AssertionError("present Sapling component lacks balance")
    children = [spends, outputs]
    return _node("v5Sapling", PERSON["v5Sapling"],
                 b"".join(_digest(item) for item in children) + tx.sapling_value_balance, children)


def _pool(component: Component, *, name: str, component_stage: str, compact_stage: str,
          memos_stage: str, noncompact_stage: str, component_person: bytes, compact_person: bytes,
          memos_person: bytes, noncompact_person: bytes) -> Json:
    if not component.actions:
        return _node(component_stage, component_person, b"")
    if component.flags is None or component.value_balance is None:
        raise AssertionError(f"present {name} component lacks effect fields")
    compact = _node(compact_stage, compact_person,
                    b"".join(item.nullifier + item.cmx + item.ephemeral_key + item.encrypted_ciphertext[:52]
                              for item in component.actions))
    memos = _node(memos_stage, memos_person,
                  b"".join(item.encrypted_ciphertext[52:564] for item in component.actions))
    noncompact = _node(noncompact_stage, noncompact_person,
                       b"".join(item.cv + item.rk + item.encrypted_ciphertext[564:] + item.out_ciphertext
                                 for item in component.actions))
    children = [compact, memos, noncompact]
    # ZIP 229 moves the component anchor out of effects.
    return _node(component_stage, component_person,
                 b"".join(_digest(item) for item in children) + component.flags + component.value_balance, children)


def _orchard(tx: V6Transaction) -> Json:
    return _pool(tx.orchard, name="Orchard", component_stage="v6Orchard",
                 compact_stage="v5OrchardCompact", memos_stage="v5OrchardMemos",
                 noncompact_stage="v5OrchardNoncompact", component_person=PERSON["v6Orchard"],
                 compact_person=PERSON["v5OrchardCompact"], memos_person=PERSON["v5OrchardMemos"],
                 noncompact_person=PERSON["v5OrchardNoncompact"])


def _ironwood(tx: V6Transaction) -> Json:
    return _pool(tx.ironwood, name="Ironwood", component_stage="v6Ironwood",
                 compact_stage="v6IronwoodCompact", memos_stage="v6IronwoodMemos",
                 noncompact_stage="v6IronwoodNoncompact", component_person=PERSON["v6Ironwood"],
                 compact_person=PERSON["v6IronwoodCompact"], memos_person=PERSON["v6IronwoodMemos"],
                 noncompact_person=PERSON["v6IronwoodNoncompact"])


def txid_tree(tx: V6Transaction) -> Json:
    """Construct the independent ZIP 229 effect/transaction-ID tree."""
    children = [_header(tx), _transparent_effect(tx), _sapling(tx), _orchard(tx), _ironwood(tx)]
    return _node("v6TxId", _top_personalization(TXID_PREFIX, tx.branch),
                 b"".join(_digest(item) for item in children), children)


def _auth_pool(component: Component, stage: str, person: bytes, name: str) -> Json:
    if not component.actions:
        return _node(stage, person, b"")
    if component.proof is None or component.binding_sig is None or component.anchor is None:
        raise AssertionError(f"present {name} component lacks authorizing fields")
    return _node(stage, person, component.proof
                 + b"".join(item.spend_auth_sig for item in component.actions)
                 + component.binding_sig + component.anchor)


def authorization_tree(tx: V6Transaction) -> Json:
    """Construct the independent ZIP 229 authorizing-data commitment tree."""
    transparent = _node("v5AuthTransparent", PERSON["v5AuthTransparent"],
                        b"".join(item.script_sig_field for item in tx.inputs))
    sapling_message = b"".join(item.proof for item in tx.sapling_spends)
    sapling_message += b"".join(item.spend_auth_sig for item in tx.sapling_spends)
    sapling_message += b"".join(item.proof for item in tx.sapling_outputs)
    if tx.sapling_spends or tx.sapling_outputs:
        if tx.sapling_binding_sig is None:
            raise AssertionError("present Sapling component lacks binding signature")
        sapling_message += tx.sapling_binding_sig
    if tx.sapling_spends:
        if tx.sapling_anchor is None:
            raise AssertionError("Sapling spends lack shared anchor")
        sapling_message += tx.sapling_anchor
    sapling = _node("v6AuthSapling", PERSON["v6AuthSapling"], sapling_message)
    orchard = _auth_pool(tx.orchard, "v6AuthOrchard", PERSON["v6AuthOrchard"], "Orchard")
    ironwood = _auth_pool(tx.ironwood, "v6AuthIronwood", PERSON["v6AuthIronwood"], "Ironwood")
    children = [transparent, sapling, orchard, ironwood]
    return _node("v6Auth", _top_personalization(AUTH_PREFIX, tx.branch),
                 b"".join(_digest(item) for item in children), children)


def _strict_hex(value: object, code: str) -> bytes:
    if not isinstance(value, str) or not value.isascii() or len(value) % 2 or value.lower() != value:
        raise ContextError(code)
    try:
        result = bytes.fromhex(value)
    except ValueError as error:
        raise ContextError(code) from error
    if result.hex() != value:
        raise ContextError(code)
    return result


def _natural(value: object, code: str) -> int:
    if type(value) is not int or value < 0:
        raise ContextError(code)
    return value


def _previous_outputs(value: object, count: int) -> list[tuple[int, bytes]]:
    if not isinstance(value, list) or len(value) != count:
        raise ContextError("previous-output-count")
    result = []
    for item in value:
        if not isinstance(item, dict) or set(item) != {"value", "scriptPubKey"}:
            raise ContextError("previous-output-shape")
        amount = item["value"]
        if type(amount) is not int or not MIN_I64 <= amount <= MAX_I64:
            raise ContextError("previous-output-value")
        result.append((amount, _strict_hex(item["scriptPubKey"], "previous-output-script")))
    return result


def _signing(value: object, tx: V6Transaction) -> tuple[str, int | None, int | None, list[tuple[int, bytes]]]:
    if not isinstance(value, dict) or set(value) != {"target", "inputIndex", "hashType", "previousOutputs"}:
        raise ContextError("signing-shape")
    target = value["target"]
    if target not in ("shielded", "transparent"):
        raise ContextError("target")
    previous = _previous_outputs(value["previousOutputs"], len(tx.inputs) if classification(tx) == "ordinary" else 0)
    if target == "shielded":
        if value["inputIndex"] is not None or value["hashType"] is not None:
            raise ContextError("shielded-shape")
        return target, None, None, previous
    if classification(tx) != "ordinary":
        raise ContextError("transparent-target")
    index = _natural(value["inputIndex"], "input-index")
    if index >= len(tx.inputs):
        raise ContextError("input-index")
    raw_type = value["hashType"]
    if type(raw_type) is not int or not 0 <= raw_type <= 0xff:
        raise ContextError("hash-type-width")
    if raw_type not in (1, 2, 3, 0x81, 0x82, 0x83):
        raise ContextError("undefined-hash-type")
    if raw_type & 0x1f == 3 and index >= len(tx.outputs):
        raise ContextError("single-missing-output")
    return target, index, raw_type, previous


def signature_tree(tx: V6Transaction, signing: object) -> Json:
    """Construct a checked transparent or shielded V6 signature digest tree."""
    target, index, raw_type, previous = _signing(signing, tx)
    if classification(tx) in ("coinbase", "no-inputs"):
        transparent = _transparent_effect(tx)
    else:
        effective_type = 1 if target == "shielded" else raw_type
        assert effective_type is not None
        anyone_can_pay = bool(effective_type & 0x80)
        base = effective_type & 0x1f
        prevouts = _node("v5Prevouts", PERSON["v5Prevouts"],
                         b"" if anyone_can_pay else b"".join(item.outpoint for item in tx.inputs))
        amounts = _node("v5Amounts", PERSON["v5Amounts"], b"" if anyone_can_pay else b"".join(
            amount.to_bytes(8, "little", signed=True) for amount, _ in previous))
        scripts = _node("v5ScriptPubKeys", PERSON["v5ScriptPubKeys"], b"" if anyone_can_pay else b"".join(
            _compact(len(script)) + script for _, script in previous))
        sequence = _node("v5Sequence", PERSON["v5Sequence"],
                         b"" if anyone_can_pay else b"".join(item.sequence for item in tx.inputs))
        if base == 1:
            output_message = b"".join(item.wire for item in tx.outputs)
        elif base == 3:
            assert index is not None
            output_message = tx.outputs[index].wire
        else:
            output_message = b""
        outputs = _node("v5Outputs", PERSON["v5Outputs"], output_message)
        if target == "transparent":
            assert index is not None
            value, script = previous[index]
            selected_message = (tx.inputs[index].outpoint + value.to_bytes(8, "little", signed=True)
                                + _compact(len(script)) + script + tx.inputs[index].sequence)
        else:
            selected_message = b""
        selected = _node("v5SelectedInput", PERSON["v5SelectedInput"], selected_message)
        children = [prevouts, amounts, scripts, sequence, outputs, selected]
        transparent = _node("v5TransparentSignature", PERSON["v5Transparent"], bytes((effective_type,))
                            + b"".join(_digest(item) for item in children), children)
    children = [_header(tx), transparent, _sapling(tx), _orchard(tx), _ironwood(tx)]
    return _node("v6Signature", _top_personalization(TXID_PREFIX, tx.branch),
                 b"".join(_digest(item) for item in children), children)


def _request(request: object) -> tuple[V6Transaction, bytes]:
    if not isinstance(request, dict):
        raise ReferenceError("request", "shape")
    expected = {"id", "job", "occurrence", "request", "sourceHex", "start", "limit", "operation", "signing"}
    if set(request) != expected or not isinstance(request["id"], str) or not request["id"]:
        raise ReferenceError("request", "shape")
    for field in ("job", "occurrence"):
        if type(request[field]) is not int or request[field] < 0:
            raise ReferenceError("request", field)
    if request["request"] is not None and (type(request["request"]) is not int or request["request"] < 0):
        raise ReferenceError("request", "request")
    source = _strict_request_hex(request["sourceHex"])
    start, limit = request["start"], request["limit"]
    if type(start) is not int or type(limit) is not int or not 0 <= start <= limit <= len(source):
        raise ReferenceError("request", "interval")
    operation = request["operation"]
    if operation not in ("txid", "authorization", "signature"):
        raise ReferenceError("request", "operation")
    if operation == "signature":
        if request["signing"] is None:
            raise ContextError("signing-missing")
    elif request["signing"] is not None:
        raise ContextError("signing-unexpected")
    tx = parse(source, start, limit)
    if tx.stop != limit:
        raise ReferenceError("wire", "trailing-bytes")
    return tx, source


def _strict_request_hex(value: object) -> bytes:
    if not isinstance(value, str) or not value.isascii() or len(value) % 2 or value.lower() != value:
        raise ReferenceError("request", "source-hex")
    try:
        source = bytes.fromhex(value)
    except ValueError as error:
        raise ReferenceError("request", "source-hex") from error
    if source.hex() != value:
        raise ReferenceError("request", "source-hex")
    return source


def evaluate(request: object) -> Json:
    """Evaluate one exact raw V6 request in the ZIP-244-compatible result shape."""
    tx, source = _request(request)
    operation = request["operation"]
    if operation == "txid":
        tree = txid_tree(tx)
    elif operation == "authorization":
        tree = authorization_tree(tx)
    else:
        tree = signature_tree(tx, request["signing"])
    return {"request": request.copy(), "status": "ok", "provider": "python-reference",
            "classification": classification(tx),
            "source": {"start": tx.start, "stop": tx.stop, "wireHex": source[tx.start:tx.stop].hex()},
            "tree": tree, "digest": tree["digest"]}
