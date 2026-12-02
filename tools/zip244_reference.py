"""Independent bounded V5 / ZIP 244 reference construction.

This module owns its parser and all T/S/A message construction.  It deliberately
uses only :mod:`hashlib` for BLAKE2b-256; it does not invoke Lean, Zebra, or a
candidate digest helper.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
from typing import Any

Json = dict[str, Any]

V5_VERSION_WORD = 0x80000005
V5_GROUP_ID = 0x26A7270A
MIN_I64 = -(1 << 63)
MAX_I64 = (1 << 63) - 1

# ZIP 244's strings are parameter-block personalizations, never message prefixes.
PERSON = {
    "v5Header": b"ZTxIdHeadersHash",
    "v5Prevouts": b"ZTxIdPrevoutHash",
    "v5Sequence": b"ZTxIdSequencHash",
    "v5Outputs": b"ZTxIdOutputsHash",
    "v5Transparent": b"ZTxIdTranspaHash",
    "v5SaplingSpendCompact": b"ZTxIdSSpendCHash",
    "v5SaplingSpendNoncompact": b"ZTxIdSSpendNHash",
    "v5SaplingSpends": b"ZTxIdSSpendsHash",
    "v5SaplingOutputCompact": b"ZTxIdSOutC__Hash",
    "v5SaplingOutputMemos": b"ZTxIdSOutM__Hash",
    "v5SaplingOutputNoncompact": b"ZTxIdSOutN__Hash",
    "v5SaplingOutputs": b"ZTxIdSOutputHash",
    "v5Sapling": b"ZTxIdSaplingHash",
    "v5OrchardCompact": b"ZTxIdOrcActCHash",
    "v5OrchardMemos": b"ZTxIdOrcActMHash",
    "v5OrchardNoncompact": b"ZTxIdOrcActNHash",
    "v5Orchard": b"ZTxIdOrchardHash",
    "v5AuthTransparent": b"ZTxAuthTransHash",
    "v5AuthSapling": b"ZTxAuthSapliHash",
    "v5AuthOrchard": b"ZTxAuthOrchaHash",
    "v5Amounts": b"ZTxTrAmountsHash",
    "v5ScriptPubKeys": b"ZTxTrScriptsHash",
    "v5SelectedInput": b"Zcash___TxInHash",
}
TXID_PREFIX = b"ZcashTxHash_"
AUTH_PREFIX = b"ZTxAuthHash_"


class ReferenceError(ValueError):
    """A bounded-source or request refusal with stable machine-readable fields."""

    def __init__(self, kind: str, code: str, detail: str | None = None) -> None:
        self.kind = kind
        self.code = code
        super().__init__(detail or f"{kind}:{code}")


class ContextError(ReferenceError):
    """A signing context that cannot denote a checked ZIP-244 digest."""

    def __init__(self, code: str, detail: str | None = None) -> None:
        super().__init__("context", code, detail)


@dataclass(frozen=True)
class TransparentInput:
    outpoint: bytes
    script_sig: bytes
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
class OrchardAction:
    cv: bytes
    nullifier: bytes
    rk: bytes
    cmx: bytes
    ephemeral_key: bytes
    encrypted_ciphertext: bytes
    out_ciphertext: bytes
    spend_auth_sig: bytes


@dataclass(frozen=True)
class V5Transaction:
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
    orchard_actions: tuple[OrchardAction, ...]
    orchard_flags: bytes | None
    orchard_value_balance: bytes | None
    orchard_anchor: bytes | None
    orchard_proof: bytes | None
    orchard_binding_sig: bytes | None


class _Reader:
    def __init__(self, source: bytes, start: int, limit: int) -> None:
        self.source, self.at, self.limit = source, start, limit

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
        count = int.from_bytes(tail, "little")
        if count < {2: 253, 4: 65_536, 8: 4_294_967_296}[width]:
            raise ReferenceError("source", "noncanonical-compact",
                                 f"noncanonical {label} CompactSize")
        return count, lead + tail

    def count(self, label: str, minimum_width: int) -> int:
        count, _ = self.compact(label)
        if count > (self.limit - self.at) // minimum_width:
            raise ReferenceError("source", "count-overflow", f"{label} count cannot fit")
        return count


def _parse_v5(source: bytes, start: int, limit: int) -> V5Transaction:
    reader = _Reader(source, start, limit)
    version = reader.take(4, "V5 version")
    group = reader.take(4, "V5 group")
    if int.from_bytes(version, "little") != V5_VERSION_WORD:
        raise ReferenceError("source", "not-v5", "V5 version word required")
    if int.from_bytes(group, "little") != V5_GROUP_ID:
        raise ReferenceError("source", "not-v5", "V5 group identifier required")
    branch = reader.take(4, "consensus branch")
    lock_time = reader.take(4, "lock time")
    expiry_height = reader.take(4, "expiry height")

    inputs = []
    for _ in range(reader.count("transparent input", 41)):
        outpoint = reader.take(36, "transparent outpoint")
        script_length, script_field = reader.compact("transparent input script")
        script = reader.take(script_length, "transparent input script")
        inputs.append(TransparentInput(outpoint, script, script_field + script,
                                       reader.take(4, "transparent input sequence")))

    outputs = []
    for _ in range(reader.count("transparent output", 9)):
        value = reader.take(8, "transparent output value")
        script_length, script_field = reader.compact("transparent output script")
        script = reader.take(script_length, "transparent output script")
        outputs.append(TransparentOutput(value + script_field + script, value, script))

    spends = []
    for _ in range(reader.count("Sapling spend", 96)):
        spends.append(SaplingSpend(reader.take(32, "Sapling spend cv"),
                                   reader.take(32, "Sapling spend nullifier"),
                                   reader.take(32, "Sapling spend rk"), b"", b""))

    sapling_outputs = []
    for _ in range(reader.count("Sapling output", 756)):
        sapling_outputs.append(SaplingOutput(reader.take(32, "Sapling output cv"),
                                              reader.take(32, "Sapling output cmu"),
                                              reader.take(32, "Sapling output ephemeral key"),
                                              reader.take(580, "Sapling output ciphertext"),
                                              reader.take(80, "Sapling output out ciphertext"), b""))

    sapling_value_balance = sapling_anchor = sapling_binding_sig = None
    if spends or sapling_outputs:
        sapling_value_balance = reader.take(8, "Sapling value balance")
        if spends:
            sapling_anchor = reader.take(32, "Sapling shared anchor")
        proofs = [reader.take(192, "Sapling spend proof") for _ in spends]
        signatures = [reader.take(64, "Sapling spend authorization signature") for _ in spends]
        output_proofs = [reader.take(192, "Sapling output proof") for _ in sapling_outputs]
        spends = [SaplingSpend(item.cv, item.nullifier, item.rk, proof, signature)
                  for item, proof, signature in zip(spends, proofs, signatures, strict=True)]
        sapling_outputs = [SaplingOutput(item.cv, item.cmu, item.ephemeral_key, item.encrypted_ciphertext,
                                         item.out_ciphertext, proof)
                           for item, proof in zip(sapling_outputs, output_proofs, strict=True)]
        sapling_binding_sig = reader.take(64, "Sapling binding signature")

    actions = []
    for _ in range(reader.count("Orchard action", 820)):
        actions.append(OrchardAction(reader.take(32, "Orchard action cv"),
                                     reader.take(32, "Orchard action nullifier"),
                                     reader.take(32, "Orchard action rk"),
                                     reader.take(32, "Orchard action cmx"),
                                     reader.take(32, "Orchard action ephemeral key"),
                                     reader.take(580, "Orchard action ciphertext"),
                                     reader.take(80, "Orchard action out ciphertext"), b""))

    orchard_flags = orchard_value_balance = orchard_anchor = orchard_proof = orchard_binding_sig = None
    if actions:
        orchard_flags = reader.take(1, "Orchard flags")
        orchard_value_balance = reader.take(8, "Orchard value balance")
        orchard_anchor = reader.take(32, "Orchard anchor")
        proof_length, _ = reader.compact("Orchard proof length")
        orchard_proof = reader.take(proof_length, "Orchard proof")
        signatures = [reader.take(64, "Orchard action authorization signature") for _ in actions]
        actions = [OrchardAction(item.cv, item.nullifier, item.rk, item.cmx, item.ephemeral_key,
                                 item.encrypted_ciphertext, item.out_ciphertext, signature)
                   for item, signature in zip(actions, signatures, strict=True)]
        orchard_binding_sig = reader.take(64, "Orchard binding signature")

    return V5Transaction(start, reader.at, version, group, branch, lock_time, expiry_height,
                         tuple(inputs), tuple(outputs), tuple(spends), tuple(sapling_outputs),
                         sapling_value_balance, sapling_anchor, sapling_binding_sig, tuple(actions),
                         orchard_flags, orchard_value_balance, orchard_anchor, orchard_proof,
                         orchard_binding_sig)


def parse(source: bytes, start: int = 0, limit: int | None = None) -> V5Transaction:
    """Parse one V5 transaction in the half-open bounded interval ``[start, limit)``."""
    if not isinstance(source, bytes):
        raise ReferenceError("source", "bytes")
    limit = len(source) if limit is None else limit
    if type(start) is not int or type(limit) is not int or start < 0 or limit < start or limit > len(source):
        raise ReferenceError("source", "interval")
    return _parse_v5(source, start, limit)


def classification(tx: V5Transaction) -> str:
    """Classify by original transparent wire shape, not by typed transaction admission."""
    if not tx.inputs:
        return "no-inputs"
    if (len(tx.inputs) == 1 and tx.inputs[0].outpoint[:32] == b"\0" * 32
            and tx.inputs[0].outpoint[32:] == b"\xff" * 4):
        return "coinbase"
    return "ordinary"


def _hash(personalization: bytes, message: bytes) -> bytes:
    if len(personalization) != 16:
        raise AssertionError("ZIP 244 personalization width")
    return hashlib.blake2b(message, digest_size=32, person=personalization).digest()


def _top_personalization(prefix: bytes, branch: bytes) -> bytes:
    personalization = prefix + branch
    if len(personalization) != 16:
        raise AssertionError("ZIP 244 top personalization width")
    return personalization


def _node(stage: str, personalization: bytes, message: bytes, children: list[Json] | tuple[Json, ...] = ()) -> Json:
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


def _header(tx: V5Transaction) -> Json:
    return _node("v5Header", PERSON["v5Header"],
                 tx.version + tx.group + tx.branch + tx.lock_time + tx.expiry_height)


def _transparent_effect(tx: V5Transaction) -> Json:
    if not tx.inputs and not tx.outputs:
        return _node("v5Transparent", PERSON["v5Transparent"], b"")
    prevouts = _node("v5Prevouts", PERSON["v5Prevouts"], b"".join(item.outpoint for item in tx.inputs))
    sequence = _node("v5Sequence", PERSON["v5Sequence"], b"".join(item.sequence for item in tx.inputs))
    outputs = _node("v5Outputs", PERSON["v5Outputs"], b"".join(item.wire for item in tx.outputs))
    children = [prevouts, sequence, outputs]
    return _node("v5Transparent", PERSON["v5Transparent"], b"".join(_digest(item) for item in children), children)


def _sapling(tx: V5Transaction) -> Json:
    if not tx.sapling_spends and not tx.sapling_outputs:
        return _node("v5Sapling", PERSON["v5Sapling"], b"")
    if tx.sapling_spends:
        if tx.sapling_anchor is None:
            raise AssertionError("Sapling spend anchor absent")
        compact = _node("v5SaplingSpendCompact", PERSON["v5SaplingSpendCompact"],
                        b"".join(item.nullifier for item in tx.sapling_spends))
        noncompact = _node("v5SaplingSpendNoncompact", PERSON["v5SaplingSpendNoncompact"],
                           b"".join(item.cv + tx.sapling_anchor + item.rk for item in tx.sapling_spends))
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
        raise AssertionError("present Sapling bundle lacks value balance")
    children = [spends, outputs]
    return _node("v5Sapling", PERSON["v5Sapling"],
                 b"".join(_digest(item) for item in children) + tx.sapling_value_balance, children)


def _orchard(tx: V5Transaction) -> Json:
    if not tx.orchard_actions:
        return _node("v5Orchard", PERSON["v5Orchard"], b"")
    compact = _node("v5OrchardCompact", PERSON["v5OrchardCompact"],
                    b"".join(item.nullifier + item.cmx + item.ephemeral_key + item.encrypted_ciphertext[:52]
                              for item in tx.orchard_actions))
    memos = _node("v5OrchardMemos", PERSON["v5OrchardMemos"],
                  b"".join(item.encrypted_ciphertext[52:564] for item in tx.orchard_actions))
    noncompact = _node("v5OrchardNoncompact", PERSON["v5OrchardNoncompact"],
                       b"".join(item.cv + item.rk + item.encrypted_ciphertext[564:] + item.out_ciphertext
                                 for item in tx.orchard_actions))
    if tx.orchard_flags is None or tx.orchard_value_balance is None or tx.orchard_anchor is None:
        raise AssertionError("present Orchard bundle lacks effect fields")
    children = [compact, memos, noncompact]
    return _node("v5Orchard", PERSON["v5Orchard"],
                 b"".join(_digest(item) for item in children)
                 + tx.orchard_flags + tx.orchard_value_balance + tx.orchard_anchor, children)


def txid_tree(tx: V5Transaction) -> Json:
    """Construct the independent ZIP-244 effect/TxID tree."""
    children = [_header(tx), _transparent_effect(tx), _sapling(tx), _orchard(tx)]
    return _node("v5TxId", _top_personalization(TXID_PREFIX, tx.branch),
                 b"".join(_digest(item) for item in children), children)


def authorization_tree(tx: V5Transaction) -> Json:
    """Construct the independent ZIP-244 authorizing-data tree."""
    transparent = _node("v5AuthTransparent", PERSON["v5AuthTransparent"],
                        b"".join(item.script_sig_field for item in tx.inputs))
    sapling_message = b"".join(item.proof for item in tx.sapling_spends)
    sapling_message += b"".join(item.spend_auth_sig for item in tx.sapling_spends)
    sapling_message += b"".join(item.proof for item in tx.sapling_outputs)
    if tx.sapling_spends or tx.sapling_outputs:
        if tx.sapling_binding_sig is None:
            raise AssertionError("present Sapling bundle lacks binding signature")
        sapling_message += tx.sapling_binding_sig
    sapling = _node("v5AuthSapling", PERSON["v5AuthSapling"], sapling_message)
    orchard_message = b""
    if tx.orchard_actions:
        if tx.orchard_proof is None or tx.orchard_binding_sig is None:
            raise AssertionError("present Orchard bundle lacks authorization fields")
        # Deliberately excludes the serialized proof CompactSize field.
        orchard_message = (tx.orchard_proof + b"".join(item.spend_auth_sig for item in tx.orchard_actions)
                           + tx.orchard_binding_sig)
    orchard = _node("v5AuthOrchard", PERSON["v5AuthOrchard"], orchard_message)
    children = [transparent, sapling, orchard]
    return _node("v5Auth", _top_personalization(AUTH_PREFIX, tx.branch),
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


def _signing(value: object, tx: V5Transaction) -> tuple[str, int | None, int | None, list[tuple[int, bytes]]]:
    if not isinstance(value, dict) or set(value) != {"target", "inputIndex", "hashType", "previousOutputs"}:
        raise ContextError("signing-shape")
    target = value["target"]
    if target not in ("shielded", "transparent"):
        raise ContextError("target")
    output_count = len(tx.inputs) if classification(tx) == "ordinary" else 0
    previous = _previous_outputs(value["previousOutputs"], output_count)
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


def signature_tree(tx: V5Transaction, signing: object) -> Json:
    """Construct a checked transparent or shielded ZIP-244 signature tree."""
    target, index, raw_type, previous = _signing(signing, tx)
    source_classification = classification(tx)
    if source_classification in ("coinbase", "no-inputs"):
        transparent = _transparent_effect(tx)
    else:
        effective_type = 1 if target == "shielded" else raw_type
        assert effective_type is not None
        anyone_can_pay = bool(effective_type & 0x80)
        base = effective_type & 0x1f
        prevouts = _node("v5Prevouts", PERSON["v5Prevouts"],
                         b"" if anyone_can_pay else b"".join(item.outpoint for item in tx.inputs))
        amounts = _node("v5Amounts", PERSON["v5Amounts"],
                        b"" if anyone_can_pay else b"".join(value.to_bytes(8, "little", signed=True)
                                                               for value, _ in previous))
        scripts = _node("v5ScriptPubKeys", PERSON["v5ScriptPubKeys"],
                        b"" if anyone_can_pay else b"".join(_compact(len(script)) + script for _, script in previous))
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
    children = [_header(tx), transparent, _sapling(tx), _orchard(tx)]
    return _node("v5Signature", _top_personalization(TXID_PREFIX, tx.branch),
                 b"".join(_digest(item) for item in children), children)


def _request(request: dict) -> tuple[V5Transaction, bytes]:
    if not isinstance(request, dict):
        raise ReferenceError("request", "shape")
    expected = {"id", "job", "occurrence", "request", "sourceHex", "start", "limit", "operation", "signing"}
    if set(request) != expected or not isinstance(request["id"], str):
        raise ReferenceError("request", "shape")
    for name in ("job", "occurrence"):
        if type(request[name]) is not int or request[name] < 0:
            raise ReferenceError("request", name)
    if request["request"] is not None and (type(request["request"]) is not int or request["request"] < 0):
        raise ReferenceError("request", "request")
    source = _strict_request_hex(request["sourceHex"])
    start, limit = request["start"], request["limit"]
    if type(start) is not int or type(limit) is not int or start < 0 or limit < start or limit > len(source):
        raise ReferenceError("request", "interval")
    if request["operation"] not in ("txid", "authorization", "signature"):
        raise ReferenceError("request", "operation")
    if request["operation"] == "signature":
        if request["signing"] is None:
            raise ContextError("signing-missing")
    elif request["signing"] is not None:
        raise ContextError("signing-unexpected")
    transaction = parse(source, start, limit)
    if transaction.stop != limit:
        raise ReferenceError("wire", "trailing-bytes")
    return transaction, source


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


def evaluate(request: dict) -> Json:
    """Evaluate one canonical request and return its independent nested message tree.

    Known malformed contexts raise :class:`ReferenceError` (usually its
    :class:`ContextError` subclass) so callers cannot mistake a fabricated
    digest for a checked-signing result.
    """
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
