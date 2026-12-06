"""Exact structural wire receipts; these do not assert block admission."""

_HEADER = (
    bytes.fromhex("05 00 00 00")
    + b"\x11" + bytes(30) + b"\x91"
    + b"\x22" + bytes(30) + b"\x92"
    + b"\x33" + bytes(30) + b"\x93"
    + bytes.fromhex("78 56 34 12 ff ff 07 20")
    + b"\x44" + bytes(30) + bytes.fromhex("94 24 aa")
    + b"\x73" * 34 + b"\xbb"
)


def _fingerprint(raw: bytes) -> int:
    # Polynomial in base 257, with every original byte contributing a nonzero digit.
    acc = 0
    for byte in raw:
        acc = (257 * acc + byte + 1) % (1 << 256)
    return acc


def _block(*transactions: bytes) -> bytes:
    return _HEADER + bytes([len(transactions)]) + b"".join(transactions)


_V4_PREFIX = bytes.fromhex("04 00 00 80 85 20 2f 89") + bytes(18)
_V4_SPEND = b"\x01" + b"\x31" * 384
_V4_OUTPUT = b"\x01" + b"\x42" * 948
_V4_TAIL = b"\x00" + b"\x53" * 64
_V4 = _block(*(_V4_PREFIX + body for body in (
    bytes(3), _V4_SPEND + b"\x00" + _V4_TAIL,
    b"\x00" + _V4_OUTPUT + _V4_TAIL, _V4_SPEND + _V4_OUTPUT + _V4_TAIL,
)))

_MODERN_CONTEXT = bytes.fromhex("5b 16 a5 37") + bytes(10)
_V5_PREFIX = bytes.fromhex("05 00 00 80 0a 27 a7 26") + _MODERN_CONTEXT
_V6_PREFIX = bytes.fromhex("06 00 00 80 98 b6 84 d8") + _MODERN_CONTEXT
_SPEND = b"\x01" + b"\x31" * 96
_OUTPUT = b"\x01" + b"\x42" * 756
_SPEND_AUTH = b"\x51" * 32 + b"\x52" * 192 + b"\x53" * 64
_OUTPUT_AUTH = b"\x54" * 192
_BALANCE = bytes(8)
_BINDING = b"\x55" * 64
_BOTH = _SPEND + _OUTPUT + _BALANCE + _SPEND_AUTH + _OUTPUT_AUTH + _BINDING


def _actions(count: int, flags: int, marker: int) -> bytes:
    return (
        bytes([count]) + bytes([marker]) * (820 * count) + bytes([flags])
        + _BALANCE + bytes([marker + 1]) * 32 + bytes([1, marker + 2])
        + bytes([marker + 3]) * (64 * count) + bytes([marker + 4]) * 64
    )


_V5_MULTI = _V5_PREFIX + _BOTH + _actions(2, 0, 0x61)
_V5 = _block(
    _V5_PREFIX + bytes(3),
    _V5_PREFIX + _SPEND + b"\x00" + _BALANCE + _SPEND_AUTH + _BINDING + b"\x00",
    _V5_PREFIX + b"\x00" + _OUTPUT + _BALANCE + _OUTPUT_AUTH + _BINDING + b"\x00",
    _V5_MULTI, _V5_MULTI,
)
_V6_IRON = _V6_PREFIX + bytes(3) + _actions(3, 4, 0x81)
_V6 = _block(
    _V6_PREFIX + bytes(4), _V6_PREFIX + bytes(2) + _actions(2, 1, 0x62) + b"\x00",
    _V6_IRON, _V6_PREFIX + _BOTH + _actions(1, 2, 0x63) + _actions(2, 0, 0x82), _V6_IRON,
)

# Columns: transaction version, Sapling spends/outputs, Orchard count/flags,
# and Ironwood count/flags. Null distinguishes an omitted tail from flags=0.
_V4_MATERIAL = [
    [4, 0, 0, 0, None, 0, None], [4, 1, 0, 0, None, 0, None],
    [4, 0, 1, 0, None, 0, None], [4, 1, 1, 0, None, 0, None],
]
_V5_MATERIAL = [
    [5, 0, 0, 0, None, 0, None], [5, 1, 0, 0, None, 0, None],
    [5, 0, 1, 0, None, 0, None], [5, 1, 1, 2, 0, 0, None], [5, 1, 1, 2, 0, 0, None],
]
_V6_MATERIAL = [
    [6, 0, 0, 0, None, 0, None], [6, 0, 0, 2, 1, 0, None],
    [6, 0, 0, 0, None, 3, 4], [6, 1, 1, 1, 2, 2, 0], [6, 0, 0, 0, None, 3, 4],
]

_EMPTY = [False, False, False]
_SAPLING = [True, False, False]
_ORCHARD = [False, True, False]
_IRONWOOD = [False, False, True]
_SAPLING_ORCHARD = [True, True, False]
_ALL = [True, True, True]
_V4_ORDER = [_EMPTY, _SAPLING, _SAPLING, _SAPLING]
_V5_ORDER = [_EMPTY, _SAPLING, _SAPLING, _SAPLING_ORCHARD, _SAPLING_ORCHARD]
_V6_ORDER = [_EMPTY, _ORCHARD, _IRONWOOD, _ALL, _IRONWOOD]


def _counts(activity: list[list[bool]]) -> list[int]:
    return [sum(pool) for pool in zip(*activity)]


def _row(id, raw, material, wire, projected=None, *, outcome="accepted", header=True) -> dict:
    if projected is None:
        projected = wire
    return {
        "id": id, "outcome": outcome, "raw_size": len(raw), "fingerprint": _fingerprint(raw),
        "header_binding": header, "wire_material": material, "wire_activity": wire,
        "wire_counts": None if wire is None else _counts(wire),
        "projected_activity": projected, "projected_counts": _counts(projected),
    }


SOURCE_CASES: list[dict] = [
    _row("v4-structural", _V4, _V4_MATERIAL, _V4_ORDER),
    _row("v4-moved-activity", _V4, _V4_MATERIAL, _V4_ORDER,
         [_SAPLING, _EMPTY, _SAPLING, _SAPLING], outcome="rawMismatch"),
    _row("v4-missing-occurrence", _V4, _V4_MATERIAL, _V4_ORDER,
         _V4_ORDER[:-1], outcome="rawMismatch"),
    _row("v4-wrong-header-id", _V4, _V4_MATERIAL, _V4_ORDER, outcome="rawMismatch", header=False),
    _row("v4-wrong-time-rebound", _V4[:100] + b"\x79" + _V4[101:], _V4_MATERIAL, _V4_ORDER,
         outcome="rawMismatch", header=False),
    _row("v4-wrong-fingerprint", _V4[:-1] + b"\x54", _V4_MATERIAL, _V4_ORDER,
         outcome="rawMismatch", header=False),
    _row("v4-trailing-byte", _V4 + b"\x00", None, None, _V4_ORDER,
         outcome="rawFraming", header=None),
    _row("v5-structural", _V5, _V5_MATERIAL, _V5_ORDER),
    _row("v5-moved-activity", _V5, _V5_MATERIAL, _V5_ORDER,
         [_SAPLING, _EMPTY, *_V5_ORDER[2:]], outcome="rawMismatch"),
    _row("v5-missing-duplicate", _V5, _V5_MATERIAL, _V5_ORDER, _V5_ORDER[:-1], outcome="rawMismatch"),
    _row("v6-structural", _V6, _V6_MATERIAL, _V6_ORDER),
    _row("v6-swapped-pool-occurrences", _V6, _V6_MATERIAL, _V6_ORDER,
         [_EMPTY, _IRONWOOD, _ORCHARD, _ALL, _IRONWOOD], outcome="rawMismatch"),
    {
        "id": "v5-in-v3-window", "fingerprint": _fingerprint(_V5), "versions": [5] * 5,
        "window": [3, 0x37A5165B, 420], "outcome": "leaf",
        "node": {
            "heights": [421, 421], "commitment": _fingerprint(_HEADER) ^ 1,
            "sapling": [11, 11, 4], "orchard": [22, 22, 2], "ironwood": [33, 33, 0],
        },
    },
]
