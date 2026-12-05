"""Frozen source-authored V6 byte cases.

Expected observations come only from :mod:`v6_reference`; no Lean/native response,
writer, or candidate projection is used to assemble a fixture expectation.
"""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
import json

from pathlib import Path
from typing import Any

import v6_reference as reference

Json = dict[str, Any]

# This explicit inventory is intentionally consumed by qualification controls rather
# than inferred from the rows returned by ``cases``.
CASE_IDS = (
    "v6-presence-empty", "v6-presence-orchard-only", "v6-presence-ironwood-only",
    "v6-presence-dual-components", "v6-sapling-spend-only", "v6-sapling-output-only",
    "v6-sapling-both", "v6-present-zero-vs-absent", "v6-asymmetric-all-fields",
    "v6-pool-equal-width-distinct", "v6-signed-int64-extrema", "v6-reserved-flags-preserved",
    "v6-orchard-bit2-preserved", "v6-ironwood-cross-address", "v6-disabled-actions-retained",
    "v6-proof-length-zero", "v6-proof-length-short-long", "v6-proof-length-canonical",
    "v6-proof-length-252-253", "v6-proof-length-65535-65536", "v6-action-count-252-253",
    "v6-nonzero-prefix", "v6-trailing",
    "v6-dispatch-selected", "v6-dispatch-wrong-group", "v6-dispatch-crossed-v5-group",
    "v6-dispatch-v5-word-v6-group", "v6-dispatch-unsupported-flagged",
    "v6-dispatch-unflagged-raw6", "v6-dispatch-truncated-group", "v6-dispatch-missing-group-exact",
    "v6-budget-fitting", "v6-budget-roomier", "v6-budget-orchard-actions", "v6-budget-ironwood-actions",
    "v6-budget-orchard-proof", "v6-budget-ironwood-proof",
    "v6-precedence-inputs-complete-fitting", "v6-precedence-inputs-complete-over-budget",
    "v6-precedence-inputs-truncated-fitting", "v6-precedence-inputs-truncated-over-budget",
    "v6-precedence-outputs-complete-fitting", "v6-precedence-outputs-complete-over-budget",
    "v6-precedence-outputs-truncated-fitting", "v6-precedence-outputs-truncated-over-budget",
    "v6-precedence-sapling-spends-complete-fitting", "v6-precedence-sapling-spends-complete-over-budget",
    "v6-precedence-sapling-spends-truncated-fitting", "v6-precedence-sapling-spends-truncated-over-budget",
    "v6-precedence-sapling-outputs-complete-fitting", "v6-precedence-sapling-outputs-complete-over-budget",
    "v6-precedence-sapling-outputs-truncated-fitting", "v6-precedence-sapling-outputs-truncated-over-budget",
    "v6-precedence-orchard-actions-complete-fitting", "v6-precedence-orchard-actions-complete-over-budget",
    "v6-precedence-orchard-actions-truncated-fitting", "v6-precedence-orchard-actions-truncated-over-budget",
    "v6-precedence-ironwood-actions-complete-fitting", "v6-precedence-ironwood-actions-complete-over-budget",
    "v6-precedence-ironwood-actions-truncated-fitting",
    "v6-precedence-orchard-proof-complete-fitting", "v6-precedence-orchard-proof-complete-over-budget",
    "v6-precedence-orchard-proof-truncated-fitting", "v6-precedence-orchard-proof-truncated-over-budget",
    "v6-precedence-ironwood-proof-complete-fitting", "v6-precedence-ironwood-proof-complete-over-budget",
    "v6-precedence-ironwood-proof-truncated-fitting", "v6-precedence-ironwood-proof-truncated-over-budget",
    "v6-precedence-envelope-flagged-missing-group", "v6-precedence-envelope-flagged-partial-group",
    "v6-precedence-envelope-flagged-complete-group", "v6-precedence-block-count-empty-transactions",
    "v6-noncanonical-ironwood-count", "v6-noncanonical-orchard-proof-length",
    "v6-noncanonical-orchard-count-fe", "v6-noncanonical-ironwood-count-ff",
    "v6-noncanonical-orchard-proof-length-fe", "v6-noncanonical-ironwood-proof-length-ff",
    "v6-huge-ironwood-count", "v6-missing-ironwood-count",
    "v6-extra-tail-after-ironwood-zero-count", "v6-truncated-common", "v6-truncated-sapling",
    "v6-truncated-sapling-spend-effect", "v6-truncated-sapling-tail-balance",
    "v6-truncated-sapling-tail-anchor", "v6-truncated-sapling-tail-spend-proof",
    "v6-truncated-sapling-tail-spend-auth-signature", "v6-truncated-sapling-tail-output-proof",
    "v6-truncated-sapling-tail-binding-signature", "v6-truncated-orchard-count",
    "v6-truncated-orchard-action-body", "v6-truncated-orchard-tail",
    "v6-truncated-orchard-proof-length", "v6-truncated-orchard-proof-payload",
    "v6-truncated-orchard-action-signature", "v6-truncated-orchard-binding-signature",
    "v6-truncated-ironwood-count", "v6-truncated-ironwood-action-body",
    "v6-truncated-ironwood-tail", "v6-truncated-ironwood-proof-length",
    "v6-truncated-ironwood-proof-payload", "v6-truncated-ironwood-action-signature",
    "v6-truncated-ironwood-binding-signature", "v6-truncated-sapling-output-only-proof",
    "v6-truncated-sapling-output-only-tail", "v6-mixed-all-formats-two-v6",
    "v6-mixed-repeated-identical-v6", "v6-mixed-v5-before-v6", "v6-mixed-v6-before-v5",
    "v6-mixed-late-empty-v6", "v6-poison-unknown-branch", "v6-poison-money-range",
    "v6-poison-high-flags", "v6-poison-wrong-proof-length", "v6-poison-coinbase-sapling-spend",
)

FAMILY_BY_ID = {
    **{identifier: "presence" for identifier in CASE_IDS if identifier.startswith("v6-presence")
       or identifier in {"v6-sapling-spend-only", "v6-sapling-output-only", "v6-sapling-both",
                           "v6-present-zero-vs-absent"}},
    **{identifier: "scalars" for identifier in CASE_IDS if identifier in {
        "v6-signed-int64-extrema", "v6-reserved-flags-preserved", "v6-orchard-bit2-preserved",
        "v6-ironwood-cross-address", "v6-disabled-actions-retained"}},
    "v6-asymmetric-all-fields": "pool-isolation", "v6-pool-equal-width-distinct": "pool-isolation",
    **{identifier: "proof-length" for identifier in CASE_IDS if identifier.startswith("v6-proof-length")},
    "v6-action-count-252-253": "compactsize",
    "v6-nonzero-prefix": "framing", "v6-trailing": "framing",
    **{identifier: "dispatch" for identifier in CASE_IDS if identifier.startswith("v6-dispatch")},
    **{identifier: "budget" for identifier in CASE_IDS if identifier.startswith("v6-budget")},
    **{identifier: "precedence" for identifier in CASE_IDS if identifier.startswith("v6-precedence")},
    **{identifier: "compactsize" for identifier in CASE_IDS if identifier.startswith("v6-noncanonical")
       or identifier == "v6-huge-ironwood-count"},
    "v6-missing-ironwood-count": "framing", "v6-extra-tail-after-ironwood-zero-count": "framing",
    **{identifier: "truncation" for identifier in CASE_IDS if identifier.startswith("v6-truncated")},
    **{identifier: "mixed" for identifier in CASE_IDS if identifier.startswith("v6-mixed")},
    **{identifier: "native-poison" for identifier in CASE_IDS if identifier.startswith("v6-poison")},
}

# The R3 cells deliberately bind complete/incomplete physical bytes separately
# from fitting/over-limit budgets. The huge count is the Ironwood overlap cell.
PRECEDENCE_MATRIX = {
    "inputs": {
        "complete-fitting": "v6-precedence-inputs-complete-fitting",
        "complete-over-budget": "v6-precedence-inputs-complete-over-budget",
        "truncated-fitting": "v6-precedence-inputs-truncated-fitting",
        "truncated-over-budget": "v6-precedence-inputs-truncated-over-budget",
    },
    "outputs": {
        "complete-fitting": "v6-precedence-outputs-complete-fitting",
        "complete-over-budget": "v6-precedence-outputs-complete-over-budget",
        "truncated-fitting": "v6-precedence-outputs-truncated-fitting",
        "truncated-over-budget": "v6-precedence-outputs-truncated-over-budget",
    },
    "sapling-spends": {
        "complete-fitting": "v6-precedence-sapling-spends-complete-fitting",
        "complete-over-budget": "v6-precedence-sapling-spends-complete-over-budget",
        "truncated-fitting": "v6-precedence-sapling-spends-truncated-fitting",
        "truncated-over-budget": "v6-precedence-sapling-spends-truncated-over-budget",
    },
    "sapling-outputs": {
        "complete-fitting": "v6-precedence-sapling-outputs-complete-fitting",
        "complete-over-budget": "v6-precedence-sapling-outputs-complete-over-budget",
        "truncated-fitting": "v6-precedence-sapling-outputs-truncated-fitting",
        "truncated-over-budget": "v6-precedence-sapling-outputs-truncated-over-budget",
    },
    "orchard-actions": {
        "complete-fitting": "v6-precedence-orchard-actions-complete-fitting",
        "complete-over-budget": "v6-precedence-orchard-actions-complete-over-budget",
        "truncated-fitting": "v6-precedence-orchard-actions-truncated-fitting",
        "truncated-over-budget": "v6-precedence-orchard-actions-truncated-over-budget",
    },
    "ironwood-actions": {
        "complete-fitting": "v6-precedence-ironwood-actions-complete-fitting",
        "complete-over-budget": "v6-precedence-ironwood-actions-complete-over-budget",
        "truncated-fitting": "v6-precedence-ironwood-actions-truncated-fitting",
        "truncated-over-budget": "v6-huge-ironwood-count",
    },
    "orchard-proof": {
        "complete-fitting": "v6-precedence-orchard-proof-complete-fitting",
        "complete-over-budget": "v6-precedence-orchard-proof-complete-over-budget",
        "truncated-fitting": "v6-precedence-orchard-proof-truncated-fitting",
        "truncated-over-budget": "v6-precedence-orchard-proof-truncated-over-budget",
    },
    "ironwood-proof": {
        "complete-fitting": "v6-precedence-ironwood-proof-complete-fitting",
        "complete-over-budget": "v6-precedence-ironwood-proof-complete-over-budget",
        "truncated-fitting": "v6-precedence-ironwood-proof-truncated-fitting",
        "truncated-over-budget": "v6-precedence-ironwood-proof-truncated-over-budget",
    },
}
BOUNDARY_WITNESS_IDS = tuple(identifier for identifier in CASE_IDS if identifier.startswith("v6-truncated-"))
INTENTIONAL_REQUEST_ALIASES = (
    frozenset(("v6-sapling-output-only", "v6-present-zero-vs-absent")),
    frozenset(("v6-sapling-spend-only", "v6-poison-coinbase-sapling-spend")),
)


def _request(identifier: str, mode: str, raw: bytes, start: int = 0, limit: int | None = None,
             budget: Json | None = None) -> Json:
    request: Json = {"id": identifier, "mode": mode, "bytes": raw.hex(), "start": start,
                     "limit": len(raw) if limit is None else limit}
    if budget is not None:
        request["budget"] = budget
    return request


def _case(identifier: str, raw: bytes, *, mode: str = "exact", start: int = 0, limit: int | None = None,
          budget: Json | None = None, eligibility: Json | None = None, provenance: Json | None = None,
          controls: list[Json] | None = None) -> Json:
    if identifier not in FAMILY_BY_ID:
        raise ValueError(f"unfrozen V6 case ID {identifier}")
    request = _request(identifier, mode, raw, start, limit, budget)
    expected = reference.observe(request)
    if expected["status"] == "ok" and expected["serialized"] != raw[start:expected["stop"]].hex():
        raise AssertionError(f"{identifier}: source serialization differs")
    return {"id": identifier, "family": FAMILY_BY_ID[identifier], "request": request, "expected": expected,
            "eligibility": eligibility or {"raw": "positive", "typed": "not-claimed"},
            "provenance": provenance or {"kind": "source-authored-synthetic-v6"},
            "controls": [] if controls is None else controls}


def _rich() -> tuple[bytes, Json]:
    """One asymmetric literal with every physical V6 region and distinct bytes."""
    raw = reference.v6_bytes(
        branch=0x37A5165B, lock_time=0x10213243, expiry_height=0x54657687,
        inputs=[reference._input(0x11), reference._input(0x31)],
        outputs=[reference._output(0x51), reference._output(0x61)],
        spends=[reference._spend(0x71), reference._spend(0x81)],
        sapling_outputs=[reference._sapling_output(0x91), reference._sapling_output(0xa1)],
        sapling_balance=-37, sapling_anchor=reference._marker(0xb1, 32),
        spend_proofs=[reference._marker(0xc1, 192), reference._marker(0xd1, 192)],
        spend_signatures=[reference._marker(0xe1, 64), reference._marker(0xf1, 64)],
        output_proofs=[reference._marker(0x21, 192), reference._marker(0x31, 192)],
        sapling_binding=reference._marker(0x41, 64),
        orchard_actions=[reference._action(0x51), reference._action(0x61)], orchard_flags=0x03,
        orchard_balance=73, orchard_proof=b"\x91\x92\x93\x94\x95",
        ironwood_actions=[reference._action(0x71)], ironwood_flags=0x07,
        ironwood_balance=-79, ironwood_proof=b"\xa1\xa2\xa3\xa4\xa5\xa6\xa7",
    )
    view = reference.parse_v6(raw, 0, len(raw))
    if (view["sapling"]["spendCount"]["value"], view["sapling"]["outputCount"]["value"],
            view["orchard"]["actionCount"]["value"], view["ironwood"]["actionCount"]["value"]) != (2, 2, 2, 1):
        raise AssertionError("asymmetric V6 source fixture lost required physical counts")
    return raw, view


def _negative(identifier: str, raw: bytes, *, mode: str = "exact", start: int = 0,
              limit: int | None = None, budget: Json | None = None, provenance: Json | None = None) -> Json:
    row = _case(identifier, raw, mode=mode, start=start, limit=limit, budget=budget,
                eligibility={"raw": "negative", "typed": "not-claimed"}, provenance=provenance)
    if row["expected"]["status"] != "refused":
        raise AssertionError(f"{identifier}: intended rejection was accepted")
    return row


def _cut(identifier: str, raw: bytes, point: int, *, provenance: Json, budget: Json | None = None) -> Json:
    if not 0 < point < len(raw):
        raise AssertionError(f"{identifier}: truncation point is outside source")
    return _negative(identifier, raw, limit=point, budget=budget,
                     provenance={**provenance, "cutAt": point, "outsideIntervalBytesRemain": len(raw) - point})


def _replace_span(raw: bytes, location: list[int], replacement: bytes) -> bytes:
    start, stop = location
    if not 0 <= start < stop <= len(raw):
        raise AssertionError("replacement span is outside source")
    return raw[:start] + replacement + raw[stop:]


def _component_controls(view: Json) -> list[Json]:
    """Static poisoned source-record declarations consumed by external comparators."""
    swapped = deepcopy(view)
    swapped["orchard"], swapped["ironwood"] = swapped["ironwood"], swapped["orchard"]
    return [
        {"id": "v6-control-pool-substitution", "kind": "source-projection-disagreement",
         "record": swapped, "expectedOutcome": "sourceMismatch"},
        {"id": "v6-control-ironwood-cross-address-erased", "kind": "source-projection-disagreement",
         "record": {"ironwoodFlags": view["ironwood"]["flags"]["value"] & ~0x04},
         "expectedOutcome": "sourceMismatch"},
    ]


def cases() -> list[Json]:
    """Return public, deterministic V6 source cases without any private corpus."""
    empty = reference.v6_bytes(lock_time=0x01020304, expiry_height=0xa1b2c3d4)
    spend_only = reference.v6_bytes(spends=[reference._spend(0x12)], sapling_balance=-1,
                                    sapling_anchor=reference._marker(0x22, 32),
                                    spend_proofs=[reference._marker(0x32, 192)],
                                    spend_signatures=[reference._marker(0x42, 64)],
                                    sapling_binding=reference._marker(0x52, 64))
    output_only = reference.v6_bytes(sapling_outputs=[reference._sapling_output(0x62)], sapling_balance=0,
                                     output_proofs=[reference._marker(0x72, 192)],
                                     sapling_binding=reference._marker(0x82, 64))
    sapling_both = reference.v6_bytes(spends=[reference._spend(0x13)],
                                      sapling_outputs=[reference._sapling_output(0x63)], sapling_balance=1,
                                      sapling_anchor=reference._marker(0x23, 32),
                                      spend_proofs=[reference._marker(0x33, 192)],
                                      spend_signatures=[reference._marker(0x43, 64)],
                                      output_proofs=[reference._marker(0x73, 192)],
                                      sapling_binding=reference._marker(0x83, 64))
    orchard_only = reference.v6_bytes(orchard_actions=[reference._action(0x14)], orchard_flags=0x03,
                                      orchard_balance=-2, orchard_proof=b"\x91\x92")
    ironwood_only = reference.v6_bytes(ironwood_actions=[reference._action(0x24)], ironwood_flags=0x07,
                                       ironwood_balance=2, ironwood_proof=b"\xa1\xa2\xa3")
    dual = reference.v6_bytes(orchard_actions=[reference._action(0x15)], orchard_flags=0x01,
                              orchard_balance=-3, orchard_proof=b"\xb1",
                              ironwood_actions=[reference._action(0x25), reference._action(0x35)], ironwood_flags=0x06,
                              ironwood_balance=3, ironwood_proof=b"\xc1\xc2")
    equal_width = reference.v6_bytes(orchard_actions=[reference._action(0x16)], orchard_flags=0x03,
                                     orchard_balance=0x01020304050607, orchard_proof=b"\xd1\xd2\xd3",
                                     ironwood_actions=[reference._action(0x26)], ironwood_flags=0x07,
                                     ironwood_balance=-0x1121314151617, ironwood_proof=b"\xe1\xe2\xe3")
    rich, rich_view = _rich()

    canonical = reference.v6_bytes(orchard_actions=[reference._action(0x27)], orchard_flags=0x03,
                                   orchard_proof=reference._marker(0x91, 4992),
                                   ironwood_actions=[reference._action(0x37)], ironwood_flags=0x07,
                                   ironwood_proof=reference._marker(0xa1, 4992))
    proof_width = reference.v6_bytes(orchard_actions=[reference._action(0x47)], orchard_flags=0,
                                     orchard_proof=reference._marker(0x51, 252),
                                     ironwood_actions=[reference._action(0x57)], ironwood_flags=4,
                                     ironwood_proof=reference._marker(0x61, 253))
    proof_size_width = reference.v6_bytes(orchard_actions=[reference._action(0x48)], orchard_flags=0,
                                          orchard_proof=reference._marker(0x71, 65535),
                                          ironwood_actions=[reference._action(0x58)], ironwood_flags=4,
                                          ironwood_proof=reference._marker(0x81, 65536))
    action_count_width = reference.v6_bytes(
        orchard_actions=[reference._action(0x20 + index) for index in range(252)],
        orchard_flags=0x01,
        ironwood_actions=[reference._action(0xa0 + index) for index in range(253)],
        ironwood_flags=0x06)
    zero_proof = reference.v6_bytes(orchard_actions=[reference._action(0x67)], orchard_flags=0,
                                    orchard_proof=b"", ironwood_actions=[reference._action(0x77)],
                                    ironwood_flags=4, ironwood_proof=b"\x71")
    short_long = reference.v6_bytes(orchard_actions=[reference._action(0x87)], orchard_flags=0,
                                    orchard_proof=b"\x81", ironwood_actions=[reference._action(0x97)],
                                    ironwood_flags=4, ironwood_proof=reference._marker(0xa1, 253))

    rows = [
        _case("v6-presence-empty", empty, provenance={"kind": "source-authored-synthetic-v6", "minimumBytes": 26,
              "mandatoryIronwoodZeroCount": True}),
        _case("v6-presence-orchard-only", orchard_only),
        _case("v6-presence-ironwood-only", ironwood_only),
        _case("v6-presence-dual-components", dual),
        _case("v6-sapling-spend-only", spend_only),
        _case("v6-sapling-output-only", output_only),
        _case("v6-sapling-both", sapling_both),
        _case("v6-present-zero-vs-absent", output_only, provenance={"kind": "source-authored-synthetic-v6",
              "presentZeroSaplingBalance": True, "emptyCase": "v6-presence-empty"}),
        _case("v6-asymmetric-all-fields", rich, provenance={"kind": "source-authored-asymmetric-v6",
              "counts": {"inputs": 2, "outputs": 2, "spends": 2, "saplingOutputs": 2,
                         "orchardActions": 2, "ironwoodActions": 1}}, controls=_component_controls(rich_view)),
        _case("v6-pool-equal-width-distinct", equal_width, controls=_component_controls(reference.parse_v6(equal_width, 0, len(equal_width)))),
        _case("v6-signed-int64-extrema", reference.v6_bytes(
            spends=[reference._spend(0x18)], sapling_balance=-(1 << 63), sapling_anchor=reference._marker(0x28, 32),
            spend_proofs=[reference._marker(0x38, 192)], spend_signatures=[reference._marker(0x48, 64)],
            sapling_binding=reference._marker(0x58, 64), orchard_actions=[reference._action(0x68)],
            orchard_balance=(1 << 63) - 1, ironwood_actions=[reference._action(0x78)], ironwood_balance=-(1 << 63))),
        _case("v6-reserved-flags-preserved", reference.v6_bytes(orchard_actions=[reference._action(0x19)], orchard_flags=0x83,
              ironwood_actions=[reference._action(0x29)], ironwood_flags=0x87),
              eligibility={"raw": "positive", "typed": "native-refusal:orchard-flags"}),
        _case("v6-orchard-bit2-preserved", reference.v6_bytes(orchard_actions=[reference._action(0x1a)], orchard_flags=0x04),
              eligibility={"raw": "positive", "typed": "native-refusal:orchard-flags"}),
        _case("v6-ironwood-cross-address", reference.v6_bytes(ironwood_actions=[reference._action(0x2a)], ironwood_flags=0x04),
              eligibility={"raw": "positive", "typed": "native-shared"}),
        _case("v6-disabled-actions-retained", reference.v6_bytes(orchard_actions=[reference._action(0x1b)], orchard_flags=0,
              ironwood_actions=[reference._action(0x2b)], ironwood_flags=0)),
        _case("v6-proof-length-zero", zero_proof, provenance={"kind": "raw-proof-length", "orchard": 0, "ironwood": 1}),
        _case("v6-proof-length-short-long", short_long, provenance={"kind": "raw-proof-length", "orchard": 1, "ironwood": 253}),
        _case("v6-proof-length-canonical", canonical, provenance={"kind": "raw-proof-length", "orchard": 4992,
              "ironwood": 4992, "canonicalForOneAction": 4992}),
        _case("v6-proof-length-252-253", proof_width, provenance={"kind": "CompactSize-width", "orchard": 252,
              "ironwood": 253, "orchardWire": "fc", "ironwoodWire": "fdfd00"}),
        _case("v6-proof-length-65535-65536", proof_size_width,
              provenance={"kind": "CompactSize-width", "orchard": 65535, "ironwood": 65536,
                          "orchardWire": "fdffff", "ironwoodWire": "fe00000100"}),
        _case("v6-action-count-252-253", action_count_width,
              provenance={"kind": "CompactSize-width", "orchard": 252, "ironwood": 253,
                          "orchardWire": "fc", "ironwoodWire": "fdfd00"}),
    ]

    backing = b"\x91\x92\x93\x94\x95\x96\x97" + rich + b"\xe1\xe2\xe3"
    rows.append(_case("v6-nonzero-prefix", backing, mode="prefix", start=7, limit=7 + len(rich),
                      provenance={"kind": "bounded-original-backing", "outsideInterval": True}))
    rows.append(_negative("v6-trailing", rich + b"\xa5\xa6", provenance={"kind": "exact-trailing-refusal"}))

    v6_group = reference.V6_GROUP_ID.to_bytes(4, "little")
    v5_group = reference.V5_GROUP_ID.to_bytes(4, "little")
    rows.extend((
        _case("v6-dispatch-selected", rich, mode="dispatch"),
        _negative("v6-dispatch-wrong-group", reference.V6_VERSION_WORD.to_bytes(4, "little") + (0xdeadbeef).to_bytes(4, "little"), mode="dispatch"),
        _negative("v6-dispatch-crossed-v5-group", reference.V6_VERSION_WORD.to_bytes(4, "little") + v5_group, mode="dispatch"),
        _negative("v6-dispatch-v5-word-v6-group", reference.V5_VERSION_WORD.to_bytes(4, "little") + v6_group, mode="dispatch"),
        _negative("v6-dispatch-unsupported-flagged", (0x80000007).to_bytes(4, "little") + v6_group, mode="dispatch"),
        _case("v6-dispatch-unflagged-raw6", reference.effective_v2(6, 0x33445566), mode="dispatch",
              provenance={"kind": "legacy-selection", "expectedClassification": "effective-v2"}),
        _negative("v6-dispatch-truncated-group", reference.V6_VERSION_WORD.to_bytes(4, "little") + b"\x98\xb6", mode="dispatch"),
        _negative("v6-dispatch-missing-group-exact", reference.V6_VERSION_WORD.to_bytes(4, "little"), mode="exact"),
    ))

    rich_budget = reference.default_budget(rich_view)
    rows.extend((
        _case("v6-budget-fitting", rich, budget=rich_budget),
        _case("v6-budget-roomier", rich, budget={key: value + 1 for key, value in rich_budget.items()}),
        _negative_budget("v6-budget-orchard-actions", rich, {**rich_budget, "actions": rich_budget["actions"] - 1}),
        _negative_budget("v6-budget-ironwood-actions", rich, {**rich_budget, "ironwoodActions": rich_budget["ironwoodActions"] - 1}),
        _negative_budget("v6-budget-orchard-proof", rich, {**rich_budget, "orchardProofBytes": rich_budget["orchardProofBytes"] - 1}),
        _negative_budget("v6-budget-ironwood-proof", rich, {**rich_budget, "ironwoodProofBytes": rich_budget["ironwoodProofBytes"] - 1}),
    ))

    input_precedence = reference.v6_bytes(inputs=[reference._input(0x44)])
    output_precedence = reference.v6_bytes(outputs=[reference._output(0x54)])
    spend_precedence = reference.v6_bytes(
        spends=[reference._spend(0x64)], sapling_balance=-5, sapling_anchor=reference._marker(0x74, 32),
        spend_proofs=[reference._marker(0x84, 192)], spend_signatures=[reference._marker(0x94, 64)],
        sapling_binding=reference._marker(0xa4, 64))
    sapling_output_precedence = reference.v6_bytes(
        sapling_outputs=[reference._sapling_output(0xb4)], sapling_balance=5,
        output_proofs=[reference._marker(0xc4, 192)], sapling_binding=reference._marker(0xd4, 64))
    orchard_precedence = reference.v6_bytes(
        orchard_actions=[reference._action(0xe4)], orchard_flags=1, orchard_proof=b"\x01")
    ironwood_precedence = reference.v6_bytes(
        ironwood_actions=[reference._action(0xf4)], ironwood_flags=2, ironwood_proof=b"\x02")
    orchard_proof_precedence = reference.v6_bytes(
        orchard_actions=[reference._action(0x04)], orchard_flags=1, orchard_proof=b"\x11\x12")
    ironwood_proof_precedence = reference.v6_bytes(
        ironwood_actions=[reference._action(0x14)], ironwood_flags=2, ironwood_proof=b"\x21\x22")
    input_view = reference.parse_v6(input_precedence, 0, len(input_precedence))
    output_precedence_view = reference.parse_v6(output_precedence, 0, len(output_precedence))
    spend_precedence_view = reference.parse_v6(spend_precedence, 0, len(spend_precedence))
    sapling_output_precedence_view = reference.parse_v6(sapling_output_precedence, 0, len(sapling_output_precedence))
    orchard_precedence_view = reference.parse_v6(orchard_precedence, 0, len(orchard_precedence))
    ironwood_precedence_view = reference.parse_v6(ironwood_precedence, 0, len(ironwood_precedence))
    orchard_proof_precedence_view = reference.parse_v6(orchard_proof_precedence, 0, len(orchard_proof_precedence))
    ironwood_proof_precedence_view = reference.parse_v6(ironwood_proof_precedence, 0, len(ironwood_proof_precedence))
    rows.extend(_precedence_rows("inputs", input_precedence, "inputs",
                                 input_view["transparent"]["inputs"][0]["location"][0] + 40))
    rows.extend(_precedence_rows("outputs", output_precedence, "outputs",
                                 output_precedence_view["transparent"]["outputs"][0]["location"][0] + 8))
    rows.extend(_precedence_rows("sapling-spends", spend_precedence, "spends",
                                 spend_precedence_view["sapling"]["spends"][0]["location"][1] - 1))
    rows.extend(_precedence_rows("sapling-outputs", sapling_output_precedence, "saplingOutputs",
                                 sapling_output_precedence_view["sapling"]["outputs"][0]["location"][1] - 1))
    rows.extend(_precedence_rows("orchard-actions", orchard_precedence, "actions",
                                 orchard_precedence_view["orchard"]["actions"][0]["location"][1] - 1))
    rows.extend(_precedence_rows("ironwood-actions", ironwood_precedence, "ironwoodActions",
                                 ironwood_precedence_view["ironwood"]["actions"][0]["location"][1] - 1,
                                 omit_overlap=True))
    rows.extend(_precedence_rows("orchard-proof", orchard_proof_precedence, "orchardProofBytes",
                                 orchard_proof_precedence_view["orchard"]["proof"]["location"][1] - 1))
    rows.extend(_precedence_rows("ironwood-proof", ironwood_proof_precedence, "ironwoodProofBytes",
                                 ironwood_proof_precedence_view["ironwood"]["proof"]["location"][1] - 1))
    rows.extend((
        _negative("v6-precedence-envelope-flagged-missing-group", bytes.fromhex("05000080"),
                  provenance={"kind": "r3-envelope-precedence", "groupBytes": 0}),
        _negative("v6-precedence-envelope-flagged-partial-group", bytes.fromhex("0500008098b6"),
                  provenance={"kind": "r3-envelope-precedence", "groupBytes": 2}),
        _negative("v6-precedence-envelope-flagged-complete-group",
                  (0x80000005).to_bytes(4, "little") + reference.V6_GROUP_ID.to_bytes(4, "little"),
                  provenance={"kind": "r3-envelope-precedence", "groupBytes": 4}),
        _negative("v6-precedence-block-count-empty-transactions",
                  reference.source_header()[:reference.HEADER_FIXED_BYTES] + b"\x00\x01", mode="block",
                  provenance={"kind": "r3-block-count-feasibility", "transactionCount": 1,
                              "transactionBytes": 0}),
    ))

    empty_view = reference.parse_v6(empty, 0, len(empty))
    noncanonical_count = empty[:-1] + b"\xfd\x00\x00"
    zero_view = reference.parse_v6(zero_proof, 0, len(zero_proof))
    proof_start, proof_stop = zero_view["orchard"]["proofLength"]["location"]
    noncanonical_proof = zero_proof[:proof_start] + b"\xfd\x00\x00" + zero_proof[proof_stop:]
    nonminimal_proofs = reference.v6_bytes(
        orchard_actions=[reference._action(0x18)], orchard_proof=b"\x31",
        ironwood_actions=[reference._action(0x28)], ironwood_proof=b"\x41")
    nonminimal_proofs_view = reference.parse_v6(nonminimal_proofs, 0, len(nonminimal_proofs))
    noncanonical_orchard_count_fe = _replace_span(
        empty, empty_view["orchard"]["actionCount"]["location"], b"\xfe\x01\x00\x00\x00")
    noncanonical_ironwood_count_ff = _replace_span(
        empty, empty_view["ironwood"]["actionCount"]["location"], b"\xff\x01\x00\x00\x00\x00\x00\x00\x00")
    noncanonical_orchard_proof_fe = _replace_span(
        nonminimal_proofs, nonminimal_proofs_view["orchard"]["proofLength"]["location"], b"\xfe\x01\x00\x00\x00")
    noncanonical_ironwood_proof_ff = _replace_span(
        nonminimal_proofs, nonminimal_proofs_view["ironwood"]["proofLength"]["location"],
        b"\xff\x01\x00\x00\x00\x00\x00\x00\x00")
    huge_ironwood = empty[:-1] + b"\xff" + ((1 << 64) - 1).to_bytes(8, "little")
    zero_budget = {key: 0 for key in reference.BUDGET_KEYS}
    rows.extend((
        _negative("v6-noncanonical-ironwood-count", noncanonical_count),
        _negative("v6-noncanonical-orchard-proof-length", noncanonical_proof),
        _negative("v6-noncanonical-orchard-count-fe", noncanonical_orchard_count_fe,
                  provenance={"kind": "noncanonical-compactsize", "position": "orchard-action-count", "wire": "fe01000000"}),
        _negative("v6-noncanonical-ironwood-count-ff", noncanonical_ironwood_count_ff,
                  provenance={"kind": "noncanonical-compactsize", "position": "ironwood-action-count", "wire": "ff0100000000000000"}),
        _negative("v6-noncanonical-orchard-proof-length-fe", noncanonical_orchard_proof_fe,
                  provenance={"kind": "noncanonical-compactsize", "position": "orchard-proof-length", "wire": "fe01000000"}),
        _negative("v6-noncanonical-ironwood-proof-length-ff", noncanonical_ironwood_proof_ff,
                  provenance={"kind": "noncanonical-compactsize", "position": "ironwood-proof-length", "wire": "ff0100000000000000"}),
        _negative("v6-huge-ironwood-count", huge_ironwood, budget=zero_budget,
                  provenance={"kind": "r3-count-budget-overlap", "site": "ironwood-actions",
                              "physical": "truncated", "budget": "over-limit"}),
        _negative("v6-missing-ironwood-count", empty[:-1]),
        _negative("v6-extra-tail-after-ironwood-zero-count", empty + b"\0"),
    ))

    output_view = reference.parse_v6(output_only, 0, len(output_only))
    orchard, ironwood = rich_view["orchard"], rich_view["ironwood"]
    sapling = rich_view["sapling"]
    truncations = {
        "v6-truncated-common": rich_view["expiryHeight"]["location"][1] - 1,
        "v6-truncated-sapling": sapling["spendCount"]["location"][1] - 1,
        "v6-truncated-sapling-spend-effect": sapling["spends"][0]["location"][1] - 1,
        "v6-truncated-sapling-tail-balance": sapling["valueBalance"]["location"][1] - 1,
        "v6-truncated-sapling-tail-anchor": sapling["sharedAnchor"]["location"][1] - 1,
        "v6-truncated-sapling-tail-spend-proof": sapling["spends"][0]["proof"]["location"][1] - 1,
        "v6-truncated-sapling-tail-spend-auth-signature": sapling["spends"][0]["spendAuthSig"]["location"][1] - 1,
        "v6-truncated-sapling-tail-output-proof": sapling["outputs"][0]["proof"]["location"][1] - 1,
        "v6-truncated-sapling-tail-binding-signature": sapling["bindingSig"]["location"][1] - 1,
        "v6-truncated-orchard-count": orchard["actionCount"]["location"][1] - 1,
        "v6-truncated-orchard-action-body": orchard["actions"][0]["location"][1] - 1,
        "v6-truncated-orchard-tail": orchard["anchor"]["location"][1] - 1,
        "v6-truncated-orchard-proof-length": orchard["proofLength"]["location"][1] - 1,
        "v6-truncated-orchard-proof-payload": orchard["proof"]["location"][1] - 1,
        "v6-truncated-orchard-action-signature": orchard["actions"][0]["spendAuthSig"]["location"][1] - 1,
        "v6-truncated-orchard-binding-signature": orchard["bindingSig"]["location"][1] - 1,
        "v6-truncated-ironwood-count": ironwood["actionCount"]["location"][1] - 1,
        "v6-truncated-ironwood-action-body": ironwood["actions"][0]["location"][1] - 1,
        "v6-truncated-ironwood-tail": ironwood["anchor"]["location"][1] - 1,
        "v6-truncated-ironwood-proof-length": ironwood["proofLength"]["location"][1] - 1,
        "v6-truncated-ironwood-proof-payload": ironwood["proof"]["location"][1] - 1,
        "v6-truncated-ironwood-action-signature": ironwood["actions"][0]["spendAuthSig"]["location"][1] - 1,
        "v6-truncated-ironwood-binding-signature": ironwood["bindingSig"]["location"][1] - 1,
    }
    rows.extend(_cut(identifier, rich, point, provenance={"kind": "physical-boundary", "source": "rich",
                                                           "boundaryWitness": True})
                for identifier, point in truncations.items())
    rows.extend((
        _cut("v6-truncated-sapling-output-only-proof", output_only,
             output_view["sapling"]["outputs"][0]["proof"]["location"][1] - 1,
             provenance={"kind": "physical-boundary", "source": "output-only", "boundaryWitness": True}),
        _cut("v6-truncated-sapling-output-only-tail", output_only,
             output_view["sapling"]["bindingSig"]["location"][1] - 1,
             provenance={"kind": "physical-boundary", "source": "output-only", "boundaryWitness": True}),
    ))

    v6_a = dual
    v6_b = ironwood_only
    all_formats = reference.source_block([reference.legacy_v1(1), reference.effective_v2(5, 2),
                                          reference.legacy_v3(3, 4), reference.legacy_v4(5, 6),
                                          reference.v5_empty(7), v6_a, v6_b])
    repeated = reference.source_block([reference.legacy_v1(1), empty, reference.effective_v2(5, 2), empty])
    rows.extend((
        _case("v6-mixed-all-formats-two-v6", all_formats, mode="block", provenance={"kind": "mixed-structural",
              "formats": ["v1", "effective-v2", "v3", "v4", "v5", "v6", "v6"]}),
        _case("v6-mixed-repeated-identical-v6", repeated, mode="block", provenance={"kind": "mixed-structural",
              "equalV6Indices": [1, 3]}),
        _case("v6-mixed-v5-before-v6", reference.source_block([reference.v5_empty(8), v6_a]), mode="block"),
        _case("v6-mixed-v6-before-v5", reference.source_block([v6_a, reference.v5_empty(9)]), mode="block"),
        _case("v6-mixed-late-empty-v6", reference.source_block([reference.legacy_v1(1), reference.effective_v2(5, 2),
              reference.legacy_v3(3, 4), reference.legacy_v4(5, 6), reference.v5_empty(10), empty]), mode="block",
              provenance={"kind": "protected-consumer-preflight", "lateV6Index": 5, "emptyComponents": True}),
    ))

    rows.extend((
        _case("v6-poison-unknown-branch", reference.v6_bytes(branch=0xa5a5a5a5),
              eligibility={"raw": "positive", "typed": "not-claimed"}),
        _case("v6-poison-money-range", reference.v6_bytes(outputs=[((1 << 63) - 1).to_bytes(8, "little", signed=True) + b"\0"]),
              eligibility={"raw": "positive", "typed": "not-claimed"}),
        _case("v6-poison-high-flags", reference.v6_bytes(orchard_actions=[reference._action(0x3a)], orchard_flags=0x80),
              eligibility={"raw": "positive", "typed": "not-claimed"}),
        _case("v6-poison-wrong-proof-length", reference.v6_bytes(orchard_actions=[reference._action(0x4a)], orchard_flags=0,
              orchard_proof=b"\x41"), eligibility={"raw": "positive", "typed": "not-claimed"},
              provenance={"kind": "source-authored-native-proof-size-poison", "actualProofBytes": 1,
                          "canonicalForOneAction": 4992}),
        _case("v6-poison-coinbase-sapling-spend", spend_only,
              eligibility={"raw": "positive", "typed": "not-claimed"},
              provenance={"kind": "raw-representation-not-coinbase-context", "doesNotClaimStandaloneReaderRefusal": True}),
    ))
    if tuple(row["id"] for row in rows) != CASE_IDS:
        raise AssertionError("V6 source fixture case inventory/order differs")
    return rows


def _negative_budget(identifier: str, raw: bytes, budget: Json) -> Json:
    row = _case(identifier, raw, budget=budget, eligibility={"raw": "positive", "typed": "not-claimed"},
                provenance={"kind": "explicit-operational-budget"})
    if row["expected"] != {"id": identifier, "status": "refused", "start": 0, "limit": len(raw),
                           "kind": "resource", "code": "budget"}:
        raise AssertionError(f"{identifier}: budget refusal changed")
    return row


def _precedence_rows(site: str, raw: bytes, budget_key: str, cut: int, *, omit_overlap: bool = False) -> list[Json]:
    """Freeze the four physical/budget outcomes for one bounded reader site."""
    view = reference.parse_v6(raw, 0, len(raw))
    fitting = reference.default_budget(view)
    over_budget = {**fitting, budget_key: fitting[budget_key] - 1}
    base = f"v6-precedence-{site}"
    provenance = {"kind": "r3-counted-precedence", "site": site, "budgetKey": budget_key}
    rows = [
        _case(f"{base}-complete-fitting", raw, budget=fitting,
              provenance={**provenance, "physical": "complete", "budget": "fitting"}),
        _negative(f"{base}-complete-over-budget", raw, budget=over_budget,
                  provenance={**provenance, "physical": "complete", "budget": "over-limit"}),
        _cut(f"{base}-truncated-fitting", raw, cut, budget=fitting,
             provenance={**provenance, "physical": "truncated", "budget": "fitting"}),
    ]
    if not omit_overlap:
        rows.append(_cut(f"{base}-truncated-over-budget", raw, cut, budget=over_budget,
                         provenance={**provenance, "physical": "truncated", "budget": "over-limit"}))
    return rows


def normalized_request(request: Json) -> Json:
    """Drop only identity while making omitted budgets explicit for duplicate audit."""
    return {"mode": request["mode"], "bytes": request["bytes"], "start": request["start"],
            "limit": request["limit"], "budget": request.get("budget")}


def request_audit(rows: list[Json]) -> Json:
    """Report content-distinct witnesses and reject undeclared request aliases."""
    by_content: dict[str, list[str]] = {}
    for row in rows:
        normalized = normalized_request(row["request"])
        key = json.dumps(normalized, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
        by_content.setdefault(key, []).append(row["id"])
    aliases = {frozenset(identifiers) for identifiers in by_content.values() if len(identifiers) > 1}
    if aliases != set(INTENTIONAL_REQUEST_ALIASES):
        raise AssertionError(f"V6 request aliases differ: actual={sorted(map(sorted, aliases))}")
    boundary = [row for row in rows if row["id"] in BOUNDARY_WITNESS_IDS]
    boundary_content = {
        json.dumps(normalized_request(row["request"]), sort_keys=True, separators=(",", ":"), ensure_ascii=True)
        for row in boundary
    }
    return {
        "caseCount": len(rows),
        "distinctRequests": len(by_content),
        "intentionalAliases": sorted((sorted(group) for group in aliases)),
        "boundaryWitnesses": len(boundary),
        "distinctBoundaryRequests": len(boundary_content),
    }


def normalized_request_matrix_sha256(rows: list[Json]) -> str:
    """Hash the source-authored request content with explicit mode and budget."""
    matrix = {row["id"]: normalized_request(row["request"]) for row in rows}
    return sha256(json.dumps(matrix, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()).hexdigest()


def retained_cases(corpus: Path) -> list[Json]:
    """Return immutable original-only V6 cases after verifying their frozen anchors."""
    return reference.retained_cases(corpus)
NATIVE_CASE_IDS = (
    "v6-native-original-h420-ironwood-only", "v6-native-original-h424-dual",
    "v6-native-original-h425-sapling-output", "v6-native-original-h429-sapling-spend",
    "v6-native-prefix-original-h420-with-suffix", "v6-native-exact-trailing-original-h420",
    "v6-native-transform-unknown-branch", "v6-native-transform-v6-unsupported-branch",
    "v6-native-transform-money-range", "v6-native-transform-orchard-high-flags",
    "v6-native-transform-orchard-proof-short", "v6-native-transform-field-encoding",
    "v6-native-transform-coinbase-sapling-spends", "v6-native-transform-compact-size-noncanonical",
    "v6-native-transform-truncated-tail",
)


def _native_request(identifier: str, mode: str, raw: bytes, start: int, limit: int) -> Json:
    return {"id": identifier, "mode": mode, "bytes": raw.hex(), "start": start, "limit": limit}


def _changed_word(raw: bytes, location: list[int], value: int) -> bytes:
    start, stop = location
    if stop - start != 4 or not 0 <= value <= 0xffffffff:
        raise AssertionError("native word mutation coordinate differs")
    return raw[:start] + value.to_bytes(4, "little") + raw[stop:]


def _shorten_proof(raw: bytes, view: Json, pool: str) -> tuple[bytes, int]:
    component = view[pool]
    length_start, length_stop = component["proofLength"]["location"]
    proof_start, proof_stop = component["proof"]["location"]
    wire = raw[length_start:length_stop]
    value = component["proofLength"]["value"]
    if not value or wire[0] != 253 or len(wire) != 3:
        raise AssertionError("native proof-short control lacks a two-byte CompactSize proof length")
    changed = bytearray(raw)
    changed[length_start + 1:length_stop] = (value - 1).to_bytes(2, "little")
    del changed[proof_stop - 1]
    return bytes(changed), proof_stop - 1


def _native_transform(identifier: str, raw: bytes, start: int, limit: int, code: str, provenance: Json) -> Json:
    source = reference.observe(_request(identifier, "exact", raw, start, limit))
    return {"id": identifier, "sourceMode": "original-edit", "request": _native_request(
        identifier, "exact", raw, start, limit), "expectation": {"status": "refused", "kind": "native", "code": code},
        "provenance": provenance, "rawExpectation": source}


def native_cases(originals: list[Json]) -> list[Json]:
    """Derive native-reader requests only from already-bound retained V6 records.

    Original positives use whole original block buffers plus their frozen transaction
    intervals. Every poison is either a local edit of that buffer or a bounded-limit
    control; no candidate/native field is used to construct a source expectation.
    """
    expected_heights = [420, 424, 425, 429]
    if not isinstance(originals, list) or [row.get("provenance", {}).get("height") for row in originals] != expected_heights:
        raise ValueError("native V6 cases require ordered retained H420/H424/H425/H429 records")
    by_height = {row["provenance"]["height"]: row for row in originals}
    rows: list[Json] = []
    for height, row in by_height.items():
        request, view = row["request"], row["expected"]["view"]
        if row["expected"]["status"] != "ok" or view["stop"] != request["limit"]:
            raise ValueError(f"native V6 original H{height} is not an exact source record")
        identifier = "v6-native-original-" + {
            420: "h420-ironwood-only", 424: "h424-dual", 425: "h425-sapling-output", 429: "h429-sapling-spend",
        }[height]
        raw = bytes.fromhex(request["bytes"])
        rows.append({"id": identifier, "sourceMode": "original", "request": _native_request(
            identifier, "exact", raw, request["start"], request["limit"]),
            "expectation": {"status": "ok", "stop": request["limit"], "serialized": view["source"]["wireHex"],
                            "fields": view["nativeProjection"]}, "provenance": row["provenance"]})

    h420, h424, h425, h429 = by_height[420], by_height[424], by_height[425], by_height[429]
    h420_request, h420_view = h420["request"], h420["expected"]["view"]
    h420_raw = bytes.fromhex(h420_request["bytes"])
    original_wire = h420_raw[h420_request["start"]:h420_request["limit"]]
    padded = b"\x91\x92\x93\x94\x95\x96\x97" + original_wire + b"\xa5"
    padded_start, padded_stop, padded_limit = 7, 7 + len(original_wire), 8 + len(original_wire)
    rows.extend((
        {"id": "v6-native-prefix-original-h420-with-suffix", "sourceMode": "wrapper-original-suffix",
         "request": _native_request("v6-native-prefix-original-h420-with-suffix", "prefix", padded, padded_start, padded_limit),
         "expectation": {"status": "ok", "stop": padded_stop, "serialized": h420_view["source"]["wireHex"],
                         "fields": h420_view["nativeProjection"]},
         "provenance": {"basis": "same-padded-backing-as-exact-wrapper", **h420["provenance"]}},
        {"id": "v6-native-exact-trailing-original-h420", "sourceMode": "wrapper-original-suffix",
         "request": _native_request("v6-native-exact-trailing-original-h420", "exact", padded, padded_start, padded_limit),
         "expectation": {"status": "refused", "kind": "trailing", "code": "bytes-remaining", "stop": padded_stop},
         "provenance": {"basis": "exact-wrapper-after-successful-original-prefix", **h420["provenance"]}},
    ))

    unknown_branch_raw = _changed_word(h420_raw, h420_view["branchId"]["location"], 0xa5a5a5a5)
    h425_request, h425_view = h425["request"], h425["expected"]["view"]
    h425_raw = bytes.fromhex(h425_request["bytes"])
    unsupported_branch_raw = _changed_word(h425_raw, h425_view["branchId"]["location"], 0xc2d6d0b4)
    output = h420_view["transparent"]["outputs"][0]["value"]["location"]
    money_raw = h420_raw[:output[0]] + ((1 << 63) - 1).to_bytes(8, "little", signed=True) + h420_raw[output[1]:]
    h424_request, h424_view = h424["request"], h424["expected"]["view"]
    h424_raw = bytes.fromhex(h424_request["bytes"])
    flags_at = h424_view["orchard"]["flags"]["location"][0]
    flags_raw = h424_raw[:flags_at] + bytes((h424_raw[flags_at] | 0x80,)) + h424_raw[flags_at + 1:]
    proof_raw, removed_at = _shorten_proof(h424_raw, h424_view, "orchard")
    cv_start, cv_stop = h420_view["ironwood"]["actions"][0]["cv"]["location"]
    field_raw = h420_raw[:cv_start] + b"\xff" * (cv_stop - cv_start) + h420_raw[cv_stop:]
    h429_request, h429_view = h429["request"], h429["expected"]["view"]
    h429_raw = bytes.fromhex(h429_request["bytes"])
    coinbase_input = h420_view["transparent"]["inputs"][0]["location"]
    h429_input_count = h429_view["transparent"]["inputCount"]["location"]
    if h429_raw[slice(*h429_input_count)] != b"\0":
        raise AssertionError("coinbase/Sapling-spend control no longer starts from an empty input list")
    coinbase_wire = h420_raw[slice(*coinbase_input)]
    coinbase_spend_raw = (h429_raw[:h429_input_count[0]] + b"\x01" + coinbase_wire
                          + h429_raw[h429_input_count[1]:])
    coinbase_spend_limit = h429_request["limit"] + len(coinbase_wire)
    action_count = h420_view["ironwood"]["actionCount"]["location"]
    if action_count[1] - action_count[0] != 1 or h420_raw[action_count[0]] != 1:
        raise AssertionError("native noncanonical control no longer targets one Ironwood action count")
    compact_raw = h420_raw[:action_count[0]] + b"\xfd\x01\x00" + h420_raw[action_count[1]:]
    truncated_limit = h420_view["ironwood"]["bindingSig"]["location"][1] - 1
    rows.extend((
        _native_transform("v6-native-transform-unknown-branch", unknown_branch_raw, h420_request["start"],
                          h420_request["limit"], "unknown-branch-id", h420["provenance"]),
        _native_transform("v6-native-transform-v6-unsupported-branch", unsupported_branch_raw, h425_request["start"],
                          h425_request["limit"], "v6-unsupported-branch", h425["provenance"]),
        _native_transform("v6-native-transform-money-range", money_raw, h420_request["start"],
                          h420_request["limit"], "money-range", h420["provenance"]),
        _native_transform("v6-native-transform-orchard-high-flags", flags_raw, h424_request["start"],
                          h424_request["limit"], "orchard-flags", h424["provenance"]),
        _native_transform("v6-native-transform-orchard-proof-short", proof_raw, h424_request["start"],
                          h424_request["limit"] - 1, "orchard-proof-length",
                          {**h424["provenance"], "removedAt": removed_at}),
        _native_transform("v6-native-transform-field-encoding", field_raw, h420_request["start"],
                          h420_request["limit"], "field-encoding", h420["provenance"]),
        _native_transform("v6-native-transform-coinbase-sapling-spends", coinbase_spend_raw, h429_request["start"],
                          coinbase_spend_limit, "coinbase-sapling-spends",
                          {**h429["provenance"], "coinbaseInputSource": h420["provenance"]["transactionSha256"]}),
        _native_transform("v6-native-transform-compact-size-noncanonical", compact_raw, h420_request["start"],
                          h420_request["limit"] + 2, "compact-size-noncanonical", h420["provenance"]),
        _native_transform("v6-native-transform-truncated-tail", h420_raw, h420_request["start"], truncated_limit,
                          "truncated", {**h420["provenance"], "cutAt": truncated_limit}),
    ))
    if tuple(row["id"] for row in rows) != NATIVE_CASE_IDS:
        raise AssertionError("native V6 fixture case inventory/order differs")
    return rows


