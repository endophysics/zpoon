"""Independent monetary and funding component cases.

This module deliberately contains only arithmetic and the pinned rule reading used to
construct expectations.  It does not import a candidate, an adapter, or an oracle.
A component driver must send only :func:`candidate_input` to the candidate and bind
its observation to :func:`input_sha256`.

The cases describe supplied component context.  They do not claim raw-block
validity, native proof verification, public ancestry, or full NU6.1 block execution.
"""
from __future__ import annotations

from collections.abc import Iterable, Iterator, Mapping, Sequence
from copy import deepcopy
from hashlib import sha256
import json
from random import Random
from typing import Any

Json = dict[str, Any]

MAX_MONEY = 2_100_000_000_000_000
MAX_SUBSIDY = 1_250_000_000
POOL_COORDINATES = ("transparent", "sprout", "sapling", "orchard", "ironwood")
INSTALLED_COORDINATES = (*POOL_COORDINATES, "deferred")
PROFILE_CANOPY_ACTIVATION = 106
PROFILE_NU6_ACTIVATION = 280
PROFILE_NU6_1_ACTIVATION = 296
PROFILE_NU6_2_ACTIVATION = 412
PROFILE_NU6_3_ACTIVATION = 420
_POOL_ORIGIN = {
    "provision": (
        "Pinned Zebra 534549fe6b4c851b4785515fd03380cbea9e1a23 "
        "zebra-chain/src/amount.rs and value-pool block accumulation; "
        "requirements operation:accounting:historical-checked-pool-prefix."
    ),
    "derivation": (
        "Sum supplied transaction contributions in serialized order in Zebra signs; "
        "the stored chain delta is the negation of that prefix, and every completed "
        "prefix is in [-MAX_MONEY, MAX_MONEY]."
    ),
}
_INSTALL_ORIGIN = {
    "provision": (
        "Protocol Specification chain value pool balances and requirements "
        "operation:accounting:historical-checked-pool-install."
    ),
    "derivation": (
        "Add each supplied chain delta once to its installed coordinate, add the "
        "deferred contribution once, range-check all six proposed coordinates, then "
        "range-check their total."
    ),
}
_CLAIM_ORIGIN = {
    "provision": (
        "Protocol Specification §7.1.2 transaction consensus rules, pinned lines "
        "14162–14178; ZIP 236; resolved decision "
        "review:ironwood-coinbase-accounting; requirements "
        "operation:accounting:nu6-exact-claim."
    ),
    "derivation": (
        "First sum transparent outputs, then subtract signed Sapling, Orchard, and Ironwood "
        "balances with a signed range check after each subtraction; NU6 compares "
        "coinbase value plus deferred contribution exactly to subsidy plus actual fees."
    ),
}
_STAGE_ORIGIN = {
    "provision": (
        "Pinned Zebra 534549fe6b4c851b4785515fd03380cbea9e1a23 "
        "zebra-chain/src/amount.rs and subsidy/check.rs; requirements "
        "operation:accounting:nu6-checked-amount-stages."
    ),
    "derivation": (
        "Use arbitrary-precision integers to expose the specified intermediate "
        "order: each addition or subtraction is range-checked before a later term can cancel it."
    ),
}
_FUNDING_ORIGIN = {
    "provision": (
        "ZIP 207 Revision 1 §§Funding streams and Deferred Development Fund Chain "
        "Value Pool Balance; ZIP 2001 §§Specification and Changes to ZIP 207; ZIP 1015 "
        "§Specification; requirements operation:accounting:nu6-direct-funding."
    ),
    "derivation": (
        "For each active half-open stream independently floor subsidy*numerator/denominator; "
        "select its recipient from the signed address-period difference; consume one distinct "
        "matching direct output per obligation; deferred recipients contribute only to the "
        "deferred coordinate. The probe solves firstHalvingHeight = 288 − Blossom for a "
        "synthetic schedule with zero shift and a pre-Blossom interval of 144. The "
        "separately supplied post-Blossom interval also affects the effective subsidy and "
        "period phase; inconsistent interval probes do not assert schedule coherence. "
        "The adapter scales maxSubsidy to recover the supplied subsidy and records the projection."
    ),
}

_NU61_ORIGIN = {
    "provision": (
        "ZIP 271 §7.1.2 lockbox disbursement ordering and output multiplicity; "
        "ZIP 214 Revision 2 continued 8% direct and 12% deferred funding; "
        "pinned Zebra subsidy/check.rs checked deferred delta and shared output inventory."
    ),
    "derivation": (
        "Construct C - L with checked signed subtraction before adding it to Q, "
        "then require one output occurrence per direct-funding or lockbox obligation. "
        "The fixed payout is selected only at the configured NU6.1 activation, even "
        "when subsidy is zero."
    ),
}

_POOL_ORIGIN["derivation"] += (
    " Pool applicability is the loaded profile's effective Canopy policy; a contradictory "
    "requested canopy flag is a typed unsupported input, never an executed pool observation."
)


def _profile_canopy_active(height: int) -> bool:
    return height >= PROFILE_CANOPY_ACTIVATION


def _profile_nu6_active(height: int) -> bool:
    return height >= PROFILE_NU6_ACTIVATION


def canonical_input_bytes(case_or_input: Mapping[str, Any]) -> bytes:
    """Return the sole canonical candidate transport: sorted, compact UTF-8 JSON."""
    input_value = case_or_input.get("input", case_or_input)
    if not isinstance(input_value, Mapping):
        raise TypeError("case input must be a JSON object")
    return json.dumps(
        input_value,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    ).encode("utf-8")


def input_sha256(case_or_input: Mapping[str, Any]) -> str:
    """Digest exactly the bytes a component candidate is allowed to receive."""
    return sha256(canonical_input_bytes(case_or_input)).hexdigest()


def candidate_input(case: Mapping[str, Any]) -> Json:
    """Return an isolated decoded input object without the expected result."""
    return json.loads(canonical_input_bytes(case).decode("utf-8"))


def _range(value: int, maximum: int = MAX_MONEY) -> bool:
    return -maximum <= value <= maximum


def _money(value: int, maximum: int = MAX_MONEY) -> bool:
    return 0 <= value <= maximum


def _zero_coordinates() -> Json:
    return {coordinate: 0 for coordinate in POOL_COORDINATES}


def _coordinates(values: Mapping[str, int] | None = None) -> Json:
    supplied = values or {}
    unknown = set(supplied) - set(POOL_COORDINATES)
    if unknown:
        raise ValueError(f"unknown pool coordinates: {sorted(unknown)}")
    return {coordinate: int(supplied.get(coordinate, 0)) for coordinate in POOL_COORDINATES}

def _installed_coordinates(values: Mapping[str, int] | None = None) -> Json:
    supplied = values or {}
    unknown = set(supplied) - set(INSTALLED_COORDINATES)
    if unknown:
        raise ValueError(f"unknown pool coordinates: {sorted(unknown)}")
    return {coordinate: int(supplied.get(coordinate, 0)) for coordinate in INSTALLED_COORDINATES}

def _decoded_context(input_value: Mapping[str, Any]) -> Json:
    context = input_value["context"]
    height = int(context["effectiveHeight"])
    return {
        "effectiveHeight": height,
        "maxMoney": int(context["maxMoney"]),
        "zebraCompatible": bool(context["zebraCompatible"]),
        "canopyActive": _profile_canopy_active(height),
        "nu6Active": _profile_nu6_active(height),
        "profileCanopyActivation": PROFILE_CANOPY_ACTIVATION,
        "profileNu6Activation": PROFILE_NU6_ACTIVATION,
    }


def _context_applicability_observation(input_value: Mapping[str, Any]) -> Json | None:
    context = input_value["context"]
    height = int(context["effectiveHeight"])
    canopy_active = _profile_canopy_active(height)
    if bool(context["canopyActive"]) != canopy_active:
        return {
            "stage": "context-applicability",
            "outcome": "unsupported-input",
            "componentInvoked": False,
            "reason": "canopy-active-mismatch",
            "requestedCanopyActive": bool(context["canopyActive"]),
            "profileCanopyActive": canopy_active,
        }
    nu6_active = _profile_nu6_active(height)
    if bool(context["nu6Active"]) != nu6_active:
        return {
            "stage": "context-applicability",
            "outcome": "unsupported-input",
            "componentInvoked": False,
            "reason": "nu6-active-mismatch",
            "requestedNu6Active": bool(context["nu6Active"]),
            "profileNu6Active": nu6_active,
        }
    return None


def _funding_schedule_projection(input_value: Mapping[str, Any]) -> tuple[Json, int, str | None]:
    """Project the synthetic consensus exactly as the Lean funding adapter constructs it."""
    period = input_value["fundingPeriod"]
    height = int(input_value["effectiveHeight"])
    first = int(period["firstHalvingHeight"])
    post = int(period["postBlossomInterval"])
    # The probe's unadjusted first halving is 144. Solve first = 288 - B
    # for an early Blossom rather than treating the supplied I as 2*P.
    blossom = max(288 - first, 0)
    actual_first = 144 if blossom >= 144 else 288 - blossom
    blossom_active = height >= blossom
    if blossom_active:
        halving = model_halving_index(
            height,
            slow_start_interval=0,
            pre_blossom_interval=144,
            post_blossom_interval=post,
            blossom_active=True,
            blossom_height=blossom,
        )
        scale = 2 ** (halving + 1)
    else:
        halving = height // 144
        scale = 2**halving
    max_subsidy = int(input_value["subsidy"]) * scale
    subsidy = max_subsidy // (2 if blossom_active else 1) // (2**halving)
    projection = {
        "firstHalvingHeight": actual_first,
        "postBlossomInterval": post,
        "length": int(period["length"]),
        "blossomHeight": blossom,
        "maxSubsidy": max_subsidy,
    }
    if not blossom_active:
        return projection, subsidy, "post-blossom-schedule-inactive"
    if actual_first != first:
        return projection, subsidy, "first-halving-height-unrepresentable"
    return projection, subsidy, None


def _decoded_amounts(value: Mapping[str, Any]) -> Json:
    unknown = set(value) - {"id", "transparentInputs", "transparentOutputs", "saplingBalance", "orchardBalance",
                            "ironwoodBalance", "joinSplits"}
    if unknown:
        raise ValueError(f"unknown monetary transaction fields: {sorted(unknown)}")
    return {
        "transparentInputs": [int(amount) for amount in value.get("transparentInputs", [])],
        "transparentOutputs": [int(amount) for amount in value["transparentOutputs"]],
        "saplingBalance": int(value["saplingBalance"]),
        "orchardBalance": int(value["orchardBalance"]),
        "ironwoodBalance": int(value.get("ironwoodBalance", 0)),
    }


def _decoded_recipient(value: Mapping[str, Any]) -> Json:
    if value["kind"] == "deferred":
        return {"kind": "deferred"}
    return {"kind": str(value["kind"]), "scriptPubKey": str(value["scriptPubKey"])}


def _decoded_stream(value: Mapping[str, Any]) -> Json:
    return {
        "id": int(value["id"]),
        "startHeight": int(value["startHeight"]),
        "endHeight": int(value["endHeight"]),
        "numerator": int(value["numerator"]),
        "denominator": int(value["denominator"]),
        "recipients": [_decoded_recipient(recipient) for recipient in value["recipients"]],
    }

def _decoded_lockbox(value: Mapping[str, Any]) -> Json:
    return {
        "address": str(value["address"]),
        "scriptPubKey": str(value["scriptPubKey"]),
        "value": int(value["value"]),
    }


def _selected_lockbox(input_value: Mapping[str, Any]) -> list[Json]:
    activation = int(input_value["lockboxActivation"])
    if int(input_value["effectiveHeight"]) != activation:
        return []
    return [_decoded_lockbox(value) for value in input_value["lockboxDisbursements"]]


def decoded_input(input_value: Mapping[str, Any]) -> Json:
    """Independently project the adapter's typed DTO, excluding transport metadata."""
    op = str(input_value["op"])
    result: Json = {
        "op": op,
        "effectiveHeight": int(input_value["effectiveHeight"]),
        "context": _decoded_context(input_value),
    }
    if _context_applicability_observation(input_value) is not None:
        return result
    if op == "pool-prefix":
        result["contributions"] = [
            {"id": str(value["id"]), "zebra": _coordinates(value["zebra"])}
            for value in input_value["contributions"]
        ]
    elif op == "transaction-amounts":
        result["transaction"] = _decoded_amounts(input_value["transaction"])
    elif op == "ordinary-fee-fold":
        result["transactions"] = [_decoded_amounts(value) for value in input_value["transactions"]]
    elif op == "coinbase-claim":
        deferred_contribution = (max(0, int(input_value["deferredContribution"]))
                                 if input_value["claimMode"] == "exact" and int(input_value["subsidy"]) > 0 else 0)
        result.update(
            coinbase=_decoded_amounts(input_value["coinbase"]),
            subsidy=int(input_value["subsidy"]),
            fees=int(input_value["fees"]),
            deferredContribution=deferred_contribution,
            claimMode=str(input_value["claimMode"]),
        )
        if "lockboxDisbursements" in input_value:
            disbursements = _selected_lockbox(input_value)
            result.update(
                lockboxDisbursements=disbursements,
                deferredDisbursement=sum(item["value"] for item in disbursements),
            )
    elif op == "funding-obligations":
        funding_period, subsidy, _ = _funding_schedule_projection(input_value)
        result.update(
            subsidy=subsidy,
            fundingPeriod=funding_period,
            streams=[_decoded_stream(stream) for stream in input_value["streams"]],
        )
    elif op == "funding-match":
        result.update(
            fundingStreams=[
                {
                    "id": int(value["streamId"]),
                    "startHeight": result["effectiveHeight"],
                    "endHeight": result["effectiveHeight"] + 1,
                    "numerator": max(0, int(value["value"])),
                    "denominator": 100,
                    "recipients": [_decoded_recipient(value["recipient"])],
                }
                for value in input_value["requiredObligations"]
            ],
            shieldedOutputs=[
                {"value": int(value["value"]), "scriptPubKey": str(value["scriptPubKey"])}
                for value in input_value["shieldedOutputs"]
            ],
            transparentOutputs=[
                {"value": int(value["value"]), "scriptPubKey": str(value["scriptPubKey"])}
                for value in input_value["transparentOutputs"]
            ],
        )
        if "lockboxDisbursements" in input_value:
            result["lockboxDisbursements"] = _selected_lockbox(input_value)
    elif op == "installed-pools":
        result.update(
            before=_installed_coordinates(input_value["before"]),
            chainDelta=_coordinates(input_value["chainDelta"]),
            deferredContribution=int(input_value["deferredContribution"]),
        )
        if "deferredDisbursement" in input_value:
            contribution = int(input_value["deferredContribution"])
            disbursement = int(input_value["deferredDisbursement"])
            result.update(
                deferredDisbursement=disbursement,
                deferredNetChange=contribution - disbursement,
            )
    elif op == "deferred-recurrence":
        blocks = [
            {
                "height": int(value["height"]),
                "ordinaryTransactionCount": int(value["ordinaryTransactionCount"]),
                "deferredContribution": int(value["deferredContribution"]),
                **(
                    {
                        "deferredDisbursement": int(value["deferredDisbursement"]),
                        "deferredNetChange": int(value["deferredContribution"]) - int(value["deferredDisbursement"]),
                    }
                    if "deferredDisbursement" in value else {}
                ),
            }
            for value in input_value["blocks"]
        ]
        result.update(initialDeferredBalance=int(input_value["initialDeferredBalance"]), blocks=blocks)
    elif op == "funding-halving":
        emission = input_value["emission"]
        result.update(
            emission={
                "maxSubsidy": int(emission["maxSubsidy"]),
                "slowStartInterval": int(emission["slowStartInterval"]),
                "preBlossomHalvingInterval": int(emission["preBlossomHalvingInterval"]),
                "postBlossomHalvingInterval": int(emission["postBlossomHalvingInterval"]),
                "blossomHeight": int(emission["blossomHeight"]),
            },
            heights=[int(height) for height in input_value["heights"]],
            streams=[_decoded_stream(stream) for stream in input_value["streams"]],
        )
    elif op == "deferred-disbursement":
        result["requestedDeferredInput"] = int(input_value["requestedDeferredInput"])
    elif op == "lockbox-selection":
        result.update(
            lockboxActivation=int(input_value["lockboxActivation"]),
            lockboxDisbursements=[_decoded_lockbox(value) for value in input_value["lockboxDisbursements"]],
        )
    else:
        raise ValueError(f"unsupported monetary operation: {op}")
    return result


def _case(
    case_id: str,
    domain: str,
    obligation: str,
    input_value: Json,
    expected: Json,
    origin: Json,
    *,
    level: str = "component",
) -> Json:
    return {
        "id": case_id,
        "domain": domain,
        "obligation": obligation,
        "level": level,
        "input": input_value,
        "decodedInput": decoded_input(input_value),
        "expected": expected,
        "origin": origin,
    }


def _context(
    height: int,
    *,
    maximum: int = MAX_MONEY,
    canopy_active: bool = True,
    zebra_compatible: bool = True,
    nu6_active: bool = True,
) -> Json:
    return {
        "effectiveHeight": height,
        "maxMoney": maximum,
        "canopyActive": canopy_active,
        "zebraCompatible": zebra_compatible,
        "nu6Active": nu6_active,
    }


def model_pool_prefix(
    contributions: Sequence[Mapping[str, Any]],
    *,
    maximum: int,
    enabled: bool,
) -> Json:
    """Evaluate ordered pool prefixes in Zebra signs, independently of an executor."""
    running = _zero_coordinates()
    prefixes: list[Json] = []
    for index, contribution in enumerate(contributions):
        zebra = _coordinates(contribution.get("zebra"))
        running = {coordinate: running[coordinate] + zebra[coordinate] for coordinate in POOL_COORDINATES}
        failed = next((coordinate for coordinate in POOL_COORDINATES if not _range(running[coordinate], maximum)), None)
        prefixes.append(
            {
                "index": index,
                "id": contribution["id"],
                "zebra": zebra,
                "zebraPrefix": dict(running),
                "chainDelta": {coordinate: -running[coordinate] for coordinate in POOL_COORDINATES},
                "accepted": failed is None or not enabled,
            }
        )
        if enabled and failed is not None:
            return {
                "stage": "pool-prefix",
                "outcome": "rejected",
                "reason": "amount",
                "prefixes": prefixes,
            }
    return {
        "stage": "pool-prefix",
        "outcome": "accepted",
        "prefixes": prefixes,
    }


def model_installed_pools(
    before: Mapping[str, int],
    chain_delta: Mapping[str, int],
    deferred_net_change: int,
    *,
    maximum: int,
    enabled: bool,
) -> Json:
    """Check proposed installed coordinates, including one signed deferred delta."""
    before_values = _installed_coordinates(before)
    deltas = _coordinates(chain_delta)
    proposed = {
        coordinate: before_values[coordinate] + deltas[coordinate]
        for coordinate in POOL_COORDINATES
    }
    proposed["deferred"] = before_values["deferred"] + deferred_net_change
    total = sum(proposed.values())
    if enabled:
        failed = next((coordinate for coordinate in INSTALLED_COORDINATES if not _money(proposed[coordinate], maximum)), None)
        if failed is not None or total > maximum:
            return {
                "stage": "installed-pools",
                "outcome": "rejected",
                "reason": "amount-or-prerequisite",
            }
    return {
        "stage": "installed-pools",
        "outcome": "accepted",
        "proposed": proposed,
        "total": total,
    }


def model_coinbase_value(
    transparent_outputs: Iterable[int],
    sapling_balance: int,
    orchard_balance: int,
    ironwood_balance: int,
    *,
    maximum: int,
) -> Json:
    """Derive the signed coinbase output value with observable checked stages."""
    total = 0
    transparent_values = list(transparent_outputs)
    for index, value in enumerate(transparent_values):
        if not _money(value, maximum) or not _money(total + value, maximum):
            return {
                "stage": "coinbase-transparent-output",
                "outcome": "rejected",
                "reason": "money-range",
                "outputIndex": index,
                "transparentTotal": total + value,
            }
        total += value
    after_sapling = total - sapling_balance
    if not _range(sapling_balance, maximum) or not _range(after_sapling, maximum):
        return {
            "stage": "coinbase-sapling-subtraction",
            "outcome": "rejected",
            "reason": "signed-range",
            "transparentTotal": total,
            "saplingBalance": sapling_balance,
            "afterSapling": after_sapling,
        }
    after_orchard = after_sapling - orchard_balance
    if not _range(orchard_balance, maximum) or not _range(after_orchard, maximum):
        return {
            "stage": "coinbase-orchard-subtraction",
            "outcome": "rejected",
            "reason": "signed-range",
            "transparentTotal": total,
            "saplingBalance": sapling_balance,
            "afterSapling": after_sapling,
            "orchardBalance": orchard_balance,
            "afterOrchard": after_orchard,
        }
    after_ironwood = after_orchard - ironwood_balance
    if not _range(ironwood_balance, maximum) or not _range(after_ironwood, maximum):
        return {
            "stage": "coinbase-ironwood-subtraction",
            "outcome": "rejected",
            "reason": "signed-range",
            "transparentTotal": total,
            "saplingBalance": sapling_balance,
            "afterSapling": after_sapling,
            "orchardBalance": orchard_balance,
            "afterOrchard": after_orchard,
            "ironwoodBalance": ironwood_balance,
            "coinbaseValue": after_ironwood,
        }
    return {
        "stage": "coinbase-output-value",
        "outcome": "accepted",
        "transparentTotal": total,
        "saplingBalance": sapling_balance,
        "afterSapling": after_sapling,
        "orchardBalance": orchard_balance,
        "afterOrchard": after_orchard,
        "ironwoodBalance": ironwood_balance,
        "coinbaseValue": after_ironwood,
    }


def model_coinbase_claim(
    coinbase: Mapping[str, Any],
    *,
    subsidy: int,
    fees: int,
    deferred_contribution: int,
    deferred_disbursement: int = 0,
    exact: bool,
    maximum: int,
) -> Json:
    """Evaluate the claim using the oracle's checked $C-L$, then $Q+(C-L)$ order."""
    value = model_coinbase_value(
        coinbase["transparentOutputs"],
        int(coinbase["saplingBalance"]),
        int(coinbase["orchardBalance"]),
        int(coinbase.get("ironwoodBalance", 0)),
        maximum=maximum,
    )
    if value["outcome"] == "rejected":
        return value
    deferred_net_change = deferred_contribution - deferred_disbursement
    claimed = value["coinbaseValue"] + deferred_net_change
    available = subsidy + fees
    if (
        not _range(deferred_contribution, maximum)
        or not _range(deferred_disbursement, maximum)
        or not _range(deferred_net_change, maximum)
        or not _range(claimed, maximum)
        or not _money(subsidy, maximum)
        or not _money(fees, maximum)
        or not _money(available, maximum)
    ):
        return {
            "stage": "coinbase-claim",
            "outcome": "constructor-rejected",
            "coinbaseValue": value["coinbaseValue"],
            "reason": "amount",
        }
    accepted = claimed == available if exact else claimed <= available
    result = {
        "stage": "coinbase-claim",
        "outcome": "accepted" if accepted else "rejected",
        "coinbaseValue": value["coinbaseValue"],
        "deferredContribution": deferred_contribution,
        "subsidy": subsidy,
        "fees": fees,
    }
    if deferred_disbursement != 0:
        result.update(
            deferredDisbursement=deferred_disbursement,
            deferredNetChange=deferred_net_change,
        )
    return result


def model_transaction_amounts(transaction: Mapping[str, Any], *, maximum: int) -> Json:
    """Derive value-in, value-out, fee, and pool signs for one resolved transaction."""
    transparent_inputs = sum(transaction["transparentInputs"])
    transparent_outputs = sum(transaction["transparentOutputs"])
    sprout_old = sum(item["vpubOld"] for item in transaction.get("joinSplits", []))
    sprout_new = sum(item["vpubNew"] for item in transaction.get("joinSplits", []))
    sapling = int(transaction.get("saplingBalance", 0))
    orchard = int(transaction.get("orchardBalance", 0))
    ironwood = int(transaction.get("ironwoodBalance", 0))
    value_in = transparent_inputs + sprout_new + max(sapling, 0) + max(orchard, 0) + max(ironwood, 0)
    value_out = transparent_outputs + sprout_old + max(-sapling, 0) + max(-orchard, 0) + max(-ironwood, 0)
    if value_out > maximum:
        return {
            "stage": "transaction-value-out",
            "outcome": "rejected",
            "reason": "amount",
        }
    if value_in > maximum:
        return {
            "stage": "transaction-value-in",
            "outcome": "rejected",
            "reason": "amount",
        }
    fee = value_in - value_out
    if fee < 0 or fee > maximum:
        return {
            "stage": "transaction-conservation",
            "outcome": "rejected",
            "valueIn": value_in,
            "valueOut": value_out,
        }
    return {
        "stage": "transaction-fee",
        "outcome": "accepted",
        "transparentInputs": transparent_inputs,
        "transparentOutputs": transparent_outputs,
        "valueIn": value_in,
        "valueOut": value_out,
        "fee": fee,
        "zebraContribution": {
            "transparent": transparent_inputs - transparent_outputs,
            "sprout": sprout_new - sprout_old,
            "sapling": sapling,
            "orchard": orchard,
            "ironwood": ironwood,
        },
        "chainDelta": {
            "transparent": transparent_outputs - transparent_inputs,
            "sprout": sprout_old - sprout_new,
            "sapling": -sapling,
            "orchard": -orchard,
            "ironwood": -ironwood,
        },
    }


def model_halving_index(
    height: int,
    *,
    slow_start_interval: int,
    pre_blossom_interval: int,
    post_blossom_interval: int,
    blossom_active: bool,
    blossom_height: int,
) -> int:
    """Independent integer form of ZIP-208 emission timing."""
    shift = slow_start_interval // 2
    if blossom_active:
        return ((blossom_height - shift) * 2 + (height - blossom_height)) // post_blossom_interval
    return (height - shift) // pre_blossom_interval


def model_block_subsidy(
    height: int,
    *,
    max_subsidy: int,
    slow_start_interval: int,
    pre_blossom_interval: int,
    post_blossom_interval: int,
    blossom_active: bool,
    blossom_height: int,
) -> int:
    """Calculate a supplied deployment's subsidy without an executable dependency."""
    shift = slow_start_interval // 2
    if height < shift:
        return (max_subsidy // slow_start_interval) * height
    if height < slow_start_interval:
        return (max_subsidy // slow_start_interval) * (height + 1)
    base = max_subsidy // 2 if blossom_active else max_subsidy
    halving = model_halving_index(
        height,
        slow_start_interval=slow_start_interval,
        pre_blossom_interval=pre_blossom_interval,
        post_blossom_interval=post_blossom_interval,
        blossom_active=blossom_active,
        blossom_height=blossom_height,
    )
    return 0 if halving >= 64 else base // (2**halving)


def model_address_period(height: int, *, first_halving_height: int, post_blossom_interval: int, period_length: int) -> int:
    """Return ZIP-207's signed period; callers subtract start-period before indexing."""
    if period_length == 0:
        return 0
    return (height + post_blossom_interval - first_halving_height) // period_length


def model_funding_obligations(
    *,
    height: int,
    canopy_active: bool,
    subsidy: int,
    first_halving_height: int,
    post_blossom_interval: int,
    period_length: int,
    streams: Sequence[Mapping[str, Any]],
) -> Json:
    """Select independently rounded active obligations and their typed destinations."""
    obligations: list[Json] = []
    if not canopy_active or subsidy == 0:
        return {"obligations": obligations, "directPayments": [], "deferredContribution": 0}
    current_period = model_address_period(
        height,
        first_halving_height=first_halving_height,
        post_blossom_interval=post_blossom_interval,
        period_length=period_length,
    )
    for stream in streams:
        if not stream["startHeight"] <= height < stream["endHeight"]:
            continue
        recipients = stream["recipients"]
        value = subsidy * stream["numerator"] // stream["denominator"]
        first = recipients[0]
        if first["kind"] == "deferred":
            recipient = {"kind": "deferred"}
            index: int | None = None
        else:
            start_period = model_address_period(
                stream["startHeight"],
                first_halving_height=first_halving_height,
                post_blossom_interval=post_blossom_interval,
                period_length=period_length,
            )
            index = current_period - start_period
            recipient = deepcopy(recipients[index]) if 0 <= index < len(recipients) else {"kind": "missing"}
        obligations.insert(0, {"streamId": stream["id"], "value": value, "recipient": recipient, "recipientIndex": index})
    direct: list[Json] = []
    for obligation in obligations:
        if obligation["recipient"]["kind"] != "deferred":
            direct.insert(0, {key: obligation[key] for key in ("streamId", "value", "recipient")})
    deferred = sum(obligation["value"] for obligation in obligations if obligation["recipient"]["kind"] == "deferred")
    return {"obligations": obligations, "directPayments": direct, "deferredContribution": deferred}


def model_match_direct_payments(
    required: Sequence[Mapping[str, Any]],
    shielded_outputs: Sequence[Mapping[str, Any]],
    transparent_outputs: Sequence[Mapping[str, Any]],
    *,
    lockbox_disbursements: Sequence[Mapping[str, Any]] = (),
) -> Json:
    """Consume one shared output occurrence inventory for funding and lockbox obligations."""
    remaining: list[tuple[str, Json]] = [
        ("funding", deepcopy(payment)) for payment in required
    ] + [
        ("lockbox", deepcopy(disbursement)) for disbursement in lockbox_disbursements
    ]

    def consume(output: Mapping[str, Any], kind: str) -> None:
        for index, (obligation_kind, obligation) in enumerate(remaining):
            if obligation_kind == "funding":
                recipient = obligation["recipient"]
                matches = (
                    recipient["kind"] == kind
                    and output["value"] == obligation["value"]
                    and output["scriptPubKey"] == recipient["scriptPubKey"]
                )
            else:
                matches = (
                    kind == "transparent"
                    and output["value"] == obligation["value"]
                    and output["scriptPubKey"] == obligation["scriptPubKey"]
                )
            if matches:
                remaining.pop(index)
                return

    for output in shielded_outputs:
        consume(output, "sapling")
    for output in transparent_outputs:
        consume(output, "transparent")
    return {
        "stage": "funding-payments",
        "outcome": "accepted" if not remaining else "rejected",
    }


def model_deferred_recurrence(
    initial: int,
    contributions: Sequence[int],
    disbursements: Sequence[int] | None = None,
) -> Json:
    """Install one signed $C-L$ deferred delta per block, including zero tails."""
    withdrawals = [0] * len(contributions) if disbursements is None else list(disbursements)
    if len(withdrawals) != len(contributions):
        raise ValueError("deferred recurrence has unequal contribution and disbursement counts")
    value = initial
    balances: list[int] = []
    for contribution, disbursement in zip(contributions, withdrawals, strict=True):
        value += contribution - disbursement
        balances.append(value)
    return {"stage": "deferred-recurrence", "outcome": "accepted", "balances": balances}


def _prefix_case(
    case_id: str,
    contributions: list[Json],
    *,
    height: int = PROFILE_NU6_ACTIVATION,
    maximum: int = MAX_MONEY,
    enabled: bool = True,
    note: str | None = None,
) -> Json:
    input_value: Json = {
        "schema": "zpoon.monetary-case-input.v1",
        "effectiveHeight": height,
        "context": _context(height, maximum=maximum, zebra_compatible=enabled),
        "op": "pool-prefix",
        "scope": "supplied accounting component; contributions are already resolved transaction effects",
        "contributions": contributions,
    }
    if note is not None:
        input_value["applicabilityNote"] = note
    return _case(
        case_id,
        "monetary",
        "operation:accounting:historical-checked-pool-prefix",
        input_value,
        model_pool_prefix(contributions, maximum=maximum, enabled=enabled),
        _POOL_ORIGIN,
    )


def _installed_case(
    case_id: str,
    before: Json,
    chain_delta: Json,
    deferred: int,
    *,
    disbursement: int = 0,
    height: int = PROFILE_NU6_3_ACTIVATION,
    maximum: int = MAX_MONEY,
    enabled: bool = True,
    obligation: str = "operation:accounting:historical-checked-pool-install",
    origin: Json = _INSTALL_ORIGIN,
) -> Json:
    input_value: Json = {
        "schema": "zpoon.monetary-case-input.v1",
        "effectiveHeight": height,
        "context": _context(height, maximum=maximum, zebra_compatible=enabled),
        "op": "installed-pools",
        "scope": "supplied prepared component and completion-side monetary state only",
        "before": before,
        "chainDelta": chain_delta,
        "deferredContribution": deferred,
    }
    if disbursement:
        input_value["deferredDisbursement"] = disbursement
    return _case(
        case_id,
        "monetary",
        obligation,
        input_value,
        model_installed_pools(before, chain_delta, deferred - disbursement, maximum=maximum, enabled=enabled),
        origin,
    )


def _claim_case(
    case_id: str,
    coinbase: Json,
    *,
    subsidy: int,
    fees: int,
    deferred: int,
    exact: bool,
    height: int,
    lockbox_disbursements: list[Json] | None = None,
    lockbox_activation: int = PROFILE_NU6_1_ACTIVATION,
    maximum: int = MAX_MONEY,
    obligation: str | None = None,
    origin: Json | None = None,
) -> Json:
    input_value: Json = {
        "schema": "zpoon.monetary-case-input.v1",
        "effectiveHeight": height,
        "context": _context(height, maximum=maximum, nu6_active=exact),
        "op": "coinbase-claim",
        "scope": "supplied subsidy and actual ordinary-fee total; not an authenticated parent or raw block",
        "coinbase": coinbase,
        "subsidy": subsidy,
        "fees": fees,
        "deferredContribution": deferred,
        "claimMode": "exact" if exact else "upper-bound",
    }
    if lockbox_disbursements is not None:
        input_value.update(
            lockboxActivation=lockbox_activation,
            lockboxDisbursements=lockbox_disbursements,
        )
    disbursement = (sum(int(item["value"]) for item in lockbox_disbursements)
                    if lockbox_disbursements is not None and height == lockbox_activation else 0)
    return _case(
        case_id,
        "monetary",
        obligation or ("operation:accounting:nu6-exact-claim" if exact else "operation:accounting:nu6-checked-amount-stages"),
        input_value,
        model_coinbase_claim(
            coinbase,
            subsidy=subsidy,
            fees=fees,
            deferred_contribution=deferred,
            deferred_disbursement=disbursement,
            exact=exact,
            maximum=maximum,
        ),
        origin or (_CLAIM_ORIGIN if exact else _STAGE_ORIGIN),
    )


def _funding_case(
    case_id: str,
    input_value: Json,
    expected: Json,
    *,
    level: str = "component",
    obligation: str = "operation:accounting:nu6-direct-funding",
    origin: Json = _FUNDING_ORIGIN,
) -> Json:
    return _case(
        case_id,
        "funding",
        obligation,
        input_value,
        expected,
        origin,
        level=level,
    )


def _curated_pool_cases() -> Iterator[Json]:
    maximum = MAX_MONEY
    yield _prefix_case(
        "monetary-pool-overshoot-then-cancel",
        [
            {"id": "coinbase", "zebra": {"transparent": -1}},
            {"id": "ordinary-withdrawal", "zebra": {"transparent": maximum + 2}},
            {"id": "ordinary-deposit", "zebra": {"transparent": -1}},
        ],
    )
    yield _prefix_case(
        "monetary-pool-ironwood-overshoot-then-cancel",
        [
            {"id": "coinbase", "zebra": {"ironwood": maximum}},
            {"id": "ordinary-ironwood-overflow", "zebra": {"ironwood": 1}},
            {"id": "ordinary-ironwood-cancel", "zebra": {"ironwood": -1}},
        ],
        height=PROFILE_NU6_3_ACTIVATION,
        note="The second completed Ironwood prefix fails before the later cancellation.",
    )
    yield _prefix_case(
        "monetary-pool-balanced-staged-transaction",
        [
            {"id": "coinbase", "zebra": {"transparent": 0}},
            {"id": "ordinary-balanced", "zebra": {"transparent": maximum}},
        ],
    )
    yield _prefix_case(
        "monetary-pool-within-range-cancellation",
        [
            {"id": "coinbase", "zebra": {"transparent": -maximum}},
            {"id": "ordinary-cancel", "zebra": {"transparent": maximum}},
        ],
    )
    yield _prefix_case(
        "monetary-pool-coinbase-prefix-direct-only",
        [{"id": "coinbase", "zebra": {"transparent": maximum + 1}}],
        note=(
            "Direct guard-only boundary: a full NU6 coinbase cannot form this contribution because "
            "its own output arithmetic rejects first. It remains a narrowed helper case rather than "
            "a claim of raw-block reachability."
        ),
    )
    yield _prefix_case(
        "monetary-pool-coinbase-prefix-at-maximum",
        [{"id": "coinbase", "zebra": {"sapling": maximum}}],
        note="Reachable signed component boundary: equality is permitted.",
    )
    for coordinate in POOL_COORDINATES:
        for label, amount in (("min", -maximum), ("min-minus-one", -maximum - 1), ("max", maximum), ("max-plus-one", maximum + 1)):
            yield _prefix_case(
                f"monetary-pool-{coordinate}-{label}",
                [{"id": f"ordinary-{coordinate}", "zebra": {coordinate: amount}}],
                height=PROFILE_NU6_3_ACTIVATION if coordinate == "ironwood" else PROFILE_NU6_ACTIVATION,
                note=(
                    "The positive Sprout chain direction is direct-guard-only at NU6 because "
                    "ordinary Sprout deposits are forbidden; other entries are supplied component effects."
                    if coordinate == "sprout" and amount < 0
                    else None
                ),
            )
    yield _prefix_case(
        "monetary-pool-zcashd-scope-unchecked",
        [{"id": "ordinary-over-bound", "zebra": {"orchard": maximum + 1}}],
        enabled=False,
        note="Intentional zcashd-only applicability control, not a consensus failure for that selected deployment.",
    )
    contradictory = {
        "schema": "zpoon.monetary-case-input.v1",
        "effectiveHeight": 280,
        "context": _context(280, canopy_active=False),
        "op": "pool-prefix",
        "scope": "direct profile-applicability control; the requested Canopy flag contradicts the loaded configured-regtest-nu6 profile",
        "contributions": [{"id": "ordinary", "zebra": {"transparent": 0}}],
    }
    yield _case(
        "monetary-pool-profile-canopy-contradiction",
        "monetary",
        "operation:accounting:historical-checked-pool-prefix",
        contradictory,
        _context_applicability_observation(contradictory),
        _POOL_ORIGIN,
    )


def _reduced_prefix_cases() -> Iterator[Json]:
    """Exhaust all two-contribution prefixes over a deliberately tiny signed domain."""
    values = (-2, -1, 0, 1, 2)
    spelling = {-2: "n2", -1: "n1", 0: "z", 1: "p1", 2: "p2"}
    for first in values:
        for second in values:
            yield _prefix_case(
                f"monetary-pool-reduced-exhaustive-{spelling[first]}-{spelling[second]}",
                [
                    {"id": "coinbase", "zebra": {"transparent": first}},
                    {"id": "ordinary", "zebra": {"transparent": second}},
                ],
                maximum=1,
            )


def _curated_staging_and_claim_cases() -> Iterator[Json]:
    staged = {
        "transparentInputs": [MAX_MONEY],
        "transparentOutputs": [MAX_MONEY],
        "saplingBalance": 1,
        "orchardBalance": -1,
    }
    yield _case(
        "monetary-transaction-output-addition-before-input-subtraction",
        "monetary",
        "operation:accounting:nu6-checked-amount-stages",
        {
            "schema": "zpoon.monetary-case-input.v1",
            "effectiveHeight": 280,
            "context": _context(280),
            "op": "transaction-amounts",
            "scope": "resolved inputs and declared shielded balances for a component transaction",
            "transaction": staged,
        },
        model_transaction_amounts(staged, maximum=MAX_MONEY),
        _STAGE_ORIGIN,
    )
    signed_transfer = {
        "transparentInputs": [14],
        "transparentOutputs": [10],
        "saplingBalance": 3,
        "orchardBalance": 1,
        "joinSplits": [],
    }
    yield _case(
        "monetary-transaction-and-chain-signs-multipool",
        "monetary",
        "operation:accounting:historical-checked-pool-prefix",
        {
            "schema": "zpoon.monetary-case-input.v1",
            "effectiveHeight": 280,
            "context": _context(280),
            "op": "transaction-amounts",
            "scope": "resolved component transaction with transparent, Sapling, and Orchard effects",
            "transaction": signed_transfer,
        },
        model_transaction_amounts(signed_transfer, maximum=MAX_MONEY),
        _POOL_ORIGIN,
    )
    yield _case(
        "monetary-ordinary-fold-transaction-and-chain-signs-multipool",
        "monetary",
        "operation:accounting:historical-checked-pool-prefix",
        {
            "schema": "zpoon.monetary-case-input.v1",
            "effectiveHeight": PROFILE_NU6_ACTIVATION,
            "context": _context(PROFILE_NU6_ACTIVATION),
            "op": "ordinary-fee-fold",
            "scope": "one production ordinary-fold transaction with anchored projected Sapling and Orchard components; no cryptographic proof validation is claimed",
            "transactions": [signed_transfer],
        },
        {
            "stage": "ordinary-fee-fold",
            "outcome": "accepted",
            "feeTotal": 8,
            "transparentDelta": -4,
            "saplingDelta": -3,
            "orchardDelta": -1,
            "ironwoodDelta": 0,
        },
        _POOL_ORIGIN,
    )
    ironwood_transfer = {
        "transparentInputs": [17],
        "transparentOutputs": [10],
        "saplingBalance": 3,
        "orchardBalance": 2,
        "ironwoodBalance": 4,
        "joinSplits": [],
    }
    yield _case(
        "monetary-ordinary-fold-ironwood-fee-and-delta",
        "monetary",
        "operation:accounting:historical-checked-pool-prefix",
        {
            "schema": "zpoon.monetary-case-input.v1",
            "effectiveHeight": PROFILE_NU6_3_ACTIVATION + 1,
            "context": _context(PROFILE_NU6_3_ACTIVATION + 1),
            "op": "ordinary-fee-fold",
            "scope": "one NU6.3 ordinary fold with independent nonzero Ironwood, Orchard, and Sapling deltas",
            "transactions": [ironwood_transfer],
        },
        {
            "stage": "ordinary-fee-fold",
            "outcome": "accepted",
            "feeTotal": 16,
            "transparentDelta": -7,
            "saplingDelta": -3,
            "orchardDelta": -2,
            "ironwoodDelta": -4,
        },
        _POOL_ORIGIN,
    )
    fee_transactions = [
        {"id": "ordinary-a", "transparentInputs": [13], "transparentOutputs": [10], "saplingBalance": 0, "orchardBalance": 0},
        {"id": "ordinary-b", "transparentInputs": [17], "transparentOutputs": [9], "saplingBalance": 0, "orchardBalance": 0},
    ]
    yield _case(
        "monetary-fees-positive-own-fees-and-multiple-transactions",
        "monetary",
        "operation:accounting:nu6-exact-claim",
        {
            "schema": "zpoon.monetary-case-input.v1",
            "effectiveHeight": PROFILE_NU6_ACTIVATION,
            "context": _context(PROFILE_NU6_ACTIVATION),
            "op": "ordinary-fee-fold",
            "scope": "two ordered resolved ordinary transactions; each fee belongs to its own transaction",
            "transactions": fee_transactions,
        },
        {
            "stage": "ordinary-fee-fold",
            "outcome": "accepted",
            "feeTotal": 11,
            "transparentDelta": -11,
            "saplingDelta": 0,
            "orchardDelta": 0,
            "ironwoodDelta": 0,
        },
        _CLAIM_ORIGIN,
    )
    signed_coinbase = {"transparentOutputs": [97], "saplingBalance": 5, "orchardBalance": -3}
    yield _claim_case(
        "monetary-claim-nu6-exact-signed-shielded",
        signed_coinbase,
        subsidy=100,
        fees=7,
        deferred=12,
        exact=True,
        height=280,
    )
    yield _claim_case(
        "monetary-coinbase-ironwood-exact-claim",
        {"transparentOutputs": [100], "saplingBalance": 5, "orchardBalance": -3, "ironwoodBalance": 4},
        subsidy=100,
        fees=7,
        deferred=13,
        exact=True,
        height=PROFILE_NU6_3_ACTIVATION,
    )
    yield _claim_case(
        "monetary-coinbase-ironwood-subtraction-overflow",
        {"transparentOutputs": [MAX_MONEY], "saplingBalance": 0, "orchardBalance": 0, "ironwoodBalance": -1},
        subsidy=MAX_MONEY,
        fees=0,
        deferred=0,
        exact=True,
        height=PROFILE_NU6_3_ACTIVATION,
    )
    yield _claim_case(
        "monetary-coinbase-ironwood-balance-out-of-range",
        {"transparentOutputs": [0], "saplingBalance": 0, "orchardBalance": 0, "ironwoodBalance": MAX_MONEY + 1},
        subsidy=0,
        fees=0,
        deferred=0,
        exact=True,
        height=PROFILE_NU6_3_ACTIVATION,
    )
    yield _claim_case(
        "monetary-claim-nu6-underclaim-rejected",
        {"transparentOutputs": [96], "saplingBalance": 5, "orchardBalance": -3},
        subsidy=100,
        fees=7,
        deferred=12,
        exact=True,
        height=280,
    )
    yield _claim_case(
        "monetary-claim-nu6-overclaim-rejected",
        {"transparentOutputs": [98], "saplingBalance": 5, "orchardBalance": -3},
        subsidy=100,
        fees=7,
        deferred=12,
        exact=True,
        height=280,
    )
    yield _claim_case(
        "monetary-claim-pre-nu6-underclaim-accepted",
        {"transparentOutputs": [99], "saplingBalance": 0, "orchardBalance": 0},
        subsidy=100,
        fees=7,
        deferred=0,
        exact=False,
        height=279,
    )
    yield _claim_case(
        "monetary-claim-pre-nu6-exact-accepted",
        {"transparentOutputs": [107], "saplingBalance": 0, "orchardBalance": 0},
        subsidy=100,
        fees=7,
        deferred=0,
        exact=False,
        height=279,
    )
    yield _claim_case(
        "monetary-claim-pre-nu6-overclaim-rejected",
        {"transparentOutputs": [108], "saplingBalance": 0, "orchardBalance": 0},
        subsidy=100,
        fees=7,
        deferred=0,
        exact=False,
        height=279,
    )
    yield _claim_case(
        "monetary-claim-deferred-addition-overflow",
        {"transparentOutputs": [MAX_MONEY], "saplingBalance": 0, "orchardBalance": 0},
        subsidy=MAX_MONEY,
        fees=0,
        deferred=1,
        exact=True,
        height=280,
    )
    yield _claim_case(
        "monetary-claim-subsidy-fee-addition-overflow",
        {"transparentOutputs": [MAX_MONEY - 1], "saplingBalance": 0, "orchardBalance": 0},
        subsidy=MAX_MONEY,
        fees=1,
        deferred=0,
        exact=True,
        height=280,
    )
    yield _claim_case(
        "monetary-claim-signed-intermediate-cannot-cancel",
        {"transparentOutputs": [MAX_MONEY], "saplingBalance": -1, "orchardBalance": 1},
        subsidy=MAX_MONEY,
        fees=0,
        deferred=0,
        exact=True,
        height=280,
    )


def _curated_installation_cases() -> Iterator[Json]:
    yield _installed_case(
        "monetary-installed-total-after-deferred",
        {"transparent": MAX_MONEY, "sprout": 0, "sapling": 0, "orchard": 0, "deferred": 0},
        _zero_coordinates(),
        1,
    )
    yield _installed_case(
        "monetary-installed-total-boundary",
        {"transparent": MAX_MONEY - 1, "sprout": 0, "sapling": 0, "orchard": 0, "deferred": 0},
        _zero_coordinates(),
        1,
    )
    zero_installed = {coordinate: 0 for coordinate in INSTALLED_COORDINATES}
    yield _installed_case(
        "monetary-installed-ironwood-zero",
        zero_installed,
        _zero_coordinates(),
        0,
    )
    yield _installed_case(
        "monetary-installed-ironwood-exact-maximum",
        zero_installed,
        {**_zero_coordinates(), "ironwood": MAX_MONEY},
        0,
    )
    yield _installed_case(
        "monetary-installed-ironwood-negative",
        zero_installed,
        {**_zero_coordinates(), "ironwood": -1},
        0,
    )
    yield _installed_case(
        "monetary-installed-ironwood-above-maximum",
        zero_installed,
        {**_zero_coordinates(), "ironwood": MAX_MONEY + 1},
        0,
    )
    yield _installed_case(
        "monetary-installed-ironwood-nonzero-parent",
        {**zero_installed, "ironwood": 7},
        {**_zero_coordinates(), "ironwood": 1},
        0,
    )
    yield _installed_case(
        "monetary-installed-six-coordinate-total-ironwood",
        {**zero_installed, "transparent": MAX_MONEY - 1},
        {**_zero_coordinates(), "ironwood": 2},
        0,
    )
    for coordinate in INSTALLED_COORDINATES:
        before = {name: 0 for name in INSTALLED_COORDINATES}
        before[coordinate] = MAX_MONEY
        if coordinate == "deferred":
            delta = _zero_coordinates()
            deferred = 1
        else:
            delta = _zero_coordinates()
            delta[coordinate] = 1
            deferred = 0
        yield _installed_case(f"monetary-installed-{coordinate}-coordinate-bound", before, delta, deferred)
    yield _installed_case(
        "monetary-installed-zcashd-scope-unchecked",
        {"transparent": MAX_MONEY, "sprout": 0, "sapling": 0, "orchard": 0, "deferred": 0},
        _zero_coordinates(),
        1,
        enabled=False,
    )

def _nu61_lockbox(value: int = 2, script: str = "51", address: str = "lockbox-0") -> Json:
    return {"address": address, "scriptPubKey": script, "value": value}


def _nu61_funding_match_input(
    *,
    outputs: list[Json],
    required: list[Json],
    lockbox: list[Json],
    height: int = PROFILE_NU6_1_ACTIVATION,
) -> Json:
    return {
        "schema": "zpoon.monetary-case-input.v1",
        "effectiveHeight": height,
        "context": _context(height),
        "op": "funding-match",
        "scope": (
            "supplied NU6.1 component schedule with one shared transparent-output occurrence inventory; "
            "the values are synthetic and do not claim public payout parameters"
        ),
        "requiredObligations": required,
        "lockboxActivation": PROFILE_NU6_1_ACTIVATION,
        "lockboxDisbursements": lockbox,
        "shieldedOutputs": [],
        "transparentOutputs": outputs,
    }


def _curated_nu61_monetary_cases() -> Iterator[Json]:
    payout = [_nu61_lockbox()]
    yield _claim_case(
        "monetary-nu61-checked-net-deferred-order",
        {"transparentOutputs": [MAX_MONEY], "saplingBalance": 0, "orchardBalance": 0},
        subsidy=MAX_MONEY - 1,
        fees=0,
        deferred=1,
        exact=True,
        height=PROFILE_NU6_1_ACTIVATION,
        lockbox_disbursements=payout,
        obligation="obligation:nu61:checked-net-deferred",
        origin=_NU61_ORIGIN,
    )
    subsidy, contribution = 156_250_000, 18_750_000
    yield _claim_case(
        "monetary-nu61-equal-claim-overflows-both-sums",
        {"transparentOutputs": [MAX_MONEY], "saplingBalance": 0, "orchardBalance": 0},
        subsidy=subsidy,
        fees=MAX_MONEY - (subsidy - contribution),
        deferred=contribution,
        exact=True,
        height=3_146_401,
        lockbox_disbursements=[],
        lockbox_activation=3_146_400,
        obligation="obligation:nu61:checked-net-deferred",
        origin={**_NU61_ORIGIN, "derivation": (
            "Mainnet H3146401 supplies the subsidy and its 12% deferred share; "
            "no payout is scheduled. Supply Q = M and F = M - (B - C). "
            "Both checked sums equal M + 18,750,000, so the exact equality "
            "holds but both result domains fail. These are supplied component "
            "coordinates, not an authenticated public parent or block."
        )},
    )
    yield _claim_case(
        "monetary-nu61-zero-subsidy-fixed-payout",
        {"transparentOutputs": [2], "saplingBalance": 0, "orchardBalance": 0},
        subsidy=0,
        fees=0,
        deferred=0,
        exact=True,
        height=PROFILE_NU6_1_ACTIVATION,
        lockbox_disbursements=payout,
        obligation="obligation:nu61:checked-net-deferred",
        origin=_NU61_ORIGIN,
    )
    yield _installed_case(
        "monetary-nu61-signed-installed-reserve",
        {"transparent": 0, "sprout": 0, "sapling": 0, "orchard": 0, "deferred": 9},
        _zero_coordinates(),
        1,
        disbursement=2,
        height=PROFILE_NU6_1_ACTIVATION,
        obligation="obligation:nu61:checked-net-deferred",
        origin=_NU61_ORIGIN,
    )
    recurrence_input: Json = {
        "schema": "zpoon.monetary-case-input.v1",
        "effectiveHeight": 297,
        "context": _context(297),
        "op": "deferred-recurrence",
        "scope": "two supplied NU6.1 Prepared installations retain C, L, and their one signed installed delta",
        "initialDeferredBalance": 2,
        "blocks": [
            {"height": 296, "ordinaryTransactionCount": 0, "deferredContribution": 1, "deferredDisbursement": 2},
            {"height": 297, "ordinaryTransactionCount": 1, "deferredContribution": 3, "deferredDisbursement": 0},
        ],
    }
    recurrence_expected = model_deferred_recurrence(2, [1, 3], [2, 0])
    recurrence_expected["blocks"] = [
        {
            **block,
            "deferredNetChange": block["deferredContribution"] - block["deferredDisbursement"],
            "deferredBalance": balance,
        }
        for block, balance in zip(recurrence_input["blocks"], recurrence_expected["balances"], strict=True)
    ]
    yield _funding_case(
        "funding-nu61-signed-deferred-recurrence",
        recurrence_input,
        recurrence_expected,
        obligation="obligation:nu61:checked-net-deferred",
        origin=_NU61_ORIGIN,
    )

    direct = [{"streamId": 40, "value": 5, "recipient": {"kind": "transparent", "scriptPubKey": "52"}}]
    chunks = [_nu61_lockbox(7, "51", "lockbox-a"), _nu61_lockbox(7, "51", "lockbox-b")]
    occurrences = (
        ("funding-nu61-exact-disbursement-occurrences", [{"value": 5, "scriptPubKey": "52"},
                                                         {"value": 7, "scriptPubKey": "51"},
                                                         {"value": 7, "scriptPubKey": "51"}]),
        ("funding-nu61-missing-disbursement-occurrence", [{"value": 5, "scriptPubKey": "52"},
                                                           {"value": 7, "scriptPubKey": "51"}]),
        ("funding-nu61-compensating-disbursement-value", [{"value": 5, "scriptPubKey": "52"},
                                                           {"value": 14, "scriptPubKey": "51"}]),
        ("funding-nu61-wrong-disbursement-script", [{"value": 5, "scriptPubKey": "52"},
                                                     {"value": 7, "scriptPubKey": "53"},
                                                     {"value": 7, "scriptPubKey": "51"}]),
        ("funding-nu61-extra-output-after-exact-obligations", [{"value": 5, "scriptPubKey": "52"},
                                                                {"value": 7, "scriptPubKey": "51"},
                                                                {"value": 7, "scriptPubKey": "51"},
                                                                {"value": 99, "scriptPubKey": "54"}]),
    )
    for case_id, outputs in occurrences:
        input_value = _nu61_funding_match_input(outputs=outputs, required=direct, lockbox=chunks)
        yield _funding_case(
            case_id,
            input_value,
            model_match_direct_payments(direct, [], outputs, lockbox_disbursements=chunks),
            obligation="obligation:nu61:exact-disbursement-occurrences",
            origin=_NU61_ORIGIN,
        )
    shared = [_nu61_lockbox(7, "51", "lockbox-c")]
    collision_required = [{"streamId": 41, "value": 7, "recipient": {"kind": "transparent", "scriptPubKey": "51"}}]
    collision_outputs = [{"value": 7, "scriptPubKey": "51"}]
    collision_input = _nu61_funding_match_input(
        outputs=collision_outputs,
        required=collision_required,
        lockbox=shared,
    )
    yield _funding_case(
        "funding-nu61-direct-payment-disbursement-occurrence-collision",
        collision_input,
        model_match_direct_payments(
            collision_required,
            [],
            collision_outputs,
            lockbox_disbursements=shared,
        ),
        obligation="obligation:nu61:exact-disbursement-occurrences",
        origin=_NU61_ORIGIN,
    )
    for case_id, height, selected in (
        ("funding-nu61-payout-scheduled-at-activation", PROFILE_NU6_1_ACTIVATION, payout),
        ("funding-nu61-no-postactivation-extra-payout", PROFILE_NU6_1_ACTIVATION + 1, []),
    ):
        yield _funding_case(
            case_id,
            {
                "schema": "zpoon.monetary-case-input.v1",
                "effectiveHeight": height,
                "context": _context(height),
                "op": "lockbox-selection",
                "scope": "supplied fixed payout schedule; selection is observed directly rather than inferred from output totals",
                "lockboxActivation": PROFILE_NU6_1_ACTIVATION,
                "lockboxDisbursements": payout,
            },
            {
                "stage": "lockbox-selection",
                "outcome": "accepted",
                "disbursements": selected,
            },
            obligation="obligation:nu61:exact-disbursement-occurrences",
            origin=_NU61_ORIGIN,
        )


def _nu6_streams() -> list[Json]:
    """The small configured-NU6 transition range, with recipient scripts pinned as inputs."""
    direct_old = {"kind": "transparent", "scriptPubKey": "a9140c0bcca02f3cba01a5d7423ac3903d40586399eb87"}
    direct_rotated = {"kind": "transparent", "scriptPubKey": "a91471e1df05024288a00802de81e08c437859586c8787"}
    return [
        {
            "id": 2,
            "startHeight": 280,
            "endHeight": 292,
            "numerator": 8,
            "denominator": 100,
            "recipients": [direct_old, direct_old, direct_rotated],
        },
        {
            "id": 3,
            "startHeight": 280,
            "endHeight": 292,
            "numerator": 12,
            "denominator": 100,
            "recipients": [{"kind": "deferred"}],
        },
    ]


def _funding_input(
    height: int,
    subsidy: int,
    streams: list[Json],
    *,
    first_halving_height: int = 282,
    post_blossom_interval: int = 288,
) -> Json:
    return {
        "schema": "zpoon.monetary-case-input.v1",
        "effectiveHeight": height,
        "context": _context(
            height,
            nu6_active=_profile_nu6_active(height),
            canopy_active=_profile_canopy_active(height),
        ),
        "op": "funding-obligations",
        "scope": "declared synthetic post-Blossom schedule; recipient scripts are supplied input data",
        "subsidy": subsidy,
        "fundingPeriod": {
            "firstHalvingHeight": first_halving_height,
            "postBlossomInterval": post_blossom_interval,
            "length": 6,
        },
        "streams": streams,
    }


def _funding_expected(input_value: Json) -> Json:
    period = input_value["fundingPeriod"]
    _, subsidy, unsupported_reason = _funding_schedule_projection(input_value)
    if unsupported_reason is not None:
        return {
            "stage": "funding-schedule",
            "outcome": "unsupported-input",
            "componentInvoked": False,
            "reason": unsupported_reason,
        }
    result = model_funding_obligations(
        height=input_value["effectiveHeight"],
        canopy_active=_profile_canopy_active(int(input_value["effectiveHeight"])),
        subsidy=subsidy,
        first_halving_height=period["firstHalvingHeight"],
        post_blossom_interval=period["postBlossomInterval"],
        period_length=period["length"],
        streams=input_value["streams"],
    )
    return {"stage": "funding-selection", "outcome": "accepted", **result}


def _curated_funding_cases() -> Iterator[Json]:
    streams = _nu6_streams()
    for label, height, subsidy in (("before-start", 279, 625_000_000), ("start", 280, 625_000_000), ("end-minus-one", 291, 312_500_000), ("expiry", 292, 312_500_000)):
        input_value = _funding_input(height, subsidy, streams)
        yield _funding_case(f"funding-half-open-{label}", input_value, _funding_expected(input_value))
    before_blossom = _funding_input(5, 1_250_000_000, streams)
    yield _funding_case(
        "funding-phase-before-blossom", before_blossom, _funding_expected(before_blossom),
        obligation="operation:accounting:funding-address-period",
    )
    before_rotation = _funding_input(287, 312_500_000, streams)
    at_rotation = _funding_input(288, 312_500_000, streams)
    yield _funding_case("funding-recipient-before-actual-rotation", before_rotation, _funding_expected(before_rotation))
    yield _funding_case("funding-recipient-at-actual-rotation", at_rotation, _funding_expected(at_rotation))
    first_halving_283 = _funding_input(
        288,
        312_500_000,
        streams,
        first_halving_height=283,
    )
    post_blossom_289 = _funding_input(
        287,
        312_500_000,
        streams,
        post_blossom_interval=289,
    )
    yield _funding_case(
        "funding-recipient-h288-first-halving-283",
        first_halving_283,
        _funding_expected(first_halving_283),
    )
    yield _funding_case(
        "funding-recipient-h287-post-blossom-289",
        post_blossom_289,
        _funding_expected(post_blossom_289),
    )
    halving_before = model_block_subsidy(
        281,
        max_subsidy=MAX_SUBSIDY,
        slow_start_interval=0,
        pre_blossom_interval=144,
        post_blossom_interval=288,
        blossom_active=True,
        blossom_height=6,
    )
    halving_at = model_block_subsidy(
        282,
        max_subsidy=MAX_SUBSIDY,
        slow_start_interval=0,
        pre_blossom_interval=144,
        post_blossom_interval=288,
        blossom_active=True,
        blossom_height=6,
    )
    yield _funding_case(
        "funding-halving-subsidy-basis",
        {
            "schema": "zpoon.monetary-case-input.v1",
            "effectiveHeight": 282,
            "context": _context(282),
            "op": "funding-halving",
            "scope": "configured-NU6 activation and second-halving boundary",
            "emission": {
                "maxSubsidy": MAX_SUBSIDY,
                "slowStartInterval": 0,
                "preBlossomHalvingInterval": 144,
                "postBlossomHalvingInterval": 288,
                "blossomHeight": 6,
            },
            "heights": [281, 282],
            "streams": streams,
        },
        {
            "stage": "funding-subsidy-basis",
            "outcome": "accepted",
            "subsidies": [{"height": 281, "subsidy": halving_before}, {"height": 282, "subsidy": halving_at}],
            "shares": [
                {"height": 281, "streamId": 2, "value": halving_before * 8 // 100},
                {"height": 281, "streamId": 3, "value": halving_before * 12 // 100},
                {"height": 282, "streamId": 2, "value": halving_at * 8 // 100},
                {"height": 282, "streamId": 3, "value": halving_at * 12 // 100},
            ],
        },
    )
    rounding_streams = [
        {"id": 10, "startHeight": 280, "endHeight": 281, "numerator": 8, "denominator": 100, "recipients": [{"kind": "transparent", "scriptPubKey": "aa"}]},
        {"id": 11, "startHeight": 280, "endHeight": 281, "numerator": 12, "denominator": 100, "recipients": [{"kind": "transparent", "scriptPubKey": "bb"}]},
    ]
    rounding_input = _funding_input(280, 107, rounding_streams)
    yield _funding_case("funding-round-each-stream-not-aggregate", rounding_input, _funding_expected(rounding_input))
    subsidy_only_streams = [
        {"id": 12, "startHeight": 280, "endHeight": 281, "numerator": 12, "denominator": 100, "recipients": [{"kind": "deferred"}]}
    ]
    subsidy_input = _funding_input(280, 107, subsidy_only_streams)
    subsidy_input["fees"] = 101
    yield _funding_case("funding-share-uses-subsidy-not-fees", subsidy_input, _funding_expected(subsidy_input))
    recurrence_input = {
        "schema": "zpoon.monetary-case-input.v1",
        "effectiveHeight": 292,
        "context": _context(292),
        "op": "deferred-recurrence",
        "scope": "three contiguous supplied block installations; the final zero is an expiry tail, not a reset",
        "initialDeferredBalance": 7,
        "blocks": [
            {"height": 290, "ordinaryTransactionCount": 2, "deferredContribution": 12},
            {"height": 291, "ordinaryTransactionCount": 0, "deferredContribution": 12},
            {"height": 292, "ordinaryTransactionCount": 3, "deferredContribution": 0},
        ],
    }
    recurrence_expected = model_deferred_recurrence(7, [12, 12, 0])
    recurrence_expected["blocks"] = [
        {**block, "deferredBalance": balance}
        for block, balance in zip(recurrence_input["blocks"], recurrence_expected["balances"], strict=True)
    ]
    yield _funding_case("funding-deferred-recurrence-expiry-zero-tail", recurrence_input, recurrence_expected)
    yield _funding_case(
        "funding-deferred-is-typed-non-payment",
        {
            "schema": "zpoon.monetary-case-input.v1",
            "effectiveHeight": 280,
            "context": _context(280),
            "op": "funding-match",
            "scope": "NU6 funding matching: deferred is a pool destination, not an address-bearing output",
            "requiredObligations": [{"streamId": 3, "value": 12, "recipient": {"kind": "deferred"}}],
            "shieldedOutputs": [],
            "transparentOutputs": [],
        },
        {
            "stage": "funding-payments",
            "outcome": "accepted",
        },
    )
    yield _funding_case(
        "funding-nu6-deferred-disbursement-not-applicable",
        {
            "schema": "zpoon.monetary-case-input.v1",
            "effectiveHeight": 280,
            "context": _context(280),
            "op": "deferred-disbursement",
            "scope": "explicit non-payment boundary; NU6 accrues the deferred pool but does not define a withdrawal",
            "requestedDeferredInput": 1,
        },
        {
            "execution": "model-only",
            "stage": "applicability",
            "outcome": "not-applicable",
            "reason": "NU6 has no deferred-pool disbursement operation",
        },
        level="model-only",
    )
    yield from _funding_matching_cases()


def _funding_matching_cases() -> Iterator[Json]:
    script = "a914111111111111111111111111111111111111111187"
    required = [
        {"streamId": 20, "value": 7, "recipient": {"kind": "transparent", "scriptPubKey": script}},
        {"streamId": 21, "value": 7, "recipient": {"kind": "transparent", "scriptPubKey": script}},
    ]
    for count in range(4):
        outputs = [{"outputId": f"output-{index}", "value": 7, "scriptPubKey": script} for index in range(count)]
        expected = model_match_direct_payments(required, [], outputs)
        yield _funding_case(
            f"funding-multiset-reduced-exhaustive-{count}-identical-outputs",
            {
                "schema": "zpoon.monetary-case-input.v1",
                "effectiveHeight": 280,
                "context": _context(280),
                "op": "funding-match",
                "scope": "reduced multiset exhaustiveness; output identity is distinct even when value and script coincide",
                "requiredObligations": required,
                "shieldedOutputs": [],
                "transparentOutputs": outputs,
            },
            expected,
        )
    sapling_required = [{"streamId": 22, "value": 9, "recipient": {"kind": "sapling", "scriptPubKey": "aa"}}]
    sapling_outputs = [{"outputId": "recovered-0", "value": 9, "scriptPubKey": "aa"}]
    yield _funding_case(
        "funding-sapling-direct-payment",
        {
            "schema": "zpoon.monetary-case-input.v1",
            "effectiveHeight": 280,
            "context": _context(280),
            "op": "funding-match",
            "scope": "source-bound recovered Sapling output supplied to the component",
            "requiredObligations": sapling_required,
            "shieldedOutputs": sapling_outputs,
            "transparentOutputs": [],
        },
        model_match_direct_payments(sapling_required, sapling_outputs, []),
    )
    wrong_kind_outputs = [{"outputId": "transparent-0", "value": 9, "scriptPubKey": "aa"}]
    yield _funding_case(
        "funding-sapling-payment-not-transparent-substitute",
        {
            "schema": "zpoon.monetary-case-input.v1",
            "effectiveHeight": 280,
            "context": _context(280),
            "op": "funding-match",
            "scope": "typed recipient matching; the equal transparent output is not a Sapling recovered output",
            "requiredObligations": sapling_required,
            "shieldedOutputs": [],
            "transparentOutputs": wrong_kind_outputs,
        },
        model_match_direct_payments(sapling_required, [], wrong_kind_outputs),
    )


def _generated_cases(seed: int, generated: int) -> Iterator[Json]:
    rng = Random(seed)
    maximum = MAX_MONEY
    boundary_values = (-maximum - 1, -maximum, -maximum + 1, -1, 0, 1, maximum - 1, maximum, maximum + 1)
    nonzero_boundary_values = tuple(value for value in boundary_values if value != 0)
    token = f"n{-seed}" if seed < 0 else str(seed)
    for index in range(generated):
        coordinate = POOL_COORDINATES[rng.randrange(len(POOL_COORDINATES))]
        first = boundary_values[rng.randrange(len(boundary_values))]
        second = boundary_values[rng.randrange(len(boundary_values))]
        third = -first - second if index % 2 else boundary_values[rng.randrange(len(boundary_values))]
        ironwood_first = nonzero_boundary_values[rng.randrange(len(nonzero_boundary_values))]
        ironwood_second = nonzero_boundary_values[rng.randrange(len(nonzero_boundary_values))]
        ironwood_third = -ironwood_first - ironwood_second if index % 2 else nonzero_boundary_values[
            rng.randrange(len(nonzero_boundary_values))
        ]
        if coordinate == "ironwood":
            first = first or ironwood_first
            second = second or ironwood_second
            third = third or ironwood_third
            effects = [{"ironwood": value} for value in (first, second, third)]
        else:
            effects = [
                {coordinate: value, "ironwood": ironwood}
                for value, ironwood in zip(
                    (first, second, third),
                    (ironwood_first, ironwood_second, ironwood_third),
                    strict=True,
                )
            ]
        contributions = [
            {"id": "coinbase", "zebra": effects[0]},
            {"id": "ordinary-0", "zebra": effects[1]},
            {"id": "ordinary-1", "zebra": effects[2]},
        ]
        case = _prefix_case(
            f"monetary-generated-{token}-{index}",
            contributions,
            height=PROFILE_NU6_3_ACTIVATION,
            note=(
                "Deterministic independent Ironwood and selected-coordinate signed-prefix boundaries. "
                "The third contribution cancels both coordinates on alternating cases, so a final-only "
                "implementation is exposed."
            ),
        )
        case["input"]["generator"] = {"name": "monetary_cases", "seed": seed, "index": index}
        yield case


def _generated_funding_cases(seed: int, generated: int) -> Iterator[Json]:
    rng = Random(seed ^ 0x5A4350)
    context = _context(280)
    for ordinal in range(generated):
        amount = rng.randrange(1, 25)
        count = rng.randrange(1, 4)
        required = [
            {"streamId": 100 + index, "value": amount,
             "recipient": {"kind": "transparent", "scriptPubKey": "51"}}
            for index in range(count)
        ]
        paid = count + (ordinal % 3) - 1
        outputs = [
            {"outputId": f"payment-{index}", "value": amount, "scriptPubKey": "51"} for index in range(paid)
        ]
        outputs.append({"outputId": "unrelated", "value": amount, "scriptPubKey": "52"})
        rng.shuffle(outputs)
        yield _funding_case(
            f"funding-generated-multiset-s{seed}-{ordinal}",
            {
                "schema": "zpoon.monetary-case-input.v1",
                "effectiveHeight": 280,
                "context": context,
                "op": "funding-match",
                "scope": "generated reduced direct-payment multiset; all obligations use a supplied active height and subsidy",
                "requiredObligations": required,
                "shieldedOutputs": [],
                "transparentOutputs": outputs,
                "generator": {"name": "funding-multiset-v1", "seed": seed, "ordinal": ordinal},
            },
            model_match_direct_payments(required, [], outputs),
        )


def shrink_generated(case: Json) -> Iterator[Json]:
    record = case["input"]
    if "generator" not in record:
        return
    next_id = case["id"] + "-smaller"
    if record["op"] == "pool-prefix":
        contributions = record["contributions"]
        for index in range(len(contributions) - 1, 0, -1):
            rows = contributions[:index] + contributions[index + 1:]
            candidate = _prefix_case(
                next_id,
                rows,
                height=int(record["effectiveHeight"]),
                maximum=int(record["context"]["maxMoney"]),
                enabled=bool(record["context"]["zebraCompatible"]),
                note=record.get("applicabilityNote"),
            )
            candidate["input"]["generator"] = record["generator"]
            yield candidate
    elif record["op"] == "funding-match":
        outputs = record["transparentOutputs"]
        for index in range(len(outputs)):
            rows = outputs[:index] + outputs[index + 1:]
            smaller = {**record, "transparentOutputs": rows}
            yield _funding_case(next_id, smaller, model_match_direct_payments(
                record["requiredObligations"], record["shieldedOutputs"], rows))


def iter_cases(*, seed: int, generated: int) -> Iterator[Json]:
    """Yield stable curated cases, then generated signed prefixes and funding multisets.

    ``generated`` is an explicit budget.  It adds cases and never replaces a
    curated boundary, including direct-guard-only and non-applicable cases.
    """
    if generated < 0:
        raise ValueError("generated must be non-negative")
    seen: set[str] = set()
    sources: tuple[Iterable[Json], ...] = (
        _curated_pool_cases(),
        _reduced_prefix_cases(),
        _curated_staging_and_claim_cases(),
        _curated_installation_cases(),
        _curated_nu61_monetary_cases(),
        _curated_funding_cases(),
        _generated_cases(seed, generated),
        _generated_funding_cases(seed, generated),
    )
    required = {"id", "domain", "obligation", "level", "input", "decodedInput", "expected", "origin"}
    for source in sources:
        for case in source:
            if case["id"] in seen:
                raise ValueError(f"duplicate case id: {case['id']}")
            if set(case) != required:
                raise ValueError(f"case {case['id']} does not implement the neutral case interface")
            if case["domain"] not in {"monetary", "funding"}:
                raise ValueError(f"case {case['id']} has an invalid domain")
            if case["level"] not in {"component", "model-only"}:
                raise ValueError(f"case {case['id']} has an invalid observation level")
            if not all(isinstance(case[field], dict) for field in ("input", "decodedInput", "expected")):
                raise ValueError(f"case {case['id']} has non-object transport")
            canonical_input_bytes(case)
            seen.add(case["id"])
            yield case
