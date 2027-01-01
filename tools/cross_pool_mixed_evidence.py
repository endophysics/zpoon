"""Independent mixed-pool accounting and state-effect evidence.

This consumer deliberately derives public flow expectations from retained original
bytes and accepted-parent snapshots.  It does not accept a contribution summary,
prepared record, or caller-supplied state as an authority for a genuine route.
Supplied-parent controls below are separately named and never credited as native
or accepted-history evidence.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass
from itertools import islice
import json
from pathlib import Path
import shutil
from types import SimpleNamespace
from typing import Any, Iterable

from historical_capture import read_hash_map
from historical_mixed_block_commitments import TARGET, compare_native, note_tree_args
from historical_mutation import Edit, build_lean, isolated_lean
from historical_nu7_evidence import _nsm_coefficient, _source_halving
from mixed_block_context import (ContextEvidence, IDS as CONTEXT_IDS, _Stage, _assert_continuation_session,
                                 _assert_session_note_jobs, _invocation, _open_stage, _probe, _raw, _snapshot_frames)
from mixed_block_reference import evaluate, expected_trace
from monetary_cases import model_deferred_recurrence
from observations import canonical_hash, identity, source_closure
from report_transport import array
from qualification import QualificationError, require, run_process, run_unittest_controls
from utxo_provenance_reference import read_original, replay_original
import orchard_action_context
import orchard_action_evidence

Json = dict[str, Any]
EMPTY_MODERN_ROOT = "2fd8e51a03d9bbe2dd809831b1497aeb68a6e37ddf707ced4aa2d8dff13529ae"

FAMILIES = frozenset({
    "cross-pool-mixed-source-inventory",
    "cross-pool-mixed-original-route",
    "cross-pool-mixed-native-positive",
    "cross-pool-mixed-state-association",
    "cross-pool-mixed-late-refusal-retry",
    "cross-pool-mixed-state-mutations",
    "cross-pool-mixed-exact-state-reference",
    "cross-pool-mixed-evidence-controls",
}) | orchard_action_evidence.FAMILIES | orchard_action_context.FAMILIES

# These are evidence identities, not a classification inferred from a verdict.
IDS = {
    "nu5_h34": "cross-pool-nu5-h34-v4-earlier-in-block-spend",
    "nu63_h420": "cross-pool-nu63-h420-ironwood-activation-disabled-spends",
    "nu63_h422": "cross-pool-nu63-h422-v5-v6-orchard",
    "nu63_h424": "cross-pool-nu63-h424-orchard-ironwood",
    "nu7_h480": "cross-pool-nu7-h480-empty-activation",
    "nu7_h481": "cross-pool-nu7-h481-v5-v6-orchard-retained-ironwood",
    "pool_refusal": "cross-pool-nu63-h424-ironwood-append-association-refusal",
    "pool_healthy": "cross-pool-nu63-h424-ironwood-append-association-healthy",
    "pool_followup": "cross-pool-nu63-h424-ironwood-append-association-followup",
    "pool_session": "cross-pool-nu63-h424-ironwood-append-association-retry",
    "installed_refusal": "cross-pool-nu63-h424-supplied-installed-total-refusal",
    "installed_healthy": "cross-pool-nu63-h424-supplied-installed-total-healthy",
    "installed_followup": "cross-pool-nu63-h424-supplied-installed-total-followup",
    "installed_session": "cross-pool-nu63-h424-supplied-installed-total-retry",
    "inventory_omission": "cross-pool-evidence-inventory-omission",
    "inventory_substitution": "cross-pool-evidence-inventory-same-count-substitution",
    "ironwood_mutation": "cross-pool-evidence-ironwood-contribution-mutation",
    "namespace_mutation": "cross-pool-evidence-namespace-association-mutation",
    "wrong_occurrence_context": "cross-pool-evidence-same-aggregate-wrong-script-occurrence",
    "synthetic_component": "cross-pool-evidence-synthetic-namespace-component",
    "sprout_anchor_payload": "cross-pool-evidence-sprout-anchor-payload-mutation",
    "sprout_anchor_positive": "cross-pool-evidence-sprout-anchor-exact-positive",
    "sprout_anchor_extra": "cross-pool-evidence-sprout-anchor-silent-extra-corruption",
    "dormant_namespace": "cross-pool-evidence-dormant-namespace-mutation",
    "snapshot_missing": "cross-pool-evidence-snapshot-missing-entry",
    "snapshot_duplicate": "cross-pool-evidence-snapshot-duplicate-entry",
    "snapshot_ill_typed": "cross-pool-evidence-snapshot-ill-typed-entry",
    "shared_accounting": "cross-pool-evidence-shared-accounting-mutation",
    "sprout_trace_parent": "cross-pool-evidence-sprout-trace-parent-anchor",
    "sprout_trace_local": "cross-pool-evidence-sprout-trace-transaction-local",
    "sprout_trace_job_anchors": "cross-pool-evidence-sprout-trace-unselected-job-anchor",
    "sprout_trace_cross_transaction": "cross-pool-evidence-sprout-trace-cross-transaction-reuse",
    "sprout_trace_frontier": "cross-pool-evidence-sprout-trace-wrong-input-frontier",
    "sprout_trace_order": "cross-pool-evidence-sprout-trace-reordered-occurrence",
}
_REQUIRED_SOURCE = {
    IDS["nu5_h34"]: ("configured-regtest-nu5", "nu5", "nu5_observation", 34, "genuine-native"),
    IDS["nu63_h420"]: ("configured-regtest-nu63", "nu63", "nu63_observation", 420, "accepted-configured-history"),
    IDS["nu63_h422"]: ("configured-regtest-nu63", "nu63", "nu63_observation", 422, "genuine-native"),
    IDS["nu63_h424"]: ("configured-regtest-nu63", "nu63", "nu63_observation", 424, "genuine-native"),
    IDS["nu7_h480"]: ("configured-regtest-nu7", "nu7", "nu7_observation", 480, "accepted-configured-history"),
    IDS["nu7_h481"]: ("configured-regtest-nu7", "nu7", "nu7_observation", 481, "genuine-native"),
}

_COMPILED_LABELS = {
    IDS["nu5_h34"]: CONTEXT_IDS["mixed"],
    IDS["nu63_h420"]: CONTEXT_IDS["nu63_activation"],
    IDS["nu63_h422"]: CONTEXT_IDS["nu63_mixed"],
    IDS["nu63_h424"]: CONTEXT_IDS["nu63_dual"],
    IDS["nu7_h481"]: CONTEXT_IDS["nu7_mixed"],
}


@dataclass(frozen=True)
class CrossPoolMixedEvidence:
    """Gate-shaped result; ``launches`` contains only this module's processes."""

    families: dict[str, int]
    cases: list[Json]
    artifacts: list[Json]
    launches: list[Json]
    action_stage: _Stage


def _strict(actual: object, expected: object, label: str) -> None:
    if type(actual) is not type(expected):
        raise QualificationError(f"{label}: type differs")
    if isinstance(expected, dict):
        require(set(actual) == set(expected), f"{label}: object keys differ")
        for key in expected:
            _strict(actual[key], expected[key], f"{label}.{key}")
    elif isinstance(expected, list):
        require(len(actual) == len(expected), f"{label}: list length differs")
        for index, (got, want) in enumerate(zip(actual, expected, strict=True)):
            _strict(got, want, f"{label}[{index}]")
    else:
        require(actual == expected, f"{label}: expected {expected!r}, got {actual!r}")


def _rows(path: Path, label: str) -> list[Json]:
    try:
        rows = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line]
    except (OSError, json.JSONDecodeError) as error:
        raise QualificationError(f"{label}: invalid JSONL: {error}") from error
    require(all(isinstance(row, dict) for row in rows), f"{label}: JSONL row is not an object")
    return rows


def _load(path: Path, label: str) -> Json:
    try:
        value = json.loads(path.read_bytes())
    except (OSError, json.JSONDecodeError) as error:
        raise QualificationError(f"{label}: invalid JSON: {error}") from error
    require(isinstance(value, dict), f"{label}: JSON value is not an object")
    return value


def _dump_lines(path: Path, values: Iterable[Json]) -> None:
    with path.open("x", encoding="utf-8") as out:
        for value in values:
            json.dump(value, out, sort_keys=True, separators=(",", ":"))
            out.write("\n")


def _display(raw: bytes) -> str:
    require(len(raw) == 32, "Hash32 width differs")
    return raw[::-1].hex()


def _pool_bundle(transaction: Json, name: str) -> Json | None:
    value = transaction.get(name)
    require(value is None or isinstance(value, dict), f"{name}: bundle is not an object")
    return value


def _bundle_balance(bundle: Json | None, label: str) -> int:
    if bundle is None:
        return 0
    value = bundle.get("valueBalance")
    require(type(value) is int, f"{label}: value balance is not an integer")
    return value


def _bundle_actions(bundle: Json | None, label: str) -> list[Json]:
    if bundle is None:
        return []
    actions = bundle.get("actions")
    require(isinstance(actions, list) and all(isinstance(row, dict) for row in actions),
            f"{label}: actions are not an object list")
    return actions


def _sum_money(values: Iterable[int], maximum: int, label: str) -> int:
    """The source's checked non-negative addition schedule, retaining each bound."""
    total = 0
    for value in reversed(tuple(values)):
        require(type(value) is int and 0 <= value <= maximum and 0 <= total <= maximum,
                f"{label}: unchecked money operand")
        total += value
        require(total <= maximum, f"{label}: checked intermediate exceeds maxMoney")
    return total


def _signed_subtract(left: int, right: int, maximum: int, label: str) -> int:
    require(type(left) is int and type(right) is int and -maximum <= left <= maximum and -maximum <= right <= maximum,
            f"{label}: signed operand is outside the source range")
    result = left - right
    require(-maximum <= result <= maximum, f"{label}: signed intermediate exceeds source range")
    return result


def _bundle_nullifier_roles(bundle: Json | None, label: str) -> tuple[list[str], list[str]]:
    actions = _bundle_actions(bundle, label)
    values = [row.get("nullifier") for row in actions]
    enabled = True if bundle is None else bundle.get("enableSpends", True)
    require(type(enabled) is bool, f"{label}: enableSpends is not a boolean")
    return values, [] if enabled else values

def _flow(transaction: Json, previous: list[Json], maximum: int, *, ordinal: int, format_: str) -> Json:
    inputs = transaction.get("inputs")
    outputs = transaction.get("outputs")
    joinsplits = transaction.get("joinSplits")
    require(isinstance(inputs, list) and isinstance(outputs, list) and isinstance(joinsplits, list),
            f"occurrence {ordinal}: transparent or Sprout projection is malformed")
    require(len(previous) == (0 if ordinal == 0 else len(inputs)),
            f"occurrence {ordinal}: resolved-input count differs")
    transparent_in = _sum_money((row["value"] for row in previous), maximum, f"occurrence {ordinal} inputs")
    transparent_out = _sum_money((row.get("value") for row in outputs), maximum, f"occurrence {ordinal} outputs")
    sprout_old = _sum_money((row.get("vpubOld") for row in joinsplits), maximum, f"occurrence {ordinal} Sprout old")
    sprout_new = _sum_money((row.get("vpubNew") for row in joinsplits), maximum, f"occurrence {ordinal} Sprout new")
    sapling = transaction.get("saplingBalance")
    require(type(sapling) is int and -maximum <= sapling <= maximum, f"occurrence {ordinal}: Sapling balance differs")
    orchard = _bundle_balance(_pool_bundle(transaction, "orchard"), f"occurrence {ordinal} Orchard")
    ironwood = _bundle_balance(_pool_bundle(transaction, "ironwood"), f"occurrence {ordinal} Ironwood")
    require(-maximum <= orchard <= maximum and -maximum <= ironwood <= maximum,
            f"occurrence {ordinal}: modern balance is outside source range")
    released = {"transparent": transparent_in, "sprout": sprout_new,
                "sapling": max(sapling, 0), "orchard": max(orchard, 0), "ironwood": max(ironwood, 0)}
    deposited = {"transparent": transparent_out, "sprout": sprout_old,
                 "sapling": max(-sapling, 0), "orchard": max(-orchard, 0), "ironwood": max(-ironwood, 0)}
    delta = {name: deposited[name] - released[name] for name in released}
    orchard_nullifiers, orchard_disabled = _bundle_nullifier_roles(_pool_bundle(transaction, "orchard"),
                                                                    f"occurrence {ordinal} Orchard")
    ironwood_nullifiers, ironwood_disabled = _bundle_nullifier_roles(_pool_bundle(transaction, "ironwood"),
                                                                      f"occurrence {ordinal} Ironwood")
    nullifiers = {
        "sprout": [value for split in joinsplits for value in split.get("nullifiers", ())],
        "sapling": [row.get("nullifier") for row in transaction.get("saplingSpends", ())],
        "orchard": orchard_nullifiers,
        "ironwood": ironwood_nullifiers,
    }
    commitments = {
        "sprout": 2 * len(joinsplits),
        "sapling": len(transaction.get("saplingCommitments", ())),
        "orchard": len(_bundle_actions(_pool_bundle(transaction, "orchard"), f"occurrence {ordinal} Orchard")),
        "ironwood": len(_bundle_actions(_pool_bundle(transaction, "ironwood"), f"occurrence {ordinal} Ironwood")),
    }
    named_nullifiers = [value for rows in [*nullifiers.values(), orchard_disabled, ironwood_disabled] for value in rows]
    require(all(isinstance(value, str) and len(value) == 64 for value in named_nullifiers),
            f"occurrence {ordinal}: named nullifier is malformed")
    return {"ordinal": ordinal, "format": format_, "released": released, "deposited": deposited,
            "delta": delta, "nullifiers": nullifiers,
            "disabledNullifiers": {"orchard": orchard_disabled, "ironwood": ironwood_disabled},
            "commitments": commitments, "sproutGross": {"vpubOld": sprout_old, "vpubNew": sprout_new}}


def _coinbase_stages(flow: Json, transaction: Json, maximum: int) -> Json:
    transparent = flow["deposited"]["transparent"]
    sapling = transaction["saplingBalance"]
    orchard = _bundle_balance(_pool_bundle(transaction, "orchard"), "coinbase Orchard")
    ironwood = _bundle_balance(_pool_bundle(transaction, "ironwood"), "coinbase Ironwood")
    after_sapling = _signed_subtract(transparent, sapling, maximum, "coinbase Sapling subtraction")
    after_orchard = _signed_subtract(after_sapling, orchard, maximum, "coinbase Orchard subtraction")
    claim = _signed_subtract(after_orchard, ironwood, maximum, "coinbase Ironwood subtraction")
    return {"transparentOutputs": transparent, "afterSapling": after_sapling,
            "afterOrchard": after_orchard, "claim": claim}


def _source_flows(raw: bytes, trace, height: int, maximum: int, label: str) -> tuple[Json, list[Json]]:
    """Read one original block and its *ordered* resolved outputs independently."""
    original = read_original(raw)
    reference = evaluate({"id": label, "job": 91_000 + height, "sourceHex": raw.hex(), "start": 0,
                          "limit": len(raw), "parentHistoryRoot": None})
    block = reference.get("block")
    occurrences = reference.get("occurrences")
    require(isinstance(block, dict) and isinstance(occurrences, list), f"{label}: source reference is incomplete")
    transactions = block.get("transactions")
    require(isinstance(transactions, list) and len(transactions) == len(original.transactions) == len(occurrences),
            f"{label}: occurrence inventory differs")
    flows = []
    for ordinal, (occurrence, transaction, original_tx) in enumerate(zip(occurrences, transactions, original.transactions,
                                                                            strict=True)):
        require(isinstance(occurrence, dict) and isinstance(transaction, dict), f"{label}: malformed occurrence")
        require(occurrence.get("ordinal") == ordinal and occurrence.get("format") == original_tx.format
                and transaction.get("hash") == original_tx.txid, f"{label}: original occurrence identity differs")
        require(original_tx.coinbase == (ordinal == 0), f"{label}: original coinbase occurrence differs")
        resolved = trace.contexts[height, ordinal]
        previous = [{"value": coin.output[0], "scriptPubKey": coin.output[1].hex()} for coin in resolved]
        origins = [{"originHeight": coin.origin[0], "originTransactionOrdinal": coin.origin[1],
                    "originOutputOrdinal": coin.origin[3], "originVersion": coin.origin_version,
                    "transactionId": coin.point[0]} for coin in resolved]
        flow = _flow(transaction, previous, maximum, ordinal=ordinal, format_=original_tx.format)
        flow["transactionId"] = original_tx.txid
        flow["previousOutputs"] = previous
        flow["previousOrigins"] = origins
        flows.append(flow)
    ordinary = flows[1:]
    for flow in ordinary:
        shielded_in = _sum_money((flow["released"][pool] for pool in ("sprout", "sapling", "orchard", "ironwood")),
                                 maximum, f"{label} occurrence {flow['ordinal']} shielded input")
        value_in = _sum_money((flow["released"]["transparent"], shielded_in), maximum,
                              f"{label} occurrence {flow['ordinal']} value input")
        value_out = _sum_money((flow["deposited"][pool] for pool in
                                ("transparent", "sprout", "sapling", "orchard", "ironwood")), maximum,
                               f"{label} occurrence {flow['ordinal']} value output")
        require(value_out <= value_in, f"{label}: occurrence {flow['ordinal']} has a negative fee")
        fee = value_in - value_out
        require(sum(flow["delta"].values()) == -fee,
                f"{label}: occurrence {flow['ordinal']} does not preserve signed fee composition")
        flow["fee"] = fee
        flow["feeStages"] = {"shieldedIn": shielded_in, "valueIn": value_in, "valueOut": value_out, "fee": fee}
    flows[0]["fee"] = None
    flows[0]["coinbaseStages"] = _coinbase_stages(flows[0], transactions[0], maximum)
    require(sum(sum(flow["delta"].values()) for flow in ordinary) == -sum(flow["fee"] for flow in ordinary),
            f"{label}: ordered ordinary fold lost the fee equation")
    return reference, flows


# Protocol.nextSnapshotFrame visits nonempty components in this order.
_SNAPSHOT_CORE_COMPONENTS = (
    "headers", "utxos", "sproutAnchors", "sproutNullifiers", "saplingAnchors", "saplingNullifiers",
    "historyPeaks", "prefix",
)
_SNAPSHOT_MODERN_COMPONENTS = {
    "orchard": ("orchardAnchors", "orchardNullifiers"),
    "ironwood": ("ironwoodAnchors", "ironwoodNullifiers"),
}
_ISSUED_COORDINATES = (
    "transparentValueBalance", "sproutValueBalance", "saplingValueBalance", "orchardValueBalance",
    "ironwoodValueBalance", "deferredValueBalance",
)

def _assert_receipts(receipts: tuple[Json, ...], reference: Json, flows: list[Json], before: Json, after: Json,
                     label: str) -> None:
    transactions = reference["block"]["transactions"]
    require(all(isinstance(row, dict) and row.get("ok") is True and row.get("code") == "ok"
                and isinstance(row.get("job"), dict) for row in receipts), f"{label}: native receipt failed")
    expected_common = {"height": after["height"], "parentHash": before["tip"],
                       "blockHash": reference["block"]["hash"], "rawSha256": reference["block"]["rawSha256"]}
    for receipt in receipts:
        job = receipt["job"]
        require(all(job.get(key) == value for key, value in expected_common.items()),
                f"{label}: native receipt is not associated with the accepted original")
    scripts = {row["job"].get("txIndex"): row for row in receipts if row["job"].get("kind") == 1}
    require(set(scripts) == set(range(len(transactions))), f"{label}: missing exact script contexts")
    for flow in flows:
        job = scripts[flow["ordinal"]]["job"]
        _strict(job.get("previousOutputs"), flow["previousOutputs"],
                f"{label}.occurrence-{flow['ordinal']}.ordered-previous-outputs")
    sprout_appends = [row for row in receipts if row["job"].get("kind") == 4]
    require(len(sprout_appends) == 1
            and sprout_appends[0]["job"].get("sproutFrontier") == before["sproutFrontier"]
            and sprout_appends[0].get("sproutRoot") == after["sproutRoot"]
            and sprout_appends[0].get("sproutFrontier") == after["sproutFrontier"],
            f"{label}: Sprout append receipt does not bind parent frontier and installed tree")
    for pool, verify, append in (("orchard", 11, 12), ("ironwood", 15, 16)):
        expected = [flow["ordinal"] for flow, transaction in zip(flows, transactions, strict=True)
                    if transaction.get(pool)]
        actual = [row["job"].get("txIndex") for row in receipts if row["job"].get("kind") == verify]
        require(actual == expected, f"{label}: {pool} native verification selected a different occurrence")
        appended = [row for row in receipts if row["job"].get("kind") == append]
        if after.get(pool + "Root") is None:
            require(not appended, f"{label}: inactive {pool} has an append receipt")
        else:
            require(len(appended) == 1 and appended[0].get(pool + "Root") == after[pool + "Root"]
                    and appended[0].get(pool + "Frontier") == after[pool + "Frontier"],
                    f"{label}: {pool} append receipt does not bind installed result")


def _challenge_script_occurrence(receipts: tuple[Json, ...], reference: Json, flows: list[Json],
                                 before: Json, after: Json) -> Json:
    """Keep the original block and aggregate unchanged; swap two resolution vectors."""
    identifier = IDS["wrong_occurrence_context"]
    poisoned = deepcopy(receipts)
    scripts = {row["job"]["txIndex"]: row["job"] for row in poisoned if row["job"]["kind"] == 1}
    earlier, later = scripts[1], scripts[2]
    require(earlier["previousOutputs"] != later["previousOutputs"] and later["previousOutputs"],
            f"{identifier}: original vectors do not distinguish the ordinals")
    earlier["previousOutputs"], later["previousOutputs"] = later["previousOutputs"], earlier["previousOutputs"]
    try:
        _assert_receipts(poisoned, reference, flows, before, after, identifier)
    except QualificationError as error:
        require(str(error).startswith(f"{identifier}.occurrence-1.ordered-previous-outputs:"),
                f"{identifier}: wrong occurrence did not reach the ordered witness: {error}")
        return {"id": identifier, "receiptLevel": "evidence-control", "outcome": "refused",
                "sourceRawSha256": reference["block"]["rawSha256"], "reassignedOrdinals": [1, 2],
                "unchangedFeeTotal": sum(flow["fee"] for flow in flows[1:]), "diagnostic": str(error), "executions": 1}
    raise QualificationError(f"{identifier}: comparator accepted the wrong original occurrence")


def _snapshot(frames: object, label: str, *, pool_effects: bool = False,
              canonical_pages: bool = False) -> tuple[Json, dict[str, list[Any]]]:
    require(array(frames) and len(frames) >= 2 and isinstance(frames[0], dict)
            and isinstance(frames[-1], dict), f"{label}: incomplete full snapshot")
    begin, end = frames[0], frames[-1]
    require(set(begin) == {"schemaVersion", "outcome", "state", "storedNsmValueBalance"}
            and type(begin["schemaVersion"]) is int and begin["schemaVersion"] == 2 and begin["outcome"] == "snapshot_begin"
            and isinstance(begin.get("state"), dict) and type(begin.get("storedNsmValueBalance")) is int
            and set(end) == {"schemaVersion", "outcome", "counts"}
            and type(end["schemaVersion"]) is int and end["schemaVersion"] == 2
            and end.get("outcome") == "snapshot_end" and isinstance(end.get("counts"), dict),
            f"{label}: snapshot envelope differs")
    state, counts = begin["state"], end["counts"]
    require(all(isinstance(name, str) and type(value) is int and value >= 0 for name, value in counts.items()),
            f"{label}: untyped component count")
    require(not (pool_effects or canonical_pages) or "inactiveComponents" in state,
            f"{label}: snapshot inactive-component contract is absent")
    inactive = state.get("inactiveComponents", [])
    require(isinstance(inactive, list) and all(isinstance(pool, str) and pool in _SNAPSHOT_MODERN_COMPONENTS
                                              for pool in inactive) and len(inactive) == len(set(inactive)),
            f"{label}: inactive component domain differs")
    expected = None
    if pool_effects or canonical_pages:
        expected = list(_SNAPSHOT_CORE_COMPONENTS)
        expected.extend(component for pool, components in _SNAPSHOT_MODERN_COMPONENTS.items()
                        if pool not in inactive for component in components)
        if not canonical_pages:
            require(counts.keys() == set(expected), f"{label}: snapshot component inventory differs")
    entries = _snapshot_pages(counts, islice(frames, 1, len(frames) - 1), label,
                              page_size=256 if canonical_pages else None,
                              component_order=expected if canonical_pages else None)
    return {**state, "storedNsmValueBalance": begin["storedNsmValueBalance"]}, entries


def _snapshot_pages(counts: dict[str, int], frames: Iterable[Json], label: str, *, page_size: int | None = None,
                    component_order: list[str] | None = None) -> dict[str, list[Any]]:
    if component_order is not None:
        require(counts.keys() == set(component_order), f"{label}: snapshot component inventory differs")
    entries: dict[str, list[Any]] = {name: [] for name in counts}
    ordinals: dict[str, int] = {}
    groups = []
    for page in frames:
        require(isinstance(page, dict) and set(page) == {"schemaVersion", "outcome", "component", "ordinal", "entries"}
                and type(page.get("schemaVersion")) is int and page["schemaVersion"] == 2
                and page.get("outcome") == "snapshot_page",
                f"{label}: non-page frame")
        name, ordinal, values = page["component"], page["ordinal"], page["entries"]
        require(isinstance(name, str) and name in counts and type(ordinal) is int
                and ordinal == ordinals.get(name, 0) and array(values) and values,
                f"{label}: page order or entries differ")
        if page_size is not None:
            require(len(values) == min(page_size, counts[name] - ordinal * page_size),
                    f"{label}: {name} has a missing or surplus page entry")
        if component_order is not None and (not groups or groups[-1] != name):
            groups.append(name)
        ordinals[name] = ordinal + 1
        entries[name].extend(values)
    for name, count in counts.items():
        require(len(entries[name]) == count, f"{label}: {name} snapshot count differs")
    if component_order is not None:
        # Distinguish an omitted component from reordered but complete pages.
        require(groups == [name for name in component_order if counts[name]],
                f"{label}: snapshot component order differs")
    return entries


def _hash32(value: object, label: str) -> str:
    require(isinstance(value, str) and len(value) == 64 and value == value.lower()
            and all(character in "0123456789abcdef" for character in value),
            f"{label}: Hash32 differs")
    return value


def _tree_state(entry: object, label: str) -> Json:
    require(isinstance(entry, dict) and set(entry) == {"root", "frontier", "leafCount"},
            f"{label}: TreeState shape differs")
    root, frontier, leaves = entry["root"], entry["frontier"], entry["leafCount"]
    _hash32(root, label + ".root")
    require(isinstance(frontier, str) and len(frontier) % 2 == 0
            and all(character in "0123456789abcdef" for character in frontier)
            and type(leaves) is int and leaves >= 0,
            f"{label}: TreeState payload differs")
    return {"root": root, "frontier": frontier, "leaves": leaves}


def _sprout_anchor_map(entries: list[Any], label: str) -> dict[str, Json]:
    mapping: dict[str, Json] = {}
    for ordinal, entry in enumerate(entries):
        tree = _tree_state(entry, f"{label}[{ordinal}]")
        require(tree["root"] not in mapping, f"{label}: duplicate Sprout anchor key")
        mapping[tree["root"]] = tree
    return mapping

def _assert_sprout_mapping(parent: dict[str, Json], installed: dict[str, Json], current: Json, label: str) -> None:
    expected = dict(parent)
    expected[current["root"]] = {
        "root": current["root"], "frontier": current["frontier"], "leaves": current["leaves"],
    }
    require(installed == expected, f"{label}: Sprout exact TreeState mapping differs")


def _hash_set(entries: list[Any], label: str, *, modern: bool) -> set[str]:
    if modern:
        try:
            mapping = read_hash_map(entries, label)
        except ValueError as error:
            raise QualificationError(str(error)) from error
        require(all(key == value for key, value in mapping.items()), f"{label}: stored inventory value differs")
        return set(mapping)
    values = [_hash32(value, f"{label}[{ordinal}]") for ordinal, value in enumerate(entries)]
    require(len(values) == len(set(values)), f"{label}: duplicate namespace key")
    return set(values)


def _pool_state(state: Json, pool: str, label: str) -> Json | None:
    inactive = state.get("inactiveComponents")
    require(isinstance(inactive, list) and set(inactive) <= {"orchard", "ironwood"},
            f"{label}: inactive component domain differs")
    if pool in {"orchard", "ironwood"} and pool in inactive:
        require(all(pool + field not in state for field in ("Root", "Frontier", "LeafCount", "ValueBalance")),
                f"{label}: dormant {pool} serialized state is not omitted")
        return None
    prefix = pool
    fields = ("Root", "Frontier", "LeafCount", "ValueBalance")
    values = {field: state.get(prefix + field) for field in fields}
    _hash32(values["Root"], f"{label}.{pool}Root")
    require(isinstance(values["Frontier"], str) and type(values["LeafCount"]) is int
            and values["LeafCount"] >= 0 and type(values["ValueBalance"]) is int,
            f"{label}: {pool} state is incomplete")
    return {"root": values["Root"], "frontier": values["Frontier"], "leaves": values["LeafCount"],
            "balance": values["ValueBalance"]}


def _selected_anchors(transaction: Json, pool: str, label: str) -> list[str]:
    if pool == "sapling":
        selected = [row.get("anchor") for row in transaction.get("saplingSpends", ())]
    else:
        bundle = _pool_bundle(transaction, pool)
        selected = [] if bundle is None else [bundle.get("anchor")]
    return [_hash32(anchor, f"{label}.{pool}") for anchor in selected]


def _source_subsidy(profile: Json, height: int, label: str) -> int:
    consensus = profile.get("consensus")
    require(isinstance(consensus, dict), f"{label}: profile consensus is absent")
    subsidy, activations = consensus.get("subsidy"), consensus.get("activations")
    require(isinstance(subsidy, dict) and isinstance(activations, dict), f"{label}: profile subsidy schedule is absent")
    required = ("maxSubsidy", "slowStartInterval", "preBlossomHalvingInterval", "postBlossomHalvingInterval")
    require(all(type(subsidy.get(field)) is int and subsidy[field] >= 0 for field in required)
            and type(activations.get("blossom")) is int,
            f"{label}: profile subsidy schedule is ill typed")
    shift, blossom = subsidy["slowStartInterval"] // 2, activations["blossom"]
    if height < shift:
        require(subsidy["slowStartInterval"] > 0, f"{label}: zero slow-start denominator")
        return subsidy["maxSubsidy"] // subsidy["slowStartInterval"] * height
    if height < subsidy["slowStartInterval"]:
        return subsidy["maxSubsidy"] // subsidy["slowStartInterval"] * (height + 1)
    if height < blossom:
        halving = (height - shift) // subsidy["preBlossomHalvingInterval"]
        base = subsidy["maxSubsidy"]
    else:
        nu7 = activations.get("nu7")
        require(subsidy["postBlossomHalvingInterval"] > 0, f"{label}: zero post-Blossom halving denominator")
        halving = (_source_halving(consensus, height) if type(nu7) is int else
                   (2 * (blossom - shift) + (height - blossom)) // subsidy["postBlossomHalvingInterval"])
        base = subsidy["maxSubsidy"] // 2
        if type(nu7) is int and height >= nu7:
            base //= 3
    return 0 if halving >= 64 else base // (2 ** halving)


def _logical_reserve(stored: int, height: int, activation: int | None, seed: int) -> int:
    return stored + seed if activation is not None and height == activation - 1 else stored

def _issued_coordinate(state: Json, field: str, profile: Json, label: str, *, dormant_transport_checked: bool) -> tuple[int, bool]:
    value = state.get(field)
    if value is not None:
        require(type(value) is int and value >= 0, f"{label}: issued coordinate {field} is ill typed")
        return value, False
    pool = {"orchardValueBalance": ("orchard", "nu5"), "ironwoodValueBalance": ("ironwood", "nu6_3")}.get(field)
    require(pool is not None, f"{label}: issued coordinate {field} is absent")
    name, activation_name = pool
    inactive = state.get("inactiveComponents")
    consensus = profile.get("consensus")
    activations = consensus.get("activations") if isinstance(consensus, dict) else None
    activation = activations.get(activation_name) if isinstance(activations, dict) else None
    require(dormant_transport_checked and isinstance(inactive, list) and name in inactive
            and (activation is None or type(activation) is int)
            and (activation is None or state.get("height") < activation)
            and all(name + suffix not in state for suffix in ("Root", "Frontier", "LeafCount", "ValueBalance")),
            f"{label}: dormant {name} issued projection is not justified by its state/profile transport contract")
    return 0, True


def _deferred_contribution(subsidy: Json, height: int, total_subsidy: int, exact_coinbase: bool,
                           label: str) -> int:
    streams = subsidy.get("fundingStreams")
    require(isinstance(streams, list), f"{label}: funding stream schedule is absent")
    contribution = 0
    for ordinal, stream in enumerate(streams):
        require(isinstance(stream, dict) and all(type(stream.get(field)) is int for field in
                ("id", "startHeight", "endHeight", "numerator", "denominator"))
                and stream["startHeight"] <= stream["endHeight"] and stream["numerator"] >= 0
                and stream["denominator"] > 0 and isinstance(stream.get("recipients"), list)
                and stream["recipients"], f"{label}: funding stream {ordinal} is ill typed")
        if not (exact_coinbase and stream["startHeight"] <= height < stream["endHeight"]):
            continue
        recipients = stream["recipients"]
        require(all(isinstance(recipient, dict) and isinstance(recipient.get("kind"), str)
                    for recipient in recipients), f"{label}: funding stream {ordinal} recipient is ill typed")
        if recipients[0]["kind"] == "deferred":
            require(len(recipients) == 1, f"{label}: deferred funding stream {ordinal} rotates unexpectedly")
            contribution += total_subsidy * stream["numerator"] // stream["denominator"]
    return contribution

def _assert_shared_accounting(profile: Json, flows: list[Json], before: Json, after: Json, label: str,
                              *, dormant_transport_checked: bool = False) -> Json:
    consensus = profile.get("consensus")
    require(isinstance(consensus, dict), f"{label}: shared accounting lacks consensus")
    subsidy, activations = consensus.get("subsidy"), consensus.get("activations")
    require(isinstance(subsidy, dict) and isinstance(activations, dict), f"{label}: shared accounting lacks schedule")
    height = after.get("height")
    require(type(height) is int and height == before.get("height", -1) + 1, f"{label}: shared height differs")
    fees = _sum_money((flow["fee"] for flow in flows[1:]), subsidy.get("maxMoney"), label + ".fees")
    nu6, nu61 = activations.get("nu6"), activations.get("nu6_1")
    require(nu6 is None or type(nu6) is int, f"{label}: NU6 activation is ill typed")
    require(nu61 is None or type(nu61) is int, f"{label}: NU6.1 activation is ill typed")
    exact_coinbase = type(nu6) is int and height >= nu6
    lockboxes = subsidy.get("lockboxDisbursements", [])
    require(isinstance(lockboxes, list) and all(isinstance(row, dict) and type(row.get("value")) is int
                and row["value"] >= 0 for row in lockboxes),
            f"{label}: lockbox disbursement is ill typed")

    parameters, activation = consensus.get("nu7"), activations.get("nu7")
    require(parameters is None or isinstance(parameters, dict), f"{label}: NU7 parameters are ill typed")
    require(activation is None or type(activation) is int, f"{label}: NU7 activation is ill typed")
    if parameters is None or activation is None:
        seed, reissuance, coefficient = 0, None, 0
    else:
        seed, reissuance = parameters.get("initialNsmValueBalance"), parameters.get("nsmReissuanceHeight")
        require(type(seed) is int and seed >= 0 and type(reissuance) is int and reissuance >= activation,
                f"{label}: NU7 reserve parameters differ")
        coefficient = _nsm_coefficient(consensus)
    stored_before, stored_after = before["storedNsmValueBalance"], after["storedNsmValueBalance"]
    require(type(stored_before) is int and type(stored_after) is int and stored_before >= 0 and stored_after >= 0,
            f"{label}: stored NSM reserve is ill typed")
    logical_before = _logical_reserve(stored_before, before["height"], activation, seed)
    logical_after = _logical_reserve(stored_after, height, activation, seed)
    require(before["nsmValueBalance"] == logical_before and after["nsmValueBalance"] == logical_after,
            f"{label}: logical/stored NSM reserve interpretation differs")
    if activation is None or height < activation:
        logical_parent, fee_contribution, additional, expected_stored = stored_before, 0, 0, 0
    else:
        logical_parent = seed if height == activation else stored_before
        fee_contribution = 6 * fees // 10
        additional = ((logical_parent * coefficient + 10_000_000_000 - 1) // 10_000_000_000
                      if reissuance is not None and height >= reissuance else 0)
        expected_stored = logical_parent - additional + fee_contribution
    require(stored_after == expected_stored, f"{label}: installed NSM reserve differs")
    scheduled = _source_subsidy(profile, height, label)
    total_subsidy = scheduled + additional
    contribution = _deferred_contribution(subsidy, height, total_subsidy, exact_coinbase, label)
    disbursement = sum(row["value"] for row in lockboxes) if exact_coinbase and nu61 == height else 0
    net = contribution - disbursement
    deferred = model_deferred_recurrence(before["deferredValueBalance"], [contribution], [disbursement])
    require(deferred["balances"] == [after["deferredValueBalance"]]
            and after["deferredValueBalance"] == before["deferredValueBalance"] + net,
            f"{label}: installed deferred C/L/delta differs")

    issued_before_coordinates = {
        field: _issued_coordinate(before, field, profile, label + ".before",
                                  dormant_transport_checked=dormant_transport_checked)
        for field in _ISSUED_COORDINATES
    }
    issued_after_coordinates = {
        field: _issued_coordinate(after, field, profile, label + ".after",
                                  dormant_transport_checked=dormant_transport_checked)
        for field in _ISSUED_COORDINATES
    }
    issued_before = sum(value for value, _ in issued_before_coordinates.values())
    issued_after = sum(value for value, _ in issued_after_coordinates.values())
    claim = flows[0].get("coinbaseStages", {}).get("claim")
    require(type(claim) is int, f"{label}: original coinbase claim is absent")
    miner_fees = fees - fee_contribution
    loss = total_subsidy + miner_fees - claim - net
    require(loss >= 0 and (nu6 is None or height < nu6 or loss == 0),
            f"{label}: original coinbase claim/loss differs")
    require(issued_after - issued_before == scheduled + additional - fee_contribution - loss,
            f"{label}: issued delta or reserve exclusion differs")
    return {
        "authority": "profile-consensus-and-original-byte-flow",
        "height": height,
        "fees": fees,
        "deferred": {"contribution": contribution, "disbursement": disbursement, "netChange": net,
                     "before": before["deferredValueBalance"], "after": after["deferredValueBalance"]},
        "nsm": {"seed": seed, "storedBefore": stored_before, "logicalBefore": logical_before,
                "logicalParent": logical_parent, "feeContribution": fee_contribution,
                "additionalSubsidy": additional, "storedAfter": stored_after, "logicalAfter": logical_after},
        "issued": {
            "before": issued_before, "after": issued_after, "delta": issued_after - issued_before,
            "loss": loss, "reserveExcluded": "nsmValueBalance" not in _ISSUED_COORDINATES,
            "beforeCoordinates": {field: value for field, (value, _) in issued_before_coordinates.items()},
            "afterCoordinates": {field: value for field, (value, _) in issued_after_coordinates.items()},
            "dormantZero": {
                "before": [field for field, (_, dormant) in issued_before_coordinates.items() if dormant],
                "after": [field for field, (_, dormant) in issued_after_coordinates.items() if dormant],
            },
        },
    }


def _assert_pool_effects(reference: Json, flows: list[Json], before_frames: list[Json], after_frames: list[Json],
                         profile: Json, label: str) -> Json:
    before, before_entries = _snapshot(before_frames, label + ".before", pool_effects=True)
    after, after_entries = _snapshot(after_frames, label + ".after", pool_effects=True)
    require(after["height"] == before["height"] + 1, f"{label}: state height did not advance once")
    transactions = reference["block"]["transactions"]
    dormant: dict[str, str] = {}
    for pool in ("sprout", "sapling", "orchard", "ironwood"):
        old, new = _pool_state(before, pool, label + ".before"), _pool_state(after, pool, label + ".after")
        delta = sum(flow["delta"][pool] for flow in flows)
        leaves = sum(flow["commitments"][pool] for flow in flows)
        expected_nullifiers = [value for flow in flows for value in flow["nullifiers"][pool]]
        require(len(expected_nullifiers) == len(set(expected_nullifiers)),
                f"{label}: duplicate {pool} nullifier escaped its selected namespace")
        names = (pool + "Anchors", pool + "Nullifiers")
        modern = pool in _SNAPSHOT_MODERN_COMPONENTS
        if old is None:
            require(all(name not in before_entries for name in names), f"{label}: dormant {pool} parent transport differs")
            before_nullifiers: set[str] = set()
            before_anchors: dict[str, Json] | set[str] = {} if pool == "sprout" else set()
            if new is None:
                require(all(name not in after_entries for name in names), f"{label}: dormant {pool} child transport differs")
                after_nullifiers: set[str] = set()
                after_anchors: dict[str, Json] | set[str] = {} if pool == "sprout" else set()
            else:
                require(all(name in after_entries for name in names), f"{label}: activated {pool} child transport differs")
                after_nullifiers = _hash_set(after_entries[pool + "Nullifiers"], label + f".after.{pool}.nullifiers",
                                             modern=modern)
                after_anchors = (_sprout_anchor_map(after_entries["sproutAnchors"], label + ".after.sprout.anchors")
                                 if pool == "sprout" else
                                 _hash_set(after_entries[pool + "Anchors"], label + f".after.{pool}.anchors",
                                           modern=modern))
        else:
            require(new is not None and all(name in before_entries and name in after_entries for name in names),
                    f"{label}: active {pool} transport boundary differs")
            before_nullifiers = _hash_set(before_entries[pool + "Nullifiers"], label + f".before.{pool}.nullifiers",
                                          modern=modern)
            after_nullifiers = _hash_set(after_entries[pool + "Nullifiers"], label + f".after.{pool}.nullifiers",
                                         modern=modern)
            before_anchors = (_sprout_anchor_map(before_entries["sproutAnchors"], label + ".before.sprout.anchors")
                              if pool == "sprout" else
                              _hash_set(before_entries[pool + "Anchors"], label + f".before.{pool}.anchors",
                                        modern=modern))
            after_anchors = (_sprout_anchor_map(after_entries["sproutAnchors"], label + ".after.sprout.anchors")
                             if pool == "sprout" else
                             _hash_set(after_entries[pool + "Anchors"], label + f".after.{pool}.anchors",
                                       modern=modern))
        if old is None:
            require(pool in {"orchard", "ironwood"} and not before_nullifiers and not before_anchors,
                    f"{label}: dormant {pool} parent has an unexpected namespace")
            if new is None:
                require(delta == leaves == 0 and not expected_nullifiers and after_nullifiers == before_nullifiers
                        and after_anchors == before_anchors, f"{label}: dormant {pool} changed")
                dormant[pool] = (
                    f"StateInvariant.{pool}Inactive plus Source{pool.title()}InstalledSlice.dormant"
                )
                continue
            old = {"balance": 0, "leaves": 0, "root": EMPTY_MODERN_ROOT, "frontier": "00"}
            before_anchors = {EMPTY_MODERN_ROOT}
            dormant[pool] = f"StateInvariant.{pool}Inactive -> emptyOrchardState activation base"
        require(new is not None and new["balance"] == old["balance"] + delta
                and new["leaves"] == old["leaves"] + leaves,
                f"{label}: {pool} balance or commitment count differs")
        if leaves == 0:
            require(new["root"] == old["root"] and new["frontier"] == old["frontier"],
                    f"{label}: empty {pool} append changed its tree")
        require(after_nullifiers == before_nullifiers | set(expected_nullifiers)
                and after_nullifiers - before_nullifiers == set(expected_nullifiers),
                f"{label}: {pool} named nullifier insertion differs")
        if pool == "sprout":
            _assert_sprout_mapping(before_anchors, after_anchors, new, label)
        else:
            require(after_anchors == before_anchors | {new["root"]}, f"{label}: {pool} anchor insertion differs")
            require(all(anchor in before_anchors for transaction in transactions
                        for anchor in _selected_anchors(transaction, pool, label)),
                    f"{label}: {pool} selected an anchor outside its parent namespace")
    for field in ("transparentValueBalance", "sproutValueBalance", "saplingValueBalance", "deferredValueBalance",
                  "nsmValueBalance", "storedNsmValueBalance", "height", "tip", "history"):
        require(field in before and field in after, f"{label}: shared coordinate {field} is absent")
    transparent = sum(flow["delta"]["transparent"] for flow in flows)
    require(after["transparentValueBalance"] == before["transparentValueBalance"] + transparent,
            f"{label}: installed transparent balance differs")
    shared = _assert_shared_accounting(profile, flows, before, after, label, dormant_transport_checked=True)
    return {"before": before, "after": after, "beforeEntries": before_entries, "afterEntries": after_entries,
            "dormant": dormant, "sharedAccounting": shared}

def _assert_sprout_trace(reference: Json, parent_entries: list[Any], receipts: tuple[Json, ...], label: str) -> Json:
    transactions = reference.get("block", {}).get("transactions")
    require(isinstance(transactions, list) and all(isinstance(transaction, dict) for transaction in transactions),
            f"{label}: source transaction trace differs")
    expected = []
    for tx_index, transaction in enumerate(transactions):
        join_splits = transaction.get("joinSplits", [])
        require(isinstance(join_splits, list), f"{label}: source JoinSplit inventory differs")
        for join_split_index, join_split in enumerate(join_splits):
            coordinate = f"{label}.source[{tx_index}][{join_split_index}]"
            require(isinstance(join_split, dict), f"{coordinate}: source JoinSplit shape differs")
            anchor = _hash32(join_split.get("anchor"), coordinate + ".anchor")
            expected.append((tx_index, join_split_index, anchor))
    trace_receipts = [receipt for receipt in receipts
                      if receipt.get("job", {}).get("kind") == 8]
    if not expected:
        require(not trace_receipts, f"{label}: empty Sprout route has a trace receipt")
        return {"mode": "selected-original-empty-route", "joinSplitCount": 0, "traceCount": 0, "steps": []}
    require(len(trace_receipts) == 1 and isinstance(trace_receipts[0].get("anchorTrace"), list),
            f"{label}: missing exact Sprout trace receipt")
    trace = trace_receipts[0]["anchorTrace"]
    require(len(trace) == len(expected), f"{label}: Sprout trace length differs")
    parent = _sprout_anchor_map(parent_entries, label + ".parent-anchors")
    job_trees = trace_receipts[0].get("job", {}).get("sproutAnchorTrees")
    # Only original referenced parent roots are sent, once each in encounter
    # order. Other retained entries still matter to the full state mapping.
    selected = dict.fromkeys(anchor for _, _, anchor in expected if anchor in parent)
    _strict(job_trees, [{"root": root, "frontier": parent[root]["frontier"]} for root in selected],
            label + ".trace-job.selected-parent-anchors")
    intermediates: dict[str, Json] = {}
    steps = []
    current_transaction: int | None = None
    for ordinal, ((tx_index, join_split_index, anchor), row) in enumerate(zip(expected, trace, strict=True)):
        if current_transaction != tx_index:
            current_transaction, intermediates = tx_index, {}
        require(isinstance(row, dict) and set(row) == {
            "txIndex", "joinSplitIndex", "inputRoot", "inputFrontier", "outputRoot", "outputFrontier",
        }, f"{label}.trace[{ordinal}]: trace shape differs")
        input_root = _hash32(row["inputRoot"], f"{label}.trace[{ordinal}].inputRoot")
        require(type(row["txIndex"]) is int and type(row["joinSplitIndex"]) is int
                and (row["txIndex"], row["joinSplitIndex"], input_root) == (tx_index, join_split_index, anchor),
                f"{label}.trace[{ordinal}]: transaction, JoinSplit, or input-root binding differs")
        input_tree = intermediates.get(input_root, parent.get(input_root))
        require(input_tree is not None, f"{label}.trace[{ordinal}]: input root is outside parent and transaction-local maps")
        require(input_tree["frontier"] == row["inputFrontier"],
                f"{label}.trace[{ordinal}]: input frontier differs")
        output = _tree_state({"root": row["outputRoot"], "frontier": row["outputFrontier"],
                              "leafCount": input_tree["leaves"] + 2}, f"{label}.trace[{ordinal}].output")
        intermediates[output["root"]] = output
        steps.append({**row, "inputLeafCount": input_tree["leaves"], "outputLeafCount": output["leaves"]})
    return {"mode": "receipt-bound-transaction-local", "joinSplitCount": len(expected), "traceCount": len(trace),
            "steps": steps}


def _assert_trace_refused(reference: Json, parent: list[Any], receipts: tuple[Json, ...], identifier: str,
                          diagnostic: str) -> Json:
    try:
        _assert_sprout_trace(reference, parent, receipts, identifier)
    except QualificationError as error:
        require(diagnostic in str(error), f"{identifier}: trace mutation reached the wrong comparison: {error}")
        return {"id": identifier, "outcome": "refused", "diagnostic": str(error), "executions": 1}
    raise QualificationError(f"{identifier}: transaction-local Sprout trace mutation survived")


def _sprout_trace_controls() -> list[Json]:
    a, b, c = ("11" * 32, "22" * 32, "33" * 32)
    unused = {"root": "55" * 32, "frontier": "dd"}
    parent = [{"root": a, "frontier": "aa", "leafCount": 4}, {**unused, "leafCount": 2}]
    parent_only = {
        "block": {"transactions": [{"joinSplits": [{"anchor": a}]}]},
    }
    parent_receipts = ({"job": {"kind": 8, "sproutAnchorTrees": [{"root": a, "frontier": "aa"}]}, "anchorTrace": [{
        "txIndex": 0, "joinSplitIndex": 0, "inputRoot": a, "inputFrontier": "aa",
        "outputRoot": b, "outputFrontier": "bb",
    }]},)
    local = {
        "block": {"transactions": [{"joinSplits": [{"anchor": a}, {"anchor": b}]}]},
    }
    local_receipts = ({"job": {"kind": 8, "sproutAnchorTrees": [{"root": a, "frontier": "aa"}]}, "anchorTrace": [
        {"txIndex": 0, "joinSplitIndex": 0, "inputRoot": a, "inputFrontier": "aa",
         "outputRoot": b, "outputFrontier": "bb"},
        {"txIndex": 0, "joinSplitIndex": 1, "inputRoot": b, "inputFrontier": "bb",
         "outputRoot": c, "outputFrontier": "cc"},
    ]},)
    parent_trace = _assert_sprout_trace(parent_only, parent, parent_receipts, IDS["sprout_trace_parent"])
    local_trace = _assert_sprout_trace(local, parent, local_receipts, IDS["sprout_trace_local"])
    require([(step["inputLeafCount"], step["outputLeafCount"]) for step in parent_trace["steps"]] == [(4, 6)],
            "Sprout parent-anchor component lost its positive")
    require([(step["inputLeafCount"], step["outputLeafCount"]) for step in local_trace["steps"]] == [(4, 6), (6, 8)],
            "Sprout same-transaction component lost leaf-count evolution")
    unselected = deepcopy(local_receipts)
    unselected[0]["job"]["sproutAnchorTrees"].append(unused)
    cross_transaction = deepcopy(local)
    cross_transaction["block"]["transactions"] = [{"joinSplits": [{"anchor": a}]}, {"joinSplits": [{"anchor": b}]}]
    cross_receipts = deepcopy(local_receipts)
    cross_receipts[0]["anchorTrace"][1]["txIndex"] = 1
    cross_receipts[0]["anchorTrace"][1]["joinSplitIndex"] = 0
    wrong_frontier = deepcopy(local_receipts)
    wrong_frontier[0]["anchorTrace"][1]["inputFrontier"] = "dd"
    reordered = deepcopy(local_receipts)
    reordered[0]["anchorTrace"].reverse()
    return [
        {"id": IDS["sprout_trace_parent"], "outcome": "accepted", "trace": parent_trace, "executions": 1},
        {"id": IDS["sprout_trace_local"], "outcome": "accepted", "trace": local_trace, "executions": 1},
        _assert_trace_refused(local, parent, tuple(unselected), IDS["sprout_trace_job_anchors"],
                              "trace-job.selected-parent-anchors"),
        _assert_trace_refused(cross_transaction, parent, tuple(cross_receipts), IDS["sprout_trace_cross_transaction"],
                              "input root is outside parent and transaction-local maps"),
        _assert_trace_refused(local, parent, tuple(wrong_frontier), IDS["sprout_trace_frontier"], "input frontier"),
        _assert_trace_refused(local, parent, tuple(reordered), IDS["sprout_trace_order"],
                              "transaction, JoinSplit, or input-root binding"),
    ]

def _refused_exact_control(identifier: str, action, diagnostic: str) -> Json:
    try:
        action()
    except QualificationError as error:
        require(diagnostic in str(error), f"{identifier}: wrong exact-state diagnostic: {error}")
        return {"id": identifier, "outcome": "refused", "diagnostic": str(error), "executions": 1}
    raise QualificationError(f"{identifier}: exact-state mutation survived")


def _control_snapshot(entries: list[Any] | None = None) -> list[Json]:
    components = {name: [] for name in _SNAPSHOT_CORE_COMPONENTS}
    components["sproutAnchors"] = [] if entries is None else entries
    frames: list[Json] = [{
        "schemaVersion": 2, "outcome": "snapshot_begin", "storedNsmValueBalance": 0,
        "state": {"inactiveComponents": ["orchard", "ironwood"]},
    }]
    for name in sorted(components):
        if components[name]:
            frames.append({"schemaVersion": 2, "outcome": "snapshot_page", "component": name,
                           "ordinal": 0, "entries": components[name]})
    frames.append({"schemaVersion": 2, "outcome": "snapshot_end",
                   "counts": {name: len(values) for name, values in components.items()}})
    return frames


def _exact_state_reference_controls(stages: dict[str, Any], source_rows: list[Json]) -> list[Json]:
    a, b, c = ("44" * 32, "55" * 32, "66" * 32)
    parent = _sprout_anchor_map([{"root": a, "frontier": "aa", "leafCount": 4}], "exact-parent")
    installed = _sprout_anchor_map([
        {"root": a, "frontier": "aa", "leafCount": 4},
        {"root": b, "frontier": "bb", "leafCount": 6},
    ], "exact-installed")
    current = {"root": b, "frontier": "bb", "leaves": 6}
    _assert_sprout_mapping(parent, installed, current, "exact-positive")
    payload = deepcopy(installed)
    payload[a]["leaves"] = 5
    extra = deepcopy(installed)
    extra[c] = {"root": c, "frontier": "cc", "leaves": 8}
    missing = _control_snapshot()
    missing[-1]["counts"]["sproutAnchors"] = 1
    duplicate = [
        {"root": a, "frontier": "aa", "leafCount": 4},
        {"root": a, "frontier": "bb", "leafCount": 4},
    ]
    ill_typed = [{"root": a, "frontier": "aa", "leafCount": True}]
    dormant = _control_snapshot()
    _snapshot(dormant, "dormant-positive", pool_effects=True)
    dormant_corrupt = deepcopy(dormant)
    dormant_corrupt[-1]["counts"]["orchardAnchors"] = 0
    source = next(row for row in source_rows if row["id"] == IDS["nu7_h480"])
    stage = stages[source["lane"]]
    before, _ = _snapshot(_snapshot_frames(stage, source["height"] - 1, "shared-control-before"),
                          "shared-control-before", pool_effects=True)
    after, _ = _snapshot(_snapshot_frames(stage, source["height"], "shared-control-after"),
                         "shared-control-after", pool_effects=True)
    poisoned_after = deepcopy(after)
    # Keep logical and stored projections coherent so the independent
    # installation check, not the representation check, must reject.
    poisoned_after["storedNsmValueBalance"] += 1
    poisoned_after["nsmValueBalance"] += 1
    return [
        {"id": IDS["sprout_anchor_positive"], "outcome": "accepted", "executions": 1},
        _refused_exact_control(IDS["sprout_anchor_payload"],
                               lambda: _assert_sprout_mapping(parent, payload, current, IDS["sprout_anchor_payload"]),
                               "Sprout exact TreeState mapping"),
        _refused_exact_control(IDS["sprout_anchor_extra"],
                               lambda: _assert_sprout_mapping(parent, extra, current, IDS["sprout_anchor_extra"]),
                               "Sprout exact TreeState mapping"),
        _refused_exact_control(IDS["snapshot_missing"],
                               lambda: _snapshot(missing, IDS["snapshot_missing"], pool_effects=True),
                               "sproutAnchors snapshot count"),
        _refused_exact_control(IDS["snapshot_duplicate"],
                               lambda: _sprout_anchor_map(duplicate, IDS["snapshot_duplicate"]),
                               "duplicate Sprout anchor key"),
        _refused_exact_control(IDS["snapshot_ill_typed"],
                               lambda: _sprout_anchor_map(ill_typed, IDS["snapshot_ill_typed"]),
                               "TreeState payload"),
        _refused_exact_control(IDS["dormant_namespace"],
                               lambda: _snapshot(dormant_corrupt, IDS["dormant_namespace"], pool_effects=True),
                               "component inventory"),
        _refused_exact_control(IDS["shared_accounting"],
                               lambda: _assert_shared_accounting(stage.profile, source["flows"], before,
                                                                  poisoned_after, IDS["shared_accounting"]),
                               "installed NSM reserve"),
    ]


def _context_launch(context: ContextEvidence, label: str) -> Json:
    matches = [row for row in context.launches if row.get("label") == label]
    require(len(matches) == 1, f"{label}: missing or duplicate retained context launch")
    launch = matches[0]
    require(launch.get("exitCode") == 0 and launch.get("timedOut") is False,
            f"{label}: retained context did not complete")
    return launch


def _compiled_response(output: Path, context: ContextEvidence, label: str) -> Json:
    launch = _context_launch(context, label)
    stdout = output / f"{label}.stdout.log"
    require(launch.get("stdout") == identity(stdout), f"{label}: compiled stdout identity differs")
    observed, = _rows(stdout, label + ".stdout")
    stored = _load(output / f"{label}.response.json", label + ".response")
    _strict(stored, observed, label + ".stored-response")
    require(observed.get("provider") == "lean-staged" and observed.get("status") == "ok"
            and observed.get("scope") == "completion" and observed.get("request", {}).get("id") == label,
            f"{label}: missing actual compiled completion")
    return observed


def _compiled_followup(output: Path, context: ContextEvidence) -> Json:
    """The genuine H425 observation is the third frame of the retained process."""
    label = CONTEXT_IDS["v6_continuation"]
    launch = _context_launch(context, label)
    stdout = output / f"{label}.stdout.log"
    require(launch.get("stdout") == identity(stdout), f"{label}: continuation stdout identity differs")
    responses = _rows(stdout, label + ".stdout")
    expected_ids = tuple(CONTEXT_IDS[key] for key in ("v6_poison", "v6_healthy", "v6_followup"))
    _strict(launch.get("requestIds"), list(expected_ids), label + ".launched-requests")
    _assert_continuation_session(responses, expected_ids)
    _strict(_rows(output / f"{label}.response.jsonl", label + ".response"), responses, label + ".stored-response")
    return responses[2]


def _native_response(output: Path, context: ContextEvidence, label: str) -> Json:
    native_label = label + "-zebra"
    launch = _context_launch(context, native_label)
    stdout = output / f"{native_label}.stdout.log"
    require(launch.get("stdout") == identity(stdout), f"{native_label}: native stdout identity differs")
    observed, = _rows(stdout, native_label + ".stdout")
    stored = _load(output / f"{native_label}.response.json", native_label + ".response")
    _strict(stored, observed, native_label + ".stored-response")
    require(observed.get("status") == "ok" and observed.get("request", {}).get("id") == label,
            f"{native_label}: missing genuine native projection")
    return observed


def _assert_route(output: Path, context: ContextEvidence, stage, height: int, case_id: str, level: str) -> Json:
    raw = _raw(stage.corpus, stage.index[height], case_id)
    consensus = stage.profile["consensus"]
    trace = replay_original((_raw(stage.corpus, stage.index[index], f"{case_id} H{index}")
                             for index in range(height + 1)),
                            genesis=bytes.fromhex(consensus["genesis"]["rawHex"]),
                            maturity=consensus["subsidy"]["coinbaseMaturity"],
                            max_money=consensus["subsidy"]["maxMoney"])
    reference, flows = _source_flows(raw, trace, height, consensus["subsidy"]["maxMoney"], case_id)
    require(reference["block"]["rawSha256"] == stage.index[height]["rawSha256"]
            and reference["block"]["hash"] == stage.index[height]["blockHash"],
            f"{case_id}: parsed original does not bind selected corpus occurrence")
    before_frames = _snapshot_frames(stage, height - 1, case_id + ".parent")
    after_frames = _snapshot_frames(stage, height, case_id + ".next")
    state = _assert_pool_effects(reference, flows, before_frames, after_frames, stage.profile, case_id)
    receipts = stage.transitions[height][3].get("receipts")
    require(isinstance(receipts, list), f"{case_id}: accepted native receipt list is absent")
    _assert_receipts(tuple(receipts), reference, flows, state["before"], state["after"], case_id)
    sprout_trace = _assert_sprout_trace(reference, state["beforeEntries"]["sproutAnchors"], tuple(receipts), case_id)
    row = {"id": case_id, "height": height, "lane": stage.lane, "receiptLevel": level,
           "sourceRawSha256": reference["block"]["rawSha256"], "flows": flows,
           "feeTotal": sum(flow["fee"] for flow in flows[1:]), "sproutTrace": sprout_trace,
           "sharedAccounting": state["sharedAccounting"], "dormantContracts": state["dormant"],
           "lifecycle": {"beforeInactiveComponents": state["before"]["inactiveComponents"],
                         "afterInactiveComponents": state["after"]["inactiveComponents"],
                         "beforeHistory": state["before"]["history"], "afterHistory": state["after"]["history"]},
           "shared": {field: {"before": state["before"][field], "after": state["after"][field]}
                      for field in ("transparentValueBalance", "deferredValueBalance", "nsmValueBalance",
                                    "storedNsmValueBalance", "history")},
           "poolState": {pool: {
               side: _pool_state(state[side], pool, case_id) for side in ("before", "after")}
               for pool in ("sprout", "sapling", "orchard", "ironwood")},
           "fullSnapshots": {"parent": canonical_hash(before_frames), "installed": canonical_hash(after_frames)},
           "executions": 1}
    if case_id == IDS["nu5_h34"]:
        row["occurrenceControl"] = _challenge_script_occurrence(tuple(receipts), reference, flows,
                                                                state["before"], state["after"])
    if level == "genuine-native":
        label = _COMPILED_LABELS[case_id]
        compiled = _compiled_response(output, context, label)
        native = _native_response(output, context, label)
        request = compiled["request"]
        require(bytes.fromhex(request["sourceHex"]) == raw and request.get("parentHistoryRoot") is None,
                f"{case_id}: compiled route imported a source or parent")
        derived = {**request, "parentHistoryRoot": compiled["before"]["historyRoot"]}
        expected = evaluate(derived)
        for field in ("block", "transactionRoot", "authorizationRoot", "combined"):
            _strict(compiled.get(field), expected["combinedCommitment"] if field == "combined" else expected[field],
                    f"{case_id}.compiled.{field}")
        _strict(compiled.get("trace"), expected_trace(derived), case_id + ".compiled-trace")
        _strict(compiled.get("nextSnapshot"), after_frames, case_id + ".compiled-installed-state")
        _strict(compiled.get("beforeSnapshot"), before_frames, case_id + ".compiled-parent-state")
        compare_native({**expected, "request": derived, "status": "ok",
                        "combined": expected["combinedCommitment"]}, native)
        row["compiledRoute"] = label
        row["nativeProjection"] = label + "-zebra"
    return row


def _assert_case_inventory(rows: list[Json]) -> None:
    ids = [row.get("id") for row in rows]
    require(set(ids) == set(_REQUIRED_SOURCE) and len(ids) == len(set(ids)),
            "cross-pool evidence omitted, duplicated, or substituted a required source case")
    for row in rows:
        lane, _, _, height, level = _REQUIRED_SOURCE[row["id"]]
        require(row.get("lane") == lane and row.get("height") == height and row.get("receiptLevel") == level,
                f"{row['id']}: source case coordinate differs")


def _assert_selection_witnesses(rows: list[Json]) -> None:
    by_id = {row["id"]: row for row in rows}
    h34 = by_id[IDS["nu5_h34"]]["flows"]
    same_block = [flow for flow in h34 if flow["ordinal"] == 2 and flow["format"] == "v4"
                  and flow["previousOutputs"] and isinstance(flow.get("previousOrigins"), list)]
    require(any(any(origin.get("originHeight") == 34 and origin.get("originTransactionOrdinal") == 1
                    and origin.get("originVersion") == 5 for origin in flow["previousOrigins"])
                for flow in same_block),
            "NU5 H34 lacks the required V4 same-block V5 resolved previous output")
    h422 = by_id[IDS["nu63_h422"]]["flows"]
    require({flow["format"] for flow in h422} == {"v5", "v6"}
            and any(flow["commitments"]["orchard"] for flow in h422),
            "NU6.3 H422 lacks distinct V5/V6 Orchard material")
    h424 = by_id[IDS["nu63_h424"]]
    mixed = [flow for flow in h424["flows"] if flow["commitments"]["orchard"] and flow["commitments"]["ironwood"]]
    require(len(mixed) == 1 and mixed[0]["commitments"] == {"sprout": 0, "sapling": 0, "orchard": 2, "ironwood": 1}
            and mixed[0]["delta"]["orchard"] < 0 < mixed[0]["delta"]["ironwood"] and h424["feeTotal"] == 10_000,
            "NU6.3 H424 does not distinguish Orchard from Ironwood with its exact fee")
    h420 = by_id[IDS["nu63_h420"]]
    h420_lifecycle = h420["lifecycle"]
    require("ironwood" in h420_lifecycle["beforeInactiveComponents"]
            and "ironwood" not in h420_lifecycle["afterInactiveComponents"]
            and any(flow["disabledNullifiers"]["ironwood"] for flow in h420["flows"]),
            "NU6.3 H420 lacks the required Ironwood activation with a disabled-spend action")
    h480 = by_id[IDS["nu7_h480"]]
    before_history, after_history = h480["lifecycle"]["beforeHistory"], h480["lifecycle"]["afterHistory"]
    require(len(h480["flows"]) == 1 and all(not values for flow in h480["flows"] for values in flow["nullifiers"].values())
            and before_history["branchId"] != after_history["branchId"] and after_history["leafCount"] == 1,
            "NU7 H480 lacks the required coinbase-only activation/reset witness")
    h481 = by_id[IDS["nu7_h481"]]
    require({flow["format"] for flow in h481["flows"]} == {"v5", "v6"}
            and sum(flow["commitments"]["orchard"] for flow in h481["flows"]) == 2
            and all(not flow["commitments"]["ironwood"] for flow in h481["flows"])
            and h481["feeTotal"] == 1,
            "NU7 H481 lacks the V5/V6 Orchard effects and the unchanged Ironwood slice")
    for row in rows:
        _strict(row.get("sproutTrace"), {
            "mode": "selected-original-empty-route", "joinSplitCount": 0, "traceCount": 0, "steps": [],
        }, f"{row['id']}.sprout-trace-domain")
    require(all(row.get("sharedAccounting", {}).get("authority") == "profile-consensus-and-original-byte-flow"
                and row["sharedAccounting"].get("deferred", {}).get("contribution") == 0
                and row["sharedAccounting"].get("deferred", {}).get("disbursement") == 0
                and row["sharedAccounting"].get("issued", {}).get("reserveExcluded") is True
                for row in rows),
            "selected routes lack independent C/L/delta, reserve, and issued-reference binding")

def _assert_synthetic_namespace_component(component: Json) -> None:
    """Check synthetic-only equal bytes without collapsing pool namespaces."""
    require(component.get("provenance") == "synthetic-source-component"
            and set(component) == {"provenance", "orchard", "ironwood"},
            "synthetic component is not explicitly labeled")
    selected: dict[str, set[str]] = {}
    for pool in ("orchard", "ironwood"):
        row = component[pool]
        require(isinstance(row, dict) and set(row) == {"balance", "anchor", "parentAnchors", "nullifiers", "enabled"},
                f"synthetic {pool}: shape differs")
        nullifiers, anchors = row["nullifiers"], row["parentAnchors"]
        require(row["balance"] == 0 and row["enabled"] is False and isinstance(row["anchor"], str)
                and isinstance(anchors, list) and row["anchor"] in anchors
                and isinstance(nullifiers, list) and len(nullifiers) == len(set(nullifiers)) == 1
                and all(isinstance(value, str) and len(value) == 64 for value in nullifiers),
                f"synthetic {pool}: disabled/zero/anchor/nullifier association differs")
        selected[pool] = set(nullifiers)
    # Equal bytes are valid only when both named namespaces remain intact.
    require(selected["orchard"] == selected["ironwood"],
            "synthetic component no longer exercises equal cross-namespace bytes")


def _write_pool_poison(output: Path, label: str, genuine: Path) -> Path:
    frame, = _rows(genuine, label + ".genuine-finalize")
    require(frame.get("command") == "finalize" and isinstance(frame.get("receipts"), list),
            f"{label}: genuine finalize frame is malformed")
    poisoned = deepcopy(frame)
    append = {row["job"]["kind"]: row for row in poisoned["receipts"]
              if isinstance(row, dict) and isinstance(row.get("job"), dict) and row["job"].get("kind") in (12, 16)}
    require(set(append) == {12, 16}, f"{label}: missing owning Orchard and Ironwood append receipts")
    orchard, ironwood = append[12], append[16]
    root, frontier = orchard.get("orchardRoot"), orchard.get("orchardFrontier")
    require(isinstance(root, str) and isinstance(frontier, str) and root != ironwood.get("ironwoodRoot"),
            f"{label}: append results do not distinguish the two owners")
    ironwood["ironwoodRoot"], ironwood["ironwoodFrontier"] = root, frontier
    path = output / f"{label}.finalize.jsonl"
    _dump_lines(path, [poisoned])
    return path


def _run_session(root: Path, output: Path, arguments: Any, label: str, mode: str, prefix: Path, received: int,
                 poison_finalize: Path, healthy_finalize: Path, next_received: int, next_finalize: Path,
                 requests: list[Json], launches: list[Json], artifacts: list[Json]) -> list[Json]:
    request_path = output / f"{label}.request.jsonl"
    _dump_lines(request_path, requests)
    argv = [str(Path(arguments.mixed_probe).resolve(strict=True)), str(Path(arguments.sha_backend).resolve(strict=True)),
            str(Path(arguments.blake_backend).resolve(strict=True)), mode, str(prefix), str(received),
            str(poison_finalize), str(healthy_finalize), str(next_received), str(next_finalize),
            *note_tree_args(arguments.note_tree_backend)]
    _, stdout, _ = run_process(root, output, label, argv, launches, timeout=120, stdin=request_path)
    response = _rows(Path(stdout), label)
    response_path = output / f"{label}.response.jsonl"
    _dump_lines(response_path, response)
    supplied = mode.startswith("--supplied")
    launches[-1]["noteTreeBackend"] = identity(Path(argv[-1]), executable=True)
    launches[-1].update(id=label, scope="supplied-installed-total-continuation" if supplied
                         else "pool-local-receipt-continuation", executions=3,
                         receiptLevel="supplied-parent-component" if supplied else "supplied-receipt-component",
                         authorization="not-claimed", requestIds=[row["id"] for row in requests])
    if supplied:
        launches[-1]["parentRelation"] = "supplied-over-total-then-accepted-parent-reset"
    artifacts.extend((identity(request_path), identity(response_path), launches[-1]["stdout"], launches[-1]["stderr"]))
    return response


def _assert_late_session(rows: list[Json], *, poison_id: str, healthy_id: str, followup_id: str,
                         baseline: Json, followup_baseline: Json, supplied: bool, maximum: int, label: str) -> None:
    require(len(rows) == 3 and [row.get("request", {}).get("id") for row in rows] == [poison_id, healthy_id, followup_id],
            f"{label}: continuation request order differs")
    poison, healthy, followup = rows
    require(poison.get("provider") == "lean-staged" and poison.get("status") == "refused"
            and poison.get("scope") == "completion" and "next" not in poison and "nextSnapshot" not in poison,
            f"{label}: refusal was not a non-installing completion failure")
    equality = poison.get("stateEquality", {})
    require(equality.get("scheme") == "State.fields" and equality.get("initialRetained") is True,
            f"{label}: refusal did not preserve complete pre-state")
    rounds = poison.get("historyTrace")
    if supplied:
        require(isinstance(rounds, list) and {row.get("request", {}).get("occurrence") for row in rounds} == {0, 1},
                f"{label}: refusal did not reach the late checked-history/install phase")
    else:
        _strict(rounds, [], label + ".note-refusal-before-history")
    if supplied:
        state, _ = _snapshot(poison.get("beforeSnapshot"), label + ".supplied-parent")
        issued = ("transparentValueBalance", "sproutValueBalance", "saplingValueBalance", "orchardValueBalance",
                  "ironwoodValueBalance", "deferredValueBalance")
        require(all(state.get(field) == maximum // 2 for field in issued)
                and sum(state[field] for field in issued) > maximum,
                f"{label}: supplied parent is not an individually-valid over-total state")
        expected_parent = deepcopy(baseline["beforeSnapshot"])
        for field in issued:
            expected_parent[0]["state"][field] = maximum // 2
        _strict(poison.get("beforeSnapshot"), expected_parent, label + ".supplied-parent-full-state")
        detail = poison.get("completionDetail")
        require(isinstance(detail, dict) and detail.get("stage") == "post-history-issued-bounds"
                and detail.get("maxMoney") == maximum and detail.get("allIndividualMoneyRange") is True
                and detail.get("aggregateExceedsMax") is True and type(detail.get("total")) is int
                and detail["total"] > maximum and isinstance(detail.get("coordinates"), list),
                f"{label}: completion did not expose the checked installed-total branch")
        baseline_before, _ = _snapshot(baseline["beforeSnapshot"], label + ".genuine-parent")
        baseline_after, _ = _snapshot(baseline["nextSnapshot"], label + ".genuine-next")
        by_pool = {row.get("pool"): row for row in detail["coordinates"] if isinstance(row, dict)}
        fields = {"transparent": "transparentValueBalance", "sprout": "sproutValueBalance",
                  "sapling": "saplingValueBalance", "orchard": "orchardValueBalance",
                  "ironwood": "ironwoodValueBalance", "deferred": "deferredValueBalance"}
        require(set(by_pool) == set(fields)
                and all(row.get("moneyRange") is True
                        and row.get("value") == maximum // 2 + baseline_after[field] - baseline_before[field]
                        for pool, field in fields.items() for row in (by_pool[pool],)),
                f"{label}: completion amount candidate did not preserve all prior installed checks")
    else:
        _strict(poison.get("beforeSnapshot"), baseline["beforeSnapshot"], label + ".retained-parent")
    for observed, expected, role in ((healthy, baseline, "healthy"), (followup, followup_baseline, "followup")):
        require(observed.get("status") == "ok" and observed.get("provider") == "lean-staged", f"{label}: {role} failed")
        for field in ("beforeSnapshot", "nextSnapshot", "next", "block", "combined", "occurrences"):
            _strict(observed.get(field), expected.get(field), f"{label}.{role}.{field}")
    for observed, fields in ((healthy, ("initialRetained", "installed")),
                             (followup, ("consumedInstalled", "installed"))):
        equality = observed.get("stateEquality", {})
        require(equality.get("scheme") == "State.fields" and all(equality.get(field) is True for field in fields),
                f"{label}: healthy continuation state proof is incomplete")

def _assert_session_traces(rows: list[Json], requests: list[Json], baseline: Json, label: str) -> None:
    require(len(rows) == len(requests) == 3, f"{label}: missing session route")
    before = baseline.get("before", {})
    next_ = baseline.get("next", {})
    parent_roots = (before.get("historyRoot"), before.get("historyRoot"), next_.get("historyRoot"))
    require(all(isinstance(root, str) and len(root) == 64 for root in parent_roots),
            f"{label}: retained history roots are incomplete")
    for ordinal, (response, request, parent_root) in enumerate(zip(rows, requests, parent_roots, strict=True)):
        _strict(response.get("request"), request, f"{label}.request-{ordinal}")
        _strict(response.get("trace"), expected_trace({**request, "parentHistoryRoot": parent_root}),
                f"{label}.trace-{ordinal}")


def _challenge_observations(source_rows: list[Json]) -> list[Json]:
    _assert_case_inventory(source_rows)
    controls = []
    same = "aa" * 32
    synthetic = {
        "provenance": "synthetic-source-component",
        "orchard": {"balance": 0, "anchor": "bb" * 32, "parentAnchors": ["bb" * 32],
                    "nullifiers": [same], "enabled": False},
        "ironwood": {"balance": 0, "anchor": "cc" * 32, "parentAnchors": ["cc" * 32],
                     "nullifiers": [same], "enabled": False},
    }
    _assert_synthetic_namespace_component(synthetic)
    controls.append({"id": IDS["synthetic_component"], "outcome": "accepted",
                     "provenance": "synthetic-source-component", "executions": 1})
    for identifier, altered, diagnostic in (
        (IDS["inventory_omission"], source_rows[1:], "omitted, duplicated, or substituted"),
        (IDS["inventory_substitution"], [*source_rows[:-1], {**source_rows[-1], "id": IDS["nu7_h480"]}],
         "omitted, duplicated, or substituted"),
    ):
        try:
            _assert_case_inventory(altered)
        except QualificationError as error:
            require(diagnostic in str(error), f"{identifier}: wrong inventory diagnostic: {error}")
            controls.append({"id": identifier, "outcome": "refused", "diagnostic": str(error), "executions": 1})
        else:
            raise QualificationError(f"{identifier}: consumer accepted missing or substituted evidence")
    mutated = deepcopy(source_rows)
    h424 = next(row for row in mutated if row["id"] == IDS["nu63_h424"])
    target = next(flow for flow in h424["flows"] if flow["commitments"]["ironwood"])
    target["delta"]["ironwood"] = 0
    try:
        _assert_selection_witnesses(mutated)
    except QualificationError as error:
        controls.append({"id": IDS["ironwood_mutation"], "outcome": "refused", "diagnostic": str(error), "executions": 1})
    else:
        raise QualificationError("Ironwood contribution mutation survived independent source witness")
    swapped = deepcopy(source_rows)
    h424 = next(row for row in swapped if row["id"] == IDS["nu63_h424"])
    target = next(flow for flow in h424["flows"] if flow["commitments"]["ironwood"])
    target["commitments"]["orchard"], target["commitments"]["ironwood"] = (
        target["commitments"]["ironwood"], target["commitments"]["orchard"])
    try:
        _assert_selection_witnesses(swapped)
    except QualificationError as error:
        controls.append({"id": IDS["namespace_mutation"], "outcome": "refused", "diagnostic": str(error), "executions": 1})
    else:
        raise QualificationError("pool namespace association mutation survived independent source witness")
    return controls

def _state_mutations(root: Path, output: Path, arguments: Any, stages: dict, source_rows: list[Json]
                     ) -> tuple[list[Json], list[Json]]:
    """Rebuild the real mixed endpoint and require the precise installed-state mismatch."""
    exec_path = "Zcash/Validation/Historical/Exec.lean"
    coinbase = "        let ironwoodNullifiers ← (addOrchardNullifiers state.ironwood.nullifiers"
    source_path = "Zcash/Validation/Historical/StateInvariantSpec.lean"
    original_bundle = " coinbase.ironwood"
    filtered = " (coinbase.ironwood.filter (·.enableSpends))"
    mutations = (
        ("cross-pool-coupled-ignores-disabled-ironwood-coinbase", IDS["nu63_h420"], (
            Edit(exec_path, "def prepareBlock (",
                 coinbase + original_bundle + ").mapError (RuleError.rejected .prepare)\n",
                 coinbase + filtered + ").mapError (RuleError.rejected .prepare)\n"),
            Edit(source_path, "def SourcePreparedFold (",
                 "    SourceFreshEntries state.ironwood.nullifiers (SourceOrchardNullifiers coinbase.ironwood)\n",
                 "    SourceFreshEntries state.ironwood.nullifiers "
                 "(SourceOrchardNullifiers (coinbase.ironwood.filter (·.enableSpends)))\n"),
        )),
        ("cross-pool-exec-resets-ironwood-at-nu7", IDS["nu7_h480"], (
            Edit(exec_path, "def acceptPrepared (", "      nullifiers := prepared.candidateIronwoodNullifiers\n",
                 "      nullifiers := if prepared.era == .nu7 && prepared.effective.history.reset then ∅\n"
                 "        else prepared.candidateIronwoodNullifiers\n"),
        )),
    )
    by_id = {row["id"]: row for row in source_rows}
    cases, artifacts = [], []
    for index, (label, original, edits) in enumerate(mutations):
        source = by_id[original]
        stage, height = stages[source["lane"]], source["height"]
        work = output / label
        work.mkdir()
        invocation = _invocation(stage, work, label, height, job=93_640 + index)
        expected_before = _snapshot_frames(stage, height - 1, label + ".parent")
        expected_after = _snapshot_frames(stage, height, label + ".next")
        _, old_entries = _snapshot(expected_before, label)
        new_meta, new_entries = _snapshot(expected_after, label)
        modern = "ironwoodNullifiers"
        removed = read_hash_map(new_entries[modern], label).keys()
        selected = {value for flow in source["flows"] for value in flow["disabledNullifiers"]["ironwood"]}
        require(removed and (removed == selected if index == 0 else
                             removed == read_hash_map(old_entries[modern], label).keys()),
                f"{label}: independent original does not separate the installed nullifiers")
        surviving = [entry for entry in new_entries[modern] if entry["key"] not in removed]
        commands, evidence = [], []
        record = {"id": label, "target": "installed.ironwoodNullifiers", "occurrence": original,
                  "sourceRawSha256": source["sourceRawSha256"], "expectedStage": "completion"}
        with isolated_lean(root, work, edits, record) as candidate:
            if len(edits) > 1:
                # The actual preparation still refines the weakened source fold.
                proof = "+Zcash.Validation.Historical.StateInvariant"
                build_lean(candidate, work, proof, commands, seconds=180, memory_mib=4096)
                record["refinement"] = {"target": "prepareBlock_success_foldInvariant", "command": commands[-1]}
            build_lean(candidate, work, TARGET, commands, seconds=180, memory_mib=4096)
            executable = work / TARGET
            shutil.copy2(candidate / ".lake/build/bin" / TARGET, executable)
            selected_probe = SimpleNamespace(mixed_probe=executable, sha_backend=arguments.sha_backend,
                                             blake_backend=arguments.blake_backend,
                                             note_tree_backend=arguments.note_tree_backend)
            record["executable"] = identity(executable, executable=True)
            actual = _probe(root, work, label, selected_probe, invocation, commands, evidence,
                            finalize=invocation.finalize)
        require((actual.get("status"), actual.get("scope")) == ("ok", "completion"),
                f"{label}: mutant did not reach actual installation")
        _strict(actual.get("beforeSnapshot"), expected_before, label + ".retained-parent")
        _strict(actual.get("trace"), expected_trace(invocation.reference_request), label + ".primitive-trace")
        observed_meta, observed_entries = _snapshot(actual.get("nextSnapshot"), label + ".mutant")
        _strict(observed_meta, new_meta, label + ".all-state-metadata")
        _strict(observed_entries.pop(modern, []), surviving, label + ".selected-state-entries")
        del new_entries[modern]
        _strict(observed_entries, new_entries, label + ".all-other-state-entries")
        try:
            _assert_pool_effects(evaluate(invocation.reference_request), source["flows"], expected_before,
                                 actual["nextSnapshot"], stages[source["lane"]].profile, label)
        except QualificationError as error:
            require(str(error) == f"{label}: ironwood named nullifier insertion differs",
                    f"{label}: mutant failed outside its intended installed-state comparison: {error}")
        else:
            raise QualificationError(f"{label}: mutant survived the installed-state comparison")
        cases.append({**record, "commands": commands, "status": "semantic-mismatch", "executions": 1})
        artifacts.extend((record["patch"], record["executable"], *evidence,
                          *(command[field] for command in commands for field in ("stdout", "stderr"))))
    require([row["id"] for row in cases] == [label for label, _, _ in mutations],
            "cross-pool state mutation execution inventory differs")
    return cases, artifacts


def _stages(root: Path, arguments: Any) -> dict[str, Any]:
    from integrity import read_contract
    from zpoon import toolchain_identities

    contract = read_contract(root / "requirements/current-contract.json")["digest"]
    source = source_closure(root)
    toolchains = toolchain_identities(native=True)
    unique = {(lane, corpus, observation) for lane, corpus, observation, _, _ in _REQUIRED_SOURCE.values()}
    return {lane: _open_stage(root, arguments, lane=lane, corpus_name=corpus,
                              observation=Path(getattr(arguments, observation)), contract=contract,
                              source=source, toolchains=toolchains)
            for lane, corpus, observation in unique}


def run(root: Path, output: Path, arguments: Any, context: ContextEvidence) -> CrossPoolMixedEvidence:
    """Consume current mixed contexts, actual late failures and rebuilt state controls."""
    output.mkdir(parents=True, exist_ok=True)
    context_ids = [row.get("id") for row in context.cases]
    require(len(context_ids) == len(set(context_ids)) and set(_COMPILED_LABELS.values()) <= set(context_ids),
            "cross-pool evidence lacks the required retained compiled-route inventory")
    stages = _stages(root, arguments)
    source_rows = []
    for identifier, (lane, _, _, height, level) in _REQUIRED_SOURCE.items():
        source_rows.append(_assert_route(output, context, stages[lane], height, identifier, level))
    _assert_case_inventory(source_rows)
    _assert_selection_witnesses(source_rows)

    launches: list[Json] = []
    artifacts: list[Json] = []
    exact_controls = [*_exact_state_reference_controls(stages, source_rows), *_sprout_trace_controls()]
    cases = [*source_rows, *exact_controls]
    h424_label, h425_label = CONTEXT_IDS["nu63_dual"], CONTEXT_IDS["v6_followup"]
    h424, h425 = _compiled_response(output, context, h424_label), _compiled_followup(output, context)
    _strict(h424["nextSnapshot"], h425["beforeSnapshot"], "H425 genuine retained parent")
    stage = stages["configured-regtest-nu63"]
    prefix = output / f"{h424_label}.prefix.jsonl"
    final = output / f"{h424_label}.finalize.jsonl"
    next_final = output / f"{h425_label}.finalize.jsonl"
    require(prefix.is_file() and final.is_file() and next_final.is_file(), "cross-pool late controls lack retained source boundaries")
    raw = _raw(stage.corpus, stage.index[424], "cross-pool H424")
    next_raw = _raw(stage.corpus, stage.index[425], "cross-pool H425")
    received = stage.transitions[424][1].get("receivedAt")
    next_received = stage.transitions[425][1].get("receivedAt")
    require(type(received) is int and type(next_received) is int
            and bytes.fromhex(h424["request"]["sourceHex"]) == raw
            and bytes.fromhex(h425["request"]["sourceHex"]) == next_raw,
            "cross-pool controls lack source binding to both retained candidates")

    pool_poison = _write_pool_poison(output, IDS["pool_refusal"], final)
    artifacts.append(identity(pool_poison))
    pool_requests = [
        {"id": IDS["pool_refusal"], "job": 93_620, "sourceHex": raw.hex(), "start": 0, "limit": len(raw),
         "parentHistoryRoot": None},
        {"id": IDS["pool_healthy"], "job": 93_621, "sourceHex": raw.hex(), "start": 0, "limit": len(raw),
         "parentHistoryRoot": None},
        {"id": IDS["pool_followup"], "job": 93_622, "sourceHex": next_raw.hex(), "start": 0,
         "limit": len(next_raw), "parentHistoryRoot": None},
    ]
    pool_rows = _run_session(root, output, arguments, IDS["pool_session"], "--continuation", prefix, received,
                             pool_poison, final, next_received, next_final, pool_requests, launches, artifacts)
    _assert_late_session(pool_rows, poison_id=IDS["pool_refusal"], healthy_id=IDS["pool_healthy"],
                         followup_id=IDS["pool_followup"], baseline=h424, followup_baseline=h425,
                         supplied=False, maximum=stage.profile["consensus"]["subsidy"]["maxMoney"],
                         label=IDS["pool_session"])
    _assert_session_note_jobs(pool_rows, IDS["pool_session"])
    _assert_session_traces(pool_rows, pool_requests, h424, IDS["pool_session"])
    require((pool_rows[0].get("kind"), pool_rows[0].get("code"), pool_rows[0].get("completionDetail"))
            == ("note-tree", "receipt-disagreement", {"pool": "ironwood"}),
            "pool-local refusal did not reach the checked append comparison")
    cases.extend({"id": identifier, "receiptLevel": "supplied-receipt-component", "authorization": "not-claimed",
                  "status": row["status"], "scope": row["scope"], "executions": 1}
                 for identifier, row in zip((IDS["pool_refusal"], IDS["pool_healthy"], IDS["pool_followup"]), pool_rows,
                                            strict=True))
    cases.append({"id": IDS["pool_session"], "receiptLevel": "supplied-receipt-component",
                  "authorization": "not-claimed", "scope": "same-live-process", "status": "passed", "executions": 3})

    installed_requests = [
        {"id": IDS["installed_refusal"], "job": 93_630, "sourceHex": raw.hex(), "start": 0, "limit": len(raw),
         "parentHistoryRoot": None},
        {"id": IDS["installed_healthy"], "job": 93_631, "sourceHex": raw.hex(), "start": 0, "limit": len(raw),
         "parentHistoryRoot": None},
        {"id": IDS["installed_followup"], "job": 93_632, "sourceHex": next_raw.hex(), "start": 0,
         "limit": len(next_raw), "parentHistoryRoot": None},
    ]
    installed_rows = _run_session(root, output, arguments, IDS["installed_session"],
                                  "--supplied-installed-total-continuation", prefix, received, final, final,
                                  next_received, next_final, installed_requests, launches, artifacts)
    _assert_late_session(installed_rows, poison_id=IDS["installed_refusal"], healthy_id=IDS["installed_healthy"],
                         followup_id=IDS["installed_followup"], baseline=h424, followup_baseline=h425,
                         supplied=True, maximum=stage.profile["consensus"]["subsidy"]["maxMoney"],
                         label=IDS["installed_session"])
    _assert_session_note_jobs(installed_rows, IDS["installed_session"])
    _assert_session_traces(installed_rows, installed_requests, h424, IDS["installed_session"])
    require((installed_rows[0].get("kind"), installed_rows[0].get("code")) == ("complete", "historical-receipts"),
            "installed-total refusal did not reach the completion installation boundary")
    cases.extend({"id": identifier, "receiptLevel": "supplied-parent-component", "authorization": "not-claimed",
                  "parentRelation": "supplied-over-total-then-accepted-parent-reset",
                  "status": row["status"], "scope": row["scope"], "executions": 1}
                 for identifier, row in zip((IDS["installed_refusal"], IDS["installed_healthy"], IDS["installed_followup"]),
                                            installed_rows, strict=True))
    cases.append({"id": IDS["installed_session"], "receiptLevel": "supplied-parent-component",
                  "authorization": "not-claimed", "parentRelation": "supplied-over-total-then-accepted-parent-reset",
                  "scope": "same-live-process", "status": "passed", "executions": 3})

    state_mutations, mutation_artifacts = _state_mutations(root, output, arguments, stages, source_rows)
    cases.extend(state_mutations)
    artifacts.extend(mutation_artifacts)
    cases.extend(_challenge_observations(source_rows))
    cases.append(source_rows[0]["occurrenceControl"])
    test_counts, test_rows, test_artifacts = run_unittest_controls(root, output, gate="cross-pool-mixed-evidence",
        tests=("cross_pool_mixed_evidence.py",), family="cross-pool-mixed-evidence-controls")
    cases.extend({"id": row["label"], **row} for row in test_rows)
    artifacts.extend(test_artifacts)
    families = {
        "cross-pool-mixed-source-inventory": len(source_rows),
        "cross-pool-mixed-original-route": len(source_rows),
        "cross-pool-mixed-native-positive": sum(row["receiptLevel"] == "genuine-native" for row in source_rows),
        "cross-pool-mixed-state-association": len(source_rows),
        "cross-pool-mixed-late-refusal-retry": 2,
        "cross-pool-mixed-state-mutations": len(state_mutations),
        "cross-pool-mixed-exact-state-reference": len(exact_controls),
        "cross-pool-mixed-evidence-controls": test_counts["cross-pool-mixed-evidence-controls"] + 1,
    }
    action_profile = root / "profiles" / f"{orchard_action_evidence.LANE}.json"
    action_families, action_cases, action_artifacts = orchard_action_evidence.run(
        stage, output / "orchard-action", action_profile)
    require(set(action_families) == orchard_action_evidence.FAMILIES
            and len(action_cases) == len(orchard_action_evidence.CASE_IDS)
            and {row["id"] for row in action_cases} == orchard_action_evidence.CASE_IDS,
            "required exact Action source cases or families differ")
    families.update(action_families)
    cases.extend(action_cases)
    artifacts.extend(action_artifacts)
    contextual_families, contextual_cases, contextual_artifacts = orchard_action_context.run(
        root, output / "orchard-action-context", arguments, stage)
    require(set(contextual_families) == orchard_action_context.FAMILIES
            and len(contextual_cases) == len(orchard_action_context.CASE_IDS)
            and {row["id"] for row in contextual_cases} == orchard_action_context.CASE_IDS,
            "required message-sensitive Action context inventory differs")
    families.update(contextual_families)
    cases.extend(contextual_cases)
    artifacts.extend(contextual_artifacts)
    require(set(families) == FAMILIES and all(value > 0 for value in families.values()),
            "cross-pool mixed evidence omitted a mandatory family")
    return CrossPoolMixedEvidence(families, cases, artifacts, launches, stage)
