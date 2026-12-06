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
import json
from pathlib import Path
import shutil
from types import SimpleNamespace
from typing import Any, Iterable

from historical_mixed_block_commitments import TARGET, compare_native
from historical_mutation import Edit, build_lean, isolated_lean
from mixed_block_context import (ContextEvidence, IDS as CONTEXT_IDS, _assert_continuation_session,
                                 _invocation, _open_stage, _probe, _raw, _snapshot_frames)
from mixed_block_reference import evaluate, expected_trace
from observations import canonical_hash, identity, source_closure
from qualification import QualificationError, require, run_process, run_unittest_controls
from utxo_provenance_reference import read_original, replay_original

Json = dict[str, Any]
EMPTY_MODERN_ROOT = "2fd8e51a03d9bbe2dd809831b1497aeb68a6e37ddf707ced4aa2d8dff13529ae"

FAMILIES = frozenset({
    "cross-pool-mixed-source-inventory",
    "cross-pool-mixed-original-route",
    "cross-pool-mixed-native-positive",
    "cross-pool-mixed-state-association",
    "cross-pool-mixed-late-refusal-retry",
    "cross-pool-mixed-state-mutations",
    "cross-pool-mixed-evidence-controls",
})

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


def _snapshot(frames: object, label: str) -> tuple[Json, dict[str, list[Any]]]:
    require(isinstance(frames, list) and len(frames) >= 2 and isinstance(frames[0], dict)
            and isinstance(frames[-1], dict), f"{label}: incomplete full snapshot")
    begin, end = frames[0], frames[-1]
    require(begin.get("outcome") == "snapshot_begin" and end.get("outcome") == "snapshot_end"
            and isinstance(begin.get("state"), dict) and type(begin.get("storedNsmValueBalance")) is int
            and isinstance(end.get("counts"), dict),
            f"{label}: snapshot envelope differs")
    entries: dict[str, list[Any]] = {}
    ordinals: dict[str, int] = {}
    for page in frames[1:-1]:
        require(isinstance(page, dict) and page.get("outcome") == "snapshot_page", f"{label}: non-page frame")
        name, ordinal, values = page.get("component"), page.get("ordinal"), page.get("entries")
        require(isinstance(name, str) and isinstance(values, list) and ordinal == ordinals.get(name, 0) and values,
                f"{label}: page order or entries differ")
        ordinals[name] = ordinal + 1
        entries.setdefault(name, []).extend(values)
    counts = end["counts"]
    require(all(type(value) is int and value >= 0 for value in counts.values()), f"{label}: untyped component count")
    for name, count in counts.items():
        require(len(entries.get(name, ())) == count, f"{label}: {name} snapshot count differs")
    require(set(entries) <= set(counts), f"{label}: uncounted snapshot component")
    return {**begin["state"], "storedNsmValueBalance": begin["storedNsmValueBalance"]}, entries


def _pool_state(state: Json, pool: str, label: str) -> Json | None:
    prefix = pool
    if pool in {"orchard", "ironwood"} and pool in state.get("inactiveComponents", ()):
        return None
    fields = ("Root", "Frontier", "LeafCount", "ValueBalance")
    values = {field: state.get(prefix + field) for field in fields}
    require(isinstance(values["Root"], str) and isinstance(values["Frontier"], str)
            and type(values["LeafCount"]) is int and type(values["ValueBalance"]) is int,
            f"{label}: {pool} state is incomplete")
    return {"root": values["Root"], "frontier": values["Frontier"], "leaves": values["LeafCount"],
            "balance": values["ValueBalance"]}


def _anchor_values(entries: list[Any], pool: str) -> set[str]:
    if pool == "sprout":
        return {row["root"] for row in entries if isinstance(row, dict) and isinstance(row.get("root"), str)}
    return {row for row in entries if isinstance(row, str)}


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
    for pool, verify, append in (("orchard", 11, 12), ("ironwood", 15, 16)):
        expected = [flow["ordinal"] for flow, tx in zip(flows, transactions, strict=True) if tx.get(pool)]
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


def _assert_pool_effects(reference: Json, flows: list[Json], before_frames: list[Json], after_frames: list[Json],
                         label: str) -> Json:
    before, before_entries = _snapshot(before_frames, label + ".before")
    after, after_entries = _snapshot(after_frames, label + ".after")
    require(after["height"] == before["height"] + 1, f"{label}: state height did not advance once")
    transactions = reference["block"]["transactions"]
    for pool in ("sprout", "sapling", "orchard", "ironwood"):
        old, new = _pool_state(before, pool, label + ".before"), _pool_state(after, pool, label + ".after")
        delta = sum(flow["delta"][pool] for flow in flows)
        leaves = sum(flow["commitments"][pool] for flow in flows)
        expected_nullifiers = [value for flow in flows for value in flow["nullifiers"][pool]]
        require(len(expected_nullifiers) == len(set(expected_nullifiers)),
                f"{label}: duplicate {pool} nullifier escaped its selected namespace")
        before_nullifiers = set(before_entries.get(pool + "Nullifiers", ()))
        before_anchors = _anchor_values(before_entries.get(pool + "Anchors", []), pool)
        if old is None:
            require(pool in {"orchard", "ironwood"} and not before_nullifiers,
                    f"{label}: dormant {pool} parent has an unexpected namespace")
            if new is None:
                require(delta == leaves == 0 and not expected_nullifiers, f"{label}: dormant {pool} changed")
                continue
            old = {"balance": 0, "leaves": 0, "root": EMPTY_MODERN_ROOT, "frontier": "00"}
            before_anchors = {EMPTY_MODERN_ROOT}
        require(new is not None and new["balance"] == old["balance"] + delta
                and new["leaves"] == old["leaves"] + leaves,
                f"{label}: {pool} balance or commitment count differs")
        if leaves == 0:
            require(new["root"] == old["root"] and new["frontier"] == old["frontier"],
                    f"{label}: empty {pool} append changed its tree")
        after_nullifiers = set(after_entries.get(pool + "Nullifiers", ()))
        require(after_nullifiers == before_nullifiers | set(expected_nullifiers)
                and after_nullifiers - before_nullifiers == set(expected_nullifiers),
                f"{label}: {pool} named nullifier insertion differs")
        after_anchors = _anchor_values(after_entries.get(pool + "Anchors", []), pool)
        require(after_anchors == before_anchors | {new["root"]}, f"{label}: {pool} anchor insertion differs")
        for transaction in transactions:
            if pool == "sprout":
                selected = [row.get("anchor") for row in transaction.get("joinSplits", ())]
            elif pool == "sapling":
                selected = [row.get("anchor") for row in transaction.get("saplingSpends", ())]
            else:
                bundle = _pool_bundle(transaction, pool)
                selected = [] if bundle is None else [bundle.get("anchor")]
            require(all(anchor in before_anchors for anchor in selected),
                    f"{label}: {pool} selected an anchor outside its parent namespace")
    # All shared issued coordinates are deliberately separate from the ordinary fold.
    for field in ("transparentValueBalance", "deferredValueBalance", "nsmValueBalance", "storedNsmValueBalance",
                  "height", "tip", "history"):
        require(field in before and field in after, f"{label}: shared coordinate {field} is absent")
    transparent = sum(flow["delta"]["transparent"] for flow in flows)
    require(after["transparentValueBalance"] == before["transparentValueBalance"] + transparent,
            f"{label}: installed transparent balance differs")
    return {"before": before, "after": after, "beforeEntries": before_entries, "afterEntries": after_entries}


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
    state = _assert_pool_effects(reference, flows, before_frames, after_frames, case_id)
    receipts = stage.transitions[height][3].get("receipts")
    require(isinstance(receipts, list), f"{case_id}: accepted native receipt list is absent")
    _assert_receipts(tuple(receipts), reference, flows, state["before"], state["after"], case_id)
    row = {"id": case_id, "height": height, "lane": stage.lane, "receiptLevel": level,
           "sourceRawSha256": reference["block"]["rawSha256"], "flows": flows,
           "feeTotal": sum(flow["fee"] for flow in flows[1:]),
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
            str(poison_finalize), str(healthy_finalize), str(next_received), str(next_finalize)]
    _, stdout, _ = run_process(root, output, label, argv, launches, timeout=120, stdin=request_path)
    response = _rows(Path(stdout), label)
    response_path = output / f"{label}.response.jsonl"
    _dump_lines(response_path, response)
    supplied = mode.startswith("--supplied")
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
    require(isinstance(rounds, list) and {row.get("request", {}).get("occurrence") for row in rounds} == {0, 1},
            f"{label}: refusal did not reach the late checked-history/install phase")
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
    mutations = (
        ("cross-pool-exec-ignores-disabled-ironwood-action", IDS["nu63_h420"], Edit(
            exec_path, "def prepareBlock (",
            coinbase + " coinbase.ironwood).mapError (RuleError.rejected .prepare)\n",
            coinbase + "\n"
            "          (coinbase.ironwood.bind fun bundle => if bundle.enableSpends then some bundle else none))"
            ".mapError (RuleError.rejected .prepare)\n")),
        ("cross-pool-exec-resets-ironwood-at-nu7", IDS["nu7_h480"], Edit(
            exec_path, "def acceptPrepared (", "      nullifiers := prepared.candidateIronwoodNullifiers\n",
            "      nullifiers := if prepared.era == .nu7 && prepared.effective.history.reset then ∅\n"
            "        else prepared.candidateIronwoodNullifiers\n")),
    )
    by_id = {row["id"]: row for row in source_rows}
    cases, artifacts = [], []
    for index, (label, original, edit) in enumerate(mutations):
        source = by_id[original]
        stage, height = stages[source["lane"]], source["height"]
        work = output / label
        work.mkdir()
        invocation = _invocation(stage, work, label, height, job=93_640 + index)
        expected_before = _snapshot_frames(stage, height - 1, label + ".parent")
        expected_after = _snapshot_frames(stage, height, label + ".next")
        _, old_entries = _snapshot(expected_before, label)
        new_meta, new_entries = _snapshot(expected_after, label)
        removed = set(new_entries.get("ironwoodNullifiers", ()))
        selected = {value for flow in source["flows"] for value in flow["disabledNullifiers"]["ironwood"]}
        require(removed and (removed == selected if index == 0 else
                             removed == set(old_entries["ironwoodNullifiers"])),
                f"{label}: independent original does not separate the installed nullifiers")
        surviving = sorted(set(new_entries["ironwoodNullifiers"]) - removed)
        commands, evidence = [], []
        record = {"id": label, "target": "installed.ironwoodNullifiers", "occurrence": original,
                  "sourceRawSha256": source["sourceRawSha256"], "expectedStage": "completion"}
        with isolated_lean(root, work, (edit,), record) as candidate:
            build_lean(candidate, work, TARGET, commands, seconds=180, memory_mib=4096)
            executable = work / TARGET
            shutil.copy2(candidate / ".lake/build/bin" / TARGET, executable)
            selected_probe = SimpleNamespace(mixed_probe=executable, sha_backend=arguments.sha_backend,
                                             blake_backend=arguments.blake_backend)
            record["executable"] = identity(executable, executable=True)
            actual = _probe(root, work, label, selected_probe, invocation, commands, evidence,
                            finalize=invocation.finalize)
        require((actual.get("status"), actual.get("scope")) == ("ok", "completion"),
                f"{label}: mutant did not reach actual installation")
        _strict(actual.get("beforeSnapshot"), expected_before, label + ".retained-parent")
        _strict(actual.get("trace"), expected_trace(invocation.reference_request), label + ".primitive-trace")
        observed_meta, observed_entries = _snapshot(actual.get("nextSnapshot"), label + ".mutant")
        _strict(observed_meta, new_meta, label + ".all-state-metadata")
        _strict(observed_entries.pop("ironwoodNullifiers", []), surviving, label + ".selected-state-entries")
        del new_entries["ironwoodNullifiers"]
        _strict(observed_entries, new_entries, label + ".all-other-state-entries")
        try:
            _assert_pool_effects(evaluate(invocation.reference_request), source["flows"], expected_before,
                                 actual["nextSnapshot"], label)
        except QualificationError as error:
            require(str(error) == f"{label}: ironwood named nullifier insertion differs",
                    f"{label}: mutant failed outside its intended installed-state comparison: {error}")
        else:
            raise QualificationError(f"{label}: mutant survived the installed-state comparison")
        cases.append({**record, "commands": commands, "status": "semantic-mismatch", "executions": 1})
        artifacts.extend((record["patch"], record["executable"], *evidence,
                          *(commands[0][field] for field in ("stdout", "stderr"))))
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
    cases = [*source_rows]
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
    _assert_session_traces(pool_rows, pool_requests, h424, IDS["pool_session"])
    require((pool_rows[0].get("kind"), pool_rows[0].get("code")) == ("history", "receipt-disagreement"),
            "pool-local refusal did not reach the selected append/history association")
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
        "cross-pool-mixed-evidence-controls": test_counts["cross-pool-mixed-evidence-controls"] + 1,
    }
    require(set(families) == FAMILIES and all(value > 0 for value in families.values()),
            "cross-pool mixed evidence omitted a mandatory family")
    return CrossPoolMixedEvidence(families, cases, artifacts, launches)
