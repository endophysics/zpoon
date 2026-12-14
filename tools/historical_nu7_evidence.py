"""Consume the bounded NU7 historical lanes from retained raw protocol evidence."""
from __future__ import annotations

from collections.abc import Iterator
from copy import deepcopy
import json
from hashlib import sha256
from pathlib import Path
import subprocess

from historical_capture import read_hash_map
from historical_nu5_evidence import bound_raw, frames, lines, require
from historical_nu6_evidence import assert_bound_receipts, canonical_p2pkh, claim_value
from historical_policy import PINNED_REFERENCE_STREAM_END, public_testnet_parameters
from observations import identity


NU7_BRANCH = 0x7719_0AD9
ACTIVATION = 480
PRIMARY_PROFILE = "configured-regtest-nu7"
FUNDING_PROFILE = "configured-regtest-nu7-funding"
PRIMARY_END = 780
FUNDING_END = 507
PRIMARY_REISSUANCE = 600
PRIMARY_HALVING = 750
FUNDING_REISSUANCE = 486
FUNDING_ROTATION = 498
FUNDING_STREAM_END = 506
SEED = 20_001
SCHEDULED_THROUGH_PREDECESSOR = 240_625_000_000
ISSUED_THROUGH_PREDECESSOR = 240_624_979_999
PRIMARY_PREFIX_SHA256 = "a36723c2b93738aad13cc188eaafa899df49577c8b8008139506267adac4d0cf"
FUNDING_PREFIX_SHA256 = "27902c80e9683ba9485400095f249049f75cab53f395d002cbd6b345d1802346"
HEADER_CAPACITY = 113
NSM_DENOMINATOR = 10_000_000_000
NU7_PUBLIC_PARAMETER_FAMILY = "nu7-public-and-extreme-parameters"
NU7_ACCOUNTING_VECTOR_FAMILY = "nu7-discriminating-accounting-vectors"
DIFFICULTY_VECTOR_FAMILY = "semantics-exact-difficulty-vectors"
NSM_R3_PARENT_RESERVES = (0, 1, 7_272_727, 7_272_728, 10_000_000_000, 2_100_000_000_000_000)
NSM_R3_SOURCE_REFINEMENT = "Zcash.Accounting.Historical.checkedNsmTransition_iff_source"
NSM_R3_SCOPE = "supplied_context_component"
NSM_R3_FEES = tuple(range(20))


PRIMARY_REQUIRED_FAMILIES = frozenset({
    "nu7-profile-and-prefix-provenance",
    "nu7-native-branch-and-crypto",
    "nu7-seed-storage-interpretation",
    "nu7-fee-reserve-accounting",
    "nu7-reissuance-and-halving",
    "nu7-header-context-capacity",
    "nu7-inherited-pools-and-history-reset",
    "nu7-reject-repair-nonmutation",
    "nu7-cold-replay",
    NU7_PUBLIC_PARAMETER_FAMILY,
    NU7_ACCOUNTING_VECTOR_FAMILY,
    DIFFICULTY_VECTOR_FAMILY,
})
FUNDING_REQUIRED_FAMILIES = frozenset({
    "nu7-funding-profile-and-prefix-provenance",
    "nu7-funding-native-branch-and-crypto",
    "nu7-funding-seed-storage-interpretation",
    "nu7-funding-reserve-accounting",
    "nu7-funding-payments-rotation-end",
    "nu7-funding-reject-repair-nonmutation",
    "nu7-funding-cold-replay",
})
REQUIRED_FAMILIES = {
    PRIMARY_PROFILE: PRIMARY_REQUIRED_FAMILIES,
    FUNDING_PROFILE: FUNDING_REQUIRED_FAMILIES,
}

PRIMARY_CONTROLS = {
    "nu7-activation-claim": (480, "subsidy", "commit"),
    "nu7-gross-miner-fees": (482, "miner_fees", "commit"),
    "nu7-double-deducted-fees": (482, "miner_fees", "commit"),
    "nu7-v5-old-branch-authorization": (482, "transparent_ecdsa", "commit"),
    "nu7-v4-post-activation": (482, "transaction_version", "commit"),
    "nu7-v6-wrong-wire-branch": (483, "nu7_branch_id", "commit"),
    "nu7-mixed-shielded-budget": (483, "shielded_action_limit", "commit"),
}
FUNDING_CONTROLS = {
    "nu7-activation-claim": (480, "subsidy", "commit"),
    "nu7-funding-stale-recipient": (498, "funding_stream", "commit"),
    "nu7-funding-noncanonical-push": (498, "funding_stream", "commit"),
    "nu7-funding-wrong-amount": (498, "funding_stream", "commit"),
    "nu7-funding-post-end-payment": (506, "subsidy", "commit"),
}
PRIMARY_LANDMARKS = {
    "pre-activation": 479,
    "activation": 480,
    "post-activation": 481,
    "reissuance": PRIMARY_REISSUANCE,
    "halving": PRIMARY_HALVING,
}
FUNDING_LANDMARKS = {
    "pre-activation": 479,
    "activation": 480,
    "post-activation": 481,
    "reissuance": FUNDING_REISSUANCE,
    "recipient-rotation": FUNDING_ROTATION,
    "funding-end": FUNDING_STREAM_END,
}


def _load(path: Path) -> dict:
    value = json.loads(path.read_bytes())
    require(isinstance(value, dict), f"NU7 evidence expected an object: {path}")
    return value


def _state(comparisons: dict[tuple[int, str], dict], height: int, tip: str) -> dict:
    event = comparisons.get((height, "accepted"), {})
    require(event.get("comparisonOutcome") == "identical"
            and event.get("snapshotRetention") == "fullRawSnapshots"
            and event.get("state", {}).get("tip") == tip,
            f"H{height}: NU7 lacks an identical candidate/Zebra state comparison")
    snapshots = event.get("snapshots")
    require(isinstance(snapshots, list) and [row.get("source") for row in snapshots] == ["candidate", "canopy-reference"],
            f"H{height}: NU7 state comparison is not ordered candidate then continuous Zebra")
    stored = event.get("storedNsmValueBalances")
    require(isinstance(stored, dict) and set(stored) == {"candidate", "canopy-reference"}
            and len(set(stored.values())) == 1 and all(type(value) is int and value >= 0 for value in stored.values()),
            f"H{height}: NU7 state comparison omits matching stored reserve diagnostics")
    state = event["state"]
    require(state.get("era") == ("nu7" if height >= ACTIVATION else "nu6_3"),
            f"H{height}: unexpected NU7 state era")
    if height != ACTIVATION - 1:
        require(state.get("nsmValueBalance") == stored["candidate"],
                f"H{height}: logical and stored reserve values disagree outside the seed predecessor")
    return event


def _snapshot_component(work: Path, comparison: dict, height: int, name: str, evidence: list[dict]) -> list:
    candidate, = [row["snapshot"] for row in comparison["snapshots"] if row["source"] == "candidate"]
    hashes = {entry["component"]: entry["sha256"] for entry in candidate["componentSha256"]}
    path = work / "snapshots/primary" / f"{height:010d}-accepted" / "candidate" / f"{name}.jsonl"
    actual = identity(path)
    require(actual["sha256"] == hashes.get(name), f"H{height}: retained {name} component changed after comparison")
    evidence.append(actual)
    return list(lines(path))


def _issued(state: dict) -> int:
    fields = ("transparentValueBalance", "sproutValueBalance", "saplingValueBalance", "orchardValueBalance",
              "ironwoodValueBalance", "deferredValueBalance")
    require(all(type(state.get(field)) is int and state[field] >= 0 for field in fields),
            "NU7 state omits a nonnegative issued-supply coordinate")
    return sum(state[field] for field in fields)


def _source_halving(consensus: dict, height: int) -> int:
    subsidy = consensus["subsidy"]
    shift = subsidy["slowStartInterval"] // 2
    blossom = consensus["activations"]["blossom"]
    activation = consensus["activations"]["nu7"]
    if height < blossom:
        return (height - shift) // subsidy["preBlossomHalvingInterval"]
    if height < activation:
        return (2 * (blossom - shift) + (height - blossom)) // subsidy["postBlossomHalvingInterval"]
    elapsed = 2 * (blossom - shift) + (activation - blossom)
    return (3 * elapsed + (height - activation)) // (3 * subsidy["postBlossomHalvingInterval"])


def _scheduled(consensus: dict, height: int) -> int:
    subsidy = consensus["subsidy"]
    slow = subsidy["slowStartInterval"]
    shift = slow // 2
    if height < shift:
        return subsidy["maxSubsidy"] // slow * height
    if height < slow:
        return subsidy["maxSubsidy"] // slow * (height + 1)
    blossom = consensus["activations"]["blossom"]
    activation = consensus["activations"]["nu7"]
    base = subsidy["maxSubsidy"]
    if height >= blossom:
        base = subsidy["maxSubsidy"] // 2
        if height >= activation:
            base //= 3
    halving = _source_halving(consensus, height)
    return 0 if halving >= 64 else base // (2 ** halving)


def _receipt(receipts: list[dict], kind: int, tx_index: int) -> dict:
    values = [receipt for receipt in receipts if receipt["job"].get("kind") == kind
              and receipt["job"].get("txIndex") == tx_index]
    require(len(values) == 1 and values[0].get("ok") is True and values[0].get("code") == "ok",
            f"missing successful native job {kind} for transaction {tx_index}")
    return values[0]


def _fee_transactions(transactions: list[dict], receipts: list[dict]) -> Iterator[dict]:
    """Derive transaction fees from their ordered, successful prior-output receipts."""
    for index, transaction in enumerate(transactions[1:], 1):
        previous = _receipt(receipts, 1, index)["job"]["previousOutputs"] if transaction["inputs"] else []
        require(isinstance(previous, list) and len(previous) == len(transaction["inputs"])
                and all(isinstance(output, dict) and type(output.get("value")) is int and output["value"] >= 0
                        for output in previous),
                f"transaction {index}: previous-output receipt is incomplete")
        claim = claim_value(transaction)
        fee = sum(output["value"] for output in previous) - claim
        fee += (transaction.get("ironwood") or {}).get("valueBalance", 0)
        fee += sum(item["vpubNew"] - item["vpubOld"] for item in transaction["joinSplits"])
        require(type(fee) is int and fee >= 0, f"transaction {index}: invalid independently derived fee")
        yield {"txIndex": index, "previousOutputs": previous, "claimValue": claim, "fee": fee}


def _fees(transactions: list[dict], receipts: list[dict]) -> list[int]:
    return [row["fee"] for row in _fee_transactions(transactions, receipts)]


def _authorized_versions(transactions: list[dict], receipts: list[dict], height: int) -> set[int]:
    seen = set()
    for tx_index, transaction in enumerate(transactions):
        version = transaction.get("version")
        require(version in (5, 6) and transaction.get("consensusBranchId") == NU7_BRANCH,
                f"H{height}: transaction {tx_index} did not bind an eligible NU7 format and branch")
        kinds = []
        if transaction.get("saplingSpends") or transaction.get("saplingCommitments"):
            kinds.append(6)
        if transaction.get("orchard"):
            kinds.append(11)
        if transaction.get("ironwood"):
            kinds.append(15)
        for kind in kinds:
            _receipt(receipts, kind, tx_index)
        if tx_index and kinds:
            seen.add(version)
    return seen


def _require_hello(log: Path, profile_id: str) -> None:
    hellos = [row for row in lines(log) if isinstance(row.get("capabilities"), dict)]
    require(len(hellos) == 1, "NU7 primitive transcript lacks one exact provider hello")
    hello = hellos[0]
    capabilities = hello["capabilities"]
    require(hello.get("profileId") == profile_id and capabilities.get("nu7") is True
            and capabilities.get("nu7BranchId") == NU7_BRANCH and capabilities.get("nu7HistoryVersion") == "V3"
            and capabilities.get("nu7ActionCircuit") == "PostNu6_3"
            and capabilities.get("nu7V4Eligible") is False and capabilities.get("nu7V5Eligible") is True
            and capabilities.get("nu7V6Eligible") is True
            and capabilities.get("orchardCircuits") == ["InsecurePreNu6_2", "FixedPostNu6_2", "PostNu6_3"]
            and capabilities.get("ironwoodCircuits") == ["PostNu6_3"],
            "NU7 native hello does not bind the deployed branch, history, formats, and crypto circuit")


def _funding_first_halving(consensus: dict, height: int) -> int:
    subsidy = consensus["subsidy"]
    shift = subsidy["slowStartInterval"] // 2
    blossom = consensus["activations"]["blossom"]
    activation = consensus["activations"]["nu7"]
    first = subsidy["preBlossomHalvingInterval"] + shift
    blossom_first = blossom + 2 * (first - blossom) if blossom < first else first
    return activation + 3 * (blossom_first - activation) if activation < blossom_first else blossom_first


def _funding_period(consensus: dict, height: int) -> int:
    subsidy = consensus["subsidy"]
    period = subsidy["fundingPeriodLength"]
    require(type(period) is int and period > 0, "NU7 funding period is not positive")
    phase = subsidy["postBlossomHalvingInterval"] - _funding_first_halving(consensus, height)
    activation = consensus["activations"]["nu7"]
    if height >= activation:
        return (3 * (activation + phase) + (height - activation)) // (3 * period)
    return (height + phase) // period


def _funding_recipient(consensus: dict, stream: dict, height: int) -> tuple[int, dict] | None:
    if not stream["startHeight"] <= height < stream["endHeight"]:
        return None
    recipients = stream["recipients"]
    if recipients[0]["kind"] == "deferred":
        return None
    index = _funding_period(consensus, height) - _funding_period(consensus, stream["startHeight"])
    require(0 <= index < len(recipients), f"H{height}: funding recipient index escapes the authored stream")
    return index, recipients[index]


def _funding_payment(projection: dict, recipient: dict, total_subsidy: int, stream: dict, height: int) -> dict:
    expected = total_subsidy * stream["numerator"] // stream["denominator"]
    outputs = projection["transactions"][0]["outputs"]
    matches = [output for output in outputs if output["scriptPubKey"] == recipient["scriptPubKey"] and output["value"] == expected]
    script = recipient["scriptPubKey"]
    canonical_p2sh = len(script) == 46 and script.startswith("a914") and script.endswith("87")
    require(len(matches) == 1 and (canonical_p2pkh(script) or canonical_p2sh),
            f"H{height}: actual direct funding output is absent, duplicated, or not the prescribed script")
    return {"height": height, "scriptPubKey": recipient["scriptPubKey"], "value": expected}


def _control_nonmutation(comparisons: dict[tuple[int, str], dict], name: str, height: int, parent: str) -> None:
    before = comparisons.get((height - 1, f"{name}-before"), {})
    after = comparisons.get((height - 1, f"{name}-after"), {})
    expected_sources = ["candidate", "canopy-reference"]
    for comparison in (before, after):
        require(comparison.get("comparisonOutcome") == "identical"
                and comparison.get("snapshotRetention") == "fullRawSnapshots"
                and comparison.get("state", {}).get("tip") == parent
                and [row.get("source") for row in comparison.get("snapshots", [])] == expected_sources
                and set(comparison.get("storedNsmValueBalances", {})) == set(expected_sources),
                f"{name}: rejected raw control lost a complete parent-state comparison")
    require(before["state"] == after["state"]
            and before["storedNsmValueBalances"] == after["storedNsmValueBalances"]
            and before["snapshots"] == after["snapshots"],
            f"{name}: rejected raw control mutated a compared accepted state")


def _require_controls(events: list[dict], comparisons: dict[tuple[int, str], dict], blocks: dict[int, dict],
                      expected: dict[str, tuple[int, str, str]], repairs: dict[str, dict],
                      mutations: dict[str, dict], projections: dict, receipt_rows: dict,
                      evidence: list[dict]) -> dict:
    control_events = [event for event in events if event.get("kind") in {"consensus_control", "control"}
                      and event.get("lane") == "primary" and event["control"]["name"] in expected]
    controls = {event["control"]["name"]: event for event in control_events}
    require(len(controls) == len(control_events) and set(controls) == set(expected),
            f"NU7 raw control inventory differs: missing={sorted(set(expected) - set(controls))}")
    report = {}
    for name, (height, target, source_stage) in expected.items():
        event = controls[name]
        control = event["control"]
        require((event.get("height"), control.get("target"), control.get("sourceStage"), control.get("sourceCode"),
                 control.get("witnessHeight")) == (height, target, source_stage, "zebra_rejected", height)
                and control.get("parentHeight") == height - 1
                and control.get("parentHash") == blocks[height - 1]["blockHash"],
                f"{name}: control did not retain its exact source-bound target and parent")
        raw = bound_raw(Path(event["_work"]), control)
        evidence.append(raw)
        candidate, references = event.get("candidate", {}), event.get("references", [])
        require(candidate.get("outcome") == "rejected" and len(references) == 1
                and references[0].get("outcome") == "rejected"
                and references[0].get("stage") == source_stage
                and references[0].get("reasonCode") == "zebra_rejected"
                and references[0].get("reason") == control.get("sourceDetail"),
                f"{name}: candidate/Zebra control outcome or source stage differs")
        projection = projections.get(control["rawSha256"])
        receipts = receipt_rows.get(control["rawSha256"], [])
        boundary = event.get("primitiveBoundary")
        require(boundary == {"blockHash": projection["hash"] if projection else None, "receipts": receipts}
                and (projection is None or projection["parentHash"] == control["parentHash"]),
                f"{name}: archived control does not match its raw projection and ordered native receipts")
        _control_nonmutation(comparisons, name, height, control["parentHash"])
        healthy = blocks[height]
        require(healthy["candidate"]["outcome"] == "accepted" and healthy["references"][0]["outcome"] == "accepted"
                and event["_archiveOrder"] < healthy["_archiveOrder"],
                f"{name}: original healthy repair was not accepted after the rejection")
        mutation = mutations.get(name, {})
        require(mutation.get("control") == name and mutation.get("target") == target
                and mutation.get("parentHeight") == height - 1 and mutation.get("parentHash") == control["parentHash"]
                and mutation.get("negativeRawSha256") == control["rawSha256"]
                and mutation.get("candidateResponse") == candidate["response"]
                and mutation.get("candidatePrimitiveReceipts") == receipts
                and mutation.get("references") == references
                and mutation.get("acceptedStateUnchanged") is True and mutation.get("actualOriginalControl") is True,
                f"{name}: rejected raw control did not retain its genuine candidate/reference mutation receipt")
        repair = repairs.get(name, {})
        original = repair.get("healthyOriginal", {})
        require(repair.get("control") == name and repair.get("target") == target
                and repair.get("acceptedStateUnchanged") is True and repair.get("actualOriginalRepair") is True
                and repair.get("parentHeight") == height - 1 and repair.get("negativeParentHash") == control["parentHash"]
                and repair.get("negativeRawSha256") == control["rawSha256"]
                and original == {"height": height, "parentHash": healthy["parentHash"], "blockHash": healthy["blockHash"],
                                 "rawSha256": healthy["rawSha256"]}
                and repair.get("acceptedCandidateResponse") == healthy["candidate"]["response"]
                and repair.get("acceptedPrimitiveReceipts") == healthy["acceptedLedgerObservation"]["primitiveReceipts"]
                and repair.get("references") == healthy["references"],
                f"{name}: rejection/repair receipt is not bound to the rejected raw and healthy original")
        report[name] = {"height": height, "parentHash": control["parentHash"], "rawSha256": control["rawSha256"],
                        "target": target, "repair": {"blockHash": healthy["blockHash"], "rawSha256": healthy["rawSha256"],
                                                       "response": healthy["candidate"]["response"]}}
        if target == "shielded_action_limit":
            require(projection is not None and not receipts
                    and candidate["response"].get("stage") == "prepare"
                    and candidate["response"].get("reasonCode") == "shielded_budget"
                    and references[0]["reason"].startswith("Block { source: TooManyShieldedActions {")
                    and 'pool: "shielded actions across all pools", count: 333, limit: 330' in references[0]["reason"],
                    f"{name}: mixed budget control did not stop at the decoded structural gate")
            coinbase, *ordinary = projection["transactions"]
            require(not coinbase["orchard"] and not coinbase["ironwood"]
                    and len(ordinary) == len({tx["hash"] for tx in ordinary}) == 111
                    and all(tx["version"] == 6 and tx["consensusBranchId"] == NU7_BRANCH
                            and len(tx["orchard"]["actions"]) == 2 and len(tx["ironwood"]["actions"]) == 1
                            and not (tx["saplingSpends"] or tx["saplingCommitments"] or tx["joinSplits"])
                            for tx in ordinary),
                    f"{name}: mixed budget projection did not contain 111 distinct, individually in-budget transactions")
            report[name]["budget"] = {"height": height, "distinctTransactionCount": len(ordinary),
                                      "orchardActions": 222, "ironwoodActions": 111, "globalActions": 333,
                                      "globalLimit": 330, "authorizationReached": False}
    return report


def _cold_replay(events: list[dict], profile_id: str, profile_sha256: str, landmarks: dict[str, int], terminal: int,
                 blocks: dict[int, dict], primary: dict[tuple[int, str], dict],
                 cold: dict[tuple[int, str], dict]) -> dict:
    records = [event for event in events if event.get("kind") == "nu7_cold_replay" and event.get("profileId") == profile_id]
    wanted = {**landmarks, "terminal": terminal}
    selected = {event.get("landmark"): event for event in records}
    require(len(selected) == len(records) and set(selected) == set(wanted),
            f"NU7 fresh-worker cold replay landmarks differ: missing={sorted(set(wanted) - set(selected))}")
    report = {}
    for name, height in wanted.items():
        event = selected[name]
        tip = blocks[height]["blockHash"]
        uninterrupted = _state(primary, height, tip)
        replayed = _state(cold, height, tip)
        require(event.get("height") == height and event.get("lane") == "cold"
                and event.get("profileSha256") == profile_sha256
                and event.get("candidateGenesisDerived") is True
                and event.get("referenceGenesisDerived") is True and event.get("snapshotImport") is False
                and uninterrupted["state"] == replayed["state"]
                and uninterrupted["storedNsmValueBalances"] == replayed["storedNsmValueBalances"]
                and uninterrupted["snapshots"] == replayed["snapshots"]
                and event.get("primaryCandidateSnapshot") == uninterrupted["snapshots"][0]["snapshot"]
                and event.get("coldCandidateSnapshot") == replayed["snapshots"][0]["snapshot"]
                and replayed["_archiveOrder"] < event["_archiveOrder"],
                f"NU7 cold replay {name} is not a fresh genesis-derived identical candidate state")
        report[name] = {"height": height, "primaryCandidateSnapshot": event["primaryCandidateSnapshot"],
                        "coldCandidateSnapshot": event["coldCandidateSnapshot"]}
    return report


def _reject_omissions(profile_id: str, families: dict) -> dict:
    """Prove that a complete scenario set cannot silently drop this lane's family."""
    from execution import InvalidObservation, scenario_receipts

    required = REQUIRED_FAMILIES[profile_id]
    observed = {family: count for family, count in families.items() if count > 0}
    scenario = [{"id": profile_id, "required_families": sorted(required)}]
    require(scenario_receipts(scenario, observed) == {profile_id: {family: observed[family] for family in sorted(required)}},
            "NU7 lane did not satisfy its full required family inventory")
    rejected = {}
    for family in sorted(required):
        try:
            scenario_receipts(scenario, {name: count for name, count in observed.items() if name != family})
        except InvalidObservation as error:
            require(str(error).endswith(f"did not execute required families: ['{family}']"),
                    f"{family}: omission reached an unrelated gate")
            rejected[family] = str(error)
        else:
            raise ValueError(f"NU7 qualification credited an omitted family: {family}")
    return rejected

def _observe_policy(program: Path, args: list[str], work: Path, name: str, schema: int) -> tuple[dict, list[dict]]:
    argv = [str(program), *args]
    invocation, stdout, stderr = (work / f"{name}.argv.json", work / f"{name}.json", work / f"{name}.stderr")
    invocation.write_text(json.dumps(argv) + "\n")
    with stdout.open("xb") as out, stderr.open("xb") as err:
        result = subprocess.run(argv, stdin=subprocess.DEVNULL, stdout=out, stderr=err, timeout=120)
    require(result.returncode == 0, f"{name}: NU7 policy observer failed; see {stderr}")
    report = _load(stdout)
    require((report.get("schemaVersion"), report.get("outcome")) == (schema, "ok"),
            f"{name}: malformed NU7 policy observer report")
    return report, [identity(path) for path in (invocation, stdout, stderr)]

def _nsm_claim_fields(claim: dict, name: str, height: int, vector: str, case: str) -> tuple:
    fields = ("fees", "coinbaseValue", "claimedInRange", "availableInRange", "feeInRange", "input", "accepted")
    require(isinstance(claim, dict) and all(field in claim for field in fields),
            f"{name}: malformed NSM {vector}/{case} claim at H{height}")
    return tuple(claim[field] for field in fields)


def _compare_nsm_accounting(candidate: dict, reference: dict, name: str, height: int) -> None:
    shared = ("scope", "sourceRefinement", "fractionNumerator", "reissuanceActive", "logicalParentReserve")
    require(isinstance(candidate, dict) and isinstance(reference, dict)
            and all(candidate.get(field) == reference.get(field) for field in shared)
            and candidate.get("scope") == NSM_R3_SCOPE
            and candidate.get("sourceRefinement") == NSM_R3_SOURCE_REFINEMENT,
            f"{name}: Lean and Zebra NSM component context differs at H{height}")
    candidate_vectors, reference_vectors = candidate.get("vectors"), reference.get("vectors")
    require(isinstance(candidate_vectors, list) and isinstance(reference_vectors, list)
            and [vector.get("id") for vector in candidate_vectors]
            == [vector.get("id") for vector in reference_vectors] == [f"fee-{fee}" for fee in NSM_R3_FEES],
            f"{name}: Lean and Zebra NSM component vectors differ at H{height}")
    shared_vector = ("id", "aggregateFees", "feePartition", "separatelyRoundedContribution",
                     "scheduledSubsidy", "additionalSubsidy", "reissuancePayout", "totalSubsidy",
                     "feeContribution", "minerEntitlement", "logicalParentReserve", "nextReserve", "exactCoinbase")
    for candidate_vector, reference_vector in zip(candidate_vectors, reference_vectors, strict=True):
        vector = candidate_vector["id"]
        differences = [field for field in shared_vector
                       if candidate_vector.get(field) != reference_vector.get(field)]
        require(not differences, f"{name}: Lean and Zebra NSM {vector} differ at H{height}: {differences}")
        candidate_claims, reference_claims = candidate_vector.get("claims"), reference_vector.get("claims")
        require(isinstance(candidate_claims, dict) and isinstance(reference_claims, dict)
                and set(candidate_claims) == set(reference_claims) == {"exact", "under", "over"},
                f"{name}: Lean and Zebra NSM {vector} omitted a claim control at H{height}")
        for case in ("exact", "under", "over"):
            model, source = candidate_claims[case], reference_claims[case]
            require(_nsm_claim_fields(model, name, height, vector, case)
                    == _nsm_claim_fields(source, name, height, vector, case),
                    f"{name}: Lean and Zebra NSM {vector}/{case} inputs differ at H{height}")
            require(model.get("modelVerdict", {}).get("origin")
                    == "Zcash.Validation.Historical.coinbaseOutputValue -> checkedCoinbaseClaim"
                    and source.get("referenceVerdict", {}).get("origin")
                    == "zebra_chain::parameters::subsidy::miner_fees_are_valid"
                    and source["referenceVerdict"].get("executed") is True,
                    f"{name}: NSM {vector}/{case} was not run through both coinbase components at H{height}")



def _policy_pair(lean: Path, zebra: Path, work: Path, name: str, document: Path, target: str,
                 heights: tuple[int, ...], stored_reserve: int | None,
                 prefix_index: Path | None = None, *, require_nu7: bool = True) -> tuple[dict[int, dict], list[dict]]:
    option = [] if stored_reserve is None else ["--stored-nsm-reserve", str(stored_reserve)]
    height_option = ["--heights", ",".join(map(str, heights))]
    candidate, evidence = _observe_policy(lean, [str(document), *height_option, *option], work, name + "-lean", 4)
    context = [] if prefix_index is None else ["--prefix-index", str(prefix_index)]
    reference, bound = _observe_policy(
        zebra, ["--observe-policy", target, *height_option, *option, *context], work, name + "-zebra", 3)
    evidence.extend(bound)
    expected_network = "mainnet" if target == "mainnet" else "testnet"
    require(reference.get("networkSemantics") == expected_network,
            f"{name}: native observer selected the wrong network semantics")
    if prefix_index is not None:
        require(reference.get("profileId") == _load(document)["profileId"],
                f"{name}: native observer selected the wrong configured profile")
    return _compare_policy_rows(candidate, reference, name, heights, require_nu7), evidence


def _compare_policy_rows(candidate, reference, name, heights, require_nu7):
    candidate_rows, reference_rows = candidate.get("observations"), reference.get("observations")
    require(isinstance(candidate_rows, list) and isinstance(reference_rows, list)
            and [row.get("height") for row in candidate_rows] == list(heights)
            and [row.get("height") for row in reference_rows] == list(heights),
            f"{name}: NU7 policy observers omitted or reordered heights")
    fields = ("height", "era", "branchId", "exactCoinbase", "eraSelection", "adapterCapability",
              "orchardRestricted", "orchardEnabled", "ironwoodEnabled", "orchardCircuit", "ironwoodCircuit",
              "orchardCanonicalProofs", "historyReset", "halving", "subsidy", "funding", "deferred",
              "lockboxDisbursements", "deferredNetChange", "totalSubsidy", "parentStoredNsmValueBalance",
              "nextNsmValueBalanceWithoutFees")
    rows = {}
    for observed, actual in zip(candidate_rows, reference_rows, strict=True):
        differences = [field for field in fields if observed.get(field) != actual.get(field)]
        require(not differences,
                f"{name}: Lean and Zebra NU7 policy values disagree at H{observed.get('height')}: {differences}")
        require(type(observed.get("subsidy")) is int and observed["subsidy"] > 0,
                f"{name}: policy row has no positive subsidy")
        if require_nu7:
            require(observed.get("era") == "nu7" and observed.get("branchId") == NU7_BRANCH,
                    f"{name}: policy row is not a NU7 observation")
            _compare_nsm_accounting(observed.get("nsmAccounting"), actual.get("nsmAccounting"),
                                    name, observed["height"])
        rows[observed["height"]] = observed
    return rows


def _public_direct(row: dict, name: str) -> dict:
    direct = [stream for stream in row["funding"] if stream["id"] == 2]
    require(len(direct) == 1 and direct[0]["scriptPubKey"] and direct[0]["encoded"]
            and type(direct[0]["index"]) is int and direct[0]["value"] > 0,
            f"{name}: actual direct NU7 funding recipient is absent")
    return direct[0]


def _merge_rows(*groups: dict[int, dict]) -> dict[int, dict]:
    rows = {}
    for group in groups:
        require(not set(rows) & set(group), "NU7 policy observation height was duplicated")
        rows.update(group)
    return rows


def _require_public_reserve(rows: dict[int, dict], activation: int, reissuance: int, halving: int,
                            expected_seed: int, name: str) -> None:
    at = rows[activation]
    require(at["parentStoredNsmValueBalance"] == 0 and at["totalSubsidy"] == at["subsidy"]
            and at["nextNsmValueBalanceWithoutFees"] == expected_seed,
            f"{name}: activation reserve receipt does not install the independent NU7 seed")
    for height, row in rows.items():
        if height > activation:
            require(row["parentStoredNsmValueBalance"] == 1,
                    f"{name}: NU7 stored reserve receipt did not use the supplied post-activation reserve")
    before, at_boundary, after = (rows[height] for height in (reissuance - 1, reissuance, reissuance + 1))
    require(before["totalSubsidy"] == before["subsidy"]
            and before["nextNsmValueBalanceWithoutFees"] == 1
            and all(row["totalSubsidy"] == row["subsidy"] + 1
                    and row["nextNsmValueBalanceWithoutFees"] == 0 for row in (at_boundary, after))
            and rows[halving - 1]["subsidy"] // 2 == rows[halving]["subsidy"]
            and expected_seed > 0,
            f"{name}: NU7 reissuance or halving arithmetic differs from Zebra's stored-reserve result")


def _require_public_activation_policy(rows: dict[int, dict], activation: int, name: str) -> None:
    predecessor, at, successor = (rows[height] for height in (activation - 1, activation, activation + 1))
    require((predecessor["era"], at["era"], successor["era"]) == ("nu6_3", "nu7", "nu7")
            and predecessor["branchId"] != NU7_BRANCH
            and at["branchId"] == successor["branchId"] == NU7_BRANCH
            and all(row["exactCoinbase"] for row in (predecessor, at, successor))
            and at["nsmAccounting"]["scope"] == NSM_R3_SCOPE
            and successor["nsmAccounting"]["scope"] == NSM_R3_SCOPE,
            f"{name}: public activation predecessor/successor policy selection changed")


def _nsm_coefficient(consensus: dict) -> int:
    interval = 3 * consensus["subsidy"]["postBlossomHalvingInterval"]
    require(interval > 0, "NU7 R3 selected a zero post-NU7 halving interval")
    return 6_931_680_000 // interval


def _r3_case_id(network: str, parent_reserve: int, height: int) -> str:
    return f"nu7-r3-{network}-r{parent_reserve}-h{height}"


def _r3_heights(parent_reserve: int, reissuance: int) -> tuple[int, ...]:
    # Before reissuance, MAX_MONEY cannot also absorb a positive aggregate-fee contribution.
    # The at/after MAX_MONEY vectors retain the upper-bound payout coverage.
    return ((reissuance, reissuance + 1) if parent_reserve == NSM_R3_PARENT_RESERVES[-1]
            else (reissuance - 1, reissuance, reissuance + 1))


def _r3_inventory(records: list[dict], network: str, reissuance: int) -> dict[str, dict]:
    expected = {_r3_case_id(network, reserve, height)
                for reserve in NSM_R3_PARENT_RESERVES
                for height in _r3_heights(reserve, reissuance)}
    indexed = {record.get("id"): record for record in records}
    require(len(indexed) == len(records) and set(indexed) == expected,
            f"NU7 R3 arithmetic vector inventory omitted: {sorted(expected - set(indexed))}")
    return indexed


def _collect_r3_vectors(lean: Path, zebra: Path, work: Path, network: str, document: Path, target: str,
                        reissuance: int, prefix_index: Path | None = None) -> tuple[list[dict], list[dict]]:
    records, evidence = [], []
    for reserve in NSM_R3_PARENT_RESERVES:
        heights = _r3_heights(reserve, reissuance)
        rows, bound = _policy_pair(
            lean, zebra, work, f"{network}-nu7-r3-r{reserve}", document, target, heights, reserve, prefix_index)
        evidence.extend(bound)
        for height, row in rows.items():
            records.append({
                "id": _r3_case_id(network, reserve, height),
                "outcome": "matched",
                "scope": NSM_R3_SCOPE,
                "network": network,
                "parentReserve": reserve,
                "height": height,
                "scheduledSubsidy": row["subsidy"],
                "deferredNetChange": row["deferredNetChange"],
                "nsmAccounting": row["nsmAccounting"],
            })
    return records, evidence


def _require_r3_claim(claim: dict, fees: int, coinbase: int, accepted: bool, case: str, record: dict) -> None:
    require(isinstance(claim, dict)
            and (claim.get("fees"), claim.get("coinbaseValue"), claim.get("accepted"))
            == (fees, coinbase, accepted)
            and claim.get("input", {}).get("kind") == "transparent_only",
            f"{record['id']}: NSM {case} exact-coinbase control is not discriminating")


def _validate_r3_vectors(records: list[dict], network: str, activation: int, reissuance: int, seed: int,
                         coefficient: int) -> dict[str, dict]:
    indexed = _r3_inventory(records, network, reissuance)
    for reserve in NSM_R3_PARENT_RESERVES:
        for height in _r3_heights(reserve, reissuance):
            record = indexed[_r3_case_id(network, reserve, height)]
            arithmetic = record.get("nsmAccounting")
            require(isinstance(arithmetic, dict), f"{record['id']}: NSM accounting component is absent")
            logical_parent = seed if height == activation else reserve
            reissuing = height >= reissuance
            require(record["scope"] == NSM_R3_SCOPE
                    and arithmetic.get("scope") == NSM_R3_SCOPE
                    and arithmetic.get("sourceRefinement") == NSM_R3_SOURCE_REFINEMENT
                    and (arithmetic.get("fractionNumerator"), arithmetic.get("reissuanceActive"),
                         arithmetic.get("logicalParentReserve")) == (coefficient, reissuing, logical_parent),
                    f"{record['id']}: source refinement or supplied NSM context changed")
            vectors = arithmetic.get("vectors")
            require(isinstance(vectors, list)
                    and [vector.get("id") for vector in vectors] == [f"fee-{fee}" for fee in NSM_R3_FEES],
                    f"{record['id']}: aggregate-fee vector inventory is incomplete")
            for fees, vector in zip(NSM_R3_FEES, vectors, strict=True):
                additional = ((logical_parent * coefficient + NSM_DENOMINATOR - 1) // NSM_DENOMINATOR
                              if reissuing else 0)
                contribution, miner = 6 * fees // 10, fees - 6 * fees // 10
                next_reserve = logical_parent - additional + contribution
                total_subsidy = record["scheduledSubsidy"] + additional
                exact_coinbase = total_subsidy - record["deferredNetChange"] + miner
                expected = (f"fee-{fees}", fees, record["scheduledSubsidy"], additional, additional,
                            total_subsidy, contribution, miner, logical_parent, next_reserve, exact_coinbase)
                observed = (vector.get("id"), vector.get("aggregateFees"), vector.get("scheduledSubsidy"),
                            vector.get("additionalSubsidy"), vector.get("reissuancePayout"),
                            vector.get("totalSubsidy"), vector.get("feeContribution"),
                            vector.get("minerEntitlement"), vector.get("logicalParentReserve"),
                            vector.get("nextReserve"), vector.get("exactCoinbase"))
                require(observed == expected,
                        f"{record['id']}: independently derived NSM arithmetic differs for aggregate fees {fees}")
                _require_r3_claim(vector.get("claims", {}).get("exact"), fees, exact_coinbase, True, "exact", record)
                _require_r3_claim(vector.get("claims", {}).get("under"), fees, exact_coinbase - 1, False, "under", record)
                _require_r3_claim(vector.get("claims", {}).get("over"), fees, exact_coinbase + 1, False, "over", record)
                if fees == 2:
                    require(vector.get("feePartition") == [1, 1]
                            and vector.get("separatelyRoundedContribution") == 0
                            and contribution == 1,
                            f"{record['id']}: aggregate [1, 1] fee rounding was not observed")
                else:
                    require(vector.get("feePartition") == []
                            and vector.get("separatelyRoundedContribution") == 0,
                            f"{record['id']}: unrequested fee partition changed")
    return indexed


def _r3_discriminations(mainnet: dict[str, dict], configured: dict[str, dict],
                        main_reissuance: int, configured_reissuance: int) -> list[dict]:
    public_id = _r3_case_id("mainnet", 10_000_000_000, main_reissuance)
    configured_id = _r3_case_id("configured-testnet", 10_000_000_000, configured_reissuance)
    public = mainnet[public_id]["nsmAccounting"]["vectors"][0]
    configured_vector = configured[configured_id]["nsmAccounting"]["vectors"][0]
    wrong_coefficient = (10_000_000_000 * 1_376 + NSM_DENOMINATOR - 1) // NSM_DENOMINATOR
    public_coefficient_in_configured_context = (
        10_000_000_000 * 1_375 + NSM_DENOMINATOR - 1) // NSM_DENOMINATOR
    partition = mainnet[public_id]["nsmAccounting"]["vectors"][2]
    require(public["additionalSubsidy"] == 1_375 and public["additionalSubsidy"] != wrong_coefficient
            and configured_vector["additionalSubsidy"] == 8_022_777
            and configured_vector["additionalSubsidy"] != public_coefficient_in_configured_context
            and partition["feeContribution"] == 1
            and partition["separatelyRoundedContribution"] == 0,
            "NU7 R3 arithmetic discrimination did not change its targeted observation")
    return [
        {"id": "nu7-r3-wrong-positive-coefficient-1376", "outcome": "numerically-distinguished",
         "caseId": public_id, "observation": "additionalSubsidy", "observed": public["additionalSubsidy"],
         "wrongValue": wrong_coefficient, "sourceOperator": "source-nsm-positive-coefficient-1376"},
        {"id": "nu7-r3-public-configured-coefficient-mixup", "outcome": "numerically-distinguished",
         "caseId": configured_id, "observation": "additionalSubsidy",
         "observed": configured_vector["additionalSubsidy"], "wrongValue": public_coefficient_in_configured_context,
         "sourceOperator": "source-nsm-public-configured-coefficient-mixup"},
        {"id": "nu7-r3-aggregate-fee-rounding", "outcome": "numerically-distinguished",
         "caseId": public_id, "observation": "feeContribution", "observed": partition["feeContribution"],
         "wrongValue": partition["separatelyRoundedContribution"], "sourceOperator": "source-nsm-fee-partition-rounding"},
    ]


def _r3_omission_control(records: list[dict], network: str, reissuance: int) -> dict:
    omitted = _r3_case_id(network, 10_000_000_000, reissuance)
    try:
        _r3_inventory([record for record in records if record["id"] != omitted], network, reissuance)
    except ValueError as error:
        diagnostic = str(error)
        require(diagnostic == f"NU7 R3 arithmetic vector inventory omitted: ['{omitted}']",
                f"{omitted}: R3 omission reached an unrelated gate: {diagnostic}")
        return {"id": f"omit-{omitted}", "outcome": "behavioral-kill", "caseId": omitted,
                "diagnostic": diagnostic}
    raise ValueError("NU7 R3 qualification credited an omitted arithmetic vector")


def qualify_nu7_public_parameters(root: Path, work: Path, lean: Path, zebra: Path, configured: Path,
                                  prefix_index: Path) -> tuple[dict, dict, list[dict]]:
    """Bind paired public/configured NU7 policy rows and their real Zebra arithmetic."""
    work.mkdir()
    mainnet = root / "profiles/zcash-historical-mainnet-nu7.json"
    testnet_source = root / "profiles/configured-regtest-nu5-sprout.json"
    mainnet_document = _load(mainnet)
    testnet_document = public_testnet_parameters(deepcopy(mainnet_document), _load(testnet_source))
    testnet_consensus = testnet_document["consensus"]
    testnet_consensus["nu7"] = {"initialNsmValueBalance": 55_768_414_957, "nsmReissuanceHeight": 7_305_222}
    for stream in testnet_consensus["subsidy"]["fundingStreams"]:
        if stream["startHeight"] == 3_536_500:
            stream["endHeight"] = PINNED_REFERENCE_STREAM_END["testnet"]
    testnet = work / "public-testnet-nu7-parameters.json"
    testnet.write_text(json.dumps(testnet_document, indent=2) + "\n")
    configured_document = _load(configured)
    main_consensus = mainnet_document["consensus"]
    main_activation, main_reissuance, main_halving = 3_543_405, 8_939_664, 6_132_390
    test_activation, test_reissuance, test_halving = 4_465_026, 7_305_222, 4_497_948
    require(main_consensus["nu7"] == {"initialNsmValueBalance": 36_858_445_520,
                                      "nsmReissuanceHeight": main_reissuance}
            and testnet_consensus["activations"]["nu7"] == test_activation
            and {stream["endHeight"] for stream in testnet_consensus["subsidy"]["fundingStreams"]
                 if stream["startHeight"] == 3_536_500} == {test_halving}
            and configured_document["network"]["kind"] == "configured_regtest"
            and configured_document["network"]["addressNetwork"] == "testnet"
            and configured_document["consensus"]["nu7"] == {"initialNsmValueBalance": SEED,
                                                            "nsmReissuanceHeight": PRIMARY_REISSUANCE},
            "NU7 public/configured inputs do not select the actual parameter deployments")
    main_activation_rows, evidence = _policy_pair(
        lean, zebra, work, "mainnet-nu7-activation", mainnet, "mainnet", (main_activation,), None)
    main_stored_rows, bound = _policy_pair(
        lean, zebra, work, "mainnet-nu7-stored", mainnet, "mainnet",
        (3_612_389, 3_612_390, 3_612_391, main_halving - 1, main_halving,
         main_reissuance - 1, main_reissuance, main_reissuance + 1), 1)
    evidence.extend(bound)
    test_activation_rows, bound = _policy_pair(
        lean, zebra, work, "testnet-nu7-activation", testnet, "testnet", (test_activation,), None)
    evidence.extend(bound)
    test_stored_rows, bound = _policy_pair(
        lean, zebra, work, "testnet-nu7-stored", testnet, "testnet",
        (test_activation + 1, test_halving - 1, test_halving, test_reissuance - 1, test_reissuance,
         test_reissuance + 1), 1)
    evidence.extend(bound)
    configured_activation_rows, bound = _policy_pair(
        lean, zebra, work, "configured-nu7-activation", configured, str(configured), (ACTIVATION,), None, prefix_index)
    evidence.extend(bound)
    configured_stored_rows, bound = _policy_pair(
        lean, zebra, work, "configured-nu7-stored", configured, str(configured),
        (ACTIVATION + 1, PRIMARY_REISSUANCE - 1, PRIMARY_REISSUANCE, PRIMARY_REISSUANCE + 1,
         PRIMARY_HALVING - 1, PRIMARY_HALVING), 1, prefix_index)
    evidence.extend(bound)
    main_activation_policy, bound = _policy_pair(
        lean, zebra, work, "mainnet-nu7-activation-policy", mainnet, "mainnet",
        (main_activation - 1, main_activation, main_activation + 1), 0, require_nu7=False)
    evidence.extend(bound)
    test_activation_policy, bound = _policy_pair(
        lean, zebra, work, "testnet-nu7-activation-policy", testnet, "testnet",
        (test_activation - 1, test_activation, test_activation + 1), 0, require_nu7=False)
    evidence.extend(bound)

    main_r3_vectors, bound = _collect_r3_vectors(
        lean, zebra, work, "mainnet", mainnet, "mainnet", main_reissuance)
    evidence.extend(bound)
    test_r3_vectors, bound = _collect_r3_vectors(
        lean, zebra, work, "testnet", testnet, "testnet", test_reissuance)
    evidence.extend(bound)
    configured_r3_vectors, bound = _collect_r3_vectors(
        lean, zebra, work, "configured-testnet", configured, str(configured), PRIMARY_REISSUANCE, prefix_index)
    evidence.extend(bound)
    main_coefficient = _nsm_coefficient(main_consensus)
    test_coefficient = _nsm_coefficient(testnet_consensus)
    configured_coefficient = _nsm_coefficient(configured_document["consensus"])
    require((main_coefficient, test_coefficient, configured_coefficient) == (1_375, 1_375, 8_022_777),
            "NU7 R3 independent coefficient derivation selected the wrong public or configured deployment")
    main_r3 = _validate_r3_vectors(
        main_r3_vectors, "mainnet", main_activation, main_reissuance,
        main_consensus["nu7"]["initialNsmValueBalance"], main_coefficient)
    test_r3 = _validate_r3_vectors(
        test_r3_vectors, "testnet", test_activation, test_reissuance,
        testnet_consensus["nu7"]["initialNsmValueBalance"], test_coefficient)
    configured_r3 = _validate_r3_vectors(
        configured_r3_vectors, "configured-testnet", ACTIVATION, PRIMARY_REISSUANCE, SEED, configured_coefficient)
    r3_controls = _r3_discriminations(main_r3, configured_r3, main_reissuance, PRIMARY_REISSUANCE)
    r3_omissions = [
        _r3_omission_control(main_r3_vectors, "mainnet", main_reissuance),
        _r3_omission_control(test_r3_vectors, "testnet", test_reissuance),
        _r3_omission_control(configured_r3_vectors, "configured-testnet", PRIMARY_REISSUANCE),
    ]

    evidence = [identity(mainnet), identity(testnet_source), identity(testnet), identity(configured), identity(prefix_index), *evidence]
    main_rows = _merge_rows(main_activation_rows, main_stored_rows)
    test_rows = _merge_rows(test_activation_rows, test_stored_rows)
    configured_rows = _merge_rows(configured_activation_rows, configured_stored_rows)
    _require_public_reserve(main_rows, main_activation, main_reissuance, main_halving,
                            main_consensus["nu7"]["initialNsmValueBalance"], "Mainnet")
    _require_public_reserve(test_rows, test_activation, test_reissuance, test_halving,
                            testnet_consensus["nu7"]["initialNsmValueBalance"], "Testnet")
    _require_public_reserve(configured_rows, ACTIVATION, PRIMARY_REISSUANCE, PRIMARY_HALVING, SEED,
                            "configured Testnet")
    _require_public_activation_policy(main_activation_policy, main_activation, "Mainnet")
    _require_public_activation_policy(test_activation_policy, test_activation, "Testnet")
    before, rotation, after = (main_rows[height] for height in (3_612_389, 3_612_390, 3_612_391))
    recipient_before, recipient, recipient_after = (_public_direct(row, "Mainnet") for row in (before, rotation, after))
    require(recipient_before["index"] == 11 and recipient["index"] == recipient_after["index"] == 12
            and recipient_before["scriptPubKey"] != recipient["scriptPubKey"]
            and recipient["scriptPubKey"] == recipient_after["scriptPubKey"]
            and not test_rows[test_halving]["funding"] and not main_rows[main_halving]["funding"],
            "NU7 public recipient rotation or exclusive funding end differs from Zebra")
    ledger = {
        "mainnet": {"activation": main_activation, "recipientRotation": 3_612_390, "halving": main_halving,
                    "reissuance": main_reissuance, "rows": main_rows, "r3Vectors": main_r3_vectors,
                    "activationPolicy": {"scope": "supplied_context_policy", "rows": main_activation_policy}},
        "testnet": {"activation": test_activation, "halving": test_halving, "reissuance": test_reissuance,
                    "rows": test_rows, "r3Vectors": test_r3_vectors,
                    "activationPolicy": {"scope": "supplied_context_policy", "rows": test_activation_policy}},
        "configuredTestnet": {"activation": ACTIVATION, "halving": PRIMARY_HALVING,
                              "reissuance": PRIMARY_REISSUANCE, "rows": configured_rows,
                              "r3Vectors": configured_r3_vectors},
        "r3": {"scope": NSM_R3_SCOPE, "sourceRefinement": NSM_R3_SOURCE_REFINEMENT,
               "coefficients": {"mainnet": main_coefficient, "testnet": test_coefficient,
                                "configuredTestnet": configured_coefficient},
               "operatorControls": r3_controls, "omissionControls": r3_omissions},
    }
    vector_count = sum(len(row["nsmAccounting"]["vectors"])
                       for rows in (main_r3, test_r3, configured_r3) for row in rows.values())
    return {NU7_PUBLIC_PARAMETER_FAMILY: 1, NU7_ACCOUNTING_VECTOR_FAMILY: vector_count}, ledger, evidence


def qualify_nu7_ledger(work: Path, profile_path: Path, public_families: dict | None = None) -> tuple[dict, dict, list[dict], dict]:
    """Return source-bound observed families and the compact decisive NU7 ledger."""
    profile = _load(profile_path)
    profile_id = profile.get("profileId")
    require(profile_id in REQUIRED_FAMILIES, f"unknown NU7 historical profile {profile_id!r}")
    funding = profile_id == FUNDING_PROFILE
    consensus = profile["consensus"]
    activation = consensus["activations"].get("nu7")
    nu7 = consensus.get("nu7")
    expected_end = FUNDING_END if funding else PRIMARY_END
    reissuance = FUNDING_REISSUANCE if funding else PRIMARY_REISSUANCE
    require(activation == ACTIVATION and isinstance(nu7, dict) and nu7.get("initialNsmValueBalance") == SEED
            and nu7.get("nsmReissuanceHeight") == reissuance,
            "NU7 evidence profile changed its activation, seed, or reissuance deployment")
    subsidy = consensus["subsidy"]
    require(subsidy.get("postBlossomHalvingInterval") == 288
            and 3 * subsidy["postBlossomHalvingInterval"] == 864
            and 6_931_680_000 // 864 == 8_022_777,
            "NU7 profile does not have the independently checked configured interval/coefficient")

    retained = work / "inputs/corpus"
    manifest = _load(retained / "manifest.json")
    require(manifest.get("profileId") == profile_id and manifest.get("lastHeight") == expected_end,
            "NU7 retained corpus is not the selected bounded profile")
    generation = manifest.get("generation", {})
    require(isinstance(generation.get("nu7"), dict) and generation["nu7"].get("activation") == ACTIVATION
            and generation["nu7"].get("reissuanceHeight") == reissuance
            and generation["nu7"].get("proofCircuit") == "PostNu6_3",
            "NU7 corpus generation does not bind the selected deployment")
    if funding:
        require(generation["nu7"].get("regeneratedAfterHeight") == 411,
                "NU7 funding corpus does not disclose the independently regenerated ancestry suffix")
    else:
        require(generation["nu7"].get("retainedPrefixThrough") == 479
                and generation["nu7"].get("headerContextCompleteHeight") == 593,
                "NU7 primary corpus does not declare the retained H0–479 prefix")

    index_wire = (retained / "prefix.index.jsonl").read_bytes().splitlines(keepends=True)
    prefix_length, prefix_digest = (412, FUNDING_PREFIX_SHA256) if funding else (480, PRIMARY_PREFIX_SHA256)
    require(sha256(b"".join(index_wire[:prefix_length])).hexdigest() == prefix_digest,
            "NU7 fixture did not retain its selected baseline prefix byte for byte")
    indexed = [json.loads(line) for line in index_wire]
    require([row["height"] for row in indexed] == list(range(expected_end + 1)),
            "NU7 retained prefix index is incomplete or reordered")
    index = {row["height"]: row for row in indexed}
    evidence = [identity(retained / name) for name in ("manifest.json", "prefix.index.jsonl", "controls.index.jsonl")]
    prefix_binding = {}
    for height in range(ACTIVATION):
        row = index[height]
        raw = bound_raw(work, row)
        evidence.append(raw)
        prefix_binding[height] = row["rawSha256"]
    require(sum(_scheduled(consensus, height) for height in range(1, ACTIVATION)) == SCHEDULED_THROUGH_PREDECESSOR,
            "NU7 source scheduled issuance through H479 disagrees with the independent arithmetic")

    events = []
    with (work / "events.jsonl").open("rb") as stream:
        for order, line in enumerate(stream):
            event = json.loads(line)
            event["_archiveOrder"] = order
            event["_work"] = str(work)
            events.append(event)
    blocks, comparisons = {}, {}
    cold_comparisons = {}
    for event in events:
        if event.get("lane") != "primary":
            if event.get("lane") == "cold" and event.get("kind") == "complete_state_equal":
                key = event["height"], event["label"]
                require(key not in cold_comparisons, f"duplicate NU7 cold state comparison {key}")
                cold_comparisons[key] = event
            continue
        if event.get("kind") == "block":
            height = event["height"]
            require(height not in blocks, f"H{height}: duplicate NU7 original event")
            blocks[height] = event
        elif event.get("kind") == "complete_state_equal":
            key = event["height"], event["label"]
            require(key not in comparisons, f"duplicate NU7 state comparison {key}")
            comparisons[key] = event
    require(set(blocks) == set(range(1, expected_end + 1)), "NU7 primary ledger does not retain every accepted original")

    log = work / "logs/primary-modern-primitives.stdout.raw"
    evidence.append(identity(log))
    _require_hello(log, profile_id)
    projections, receipt_rows = frames(log)
    before_seed = _state(comparisons, ACTIVATION - 2, blocks[ACTIVATION - 2]["blockHash"])
    require(before_seed["state"]["nsmValueBalance"] == 0, "H478: NU7 exposed its logical seed too early")
    predecessor = _state(comparisons, ACTIVATION - 1, blocks[ACTIVATION - 1]["blockHash"])
    pre_state = predecessor["state"]
    require(pre_state["nsmValueBalance"] == SEED
            and predecessor["storedNsmValueBalances"] == {"candidate": 0, "canopy-reference": 0}
            and _issued(pre_state) == ISSUED_THROUGH_PREDECESSOR
            and SCHEDULED_THROUGH_PREDECESSOR - _issued(pre_state) == SEED,
            "H479: logical seed interpretation is not independently bridged to the retained issued prefix")
    crypto_versions = set()
    transitions = {}
    positive_fees = 0
    parent_reserve, parent_issued = SEED, ISSUED_THROUGH_PREDECESSOR
    for height in range(ACTIVATION, expected_end + 1):
        event = blocks[height]
        row = index[height]
        projection, receipts = projections.get(row["rawSha256"]), receipt_rows.get(row["rawSha256"], [])
        require(projection is not None and projection.get("rawSha256") == row["rawSha256"]
                and projection.get("hash") == row["blockHash"]
                and projection.get("parentHash") == blocks[height - 1]["blockHash"]
                and event.get("rawSha256") == row["rawSha256"] and event.get("blockHash") == row["blockHash"]
                and event.get("candidate", {}).get("outcome") == "accepted"
                and len(event.get("references", [])) == 1 and event["references"][0].get("outcome") == "accepted",
                f"H{height}: NU7 original is not ordered candidate/Zebra acceptance for its retained raw")
        observation = event.get("acceptedLedgerObservation", {})
        require(observation.get("rawBoundProjection") == projection and observation.get("primitiveReceipts") == receipts
                and observation.get("nativeSuppliedMonetaryState") is False,
                f"H{height}: NU7 ledger substituted or supplied native component evidence")
        assert_bound_receipts(event, projection, receipts, manifest["profileSha256"])
        require(all(receipt.get("ok") is True for receipt in receipts), f"H{height}: healthy NU7 original has a failed primitive receipt")
        transactions = projection["transactions"]
        fees = _fees(transactions, receipts)
        if height == 482:
            require(fees == [1, 1], "H482: two distinct one-zatoshi fees did not reach aggregate rounding")
        total_fees = sum(fees)
        positive_fees += total_fees
        contribution = 6 * total_fees // 10
        scheduled = _scheduled(consensus, height)
        additional = (parent_reserve * 8_022_777 + NSM_DENOMINATOR - 1) // NSM_DENOMINATOR if height >= reissuance else 0
        reserve = parent_reserve - additional + contribution
        issued = parent_issued + scheduled + additional - contribution
        if (height, "accepted") in comparisons:
            state = _state(comparisons, height, row["blockHash"])["state"]
            require(state["nsmValueBalance"] == reserve and _issued(state) == issued,
                    f"H{height}: NU7 reserve/issued conservation differs from independently derived fees")
        transitions[height] = {"fees": total_fees, "contribution": contribution, "scheduled": scheduled,
                               "additional": additional, "parentReserve": parent_reserve, "reserve": reserve}
        require(0 <= reserve <= subsidy["maxMoney"], f"H{height}: NU7 reserve is out of range")
        parent_reserve, parent_issued = reserve, issued
        crypto_versions.update(_authorized_versions(transactions, receipts, height))
    require(positive_fees > 0 and crypto_versions == {5, 6},
            "NU7 lane lacks positive aggregate fees or genuine V5/V6 crypto work")

    activation_state = _state(comparisons, ACTIVATION, blocks[ACTIVATION]["blockHash"])["state"]
    require(activation_state["nsmValueBalance"] == transitions[ACTIVATION]["reserve"]
            and transitions[ACTIVATION]["parentReserve"] == SEED and transitions[ACTIVATION]["additional"] == 0,
            "H480: seed was not installed exactly once before fee accumulation")
    require(transitions[reissuance - 1]["additional"] == 0 and transitions[reissuance]["additional"] > 0,
            "NU7 reissuance boundary is not strict")
    if not funding:
        require(transitions[PRIMARY_HALVING]["scheduled"] * 2 == transitions[PRIMARY_HALVING - 1]["scheduled"],
                "NU7 configured halving is not strict")

    if not funding:
        header_comparison = _state(comparisons, 593, blocks[593]["blockHash"])
        headers = _snapshot_component(work, header_comparison, 593, "headers", evidence)
        require(len(headers) == HEADER_CAPACITY and header_comparison.get("counts", [None])[0] == HEADER_CAPACITY,
                "NU7 header snapshot did not retain the complete 102+11 context")
        parent = _state(comparisons, ACTIVATION - 1, blocks[ACTIVATION - 1]["blockHash"])
        child = _state(comparisons, ACTIVATION, blocks[ACTIVATION]["blockHash"])
        coinbase, = projections[blocks[ACTIVATION]["rawSha256"]]["transactions"]
        orchard = coinbase.get("orchard") or {}
        ironwood = coinbase.get("ironwood") or {}
        pool_changes = {"sprout": (0, 0), "sapling": (len(coinbase["saplingCommitments"]), -coinbase["saplingBalance"]),
                        "orchard": (len(orchard.get("actions", ())), -orchard.get("valueBalance", 0)),
                        "ironwood": (len(ironwood.get("actions", ())), -ironwood.get("valueBalance", 0))}
        for pool, anchors, nullifiers in (("sprout", "sproutAnchors", "sproutNullifiers"),
                                         ("sapling", "saplingAnchors", "saplingNullifiers"),
                                         ("orchard", "orchardAnchors", "orchardNullifiers"),
                                         ("ironwood", "ironwoodAnchors", "ironwoodNullifiers")):
            before, after = parent["state"], child["state"]
            leaves, change = pool_changes[pool]
            require(after[pool + "LeafCount"] == before[pool + "LeafCount"] + leaves
                    and after[pool + "ValueBalance"] == before[pool + "ValueBalance"] + change
                    and (leaves > 0 or all(before[pool + field] == after[pool + field]
                                           for field in ("Root", "Frontier"))),
                    f"H480: NU7 reset changed {pool} beyond its actual coinbase effects")
            before_anchors = _snapshot_component(work, parent, ACTIVATION - 1, anchors, evidence)
            after_anchors = _snapshot_component(work, child, ACTIVATION, anchors, evidence)
            before_nullifiers = _snapshot_component(work, parent, ACTIVATION - 1, nullifiers, evidence)
            after_nullifiers = _snapshot_component(work, child, ACTIVATION, nullifiers, evidence)
            if pool in {"orchard", "ironwood"}:
                old_anchors = read_hash_map(before_anchors, f"H479: {pool} anchors").items()
                new_anchors = read_hash_map(after_anchors, f"H480: {pool} anchors").items()
                old_nullifiers = read_hash_map(before_nullifiers, f"H479: {pool} nullifiers")
                new_nullifiers = read_hash_map(after_nullifiers, f"H480: {pool} nullifiers")
            else:
                old_anchors = {entry["root"] if pool == "sprout" else entry for entry in before_anchors}
                new_anchors = {entry["root"] if pool == "sprout" else entry for entry in after_anchors}
                old_nullifiers, new_nullifiers = set(before_nullifiers), set(after_nullifiers)
            require(old_anchors <= new_anchors, f"H480: NU7 reset erased {pool} anchors")
            require(old_nullifiers == new_nullifiers, f"H480: coinbase-only activation changed {pool} nullifiers")
        require(parent["state"]["history"]["branchId"] != NU7_BRANCH
                and child["state"]["history"]["branchId"] == NU7_BRANCH
                and child["state"]["history"]["leafCount"] == 1,
                "H480: NU7 history epoch did not reset after retaining inherited state")

    expected_controls = FUNDING_CONTROLS if funding else PRIMARY_CONTROLS
    repair_events = [event for event in events if event.get("kind") == "nu7_control_repair"]
    repairs = {event.get("control"): event for event in repair_events}
    require(len(repairs) == len(repair_events), "NU7 repair receipt names are duplicated")
    mutation_events = [event for event in events if event.get("kind") == "nu7_control_mutation"]
    mutations = {event.get("control"): event for event in mutation_events}
    require(len(mutations) == len(mutation_events) and set(mutations) == set(expected_controls),
            "NU7 raw control mutation inventory differs from the selected fixtures")
    require(set(repairs) == set(expected_controls), "NU7 raw repair inventory differs from the selected fixtures")
    control_report = _require_controls(
        events, comparisons, blocks, expected_controls, repairs, mutations, projections, receipt_rows, evidence)
    if not funding:
        require(generation["nu7"].get("mixedShieldedBudget") == control_report["nu7-mixed-shielded-budget"]["budget"],
                "NU7 corpus mixed budget declaration does not match the decoded structural result")
    reject_parent = blocks[ACTIVATION - 1]["blockHash"]
    reject_snapshot = (ACTIVATION - 1, "nu7-activation-claim-after")
    require(comparisons[reject_snapshot]["storedNsmValueBalances"] == {"candidate": 0, "canopy-reference": 0},
            "H480: a rejected activation candidate installed the stored seed")
    omitted_comparison = {key: row for key, row in comparisons.items() if key != reject_snapshot}
    try:
        _control_nonmutation(omitted_comparison, "nu7-activation-claim", ACTIVATION, reject_parent)
    except ValueError as error:
        require(str(error) == "nu7-activation-claim: rejected raw control lost a complete parent-state comparison",
                f"NU7 comparison omission reached an unrelated gate: {error}")
        comparison_omission = str(error)
    else:
        raise ValueError("NU7 qualification credited an omitted activation-state comparison")
    mixed_raw = blocks[483]["rawSha256"]
    missing_pool = [receipt for receipt in receipt_rows[mixed_raw]
                    if (receipt["job"]["kind"], receipt["job"]["txIndex"]) != (15, 1)]
    try:
        _authorized_versions(projections[mixed_raw]["transactions"], missing_pool, 483)
    except ValueError as error:
        require(str(error) == "missing successful native job 15 for transaction 1",
                f"NU7 Ironwood witness omission reached an unrelated gate: {error}")
        native_omission = str(error)
    else:
        raise ValueError("NU7 qualification credited an omitted native Ironwood witness")

    landmarks = FUNDING_LANDMARKS if funding else PRIMARY_LANDMARKS
    cold = _cold_replay(events, profile_id, manifest["profileSha256"], landmarks, expected_end,
                        blocks, comparisons, cold_comparisons)
    landmark_report = {}
    for name, height in {**landmarks, "terminal": expected_end}.items():
        state_event = _state(comparisons, height, blocks[height]["blockHash"])
        landmark_report[name] = {"height": height, "blockHash": blocks[height]["blockHash"],
                                 "rawSha256": blocks[height]["rawSha256"], "state": state_event["state"]}

    funding_report = {}
    if funding:
        streams = {stream["id"]: stream for stream in subsidy["fundingStreams"]}
        direct = streams.get(2)
        deferred = streams.get(3)
        require(isinstance(direct, dict) and isinstance(deferred, dict)
                and (direct["startHeight"], direct["endHeight"], direct["numerator"], direct["denominator"])
                == (296, FUNDING_STREAM_END, 8, 100)
                and (deferred["startHeight"], deferred["endHeight"], deferred["numerator"], deferred["denominator"])
                == (296, FUNDING_STREAM_END, 12, 100)
                and deferred["recipients"] == [{"kind": "deferred"}],
                "NU7 funding profile does not declare the live direct/deferred pair")
        require(_funding_recipient(consensus, direct, FUNDING_ROTATION - 1)[0] == 31
                and _funding_recipient(consensus, direct, FUNDING_ROTATION)[0] == 32
                and _funding_recipient(consensus, direct, FUNDING_ROTATION - 1)[1]["scriptPubKey"]
                != _funding_recipient(consensus, direct, FUNDING_ROTATION)[1]["scriptPubKey"]
                and canonical_p2pkh(_funding_recipient(consensus, direct, FUNDING_ROTATION)[1]["scriptPubKey"]),
                "NU7 funding profile does not independently select its recipient rotation")
        for height in (479, 480, 481, FUNDING_REISSUANCE, FUNDING_ROTATION, FUNDING_STREAM_END - 1):
            recipient_index, recipient = _funding_recipient(consensus, direct, height)
            subsidy_at = _scheduled(consensus, height)
            if height >= ACTIVATION:
                subsidy_at += transitions[height]["additional"]
            payment = _funding_payment(projections[blocks[height]["rawSha256"]], recipient, subsidy_at, direct, height)
            payment["recipientIndex"] = recipient_index
            funding_report[str(height)] = payment
        require(funding_report[str(FUNDING_REISSUANCE)]["value"]
                > transitions[FUNDING_REISSUANCE]["scheduled"] * direct["numerator"] // direct["denominator"],
                "reissuance did not distinguish total-subsidy funding from scheduled-only funding")
        deferred_value = pre_state["deferredValueBalance"]
        for height, reward in transitions.items():
            if height < FUNDING_STREAM_END:
                deferred_value += (reward["scheduled"] + reward["additional"]) * deferred["numerator"] // deferred["denominator"]
            if (height, "accepted") in comparisons:
                state = _state(comparisons, height, blocks[height]["blockHash"])["state"]
                require(state["deferredValueBalance"] == deferred_value,
                        f"H{height}: deferred accrual did not match the actual funded subsidy or exclusive end")
        after = projections[blocks[FUNDING_STREAM_END]["rawSha256"]]["transactions"][0]["outputs"]
        prior_scripts = {row["scriptPubKey"] for row in direct["recipients"]}
        require(not any(output["scriptPubKey"] in prior_scripts and output["value"] > 0 for output in after),
                "H506: actual coinbase retains a funding payment after the exclusive stream end")
        funding_report[str(FUNDING_STREAM_END)] = {"height": FUNDING_STREAM_END, "payment": None}

    if funding:
        families = {
            "nu7-funding-profile-and-prefix-provenance": 1,
            "nu7-funding-native-branch-and-crypto": len(crypto_versions),
            "nu7-funding-seed-storage-interpretation": 1,
            "nu7-funding-reserve-accounting": len(transitions),
            "nu7-funding-payments-rotation-end": len(funding_report),
            "nu7-funding-reject-repair-nonmutation": len(control_report),
            "nu7-funding-cold-replay": len(cold),
        }
    else:
        require(public_families is not None
                and set(public_families) == {
                    NU7_PUBLIC_PARAMETER_FAMILY, NU7_ACCOUNTING_VECTOR_FAMILY, DIFFICULTY_VECTOR_FAMILY}
                and public_families[NU7_PUBLIC_PARAMETER_FAMILY] == 1
                and public_families[NU7_ACCOUNTING_VECTOR_FAMILY] > 0
                and public_families[DIFFICULTY_VECTOR_FAMILY] > 0,
                "NU7 primary receipt lacks paired policy, accounting, or exact difficulty vector observations")
        families = {
            "nu7-profile-and-prefix-provenance": 1,
            "nu7-native-branch-and-crypto": len(crypto_versions),
            "nu7-seed-storage-interpretation": 1,
            "nu7-fee-reserve-accounting": len(transitions),
            "nu7-reissuance-and-halving": 2,
            "nu7-header-context-capacity": 1,
            "nu7-inherited-pools-and-history-reset": 5,
            "nu7-reject-repair-nonmutation": len(control_report),
            "nu7-cold-replay": len(cold),
            **public_families,
        }
    omissions = _reject_omissions(profile_id, families)
    omissions.update({"nu7-activation-state-comparison": comparison_omission,
                      "nu7-native-ironwood-receipt": native_omission})
    ledger = {
        "profileId": profile_id,
        "profileSha256": manifest["profileSha256"],
        "prefix": {"through": ACTIVATION - 1, "rawSha256ByHeight": prefix_binding},
        "landmarks": landmark_report,
        "accounting": {
            "scheduledThroughPredecessor": SCHEDULED_THROUGH_PREDECESSOR,
            "issuedThroughPredecessor": ISSUED_THROUGH_PREDECESSOR,
            "seed": SEED,
            "coefficient": 8_022_777,
            "transitions": transitions,
        },
        "controls": control_report,
        "coldReplay": cold,
    }
    if funding:
        ledger["fundingPayments"] = funding_report
    return families, ledger, evidence, omissions
