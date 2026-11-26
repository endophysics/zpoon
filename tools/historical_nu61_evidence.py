"""Bind configured NU6.1 ledger observations to original bytes and native receipts."""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import subprocess

from historical_nu5_evidence import bound_raw, frames, lines, require
from historical_nu6_evidence import (
    BALANCES, assert_bound_receipts, claim_value, compared, ordinary_fees, p2pkh_signature_witness,
)
from observations import identity

NU6_ACTIVATION = 280
NU61_ACTIVATION = 296
FUNDING_PERIOD = 300
MATURITY_PREDECESSOR = 395
MATURITY = 396
RESTRICTION_START = 408
NU62_ACTIVATION = 412
NU6_BRANCH = 0xc8e71055
NU61_BRANCH = 0x4DEC4DF0

NU61_CONTROLS = {
    "nu61-false-nu6-height": (296, "coinbase_height", "prepare", "bip34", None),
    "nu61-wrong-v5-branch": (296, "nu6_1_branch_id", "prepare", "transaction_version", None),
    "nu61-missing-lockbox-chunk": (296, "funding_stream", "finalize", "funding", None),
    "nu61-old-history-root": (297, "history_reset", "finalize", "commitment", None),
    "nu61-old-v4-sapling-authorization": (300, "sapling_spend_auth", "finalize", "native_invalid", 6),
    "nu61-old-v5-transparent-authorization": (300, "transparent_ecdsa", "finalize", "native_invalid", 1),
    "nu61-stale-direct-recipient": (300, "funding_stream", "finalize", "funding", None),
    "nu61-lockbox-spend-before-maturity": (395, "coinbase_maturity", "prepare", "immature_coinbase", None),
    "nu61-orchard-restricted-ordinary": (408, "orchard_restricted", "prepare", "orchard_restricted", None),
    "nu61-orchard-restricted-coinbase": (408, "orchard_restricted", "prepare", "orchard_restricted", None),
    "nu61-orchard-restricted-output-only": (408, "orchard_restricted", "prepare", "orchard_restricted", None),
    "nu61-orchard-restricted-late": (411, "orchard_restricted", "prepare", "orchard_restricted", None),
}

COMPONENT_CASES = {
    "predecessor-below-payout-but-final-nonnegative",
    "predecessor-equals-payout",
    "final-deferred-underflow",
    "checked-order-max-coordinate",
    "zero-subsidy-fixed-payout",
}
COMPONENT_ANCHORS = {
    "subsidyValidation", "minerFeeValidation", "deferredStateCalculation", "nonFinalizedCommit",
    "finalizedCheckpointCommit", "finalizedContextualCommit", "blockPoolFold", "poolInstallation",
}


def _decimal(value: object, label: str) -> None:
    require(isinstance(value, str) and value.lstrip("-").isdigit(), f"NU6.1 accounting {label} is not a decimal amount")


def _component_stage(value: object, label: str) -> None:
    require(isinstance(value, dict) and set(value) == {"stage", "source", "result"}
            and isinstance(value["stage"], str) and value["stage"]
            and isinstance(value["source"], str) and value["source"],
            f"NU6.1 accounting {label} has an invalid stage observation")
    result = value["result"]
    require(isinstance(result, dict) and result.get("outcome") in {"ok", "error"},
            f"NU6.1 accounting {label} has no native outcome")
    if result["outcome"] == "ok":
        observed = result.get("observed")
        require(set(result) == {"outcome", "observed"} and isinstance(observed, dict)
                and all(isinstance(key, str) and isinstance(item, str) for key, item in observed.items()),
                f"NU6.1 accounting {label} has malformed native values")
    else:
        require(set(result) == {"outcome", "error"} and isinstance(result.get("error"), str) and result["error"],
                f"NU6.1 accounting {label} has malformed native error")


def validate_nu61_accounting_component(observation: dict) -> int:
    """Validate the result shape of the pinned Zebra accounting characterization."""
    require(observation.get("schemaVersion") == 1
            and observation.get("scope") == "native-nu61-accounting-characterization",
            "NU6.1 accounting probe has an unexpected schema or scope")
    anchors = observation.get("nativeAnchors")
    require(isinstance(anchors, dict) and set(anchors) == COMPONENT_ANCHORS
            and all(isinstance(value, str) and value for value in anchors.values()),
            "NU6.1 accounting probe does not name every native call-path anchor")
    cases = observation.get("cases")
    require(isinstance(cases, dict) and set(cases) == COMPONENT_CASES,
            "NU6.1 accounting probe has a changed named-case inventory")
    for name, case in cases.items():
        require(isinstance(case, dict) and set(case) == {"stage", "typedInputs", "construction", "preconditions", "nativeVotes"}
                and case["stage"] == "native-accounting", f"NU6.1 accounting {name} has the wrong stage")
        typed = case["typedInputs"]
        require(isinstance(typed, dict) and set(typed) == {"network", "height", "parentPools", "coinbaseTransparentCoordinate", "nonCoinbaseFeeInput"}
                and isinstance(typed["network"], str) and typed["network"],
                f"NU6.1 accounting {name} lacks typed inputs")
        for field in ("height", "coinbaseTransparentCoordinate", "nonCoinbaseFeeInput"):
            _decimal(typed[field], f"{name}/{field}")
        pools = typed["parentPools"]
        require(isinstance(pools, dict) and set(pools) == {"transparent", "sprout", "sapling", "orchard", "deferred", "ironwood", "nsm"},
                f"NU6.1 accounting {name} lacks complete parent pools")
        for field, value in pools.items():
            _decimal(value, f"{name}/parentPools/{field}")
        for section in ("construction", "preconditions", "nativeVotes"):
            stages = case[section]
            require(isinstance(stages, dict) and stages, f"NU6.1 accounting {name} has no {section}")
            for stage, result in stages.items():
                require(isinstance(stage, str) and stage, f"NU6.1 accounting {name} has an unnamed {section} stage")
                _component_stage(result, f"{name}/{section}/{stage}")
    networks = observation.get("publicNetworks")
    require(isinstance(networks, dict) and set(networks) == {"mainnet", "default-testnet"},
            "NU6.1 accounting probe omits a pinned public-network observation")
    for name, network in networks.items():
        require(isinstance(network, dict) and set(network) == {
            "nu6Activation", "nu61Activation", "preActivationDeferredSegments", "preActivationReserve",
            "lockboxTotal", "reserveMatchesLockboxTotal", "fixedLockboxOutputs", "fixedScriptValueMultiplicity",
        }, f"NU6.1 accounting {name} public observation has the wrong fields")
        for field in ("nu6Activation", "nu61Activation", "preActivationReserve", "lockboxTotal"):
            _decimal(network[field], f"{name}/{field}")
        require(type(network["reserveMatchesLockboxTotal"]) is bool
                and isinstance(network["preActivationDeferredSegments"], list)
                and isinstance(network["fixedLockboxOutputs"], list)
                and isinstance(network["fixedScriptValueMultiplicity"], dict),
                f"NU6.1 accounting {name} public observation is malformed")

    def observed(case: str, section: str, stage: str) -> dict:
        result = cases[case][section][stage]["result"]
        require(result["outcome"] == "ok", f"NU6.1 accounting {case}/{stage} did not reach its observed success stage")
        return result["observed"]

    discriminating = cases["predecessor-below-payout-but-final-nonnegative"]
    require(discriminating["typedInputs"]["parentPools"]["deferred"] == "9"
            and observed("predecessor-below-payout-but-final-nonnegative", "construction", "selector") == {
                "actualBlockFees": "0", "actualSubsidyPlusFees": "9", "blockSubsidy": "9",
                "deferredContribution": "1", "lockboxTotal": "10", "reconstructedStateDelta": "-9",
            }
            and observed("predecessor-below-payout-but-final-nonnegative", "preconditions", "predecessor-and-payout")[
                "discriminatingDomain"] == "true"
            and observed("predecessor-below-payout-but-final-nonnegative", "nativeVotes", "state-and-subsidy-agree")[
                "equal"] == "true"
            and observed("predecessor-below-payout-but-final-nonnegative", "nativeVotes", "value-balance-install")[
                "installeddeferred"] == "0",
            "NU6.1 accounting probe lost the D < L <= D + C characterization")
    require(cases["predecessor-equals-payout"]["typedInputs"]["parentPools"]["deferred"] == "10"
            and observed("predecessor-equals-payout", "nativeVotes", "value-balance-install")["installeddeferred"] == "1",
            "NU6.1 accounting probe lost the exact-exhaustion installation witness")
    underflow = cases["final-deferred-underflow"]["nativeVotes"]["value-balance-install"]["result"]
    require(cases["final-deferred-underflow"]["typedInputs"]["parentPools"]["deferred"] == "8"
            and underflow["outcome"] == "error" and isinstance(underflow.get("error"), str) and underflow["error"],
            "NU6.1 accounting probe lost the final deferred underflow witness")
    checked = observed("checked-order-max-coordinate", "preconditions", "checked-evaluation-order")
    require(cases["checked-order-max-coordinate"]["typedInputs"]["coinbaseTransparentCoordinate"] == "2100000000000000"
            and checked["alternativeQPlusContributionThenPayout"].startswith("error:")
            and checked["nativeOrderQPlusDelta"].startswith("ok:"),
            "NU6.1 accounting probe lost the checked evaluation-order witness")
    zero_subsidy = observed("zero-subsidy-fixed-payout", "construction", "selector")
    require(zero_subsidy["blockSubsidy"] == "0" and zero_subsidy["lockboxTotal"] == "2"
            and observed("zero-subsidy-fixed-payout", "nativeVotes", "miner-fees-are-valid")["validated"] == "true",
            "NU6.1 accounting probe lost the zero-subsidy fixed-payout witness")
    for name, network in networks.items():
        reserve = 0
        start = int(network["nu6Activation"])
        for segment in network["preActivationDeferredSegments"]:
            require(isinstance(segment, dict) and set(segment) == {
                "startInclusive", "endExclusive", "deferredContributionPerBlock", "reserveAfterSegment"},
                f"NU6.1 accounting {name} has malformed public accrual segment")
            begin, end, rate, reported = (int(segment[field]) for field in (
                "startInclusive", "endExclusive", "deferredContributionPerBlock", "reserveAfterSegment"))
            require(begin == start and end >= begin, f"NU6.1 accounting {name} public accrual is discontinuous")
            reserve += (end - begin) * rate
            require(reserve == reported, f"NU6.1 accounting {name} public reserve recurrence is wrong")
            start = end
        require(start == int(network["nu61Activation"]) and reserve == int(network["preActivationReserve"])
                and reserve == int(network["lockboxTotal"]) and network["reserveMatchesLockboxTotal"] is True,
                f"NU6.1 accounting {name} public reserve does not match its activation payout")
        outputs = network["fixedLockboxOutputs"]
        require(len(outputs) == 10 and all(isinstance(row, dict) and set(row) == {"address", "scriptPubKey", "value"}
                                            and isinstance(row["address"], str) and row["address"]
                                            and isinstance(row["scriptPubKey"], str) and row["scriptPubKey"].startswith("a914")
                                            and row["scriptPubKey"].endswith("87") and int(row["value"]) > 0
                                            for row in outputs)
                and sum(int(row["value"]) for row in outputs) == reserve,
                f"NU6.1 accounting {name} public fixed payout is not ten P2SH occurrences")
        multiplicity = Counter(f"{row['scriptPubKey']}:{row['value']}" for row in outputs)
        require(network["fixedScriptValueMultiplicity"] == dict(multiplicity),
                f"NU6.1 accounting {name} public payout multiplicity changed")
    return len(cases)


def observe_nu61_accounting_component(work: Path, probe: Path) -> tuple[dict, list[dict]]:
    """Run and retain the pinned Zebra component characterization without synthesizing it."""
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, f"NU6.1 accounting probe repeated JSON key {key!r}")
            result[key] = value
        return result

    work.mkdir()
    command = [str(probe), "--nu61-accounting"]
    invocation, stdout, stderr = (work / "invocation.json", work / "zebra.json", work / "zebra.stderr")
    with invocation.open("x", encoding="utf-8") as stream:
        json.dump({"argv": command, "executable": identity(probe, executable=True)}, stream, indent=2)
    with stdout.open("xb") as out, stderr.open("xb") as err:
        status = subprocess.run(command, stdin=subprocess.DEVNULL, stdout=out, stderr=err, check=False).returncode
    require(status == 0, f"NU6.1 accounting probe failed ({status}); see {stderr}")
    observation = json.loads(stdout.read_bytes(), object_pairs_hook=unique)
    require(isinstance(observation, dict), "NU6.1 accounting probe did not return an object")
    validate_nu61_accounting_component(observation)
    return observation, [identity(invocation), identity(stdout), identity(stderr)]


def _height_claim(transaction: dict, expected: int, label: str) -> None:
    try:
        script = bytes.fromhex(transaction["inputs"][0]["scriptSig"])
    except (IndexError, KeyError, TypeError, ValueError) as error:
        raise ValueError(f"{label}: coinbase height claim is malformed") from error
    require(script and script[0] < len(script)
            and int.from_bytes(script[1:1 + script[0]], "little") == expected,
            f"{label}: coinbase has the wrong claimed height")


def _require_original(event: dict, height: int, blocks: dict, projected: dict, receipts: dict, comparisons: dict,
                      profile: str) -> tuple[dict, list[dict], dict]:
    raw = event.get("rawSha256")
    parent = blocks[height - 1]["blockHash"]
    projection = projected.get(raw, {})
    native = receipts.get(raw, [])
    original = event.get("acceptedLedgerObservation", {})
    require(event.get("height") == height and event.get("candidate", {}).get("outcome") == "accepted"
            and event.get("canopyFullCommitPresent") and len(event.get("references", [])) == 1
            and projection.get("hash") == event.get("blockHash") and projection.get("parentHash") == parent
            and original.get("rawBoundProjection") == projection and original.get("primitiveReceipts") == native
            and original.get("nativeSuppliedMonetaryState") is False,
            f"{height}: original bytes, result, or granular native receipt is unbound")
    assert_bound_receipts(event, projection, native, profile)
    require(all(receipt["ok"] for receipt in native), f"{height}: accepted original has failed native work")
    comparison = compared(comparisons, height, "accepted", event["blockHash"])
    return projection, native, comparison


def _funding_requirements(rules: dict, height: int) -> tuple[list[dict], list[dict], int]:
    funding = rules.get("funding")
    lockbox = rules.get("lockboxDisbursements")
    deferred = rules.get("deferred")
    require(isinstance(funding, list) and isinstance(lockbox, list) and type(deferred) is int and deferred >= 0,
            f"{height}: policy lacks selected funding, payout, or contribution")
    direct = [row for row in funding if row.get("scriptPubKey") is not None]
    require(all(type(row.get("value")) is int and row["value"] >= 0 and isinstance(row["scriptPubKey"], str)
                for row in direct), f"{height}: selected direct funding is malformed")
    require(all(isinstance(row, dict) and set(row) == {"address", "scriptPubKey", "value"}
                and isinstance(row["address"], str) and row["address"]
                and isinstance(row["scriptPubKey"], str) and row["scriptPubKey"]
                and type(row["value"]) is int and row["value"] > 0 for row in lockbox),
            f"{height}: selected lockbox disbursement is malformed")
    payout = sum(row["value"] for row in lockbox)
    require(type(rules.get("deferredNetChange")) is int and rules["deferredNetChange"] == deferred - payout,
            f"{height}: selected signed deferred delta is not contribution minus payout")
    require(bool(lockbox) == (height == NU61_ACTIVATION),
            f"{height}: lockbox selection is not activation-only")
    return direct, lockbox, payout


def _component_lines(work: Path, comparisons: dict, height: int, name: str, bound: list[dict]) -> list[dict]:
    event = comparisons[height, "accepted"]
    snapshot = next((row["snapshot"] for row in event["snapshots"] if row["source"] == "candidate"), None)
    require(isinstance(snapshot, dict), f"{height}: candidate snapshot is absent")
    observed = next((row["sha256"] for row in snapshot.get("componentSha256", []) if row.get("component") == name), None)
    path = work / "snapshots/primary" / f"{height:010d}-accepted" / "candidate" / f"{name}.jsonl"
    actual = identity(path)
    require(actual["sha256"] == observed, f"{height}: {name} component changed after comparison")
    bound.append(actual)
    return list(lines(path))


def _control_projection(name: str, event: dict, height: int, blocks: dict, comparisons: dict, projected: dict,
                        receipts: dict, profile: str) -> tuple[dict, list[dict], dict]:
    _, target, stage, code, native_kind = NU61_CONTROLS[name]
    control, candidate = event["control"], event["candidate"]
    raw = control["rawSha256"]
    parent = blocks[height - 1]["blockHash"]
    projection = projected.get(raw, {})
    attempted = receipts.get(raw, [])
    require(event.get("height") == height and control.get("target") == target
            and control.get("witnessHeight") == height
            and projection.get("parentHash") == control.get("parentHash") == parent,
            f"{name}: control changed its actual parent, target, or witness height")
    assert_bound_receipts(event, projection, attempted, profile)
    before, after = (compared(comparisons, height - 1, f"{name}-{when}", parent) for when in ("before", "after"))
    require(before["state"] == after["state"] and before["snapshots"] == after["snapshots"],
            f"{name}: rejected control changed either compared state")
    response, peers = candidate["response"], event["references"]
    require(event.get("kind") == "consensus_control" and len(peers) == 1
            and response.get("outcome") == peers[0].get("outcome") == "rejected"
            and response.get("stage") == stage and response.get("reasonCode") == code
            and candidate.get("failedNativeKind") == native_kind,
            f"{name}: control did not reject at its intended candidate rule")
    if native_kind is None:
        require(all(receipt["ok"] is True for receipt in attempted),
                f"{name}: contextual rejection has failed native work")
    else:
        require(attempted and attempted[-1]["job"]["kind"] == native_kind and attempted[-1]["ok"] is False
                and all(receipt["ok"] is True for receipt in attempted[:-1]),
                f"{name}: targeted native failure is not terminal and first")
    return projection, attempted, {"rawSha256": raw, "parentHash": parent, "candidate": response,
                                   "reference": peers[0], "before": before["snapshots"], "after": after["snapshots"],
                                   "receipts": attempted}


def validate_nu61_ledger(blocks: dict, comparisons: dict, controls: dict, handoff: dict, projected: dict,
                          receipts: dict, policy: dict, profile: str, accounting: dict) -> tuple[dict, dict]:
    """Validate the configured NU6.1 interval without trusting corpus declarations."""
    require(handoff.get("height") == NU6_ACTIVATION and handoff.get("parentHash") == blocks[NU6_ACTIVATION - 1]["blockHash"]
            and handoff.get("candidateProvider") == "existing_modern_session"
            and handoff.get("referenceProvider") == "existing_canopy_zebra_session"
            and handoff.get("providerRestarted") is False,
            "NU6.1 observations are not from the continuously retained modern session")
    require(set(NU61_CONTROLS) <= controls.keys(), "NU6.1 required positive or negative observation is missing")
    component_cases = validate_nu61_accounting_component(accounting)

    states, rows, ordering = {}, {}, []
    prior_event = blocks.get(NU61_ACTIVATION - 1, {})
    _, _, prior_comparison = _require_original(prior_event, NU61_ACTIVATION - 1, blocks, projected, receipts, comparisons, profile)
    states[NU61_ACTIVATION - 1] = prior_comparison["state"]
    for height in range(NU61_ACTIVATION, NU62_ACTIVATION):
        event = blocks.get(height, {})
        projection, native, comparison = _require_original(event, height, blocks, projected, receipts, comparisons, profile)
        after, before = comparison["state"], states[height - 1]
        states[height] = after
        rules = policy.get(height, {})
        require(rules.get("era") == "nu6_1" and rules.get("branchId") == NU61_BRANCH
                and rules.get("exactCoinbase") is True
                and rules.get("adapterCapability", {}).get("historicalAdapterSupportsHeight") is True,
                f"{height}: policy does not select supported NU6.1")
        transactions = projection.get("transactions")
        require(isinstance(transactions, list) and transactions,
                f"{height}: original block projection has no coinbase transaction")
        require(all(tx.get("version") == 4 or tx.get("version") == 5 and tx.get("consensusBranchId") == NU61_BRANCH
                    for tx in transactions), f"{height}: original transaction uses the wrong NU6.1 context")
        fees, ordered = ordinary_fees(transactions, native)
        ordering.extend(ordered)
        direct, lockbox, _ = _funding_requirements(rules, height)
        outputs = Counter((output["scriptPubKey"], output["value"]) for output in transactions[0]["outputs"])
        obligations = Counter((row["scriptPubKey"], row["value"]) for row in [*direct, *lockbox])
        require(not (obligations - outputs), f"{height}: one combined funding/lockbox output multiset is incomplete")
        subsidy, claimed, fees_total = rules.get("subsidy"), claim_value(transactions[0]), sum(fees)
        net = rules["deferredNetChange"]
        require(type(subsidy) is int and subsidy >= 0 and claimed + net == subsidy + fees_total,
                f"{height}: independently derived coinbase accounting equality failed")
        require(after["deferredValueBalance"] - before["deferredValueBalance"] == net
                and sum(after[key] - before[key] for key in BALANCES) == subsidy,
                f"{height}: signed deferred or total tracked-value transition is unexplained")
        rows[height] = {
            "height": height, "rawSha256": projection["rawSha256"], "blockHash": projection["hash"],
            "parentHash": projection["parentHash"], "subsidy": subsidy, "fees": fees_total,
            "coinbaseClaim": claimed, "deferredContribution": rules["deferred"], "lockbox": lockbox,
            "deferredNetChange": net, "direct": direct,
            "before": {key: before[key] for key in BALANCES}, "after": {key: after[key] for key in BALANCES},
            "stateFingerprints": {row["source"]: row["snapshot"]["stateSha256"] for row in comparison["snapshots"]},
            "receipts": native,
        }

    activation = rows[NU61_ACTIVATION]
    require(activation["before"]["deferredValueBalance"] == 525_000_000
            and activation["lockbox"] and len(activation["lockbox"]) == 10
            and {row["value"] for row in activation["lockbox"]} == {52_500_000}
            and len({row["scriptPubKey"] for row in activation["lockbox"]}) == 1
            and next(iter({row["scriptPubKey"] for row in activation["lockbox"]})).startswith("a914")
            and next(iter({row["scriptPubKey"] for row in activation["lockbox"]})).endswith("87")
            and sum(row["value"] for row in activation["lockbox"]) == 525_000_000
            and activation["deferredContribution"] == activation["after"]["deferredValueBalance"] == 37_500_000
            and activation["deferredNetChange"] == -487_500_000,
            "NU6.1 activation does not independently witness the configured reserve, ten P2SH payouts, and contribution")
    require(Counter((row["scriptPubKey"], row["value"]) for row in rows[FUNDING_PERIOD - 1]["direct"])
            != Counter((row["scriptPubKey"], row["value"]) for row in rows[FUNDING_PERIOD]["direct"]),
            "NU6.1 funding period did not select a distinct direct-recipient obligation")
    require(states[NU61_ACTIVATION - 1]["history"]["branchId"] == NU6_BRANCH
            and states[NU61_ACTIVATION]["history"]["branchId"] == NU61_BRANCH
            and states[NU61_ACTIVATION]["history"]["leafCount"] == 1
            and states[NU62_ACTIVATION - 1]["history"]["leafCount"] == NU62_ACTIVATION - NU61_ACTIVATION,
            "NU6.1 history did not retain the parent before resetting its new epoch")

    negatives = {}
    control_projections = {}
    for name, (height, _, _, _, _) in NU61_CONTROLS.items():
        projection, attempted, report = _control_projection(name, controls[name], height, blocks, comparisons, projected, receipts, profile)
        control_projections[name] = projection
        negatives[name] = report
        if name == "nu61-false-nu6-height":
            _height_claim(projection["transactions"][0], NU61_ACTIVATION - 1, name)
        if name == "nu61-wrong-v5-branch":
            require(any(transaction.get("version") == 5 and transaction.get("consensusBranchId") != NU61_BRANCH
                        for transaction in projection["transactions"]),
                    "NU6.1 branch control did not alter an embedded V5 branch")
        if name == "nu61-old-history-root":
            require(projection.get("commitment") != projected[rows[297]["rawSha256"]].get("commitment"),
                    "NU6.1 history control did not replace the accepted new-epoch commitment")
        if name == "nu61-missing-lockbox-chunk":
            outputs = Counter((output["scriptPubKey"], output["value"]) for output in projection["transactions"][0]["outputs"])
            required = Counter((row["scriptPubKey"], row["value"]) for row in [*activation["direct"], *activation["lockbox"]])
            require(required - outputs, "NU6.1 missing-lockbox control still satisfies the combined output multiset")
        if name == "nu61-old-v5-transparent-authorization":
            healthy = projected[rows[height]["rawSha256"]]["transactions"]
            wrong, correct = projection["transactions"][1], healthy[1]
            tx_effects = ("hash", "version", "consensusBranchId", "outputs", "lockTime", "expiryHeight")
            require(projection["transactions"][0] == healthy[0]
                    and tuple(wrong[field] for field in tx_effects) == tuple(correct[field] for field in tx_effects)
                    and correct["version"] == 5 and correct["consensusBranchId"] == NU61_BRANCH
                    and wrong["authDigest"] != correct["authDigest"]
                    and len(wrong["inputs"]) == len(correct["inputs"]) == 1,
                    f"{name}: the rejected and accepted V5 effects or wire branch differ")
            i_old, i_new = wrong["inputs"][0], correct["inputs"][0]
            require({k: v for k, v in i_old.items() if k != "scriptSig"}
                    == {k: v for k, v in i_new.items() if k != "scriptSig"}
                    and i_old["scriptSig"] != i_new["scriptSig"]
                    and all(p2pkh_signature_witness(txin["scriptSig"]) for txin in (i_old, i_new)),
                    f"{name}: did not isolate a change of the V5 P2PKH signature")
            successful = [r for r in rows[height]["receipts"] if r["job"]["kind"] == 1 and r["job"]["txIndex"] == 1]
            require(len(successful) == 1 and successful[0]["ok"] and attempted[-1]["code"] == "script"
                    and attempted[-1]["job"]["txIndex"] == 1
                    and attempted[-1]["job"]["previousOutputs"] == successful[0]["job"]["previousOutputs"],
                    f"{name}: missing matched failed and successful native ZIP 244 script receipts")
        if name == "nu61-old-v4-sapling-authorization":
            wrong = projection["transactions"][1]
            correct = projected[rows[301]["rawSha256"]]["transactions"][1]
            require(wrong["version"] == correct["version"] == 4
                    and wrong.get("consensusBranchId") is correct.get("consensusBranchId") is None
                    and wrong["saplingSpends"] == correct["saplingSpends"] and bool(correct["saplingSpends"])
                    and any(r["ok"] and r["job"]["kind"] == 6 and r["job"]["txIndex"] == 1 for r in rows[301]["receipts"]),
                    f"{name}: the otherwise valid V4 Sapling spend did not authorize in NU6.1")
        if name == "nu61-stale-direct-recipient":
            old = {"scriptPubKey": rows[FUNDING_PERIOD - 1]["direct"][0]["scriptPubKey"],
                   "value": rows[FUNDING_PERIOD - 1]["direct"][0]["value"]}
            require(old in projection["transactions"][0]["outputs"],
                    "NU6.1 stale-recipient control does not pay the prior selected recipient")
        if name.startswith("nu61-orchard-restricted"):
            require(not attempted, f"{name}: restricted Orchard action issued a prohibited native job")


    activation_coinbase = projected[rows[NU61_ACTIVATION]["rawSha256"]]["transactions"][0]
    payout_outputs = {(activation_coinbase["hash"], index): output
                      for index, output in enumerate(activation_coinbase["outputs"])
                      if (output["scriptPubKey"], output["value"])
                      in Counter((row["scriptPubKey"], row["value"]) for row in activation["lockbox"])}
    require(len(payout_outputs) >= 10, "NU6.1 activation did not expose every payout output occurrence")
    pre_maturity_inputs = {(item["prevHash"], item["index"])
                           for transaction in control_projections["nu61-lockbox-spend-before-maturity"]["transactions"][1:]
                           for item in transaction.get("inputs", [])}
    maturity_projection = projected[rows[MATURITY]["rawSha256"]]
    mature_inputs = {(item["prevHash"], item["index"])
                     for transaction in maturity_projection["transactions"][1:]
                     for item in transaction.get("inputs", [])}
    require(pre_maturity_inputs & payout_outputs.keys() and mature_inputs & payout_outputs.keys(),
            "NU6.1 maturity controls do not spend an actual activation payout")
    maturity_receipts = [receipt for receipt in rows[MATURITY]["receipts"] if receipt["job"]["kind"] == 1 and receipt["ok"]]
    require(any(any((output["scriptPubKey"], output["value"])
                    in {(row["scriptPubKey"], row["value"]) for row in activation["lockbox"]}
                    for output in receipt["job"]["previousOutputs"])
                for receipt in maturity_receipts),
            "NU6.1 mature payout spend lacks its bound successful script receipt")

    for height in (RESTRICTION_START - 1, RESTRICTION_START, NU62_ACTIVATION - 1):
        row = policy.get(height, {})
        require(row.get("orchardRestricted") is (RESTRICTION_START <= height < NU62_ACTIVATION),
                f"{height}: temporary Orchard restriction has the wrong height scope")
    restriction_transactions = projected[rows[RESTRICTION_START]["rawSha256"]]["transactions"]
    require({transaction["version"] for transaction in restriction_transactions} == {4, 5}
            and all(transaction.get("orchard") is None for transaction in restriction_transactions)
            and any(receipt["ok"] and receipt["job"]["kind"] == 11
                    for receipt in rows[RESTRICTION_START - 1]["receipts"])
            and all(states[height][field] == states[RESTRICTION_START - 1][field]
                    for height in range(RESTRICTION_START, NU62_ACTIVATION)
                    for field in ("orchardValueBalance", "orchardRoot", "orchardFrontier")),
            "NU6.1 restriction did not preserve the Orchard state or allow ordinary non-Orchard formats")
    def orchard_components(height: int) -> dict:
        compared_state = comparisons[height, "accepted"]
        candidate = next(item["snapshot"] for item in compared_state["snapshots"] if item["source"] == "candidate")
        return {item["component"]: item["sha256"] for item in candidate["componentSha256"]
                if item["component"] in {"orchardAnchors", "orchardNullifiers"}}

    orchard_before = orchard_components(RESTRICTION_START - 1)
    require(set(orchard_before) == {"orchardAnchors", "orchardNullifiers"}
            and all(orchard_components(height) == orchard_before for height in range(RESTRICTION_START, NU62_ACTIVATION)),
            "accepted Orchard restriction tail changed the compared anchor or nullifier sets")
    ordinary = control_projections["nu61-orchard-restricted-ordinary"]["transactions"]
    coinbase = control_projections["nu61-orchard-restricted-coinbase"]["transactions"]
    output_only = control_projections["nu61-orchard-restricted-output-only"]["transactions"]
    require(any(transaction.get("orchard") is not None for transaction in ordinary[1:])
            and coinbase[0].get("orchard") is not None
            and any((bundle := transaction.get("orchard")) is not None and not bundle.get("enableSpends")
                    and bundle.get("enableOutputs") for transaction in output_only),
            "NU6.1 Orchard controls do not distinguish ordinary, coinbase, and output-only actions")
    late = control_projections["nu61-orchard-restricted-late"]["transactions"]
    require(any((bundle := transaction.get("orchard")) is not None and bundle.get("enableSpends")
                and bundle.get("anchor") == states[RESTRICTION_START - 1]["orchardRoot"]
                for transaction in late),
            "NU6.1 late restriction control does not spend the retained pre-restriction Orchard note")
    for control, (height, _, _, _, _) in NU61_CONTROLS.items():
        require(controls[control].get("_archiveOrder", -1) < blocks[height].get("_archiveOrder", -1),
                f"{control}: its healthy accepted original was not observed in the same retained session")


    for control, healthy in (("nu61-false-nu6-height", NU61_ACTIVATION),
                             ("nu61-old-history-root", 297),
                             ("nu61-lockbox-spend-before-maturity", MATURITY),
                             ("nu61-orchard-restricted-ordinary", RESTRICTION_START + 1)):
        require(controls[control].get("_archiveOrder", -1) < blocks[healthy].get("_archiveOrder", -1),
                f"{control}: no healthy continuation was observed later in the retained session")

    families = {
        "nu61-ancestry": NU62_ACTIVATION - NU61_ACTIVATION,
        "nu61-exact-claim": NU62_ACTIVATION - NU61_ACTIVATION,
        "nu61-deferred-net-change": NU62_ACTIVATION - NU61_ACTIVATION,
        "nu61-lockbox-output-multiset": len(activation["lockbox"]),
        "nu61-funding-period": 2,
        "nu61-lockbox-maturity": 2,
        "nu61-history-transition": 2,
        "nu61-orchard-restriction": 4,
        "nu61-context-controls": len(NU61_CONTROLS),
        "nu61-accounting-components": component_cases,
    }
    report = {"monetary": list(rows.values()), "contextControls": negatives, "orderedSpends": ordering,
              "maturity": {"payoutOutpoints": sorted(payout_outputs), "preMaturityInputs": sorted(pre_maturity_inputs),
                           "matureInputs": sorted(mature_inputs)}, "accountingComponent": accounting}
    return families, report


def qualify_nu61_ledger(work: Path, blocks: dict, comparisons: dict, controls: dict, handoff: dict,
                         policy: dict, profile: str, accounting: dict) -> tuple[dict, dict, list[dict]]:
    path = work / "logs/primary-modern-primitives.stdout.raw"
    projected, receipts = frames(path)
    families, report = validate_nu61_ledger(blocks, comparisons, controls, handoff, projected, receipts, policy, profile, accounting)
    index = {entry["height"]: entry for entry in lines(work / "inputs/corpus/prefix.index.jsonl")}
    bound = [identity(path), identity(work / "logs/primary-modern-primitives.stdin.raw"),
             identity(work / "frames/primary-modern-primitives.jsonl"), identity(work / "inputs/corpus/prefix.index.jsonl")]
    bound += [bound_raw(work, index[height]) for height in range(NU61_ACTIVATION - 1, NU62_ACTIVATION)]
    bound += [bound_raw(work, controls[name]["control"]) for name in NU61_CONTROLS]
    selected = (NU61_ACTIVATION - 1, NU61_ACTIVATION, 297, FUNDING_PERIOD, MATURITY_PREDECESSOR,
                MATURITY, RESTRICTION_START - 1, RESTRICTION_START, RESTRICTION_START + 1, NU62_ACTIVATION - 1)
    for height in selected:
        event = comparisons[height, "accepted"]
        for row in event["snapshots"]:
            path = work / "snapshots/primary" / f"{height:010d}-accepted" / row["source"] / "state.json"
            info = identity(path)
            require(info["sha256"] == row["snapshot"]["stateSha256"] and json.loads(path.read_bytes()) == event["state"],
                    f"{height}:{row['source']}: compared state metadata changed")
            bound.append(info)
    payout_utxos = _component_lines(work, comparisons, NU61_ACTIVATION, "utxos", bound)
    mature_utxos = _component_lines(work, comparisons, MATURITY, "utxos", bound)
    payout_keys = {tuple(item) for item in report["maturity"]["payoutOutpoints"]}
    activation_utxos = {(item.get("hash"), item.get("index")) for item in payout_utxos
                        if item.get("coinbase") and item.get("originHeight") == NU61_ACTIVATION}
    mature_keys = {(item.get("hash"), item.get("index")) for item in mature_utxos}
    require(payout_keys <= activation_utxos and payout_keys - mature_keys,
            "NU6.1 payout UTXO observations do not retain activation metadata through maturity")

    omissions = {
        "no-maturity-negative": (blocks, comparisons, {key: value for key, value in controls.items()
                                  if key != "nu61-lockbox-spend-before-maturity"}, policy, accounting),
        "altered-deferred-net-change": (blocks, comparisons, controls,
                                         {**policy, NU61_ACTIVATION: {**policy[NU61_ACTIVATION],
                                                                      "deferredNetChange": policy[NU61_ACTIVATION]["deferredNetChange"] + 1}}, accounting),
        "missing-accounting-component": (blocks, comparisons, controls, policy, {}),
    }
    report["omissionRejections"] = {}
    for name, (omitted_blocks, omitted_comparisons, omitted_controls, omitted_policy, omitted_accounting) in omissions.items():
        try:
            validate_nu61_ledger(omitted_blocks, omitted_comparisons, omitted_controls, handoff, projected, receipts,
                                 omitted_policy, profile, omitted_accounting)
        except ValueError as error:
            report["omissionRejections"][name] = str(error)
        else:
            raise ValueError(f"NU6.1 qualification passed with missing evidence: {name}")
    return families, report, bound
