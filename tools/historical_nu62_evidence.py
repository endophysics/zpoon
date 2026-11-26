"""Qualify the configured NU6.2 interval from original blocks and bound receipts."""
from __future__ import annotations

import json
from pathlib import Path

from historical_nu5_evidence import bound_raw, frames, lines, require
from historical_nu6_evidence import BALANCES, assert_bound_receipts, claim_value, compared, ordinary_fees
from observations import identity, sha256


RESTRICTION_START = 408
NU62_ACTIVATION = 412
NU63_ACTIVATION = 420
NU61_BRANCH = 0x4DEC4DF0
NU62_BRANCH = 0x5437F330
FIXED_CIRCUIT = "FixedPostNu6_2"
HISTORICAL_CIRCUIT = "InsecurePreNu6_2"
CANONICAL_PROOF_BASE = 2720
CANONICAL_PROOF_ACTION = 2272

NU62_CONTROLS = {
    "nu61-orchard-restricted-ordinary": (408, "orchard_restricted", "prepare", "orchard_restricted", None),
    "nu61-orchard-restricted-late": (411, "orchard_restricted", "prepare", "orchard_restricted", None),
    "nu62-historical-circuit-at-activation": (412, "orchard_proof", "finalize", "native_invalid", 11),
    "nu62-proof-short": (412, "orchard_proof_length", "parse", "non_canonical_block", None),
    "nu62-proof-long": (412, "orchard_proof_length", "parse", "non_canonical_block", None),
    "nu62-proof-invalid": (412, "orchard_proof", "finalize", "native_invalid", 11),
    "nu62-old-history-root": (413, "history_reset", "finalize", "commitment", None),
    "nu62-v4-wrong-signing-branch": (414, "transparent_ecdsa", "finalize", "native_invalid", 1),
    "nu62-v5-wrong-signing-branch": (414, "transparent_ecdsa", "finalize", "native_invalid", 1),
    "nu62-v5-wrong-wire-branch": (414, "nu6_2_branch_id", "prepare", "transaction_version", None),
    "nu62-v6-disabled": (414, "transaction_version", "parse", "non_canonical_block", None),
    "nu62-multi-proof-short": (415, "orchard_proof_length", "parse", "non_canonical_block", None),
    "nu62-multi-proof-long": (415, "orchard_proof_length", "parse", "non_canonical_block", None),
    "nu6_3-actual-boundary": (420, "nu6_3_boundary", "capability", "nu6_3", None),
    "nu6_3-false-claimed-height": (420, "nu6_3_boundary", "capability", "nu6_3", None),
}

NU62_SOURCE_DETAILS = {
    "nu62-proof-short": "deserializing raw block: io error: Orchard proof has non-canonical length 4991; expected 4992 bytes",
    "nu62-proof-long": "deserializing raw block: io error: Orchard proof has non-canonical length 4993; expected 4992 bytes",
    "nu62-multi-proof-short": "deserializing raw block: io error: Orchard proof has non-canonical length 7263; expected 7264 bytes",
    "nu62-multi-proof-long": "deserializing raw block: io error: Orchard proof has non-canonical length 7265; expected 7264 bytes",
    "nu62-v6-disabled": "deserializing raw block: parse error: v6 transaction must have a NU6.3 or later consensus branch ID",
    "nu62-historical-circuit-at-activation": "Transaction(Halo2VerificationFailed)",
    "nu62-proof-invalid": "Transaction(Halo2VerificationFailed)",
    "nu62-v4-wrong-signing-branch": "Transaction(Script(ScriptInvalid))",
    "nu62-v5-wrong-signing-branch": "Transaction(Script(ScriptInvalid))",
    "nu62-v5-wrong-wire-branch": "Block { source: WrongTransactionConsensusBranchId }",
}


def _require_original(event: dict, height: int, blocks: dict, projected: dict, receipts: dict,
                      comparisons: dict, profile: str) -> tuple[dict, list[dict], dict]:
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
            f"{height}: original bytes, projection, or native receipts are unbound")
    assert_bound_receipts(event, projection, native, profile)
    require(all(receipt["ok"] is True for receipt in native), f"{height}: an accepted original has failed native work")
    return projection, native, compared(comparisons, height, "accepted", event["blockHash"])


def _bundle(transaction: dict, label: str) -> dict:
    bundle = transaction.get("orchard")
    require(isinstance(bundle, dict), f"{label}: transaction has no Orchard bundle")
    actions, length = bundle.get("actions"), bundle.get("proofLength")
    require(isinstance(actions, list) and actions and type(length) is int and 0 <= length <= 0xffffffff,
            f"{label}: Orchard projection lacks bounded actual proof length")
    return bundle


def _canonical_length(bundle: dict) -> int:
    return CANONICAL_PROOF_BASE + CANONICAL_PROOF_ACTION * len(bundle["actions"])


def _proof_length(transaction: dict) -> int | None:
    bundle = transaction.get("orchard")
    return bundle.get("proofLength") if isinstance(bundle, dict) else None

def _is_coinbase(transaction: dict) -> bool:
    inputs = transaction.get("inputs")
    return (isinstance(inputs, list) and len(inputs) == 1 and isinstance(inputs[0], dict)
            and inputs[0].get("prevHash") == "0" * 64 and inputs[0].get("index") == 0xffffffff)

def _orchard_receipts(receipts: list[dict], tx_index: int | None = None) -> list[dict]:
    selected = [receipt for receipt in receipts if receipt["job"].get("kind") == 11]
    if tx_index is not None:
        selected = [receipt for receipt in selected if receipt["job"].get("txIndex") == tx_index]
    require(all(type(receipt["job"].get("kind")) is int for receipt in selected),
            "Orchard primitive kind is not a numeric wire value")
    return selected


def _component(work: Path, comparisons: dict, height: int, name: str, bound: list[dict]) -> list:
    event = comparisons[height, "accepted"]
    candidate = next((row["snapshot"] for row in event["snapshots"] if row["source"] == "candidate"), None)
    require(isinstance(candidate, dict), f"{height}: candidate snapshot is absent")
    expected = next((row["sha256"] for row in candidate.get("componentSha256", []) if row.get("component") == name), None)
    path = work / "snapshots/primary" / f"{height:010d}-accepted" / "candidate" / f"{name}.jsonl"
    actual = identity(path)
    require(actual["sha256"] == expected, f"{height}: {name} component changed after comparison")
    bound.append(actual)
    return list(lines(path))


def _transaction_effects(transaction: dict) -> dict:
    return {key: value for key, value in transaction.items() if key not in {"hash", "authDigest", "rawSize", "inputs"}} | {
        "inputs": [{key: value for key, value in item.items() if key != "scriptSig"}
                   for item in transaction["inputs"]]
    }


def _authorization_only(control: dict, accepted: dict, version: int, name: str) -> None:
    control_transactions = [row for row in control["transactions"][1:] if row["version"] == version]
    accepted_transactions = [row for row in accepted["transactions"][1:] if row["version"] == version]
    pairs = [(wrong, right) for wrong in control_transactions for right in accepted_transactions
             if _transaction_effects(wrong) == _transaction_effects(right)
             and wrong["inputs"] != right["inputs"]]
    require(pairs, f"{name}: rejection did not preserve an otherwise valid transaction context")
    for wrong, right in pairs:
        require(all({key: value for key, value in old.items() if key != "scriptSig"}
                    == {key: value for key, value in new.items() if key != "scriptSig"}
                    and old.get("scriptSig") != new.get("scriptSig")
                    for old, new in zip(wrong["inputs"], right["inputs"], strict=True)),
                f"{name}: control did not isolate transparent authorization")
        if version == 5:
            require(wrong.get("consensusBranchId") == right.get("consensusBranchId") == NU62_BRANCH
                    and wrong.get("authDigest") != right.get("authDigest"),
                    f"{name}: V5 authorization control changed its wire branch or retained its authorization digest")


def _control_projection(name: str, event: dict, blocks: dict, comparisons: dict, projected: dict,
                        receipts: dict, profile: str) -> tuple[dict, list[dict], dict]:
    height, target, stage, code, native_kind = NU62_CONTROLS[name]
    control, candidate = event["control"], event["candidate"]
    raw = control["rawSha256"]
    parent = blocks[height - 1]["blockHash"]
    projection, attempted = projected.get(raw, {}), receipts.get(raw, [])
    capability = target == "nu6_3_boundary"
    source_stage, source_code = ("capability", "nu6_3") if capability else ("commit", "zebra_rejected")
    source_detail = control.get("sourceDetail")
    require(event.get("height") == height and control.get("target") == target
            and control.get("parentHeight") == height - 1 and control.get("witnessHeight") == height
            and control.get("parentHash") == parent and control.get("targetedNativeKind") == native_kind
            and control.get("sourceStage") == source_stage and control.get("sourceCode") == source_code
            and (source_detail is None if capability else isinstance(source_detail, str) and bool(source_detail))
            and (name not in NU62_SOURCE_DETAILS or source_detail == NU62_SOURCE_DETAILS[name]),
            f"{name}: control changed its target, source provenance, witness height, or accepted parent")
    before, after = (compared(comparisons, height - 1, f"{name}-{when}", parent) for when in ("before", "after"))
    require(before["state"] == after["state"] and before["snapshots"] == after["snapshots"],
            f"{name}: rejected candidate changed either compared state")
    response, references = candidate["response"], event["references"]
    expected_outcome = "unsupported" if capability else "rejected"
    expected_event = "capability_control" if capability else "consensus_control"
    require(event.get("lane") == "primary" and event.get("kind") == expected_event and len(references) == 1
            and candidate.get("outcome") == response.get("outcome") == references[0].get("outcome") == expected_outcome
            and response.get("stage") == stage and response.get("reasonCode") == code
            and candidate.get("failedNativeKind") == native_kind
            and references[0].get("stage") == source_stage and references[0].get("reasonCode") == source_code
            and references[0].get("reason") == source_detail,
            f"{name}: did not observe the expected candidate rule and bound Zebra reference rejection")
    reference = references[0]
    if target == "history_reset":
        require(source_detail.startswith("ValidateProposal(InvalidBlockCommitment(InvalidChainHistoryBlockTxAuthCommitment "),
                f"{name}: full Zebra did not reject the old-epoch header commitment")
    if stage == "parse":
        require(not projection and not attempted and "jobs" not in response and "jobs" not in reference
                and reference["reason"] == "deserializing raw block: " + response["reason"],
                f"{name}: raw parser control has an unmatched diagnostic or advanced to native work")
    if target == "orchard_proof_length":
        action_count = 2 if name.startswith("nu62-multi-") else 1
        canonical = CANONICAL_PROOF_BASE + CANONICAL_PROOF_ACTION * action_count
        observed = canonical - 1 if name.endswith("-proof-short") else canonical + 1
        diagnostic = f"Orchard proof has non-canonical length {observed}; expected {canonical} bytes"
        diagnostics = event.get("orchardProofLengthDiagnostics", {})
        require(isinstance(diagnostics, dict) and response["reason"] == f"io error: {diagnostic}"
                and diagnostics.get("nativeParseDiagnostic") == {
                    "actualProofLength": observed, "expectedProofLength": canonical,
                    "actionCount": action_count, "reason": diagnostic,
                }
                and diagnostics.get("fullZebraParseDiagnostics") == [diagnostics["nativeParseDiagnostic"]]
                and diagnostics.get("nativeJobsDispatched") == diagnostics.get("fullZebraJobsDispatched") == 0
                and diagnostics.get("independentLeanComponentRule") == "orchard_proof_length",
                f"{name}: malformed proof raw did not stop at the pinned parser before native work")
        return projection, attempted, {"rawSha256": raw, "parentHash": parent, "candidate": response,
                                       "reference": references[0], "before": before["snapshots"],
                                       "after": after["snapshots"], "receipts": attempted}
    if name == "nu62-v6-disabled":
        require(response["reason"] == "parse error: v6 transaction must have a NU6.3 or later consensus branch ID",
                "NU6.2 V6 control did not stop at parsing before semantic dispatch")
        return projection, attempted, {"rawSha256": raw, "parentHash": parent, "candidate": response,
                                       "reference": references[0], "before": before["snapshots"],
                                       "after": after["snapshots"], "receipts": attempted}
    require(projection.get("parentHash") == parent, f"{name}: control projection changed its accepted parent")
    assert_bound_receipts(event, projection, attempted, profile)
    if capability:
        require(event.get("nextHeight") == reference.get("height") == NU63_ACTIVATION
                and event.get("actualParentDerivedHeight") is True
                and event.get("expectedReasonCode") == code and event.get("candidateJobsDispatched") == 0
                and event.get("acceptedStateUnchanged") is True and event.get("consensusNegativeEvidence") is False
                and not attempted and "jobs" not in response and "jobs" not in reference,
                f"{name}: NU6.3 was not refused before job dispatch")
    elif native_kind is not None:
        receipt_code = "orchard" if native_kind == 11 else "script"
        require(attempted and type(attempted[-1]["job"]["kind"]) is int
                and attempted[-1]["job"]["kind"] == native_kind and attempted[-1]["ok"] is False
                and attempted[-1]["code"] == receipt_code
                and all(receipt["ok"] is True for receipt in attempted[:-1]),
                f"{name}: targeted native failure is not terminal and first")
    elif stage == "prepare":
        require(not attempted and "jobs" not in response, f"{name}: prepare rejection dispatched work")
    else:
        require(all(receipt["ok"] is True for receipt in attempted),
                f"{name}: contextual rejection has failed native work")
    return projection, attempted, {"rawSha256": raw, "parentHash": parent, "candidate": response,
                                   "reference": references[0], "before": before["snapshots"],
                                   "after": after["snapshots"], "receipts": attempted}


def _policy(policy: dict, height: int, *, era: str, branch: int, restricted: bool,
            circuit: str | None, canonical: bool, reset: bool) -> dict:
    row = policy.get(height, {})
    capability = row.get("adapterCapability", {})
    require(row.get("era") == era and row.get("branchId") == branch and row.get("exactCoinbase") is True
            and row.get("orchardRestricted") is restricted and row.get("orchardCircuit") == circuit
            and row.get("orchardCanonicalProofs") is canonical and row.get("historyReset") is reset
            and capability.get("historicalAdapterSupportsHeight") is True and capability.get("boundary") == "nu6_3",
            f"{height}: configured policy did not select the independently required NU6.2 rules")
    return row

def _exact_claims(policy: dict, originals: dict, states: dict) -> dict:
    observations = {}
    for height in range(NU62_ACTIVATION, NU63_ACTIVATION):
        projection, native, _ = originals[height]
        rules = policy.get(height, {})
        payouts = rules.get("lockboxDisbursements")
        fees, _ = ordinary_fees(projection["transactions"], native)
        claimed = claim_value(projection["transactions"][0])
        subsidy, deferred = rules.get("subsidy"), rules.get("deferred")
        net = rules.get("deferredNetChange")
        require(_is_coinbase(projection["transactions"][0]) and rules.get("exactCoinbase") is True
                and type(subsidy) is int and type(deferred) is int and type(net) is int
                and isinstance(payouts, list)
                and all(isinstance(item, dict) and type(item.get("value")) is int for item in payouts),
                f"{height}: configured NU6.2 policy omitted exact-claim accounting inputs")
        derived_net = deferred - sum(item["value"] for item in payouts)
        require(net == derived_net and claimed + net == subsidy + sum(fees)
                and states[height]["deferredValueBalance"] - states[height - 1]["deferredValueBalance"] == net
                and sum(states[height][key] - states[height - 1][key] for key in BALANCES) == subsidy,
                f"{height}: projected coinbase, primitive fees, and independently selected deferred net disagree")
        observations[str(height)] = {
            "subsidy": subsidy, "fees": sum(fees), "coinbaseClaim": claimed,
            "deferred": deferred, "deferredNetChange": net, "lockboxPayouts": payouts,
        }
    require(not observations[str(NU62_ACTIVATION)]["lockboxPayouts"],
            "NU6.2 activation repeats a prior lockbox payout")
    return observations


def _validate_prefix_provenance(work: Path, inherited_profile: dict, inherited_corpus: Path) -> dict:
    retained = work / "inputs/corpus"
    manifest = json.loads((retained / "manifest.json").read_bytes())
    generation = manifest.get("generation", {})
    source = generation.get("sourcePrefix", {})
    origin_path = inherited_corpus / "manifest.json"
    origin = json.loads(origin_path.read_bytes())
    expected = {field: origin[field] for field in
                ("profileId", "profileSha256", "lastHeight", "receivedAt", "indexSha256", "controlsSha256")}
    expected["manifestSha256"] = sha256(origin_path)
    require(generation.get("producer") == "historical-nu5-fixture"
            and generation.get("parent") == "derived-by-replaying-checked-nu61-bytes"
            and generation.get("circuit") == FIXED_CIRCUIT
            and source == expected == generation.get("preNu5")
            and source["profileId"] == "configured-regtest-nu61"
            and source["profileSha256"] == inherited_profile["sha256"]
            and origin.get("firstHeight") == 0 and source["lastHeight"] == NU62_ACTIVATION - 1
            and type(source["receivedAt"]) is int and 0 <= source["receivedAt"] <= manifest["receivedAt"],
            "NU6.2 corpus did not retain checked NU6.1 prefix provenance")
    index_path = inherited_corpus / "prefix.index.jsonl"
    controls_path = inherited_corpus / "controls.index.jsonl"
    require(sha256(index_path) == source["indexSha256"] and sha256(controls_path) == source["controlsSha256"]
            and (retained / "prefix.index.jsonl").read_bytes().startswith(index_path.read_bytes()),
            "NU6.2 accepted prefix changed its inherited original block index")
    retained_controls = {row["name"]: row for row in lines(retained / "controls.index.jsonl")}
    require(all(retained_controls.get(row["name"]) == row for row in lines(controls_path)),
            "NU6.2 accepted prefix changed its inherited control index")
    activations = generation.get("activations", {})
    require(activations.get("nu6") == 280 and activations.get("nu6_1") == 296
            and activations.get("nu6_2") == NU62_ACTIVATION and activations.get("nu6_3") == NU63_ACTIVATION
            and generation.get("orchardRestrictionStart") == RESTRICTION_START,
            "NU6.2 corpus generation does not state its configured activation schedule")
    fixed = generation.get("fixedProofs")
    canonical = CANONICAL_PROOF_BASE + CANONICAL_PROOF_ACTION
    expected = {
        "activation": {"height": 412, "blockPath": "blocks/0000000412.raw", "transactionIndex": 0,
                       "actionCount": 1, "canonicalProofBytes": canonical, "circuit": FIXED_CIRCUIT},
        "retainedSpend": {"height": 413, "blockPath": "blocks/0000000413.raw", "transactionIndex": 1,
                          "actionCount": 1, "canonicalProofBytes": canonical, "circuit": FIXED_CIRCUIT,
                          "noteOriginHeight": 407},
        "multiAction": {"height": 415, "blockPath": "blocks/0000000415.raw", "transactionIndex": 1,
                        "actionCount": 2, "canonicalProofBytes": CANONICAL_PROOF_BASE + 2 * CANONICAL_PROOF_ACTION,
                        "circuit": FIXED_CIRCUIT},
        "absentBundle": {"height": 416, "blockPath": "blocks/0000000416.raw", "transactionIndex": 0,
                         "orchardBundle": False},
    }
    require(fixed == expected, "NU6.2 corpus does not retain its actual fixed-proof preparation records")
    index = {entry["height"]: entry for entry in lines(work / "inputs/corpus/prefix.index.jsonl")}
    require(all(index[record["height"]]["path"] == record["blockPath"] for record in fixed.values()),
            "NU6.2 fixed-proof preparation record points outside its committed original block")
    return {"manifest": identity(work / "inputs/corpus/manifest.json"), "source": source, "fixedProofs": fixed}


def validate_nu62_ledger(work: Path, blocks: dict, comparisons: dict, controls: dict, handoff: dict,
                         projected: dict, receipts: dict, policy: dict, profile: str,
                         provenance: dict) -> tuple[dict, dict]:
    require(handoff.get("height") == 280 and handoff.get("parentHash") == blocks[279]["blockHash"]
            and handoff.get("candidateProvider") == "existing_modern_session"
            and handoff.get("referenceProvider") == "existing_canopy_zebra_session"
            and handoff.get("providerRestarted") is False,
            "NU6.2 observations are not from the continuously retained modern session")
    require(set(NU62_CONTROLS) <= controls.keys(), "NU6.2 required positive or negative observation is missing")

    states, originals, order = {}, {}, []
    for height in range(RESTRICTION_START - 1, NU63_ACTIVATION):
        event = blocks.get(height, {})
        projection, native, comparison = _require_original(event, height, blocks, projected, receipts, comparisons, profile)
        states[height] = comparison["state"]
        originals[height] = (projection, native, comparison)
        if height > RESTRICTION_START - 1:
            _, ordered = ordinary_fees(projection["transactions"], native)
            order.extend(ordered)

    _policy(policy, RESTRICTION_START - 1, era="nu6_1", branch=NU61_BRANCH, restricted=False,
            circuit=HISTORICAL_CIRCUIT, canonical=False, reset=False)
    for height in range(RESTRICTION_START, NU62_ACTIVATION):
        _policy(policy, height, era="nu6_1", branch=NU61_BRANCH, restricted=True,
                circuit=HISTORICAL_CIRCUIT, canonical=False, reset=False)
    _policy(policy, NU62_ACTIVATION, era="nu6_2", branch=NU62_BRANCH, restricted=False,
            circuit=FIXED_CIRCUIT, canonical=True, reset=True)
    for height in range(NU62_ACTIVATION + 1, NU63_ACTIVATION):
        _policy(policy, height, era="nu6_2", branch=NU62_BRANCH, restricted=False,
                circuit=FIXED_CIRCUIT, canonical=True, reset=False)
    exact_claims = _exact_claims(policy, originals, states)
    cutoff = policy.get(NU63_ACTIVATION, {})
    require(cutoff.get("era") == "nu6_3" and cutoff.get("branchId") != NU62_BRANCH
            and cutoff.get("exactCoinbase") is True and cutoff.get("orchardRestricted") is False
            and cutoff.get("orchardCircuit") is None and cutoff.get("orchardCanonicalProofs") is False
            and cutoff.get("historyReset") is False
            and cutoff.get("adapterCapability") == {"historicalAdapterSupportsHeight": False, "boundary": "nu6_3"},
            "NU6.3 policy observation does not distinguish capability refusal from NU6.2 consensus")

    pre_projection, pre_receipts, _ = originals[RESTRICTION_START - 1]
    pre_bundles = [(index, _bundle(transaction, f"{RESTRICTION_START - 1}/{index}"))
                   for index, transaction in enumerate(pre_projection["transactions"])
                   if isinstance(transaction.get("orchard"), dict)]
    require(any(receipt["ok"] and receipt["proofs"] == 1 for index, _ in pre_bundles
                for receipt in _orchard_receipts(pre_receipts, index)),
            "pre-restriction accepted original lacks a genuine historical-circuit Orchard proof")
    require(all(transaction.get("orchard") is None and "proofLength" not in transaction
                for height in range(RESTRICTION_START, NU62_ACTIVATION)
                for transaction in originals[height][0]["transactions"]),
            "accepted restriction continuation contains an Orchard bundle or unbound proof length")
    require(all(states[height][field] == states[RESTRICTION_START - 1][field]
                for height in range(RESTRICTION_START, NU62_ACTIVATION)
                for field in ("orchardValueBalance", "orchardRoot", "orchardFrontier", "orchardLeafCount")),
            "restriction continuation changed retained Orchard pool state")

    activation, activation_receipts, _ = originals[NU62_ACTIVATION]
    fixed = [(index, _bundle(transaction, f"{NU62_ACTIVATION}/{index}"))
             for index, transaction in enumerate(activation["transactions"])
             if isinstance(transaction.get("orchard"), dict)]
    require(fixed and all(bundle["proofLength"] == _canonical_length(bundle) for _, bundle in fixed),
            "NU6.2 activation does not project exact canonical fixed-circuit proof bytes")
    activation_record = provenance["fixedProofs"]["activation"]
    activation_bundle = next((bundle for index, bundle in fixed if index == activation_record["transactionIndex"]), None)
    require(isinstance(activation_bundle, dict)
            and len(activation_bundle["actions"]) == activation_record["actionCount"]
            and activation_bundle["proofLength"] == activation_record["canonicalProofBytes"],
            "NU6.2 activation fixed-proof record does not bind the projected actual proof bytes")
    activation_transaction = next((transaction for index, transaction in enumerate(activation["transactions"])
                                   if index == activation_record["transactionIndex"]), {})
    require(_is_coinbase(activation_transaction),
            "NU6.2 fixed one-action proof is not bound to its actual coinbase witness")
    for index, _ in fixed:
        proof_receipts = _orchard_receipts(activation_receipts, index)
        require(len(proof_receipts) == 1 and proof_receipts[0]["ok"] and proof_receipts[0]["proofs"] == 1
                and "circuit" not in proof_receipts[0]["job"] and "orchardCircuit" not in proof_receipts[0]["job"],
                "NU6.2 activation lacks its bound successful fixed-circuit primitive receipt")
    require(states[NU62_ACTIVATION - 1]["history"]["branchId"] == NU61_BRANCH
            and states[NU62_ACTIVATION]["history"]["branchId"] == NU62_BRANCH
            and states[NU62_ACTIVATION]["history"]["leafCount"] == 1
            and states[NU62_ACTIVATION]["orchardLeafCount"] >= states[NU62_ACTIVATION - 1]["orchardLeafCount"] > 0,
            "NU6.2 activation did not reset history after retaining its Orchard state")
    history_auth = [receipt for receipt in activation_receipts if receipt["job"]["kind"] == 13]
    history_append = [receipt for receipt in activation_receipts if receipt["job"]["kind"] == 9]
    require(len(history_auth) == 1
            and history_auth[0]["job"]["history"]["root"] == states[NU62_ACTIVATION - 1]["history"]["root"]
            and history_auth[0]["blockCommitment"] == activation["commitment"]
            and len(history_append) == 1 and history_append[0]["job"]["history"] is None
            and history_append[0]["history"]["root"] == states[NU62_ACTIVATION]["history"]["root"],
            "NU6.2 activation did not authorize against the accepted old history before the epoch reset")

    spend, spend_receipts, _ = originals[NU62_ACTIVATION + 1]
    spend_history = [receipt for receipt in spend_receipts if receipt["job"]["kind"] == 13]
    require(len(spend_history) == 1
            and spend_history[0]["job"]["history"]["root"] == states[NU62_ACTIVATION]["history"]["root"]
            and spend_history[0]["blockCommitment"] == spend["commitment"],
            "NU6.2 continuation commitment did not use the installed history epoch")
    spends = [(index, _bundle(transaction, f"{NU62_ACTIVATION + 1}/{index}"))
              for index, transaction in enumerate(spend["transactions"])
              if isinstance(transaction.get("orchard"), dict) and transaction["orchard"].get("enableSpends")]
    require(spends and all(bundle["proofLength"] == _canonical_length(bundle) for _, bundle in spends)
            and states[NU62_ACTIVATION + 1]["history"]["branchId"] == NU62_BRANCH
            and states[NU62_ACTIVATION + 1]["history"]["leafCount"] == 2,
            "NU6.2 continuation does not use the new history epoch with canonical fixed proofs")
    retained_record = provenance["fixedProofs"]["retainedSpend"]
    retained_bundle = next((bundle for index, bundle in spends if index == retained_record["transactionIndex"]), None)
    require(isinstance(retained_bundle, dict)
            and len(retained_bundle["actions"]) == retained_record["actionCount"]
            and retained_bundle["proofLength"] == retained_record["canonicalProofBytes"]
            and retained_bundle["anchor"] == states[retained_record["noteOriginHeight"]]["orchardRoot"],
            "NU6.2 retained-note proof record does not bind the pre-restriction note anchor")
    retained_transaction = next((transaction for index, transaction in enumerate(spend["transactions"])
                                 if index == retained_record["transactionIndex"]), {})
    require(isinstance(retained_transaction, dict) and not _is_coinbase(retained_transaction),
            "NU6.2 retained-note one-action proof is not bound to its ordinary witness")
    anchors_before = _component(work, comparisons, RESTRICTION_START - 1, "orchardAnchors", [])
    anchors_restricted = _component(work, comparisons, NU62_ACTIVATION - 1, "orchardAnchors", [])
    require(anchors_restricted == anchors_before,
            "NU6.1 restriction did not retain the pre-reactivation Orchard anchor set")
    nullifiers_before = _component(work, comparisons, NU62_ACTIVATION, "orchardNullifiers", [])
    nullifiers_after = _component(work, comparisons, NU62_ACTIVATION + 1, "orchardNullifiers", [])
    spent_nullifiers = {action["nullifier"] for _, bundle in spends for action in bundle["actions"]}
    require(set(nullifiers_before) | spent_nullifiers == set(nullifiers_after)
            and not (spent_nullifiers & set(nullifiers_before)),
            "NU6.2 retained-note spends did not install their fresh nullifiers")
    for index, _ in spends:
        proof_receipts = _orchard_receipts(spend_receipts, index)
        require(len(proof_receipts) == 1 and proof_receipts[0]["ok"] and proof_receipts[0]["proofs"] == 1,
                "post-reactivation retained-note spend lacks a successful fixed-circuit receipt")

    continuation, continuation_receipts, _ = originals[414]
    versions = {transaction["version"] for transaction in continuation["transactions"]}
    require({4, 5} <= versions and 6 not in versions
            and all(transaction["version"] != 5 or transaction.get("consensusBranchId") == NU62_BRANCH
                    for transaction in continuation["transactions"]),
            "NU6.2 continuation does not preserve V4/V5 while retaining the selected branch")
    fees, _ = ordinary_fees(continuation["transactions"], continuation_receipts)
    require(fees and all(fee >= 0 for fee in fees), "NU6.2 V4/V5 continuation lacks bound ordinary fees")

    multi, multi_receipts, _ = originals[415]
    multi_record = provenance["fixedProofs"]["multiAction"]
    multi_transaction = next((transaction for index, transaction in enumerate(multi["transactions"])
                              if index == multi_record["transactionIndex"]), {})
    multi_bundle = _bundle(multi_transaction, "415 multi-action")
    require(not _is_coinbase(multi_transaction)
            and len(multi_bundle["actions"]) == multi_record["actionCount"]
            and multi_bundle["proofLength"] == multi_record["canonicalProofBytes"]
            and multi_bundle["proofLength"] == _canonical_length(multi_bundle),
            "NU6.2 multi-action proof does not use its actual fixed-circuit proof length")
    multi_proof_receipts = _orchard_receipts(multi_receipts, multi_record["transactionIndex"])
    require(len(multi_proof_receipts) == 1 and multi_proof_receipts[0]["ok"]
            and multi_proof_receipts[0]["proofs"] == 1,
            "NU6.2 multi-action proof lacks a bound successful primitive receipt")

    absent, absent_receipts, _ = originals[416]
    absent_record = provenance["fixedProofs"]["absentBundle"]
    absent_transaction = next((transaction for index, transaction in enumerate(absent["transactions"])
                               if index == absent_record["transactionIndex"]), {})
    require(_is_coinbase(absent_transaction) and absent_transaction.get("orchard") is None
            and "proofLength" not in absent_transaction
            and not _orchard_receipts(absent_receipts, absent_record["transactionIndex"]),
            "NU6.2 absent-bundle witness invented a proof length or an Orchard primitive job")
    final_state = states[NU63_ACTIVATION - 1]
    require(final_state["history"]["branchId"] == NU62_BRANCH
            and final_state["history"]["leafCount"] == NU63_ACTIVATION - NU62_ACTIVATION
            and all(type(final_state[key]) is int and final_state[key] >= 0 for key in BALANCES),
            "NU6.2 final supported tip lacks the retained complete state")

    negatives, control_projections = {}, {}
    for name in NU62_CONTROLS:
        projection, attempted, report = _control_projection(name, controls[name], blocks, comparisons, projected, receipts, profile)
        negatives[name], control_projections[name] = report, projection
        if NU62_CONTROLS[name][1] == "orchard_proof":
            bundles = [_bundle(transaction, name) for transaction in projection["transactions"] if transaction.get("orchard")]
            require(bundles, f"{name}: control does not retain an Orchard proof-bearing transaction")
            require(any(bundle["proofLength"] == _canonical_length(bundle) for bundle in bundles),
                    f"{name}: cryptographic negative does not retain canonical proof length")
        if name == "nu62-v5-wrong-wire-branch":
            require(any(transaction.get("consensusBranchId") not in (None, NU62_BRANCH)
                        for transaction in projection["transactions"]),
                    "NU6.2 wire-branch control did not alter its V5 branch")
        if name == "nu6_3-actual-boundary":
            _height_claim(projection["transactions"][0], NU63_ACTIVATION, name)
        if name == "nu6_3-false-claimed-height":
            _height_claim(projection["transactions"][0], NU63_ACTIVATION - 1, name)
        if name.startswith("nu6_3-"):
            require(len(projection["transactions"]) == 1 and projection["transactions"][0].get("orchard") is None,
                    f"{name}: capability control is not a well-formed non-Orchard candidate")

    _authorization_only(control_projections["nu62-v4-wrong-signing-branch"], continuation, 4,
                        "nu62-v4-wrong-signing-branch")
    _authorization_only(control_projections["nu62-v5-wrong-signing-branch"], continuation, 5,
                        "nu62-v5-wrong-signing-branch")
    historical = control_projections["nu62-historical-circuit-at-activation"]
    accepted_effects = {(transaction["version"], transaction.get("consensusBranchId"), _proof_length(transaction))
                        for transaction in activation["transactions"]}
    require(any((transaction["version"], transaction.get("consensusBranchId"), _proof_length(transaction))
                in accepted_effects for transaction in historical["transactions"] if transaction.get("orchard")),
            "historical-circuit negative is not otherwise contextualized as a NU6.2 candidate")

    for name, (height, target, _, _, _) in NU62_CONTROLS.items():
        if target != "nu6_3_boundary":
            require(controls[name].get("_archiveOrder", -1) < blocks[height].get("_archiveOrder", -1),
                    f"{name}: no healthy continuation followed the negative in the retained session")

    families = {
        "nu62-ancestry": NU63_ACTIVATION - RESTRICTION_START + 1,
        "nu62-policy-selection": NU63_ACTIVATION - RESTRICTION_START + 1,
        "nu62-exact-coinbase-deferred": len(exact_claims),
        "nu62-restriction-continuity": NU62_ACTIVATION - RESTRICTION_START,
        "nu62-fixed-circuit": len(fixed) + len(spends) + 1,
        "nu62-canonical-proof-length": len(fixed) + len(spends) + 6,
        "nu62-key-separation": 2,
        "nu62-history-transition": 2,
        "nu62-retained-note-spend": len(spends),
        "nu62-v4-v5-authorization": 3,
        "nu62-v6-disabled": 1,
        "nu62-nu63-boundary": 2,
        "nu62-prefix-provenance": 1,
    }
    report = {
        "prefixProvenance": provenance,
        "selectedStates": {str(height): states[height] for height in (407, 408, 411, 412, 413, 414, 415, 416, 419)},
        "history": {"activationParent": states[411]["history"], "activation": states[412]["history"],
                    "next": states[413]["history"], "final": states[419]["history"]},
        "exactCoinbaseDeferred": exact_claims,
        "contextControls": negatives,
        "orderedSpends": order,
    }
    return families, report


def _height_claim(transaction: dict, expected: int, label: str) -> None:
    try:
        script = bytes.fromhex(transaction["inputs"][0]["scriptSig"])
    except (IndexError, KeyError, TypeError, ValueError) as error:
        raise ValueError(f"{label}: coinbase height claim is malformed") from error
    require(script and script[0] < len(script)
            and int.from_bytes(script[1:1 + script[0]], "little") == expected,
            f"{label}: coinbase has the wrong claimed height")


def qualify_nu62_ledger(work: Path, blocks: dict, comparisons: dict, controls: dict, handoff: dict,
                         policy: dict, profile: str, inherited_profile: dict,
                         inherited_corpus: Path) -> tuple[dict, dict, list[dict]]:
    path = work / "logs/primary-modern-primitives.stdout.raw"
    projected, receipts = frames(path)
    provenance = _validate_prefix_provenance(work, inherited_profile, inherited_corpus)
    families, report = validate_nu62_ledger(work, blocks, comparisons, controls, handoff, projected, receipts,
                                            policy, profile, provenance)
    index = {entry["height"]: entry for entry in lines(work / "inputs/corpus/prefix.index.jsonl")}
    bound = [identity(path), identity(work / "logs/primary-modern-primitives.stdin.raw"),
             identity(work / "frames/primary-modern-primitives.jsonl"),
             identity(work / "inputs/corpus/prefix.index.jsonl"),
             identity(work / "inputs/corpus/manifest.json")]
    bound += [bound_raw(work, index[height]) for height in range(RESTRICTION_START - 1, NU63_ACTIVATION)]
    bound += [bound_raw(work, controls[name]["control"]) for name in NU62_CONTROLS]
    for height in (407, 408, 411, 412, 413, 414, 415, 416, 419):
        event = comparisons[height, "accepted"]
        for row in event["snapshots"]:
            state = work / "snapshots/primary" / f"{height:010d}-accepted" / row["source"] / "state.json"
            actual = identity(state)
            require(actual["sha256"] == row["snapshot"]["stateSha256"] and json.loads(state.read_bytes()) == event["state"],
                    f"{height}:{row['source']}: complete compared state changed")
            bound.append(actual)
    for height, name in ((407, "orchardAnchors"), (411, "orchardAnchors"), (412, "orchardNullifiers"),
                         (413, "orchardNullifiers")):
        _component(work, comparisons, height, name, bound)

    omissions = {
        "no-fixed-proof": ({key: value for key, value in projected.items() if key != blocks[412]["rawSha256"]}, receipts),
        "no-nu63-capability-control": (projected, receipts, {key: value for key, value in controls.items()
                                                               if key != "nu6_3-actual-boundary"}),
        "stale-profile-receipt": (projected, {**receipts, blocks[412]["rawSha256"]: [
            {**receipt, "job": {**receipt["job"], "profileSha256": "0" * 64}}
            for receipt in receipts[blocks[412]["rawSha256"]]]}),
    }
    report["omissionRejections"] = {}
    for name, values in omissions.items():
        if len(values) == 2:
            altered_projected, altered_receipts = values
            altered_controls = controls
        else:
            altered_projected, altered_receipts, altered_controls = values
        try:
            validate_nu62_ledger(work, blocks, comparisons, altered_controls, handoff, altered_projected,
                                 altered_receipts, policy, profile, provenance)
        except ValueError as error:
            report["omissionRejections"][name] = str(error)
        else:
            raise ValueError(f"NU6.2 qualification passed with missing evidence: {name}")
    return families, report, bound
