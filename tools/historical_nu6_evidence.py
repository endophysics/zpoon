"""Qualify the NU6 ledger from original projections, jobs, and two complete states."""
from __future__ import annotations

from collections import Counter
from copy import deepcopy
import json
from pathlib import Path

from historical_nu5_evidence import bound_raw, frames, lines, require, withdrawal_witness
from observations import identity

ACTIVATION, HALVING, ROTATION, EXPIRY, CUTOFF = 280, 282, 288, 292, 296
BRANCH = 0xc8e71055
BALANCES = ("transparentValueBalance", "sproutValueBalance", "saplingValueBalance", "orchardValueBalance", "deferredValueBalance")
# The old NU6 lane ends at CUTOFF - 1. Its final evidence is an invalid H296
# height claim, not an unsupported NU6.1 execution.
ENDPOINT_FALSE_HEIGHT = "nu61-false-nu6-height"
SAME_BLOCK_WITNESS = {
    "height": 281,
    "txIndex": 2,
    "txid": "8a0ed0f03edb4001e20481e800d323fa5375c8623f2edda6b421bc5871081710",
    "previousTxIndex": 1,
    "previousTxid": "5050f0e7c01d59832a2bf26f7c1fe78916dba6b95c790b231d52bf0c2373bcc8",
    "previousOutputIndex": 0,
    "previousOutput": {
        "scriptPubKey": "76a9140ada1792c85edf8f4ec5a867105457f8db03712188ac",
        "value": 20_833_332,
    },
    "scriptSig": "47304402204bf6182b76d5186afd8ba4fb161fb811a4f33c9600d7712acf0b379be19391d2022003b626c781c3c37cf9e7ca9ccef1e44738211acaa54e2fa1ead11deddbe71b1b0121030add3a0b74e0053ff5884654468d7ee8ec40d7cbd7fe15f2fd9a596616a7c337",
}
CONTROLS = {
    "pre-nu6-overclaim": (279, "prepare", "subsidy", None),
    "pre-nu6-false-nu6-height": (279, "prepare", "bip34", None),
    "nu6-false-nu5-height": (280, "prepare", "bip34", None),
    "nu6-underclaim-one": (281, "prepare", "subsidy", None),
    "nu6-overclaim-one": (281, "prepare", "subsidy", None),
    "nu6-old-history-root": (281, "finalize", "commitment", None),
    "nu6-wrong-v5-branch": (281, "prepare", "transaction_version", None),
    "nu6-old-v4-authorization": (281, "finalize", "native_invalid", 2),
    "nu6-malformed-sprout-proof": (281, "finalize", "native_invalid", 5),
    "nu6-malformed-orchard-proof": (281, "finalize", "native_invalid", 11),
    "nu6-old-subsidy": (282, "prepare", "subsidy", None),
    "nu6-deferred-allocated-to-miner": (282, "prepare", "subsidy", None),
    "nu6-missing-direct-payment": (283, "finalize", "funding", None),
    "nu6-wrong-direct-script": (283, "finalize", "funding", None),
    "nu6-wrong-direct-value": (283, "finalize", "funding", None),
    "nu6-stale-recipient": (288, "finalize", "funding", None),
    "nu6-stale-contribution": (292, "prepare", "subsidy", None),
    "nu6-tail-underclaim": (293, "prepare", "subsidy", None),
    "nu6-false-nu61-height": (295, "prepare", "bip34", None),
    "nu61-false-nu6-height": (296, "prepare", "bip34", None),
}

CLAIM_MUTATIONS = {
    "pre-nu6-overclaim": lambda rows: 2,  # healthy block claimed B - 1
    "nu6-underclaim-one": lambda rows: -1,
    "nu6-overclaim-one": lambda rows: 1,
    "nu6-tail-underclaim": lambda rows: -1,
    "nu6-old-subsidy": lambda rows: rows[HALVING - 1]["subsidy"] - rows[HALVING]["subsidy"],
    "nu6-deferred-allocated-to-miner": lambda rows: rows[HALVING]["deferredContribution"],
    "nu6-stale-contribution": lambda rows: -rows[EXPIRY - 1]["deferredContribution"],
}


def compared(comparisons: dict, height: int, label: str, tip: str) -> dict:
    event = comparisons.get((height, label), {})
    require(event.get("comparisonOutcome") == "identical" and event.get("snapshotRetention") == "fullRawSnapshots",
            f"{height}:{label}: missing independent full snapshot comparison")
    state = event.get("state", {})
    require(state.get("tip") == tip and all(type(state.get(key)) is int and state[key] >= 0 for key in BALANCES),
            f"{height}:{label}: compared state lacks the actual tip and complete monetary balances")
    snapshots = {row["source"]: row["snapshot"] for row in event["snapshots"]}
    require(snapshots.keys() == {"candidate", "canopy-reference"}, f"{height}:{label}: missing continuous reference state")
    for snapshot in snapshots.values():
        receipt = snapshot["identity"]
        require(receipt.get("deferredValueBalance") == state["deferredValueBalance"]
                and receipt["height"] == height and receipt["tip"] == tip, f"{height}:{label}: deferred comparison omitted")
    return event


def assert_bound_receipts(event: dict, projection: dict, receipts: list[dict], profile: str) -> None:
    expected = (event["height"], projection["parentHash"], projection["hash"], projection["rawSha256"], profile)
    for receipt in receipts:
        job = receipt["job"]
        require(tuple(job[k] for k in ("height", "parentHash", "blockHash", "rawSha256", "profileSha256")) == expected,
                f"{event['height']}: receipt changed a raw, parent, job, or profile binding")


def claim_value(tx: dict) -> int:
    return (sum(out["value"] for out in tx["outputs"]) - tx["saplingBalance"]
            - (tx.get("orchard") or {}).get("valueBalance", 0))


def transaction_fee(tx: dict, previous: list[dict]) -> int:
    return (sum(out["value"] for out in previous) - claim_value(tx)
            + sum(js["vpubNew"] - js["vpubOld"] for js in tx["joinSplits"]))


def canonical_p2pkh(script: object) -> bool:
    if not isinstance(script, str):
        return False
    try:
        wire = bytes.fromhex(script)
    except ValueError:
        return False
    return (wire.hex() == script and len(wire) == 25 and wire[:3] == b"\x76\xa9\x14"
            and wire[-2:] == b"\x88\xac")


def strict_der_signature_with_sighash(signature: bytes) -> bool:
    if len(signature) < 10 or signature[-1] not in (1, 2, 3, 0x81, 0x82, 0x83):
        return False
    der = signature[:-1]
    if len(der) < 8 or der[0] != 0x30 or der[1] != len(der) - 2 or der[2] != 0x02:
        return False
    r_length = der[3]
    s_type = 4 + r_length
    if r_length == 0 or s_type + 2 > len(der) or der[s_type] != 0x02:
        return False
    s_length = der[s_type + 1]
    if s_length == 0 or s_type + 2 + s_length != len(der):
        return False
    r, s = der[4:s_type], der[s_type + 2:]
    return (not r[0] & 0x80 and not s[0] & 0x80
            and not (len(r) > 1 and r[0] == 0 and not r[1] & 0x80)
            and not (len(s) > 1 and s[0] == 0 and not s[1] & 0x80))


def p2pkh_signature_witness(script: object) -> bool:
    if not isinstance(script, str):
        return False
    try:
        wire = bytes.fromhex(script)
    except ValueError:
        return False
    if wire.hex() != script or len(wire) < 3:
        return False
    signature_end = 1 + wire[0]
    if wire[0] == 0 or wire[0] > 75 or signature_end >= len(wire):
        return False
    public_key_end = signature_end + 1 + wire[signature_end]
    signature = wire[1:signature_end]
    public_key = wire[signature_end + 1:public_key_end]
    return (public_key_end == len(wire) and len(public_key) == 33 and public_key[0] in (2, 3)
            and strict_der_signature_with_sighash(signature))


def signed_same_block_fee_witness(event: dict, projection: dict, receipts: list[dict], profile: str) -> dict:
    witness = SAME_BLOCK_WITNESS
    require(event["height"] == witness["height"], "signed same-block witness has the wrong height")
    transactions = projection["transactions"]
    require(len(transactions) > max(witness["txIndex"], witness["previousTxIndex"]),
            "signed same-block witness is missing its ordered transactions")
    previous_tx = transactions[witness["previousTxIndex"]]
    tx = transactions[witness["txIndex"]]
    require(previous_tx["hash"] == witness["previousTxid"] and tx["hash"] == witness["txid"],
            "signed same-block witness changed its designated transactions")
    require(len(tx["inputs"]) == 1, "signed same-block spend does not have its designated input")
    input_ = tx["inputs"][0]
    require((input_["prevHash"], input_["index"]) == (previous_tx["hash"], witness["previousOutputIndex"]),
            "signed same-block spend does not reference the earlier transaction's designated output")
    previous_output = previous_tx["outputs"][witness["previousOutputIndex"]]
    require(previous_output == witness["previousOutput"] and canonical_p2pkh(previous_output["scriptPubKey"]),
            "signed same-block spend does not use the real canonical P2PKH output")
    script = input_.get("scriptSig")
    require(script not in (None, ""), "signed same-block spend lacks its signature/public-key script witness")
    require(p2pkh_signature_witness(script), "signed same-block spend has a noncanonical signature/public-key script witness")
    require(script == witness["scriptSig"], "signed same-block spend has a substituted signature/public-key script witness")
    script_receipts = [receipt for receipt in receipts
                       if receipt["job"]["kind"] == 1 and receipt["job"]["txIndex"] == witness["txIndex"]]
    require(len(script_receipts) == 1, "signed same-block spend lacks its exact native script receipt")
    receipt = script_receipts[0]
    job = receipt["job"]
    expected = (event["height"], projection["parentHash"], projection["hash"], projection["rawSha256"], profile)
    require(receipt["ok"] is True and receipt["code"] == "ok"
            and tuple(job[key] for key in ("height", "parentHash", "blockHash", "rawSha256", "profileSha256")) == expected
            and job["previousOutputs"] == [previous_output],
            "signed same-block spend is not bound to its successful native P2PKH script receipt")
    fee = transaction_fee(tx, job["previousOutputs"])
    require(fee > 0, "signed same-block spend has no positive independently derived fee")
    return {"height": event["height"], "rawSha256": projection["rawSha256"], "parentHash": projection["parentHash"],
            "profileSha256": profile, "txIndex": witness["txIndex"], "txid": tx["hash"],
            "previousTxIndex": witness["previousTxIndex"], "previousTxid": previous_tx["hash"],
            "previousOutputIndex": witness["previousOutputIndex"], "previousOutput": dict(previous_output),
            "scriptSig": script, "scriptReceipt": {"kind": job["kind"], "ok": receipt["ok"], "code": receipt["code"]},
            "fee": fee}


def ordinary_fees(transactions: list[dict], receipts: list[dict]) -> tuple[list[int], list]:
    scripts = {item["job"]["txIndex"]: item["job"]["previousOutputs"] for item in receipts
               if item["job"]["kind"] == 1 and item["ok"]}
    fees, ordered = [], []
    earlier = {transactions[0]["hash"]: transactions[0]}
    for index, tx in enumerate(transactions[1:], 1):
        previous = scripts.get(index, [])
        require(len(previous) == len(tx["inputs"]), f"transaction {index} lacks checked spending inputs")
        for input_, utxo in zip(tx["inputs"], previous, strict=True):
            if input_["prevHash"] in earlier:
                require(earlier[input_["prevHash"]]["outputs"][input_["index"]] == utxo,
                        "same-block script receipt does not spend that transaction's actual output")
                ordered.append([input_["prevHash"], input_["index"], tx["hash"]])
        fee = transaction_fee(tx, previous)
        require(fee >= 0, f"transaction {index}: negative derived fee")
        fees.append(fee)
        earlier[tx["hash"]] = tx
    return fees, ordered


def validate_ledger(blocks: dict, comparisons: dict, controls: dict, handoff: dict, projected: dict,
                    receipts: dict, policy: dict, profile: str) -> tuple[dict, dict]:
    require(handoff.get("height") == ACTIVATION and handoff.get("parentHash") == blocks[279]["blockHash"]
            and handoff.get("providerRestarted") is False, "modern provider was not retained at NU6")
    require(set(CONTROLS) <= controls.keys(), "missing original contextual controls")
    states, rows, dependencies = {}, {}, []
    for height in range(ACTIVATION - 2, CUTOFF):
        event = blocks.get(height, {})
        raw, parent = event.get("rawSha256"), blocks[height - 1]["blockHash"]
        projection = projected.get(raw, {})
        original = event.get("acceptedLedgerObservation", {})
        native = receipts.get(raw, [])
        require(event.get("canopyFullCommitPresent") and len(event.get("references", [])) == 1
                and projection.get("hash") == event.get("blockHash") and projection.get("parentHash") == parent
                and original.get("rawBoundProjection") == projection and original.get("primitiveReceipts") == native
                and original.get("nativeSuppliedMonetaryState") is False,
                f"{height}: original bytes or granular receipts not joined to both validators")
        assert_bound_receipts(event, projection, native, profile)
        require(all(item["ok"] for item in native), f"{height}: an original has unsuccessful native work")
        comparison = compared(comparisons, height, "accepted", event["blockHash"])
        states[height] = after = comparison["state"]
        if height == ACTIVATION - 2:
            continue
        before = states[height - 1]
        rules = policy.get(height, {})
        require(rules.get("exactCoinbase") == (height >= ACTIVATION), f"{height}: wrong checked claim selection")
        txs = projection["transactions"]
        require(height < ACTIVATION or all(tx["version"] == 4 or tx["version"] == 5
                and tx.get("consensusBranchId") == BRANCH for tx in txs), f"{height}: wrong NU6 transaction context")
        fees, ordered = ordinary_fees(txs, native)
        dependencies.extend(ordered)
        outputs = Counter((out["scriptPubKey"], out["value"]) for out in txs[0]["outputs"])
        required = [row for row in rules["funding"] if row["scriptPubKey"] is not None]
        need = Counter((row["scriptPubKey"], row["value"]) for row in required)
        require(not (need - outputs), f"{height}: independently selected direct funding payment missing")
        if height == HALVING + 1:
            require(bool(need) and all(outputs[k] > v for k, v in need.items()), "extra matching direct output not executed")
        deferred = rules.get("deferred")
        require(type(deferred) is int and ((deferred > 0) == (ACTIVATION <= height < EXPIRY))
                and deferred == sum(row["value"] for row in rules["funding"] if row["id"] == 3),
                f"{height}: missing positive derived contribution or exclusive funding window")
        subsidy, claimed, fee_total = rules["subsidy"], claim_value(txs[0]), sum(fees)
        underclaim = subsidy + fee_total - claimed - deferred
        require(underclaim == int(height == ACTIVATION - 1), f"{height}: original does not witness the required coinbase claim")
        require(after["deferredValueBalance"] - before["deferredValueBalance"] == deferred
                and sum(after[key] - before[key] for key in BALANCES) == subsidy - underclaim,
                f"{height}: unexplained tracked-ledger or deferred state transition")
        rows[height] = dict(height=height, rawSha256=raw, blockHash=projection["hash"], parentHash=parent,
                            era=rules["era"], branchId=rules["branchId"], exactCoinbase=rules["exactCoinbase"],
                            halving=rules["halving"], subsidy=subsidy, fees=fee_total, txFees=fees, direct=required,
                            deferredContribution=deferred, coinbaseClaim=claimed, underclaim=underclaim,
                            before={key: before[key] for key in BALANCES}, after={key: after[key] for key in BALANCES},
                            stateFingerprints={row["source"]: row["snapshot"]["stateSha256"] for row in comparison["snapshots"]},
                            receipts=native)
    parent, first, last = (states[h] for h in (279, 280, 295))
    require(parent["era"] == "nu5" and parent["history"]["branchId"] == 0xc2d6d0b4
            and first["history"]["branchId"] == last["history"]["branchId"] == BRANCH
            and first["history"]["leafCount"] == 1 and last["history"]["leafCount"] == 16
            and all(parent[key] > 0 for key in BALANCES[:-1]) and parent["deferredValueBalance"] == 0,
            "missing inherited pool state or NU6 history reset")
    activation_jobs = rows[ACTIVATION]["receipts"]
    authorization = [item for item in activation_jobs if item["job"]["kind"] == 13]
    require(len(authorization) == 1 and authorization[0]["job"]["history"]["root"] == parent["history"]["root"]
            and authorization[0]["blockCommitment"] == projected[rows[ACTIVATION]["rawSha256"]]["commitment"],
            "NU6 activation did not commit to the accepted NU5 history root and native authorization data")
    recovery = {item["job"]["kind"] for item in activation_jobs if item["job"]["txIndex"] == 0
                and item["job"]["kind"] in (10, 14) and item["recoveredOutputs"]
                and all(output["plaintextVersion"] == 2 for output in item["recoveredOutputs"])}
    require(recovery == {10, 14}, "activation lacks genuine Sapling and Orchard coinbase recovery")
    first_direct, halved_direct, rotated_direct = (rows[h]["direct"][0] for h in (ACTIVATION, HALVING, ROTATION))
    require([item["index"] for item in (first_direct, halved_direct, rotated_direct)] == [0, 1, 2]
            and first_direct["encoded"] == halved_direct["encoded"] != rotated_direct["encoded"]
            and rows[HALVING - 1]["subsidy"] == 2 * rows[HALVING]["subsidy"]
            and first_direct["value"] == 2 * halved_direct["value"] == 2 * rotated_direct["value"],
            "halving and original recipient rotation are not distinct")
    spend = rows[ACTIVATION + 1]
    projection = projected[spend["rawSha256"]]
    tx_index, tx, js, jobs = withdrawal_witness(blocks[ACTIVATION + 1], projection, spend["receipts"],
                                               parent=spend["parentHash"], profile=profile)
    same_block_witness = signed_same_block_fee_witness(blocks[SAME_BLOCK_WITNESS["height"]], projection,
                                                        spend["receipts"], profile)
    require(dependencies and spend["fees"] > 0
            and spend["before"]["sproutValueBalance"] - spend["after"]["sproutValueBalance"] == js["vpubNew"],
            "missing positive Sprout debit or aggregate ordinary fees")
    sapling_formats = {tx_['version'] for i, tx_ in enumerate(projection['transactions'][1:], 1)
                       if tx_["saplingCommitments"] and any(item["job"]["kind"] == 6 and item["job"]["txIndex"] == i
                                                          for item in spend["receipts"])}
    require(sapling_formats == {4, 5} and any(tx_.get("orchard") and tx_["orchard"]["enableSpends"]
            and tx_["orchard"]["valueBalance"] > 0 and any(item["job"]["kind"] == 11 and item["job"]["txIndex"] == i
            for item in spend["receipts"]) for i, tx_ in enumerate(projection["transactions"][1:], 1)),
            "missing NU6 V4/V5 Sapling or historic Orchard spend verification")

    negatives = {}
    for name, (height, stage, code, kind) in CONTROLS.items():
        event = controls[name]
        control, candidate = event["control"], event["candidate"]
        raw = control["rawSha256"]
        parent = blocks[height - 1]["blockHash"]
        projection = projected.get(raw, {})
        attempted = receipts.get(raw, [])
        require(event["height"] == height and projection.get("parentHash") == control["parentHash"] == parent,
                f"{name}: not the intended original parent and height")
        assert_bound_receipts(event, projection, attempted, profile)
        before, after = (compared(comparisons, height - 1, f"{name}-{when}", parent) for when in ("before", "after"))
        require(before["state"] == after["state"] and before["snapshots"] == after["snapshots"], f"{name}: comparison changed on failure")
        response, peers = candidate["response"], event["references"]
        require(len(peers) == 1 and response.get("reasonCode") == code and candidate["failedNativeKind"] == kind,
                f"{name}: wrong candidate or reference receipt")
        require(response["outcome"] == peers[0]["outcome"] == "rejected" and response.get("stage") == stage
                and (height == CUTOFF or blocks[height]["candidate"]["outcome"] == "accepted"),
                f"{name}: failed at the wrong rule or prevented the healthy original")
        if kind is None:
            require(all(item["ok"] is True for item in attempted), f"{name}: contextual rejection has failed native work")
        else:
            require(attempted and attempted[-1]["job"]["kind"] == kind and attempted[-1]["ok"] is False,
                    f"{name}: expected native failure is not the terminal receipt")
            require(all(item["ok"] is True for item in attempted[:-1]),
                    f"{name}: expected native failure is not the first failure")
        if name == ENDPOINT_FALSE_HEIGHT:
            coinbase = projection["transactions"][0]
            script = bytes.fromhex(coinbase["inputs"][0]["scriptSig"])
            require(event["kind"] == "consensus_control" and control["target"] == "coinbase_height"
                    and int.from_bytes(script[1:1 + script[0]], "little") == CUTOFF - 1
                    and blocks[CUTOFF - 1]["candidate"]["outcome"] == "accepted",
                    "old NU6 endpoint lacks the H296 false-height and healthy-predecessor witness")
        if name in CLAIM_MUTATIONS or control["target"] == "funding_stream":
            healthy = projected[rows[height]["rawSha256"]]["transactions"]
            mutated = projection["transactions"]
            delta = CLAIM_MUTATIONS[name](rows) if name in CLAIM_MUTATIONS else 0
            require(mutated[1:] == healthy[1:] and claim_value(mutated[0]) == claim_value(healthy[0]) + delta,
                    f"{name}: the actual control bytes do not isolate the declared monetary rule")
        if name == "nu6-stale-recipient":
            old = rows[ROTATION - 1]["direct"][0]
            require({"value": old["value"], "scriptPubKey": old["scriptPubKey"]} in projection["transactions"][0]["outputs"],
                    "stale recipient control does not pay the previously selected address")
        negatives[name] = dict(rawSha256=raw, parentHash=parent, height=height, candidate=response,
                               reference=peers[0], before=before["snapshots"], after=after["snapshots"], receipts=attempted)
    families = {"nu6-ancestry": ACTIVATION + 1, "nu6-exact-claim": CUTOFF - ACTIVATION,
                "nu6-deferred": EXPIRY - ACTIVATION, "nu6-halving": 1, "nu6-rotation": 2,
                "nu6-expiry": CUTOFF - EXPIRY, "nu6-inherited": len(jobs),
                "nu6-context-controls": len(CONTROLS), "nu6-cutoff-false-height": 1}
    return families, {"monetary": list(rows.values()), "contextControls": negatives, "sameBlockSpends": dependencies,
                      "signedSameBlockFeeWitness": same_block_witness,
                      "sprout": {"txid": tx["hash"], "txIndex": tx_index, "vpubNew": js["vpubNew"],
                                 "anchor": js["anchor"], "nullifiers": js["nullifiers"], "receipts": jobs}}


def funded_prefix(work: Path, index: dict, blocks: dict, comparisons: dict, sprout: dict, bound: list) -> dict:
    funding = 101
    pre_log = work / "logs/primary-primitives.stdout.raw"
    projections, _ = frames(pre_log)
    deposit = projections[blocks[funding]["rawSha256"]]
    require(deposit["hash"] == blocks[funding]["blockHash"], "funding projection not bound to its accepted raw")
    deposits = [(tx, js) for tx in deposit["transactions"][1:] for js in tx["joinSplits"] if js["vpubOld"] > 0]
    require(len(deposits) == 1, "missing the retained positive Sprout deposit")
    tx, js = deposits[0]
    require(len(tx["inputs"]) == 1 and not tx["outputs"] and js["vpubNew"] == 0,
            "funded Sprout deposit is not a mature transparent-to-Sprout transfer")

    def component(height: int, name: str) -> list:
        comparison = comparisons[height, "accepted"]
        receipt = next(row["snapshot"] for row in comparison["snapshots"] if row["source"] == "candidate")
        observed = next(row["sha256"] for row in receipt["componentSha256"] if row["component"] == name)
        path = work / "snapshots/primary" / f"{height:010d}-accepted" / "candidate" / f"{name}.jsonl"
        actual = identity(path)
        require(actual["sha256"] == observed, f"original {name} component changed at {height}")
        bound.append(actual)
        return list(lines(path))

    source = tx["inputs"][0]
    funding_utxo = next((coin for coin in component(funding - 1, "utxos")
                         if (coin["hash"], coin["index"]) == (source["prevHash"], source["index"])), None)
    require(funding_utxo is not None and funding_utxo["coinbase"] and funding_utxo["originHeight"] == 1
            and source["prevHash"] == projections[blocks[1]["rawSha256"]]["transactions"][0]["hash"],
            "deposit did not consume the genesis-descended coinbase at its 100-block maturity")
    pool = "sproutValueBalance"
    before, funded, activation = (comparisons[h, "accepted"]["state"] for h in (funding - 1, funding, ACTIVATION))
    require(funded[pool] - before[pool] == js["vpubOld"] == sprout["vpubNew"] and funded[pool] == activation[pool]
            and funded["sproutRoot"] == sprout["anchor"]
            and sprout["anchor"] in {entry["root"] for entry in component(ACTIVATION, "sproutAnchors")},
            "withdrawal did not spend the original deposited value and anchor through NU6 activation")
    prior_nullifiers, current_nullifiers = (set(component(h, "sproutNullifiers")) for h in (ACTIVATION, ACTIVATION + 1))
    require(not prior_nullifiers.intersection(sprout["nullifiers"])
            and current_nullifiers - prior_nullifiers == set(sprout["nullifiers"]),
            "withdrawal failed to install precisely its fresh nullifiers")
    bound.extend([identity(pre_log), bound_raw(work, index[1]), bound_raw(work, index[funding])])
    return {"height": funding, "rawSha256": deposit["rawSha256"], "blockHash": deposit["hash"],
            "txid": tx["hash"], "anchor": sprout["anchor"], "value": js["vpubOld"],
            "coinbaseHeight": funding_utxo["originHeight"], "coinbaseTxid": source["prevHash"]}


def qualify_ledger(work: Path, blocks: dict, comparisons: dict, controls: dict, handoff: dict,
                   policy: dict, profile: str) -> tuple[dict, dict, list[dict]]:
    path = work / "logs/primary-modern-primitives.stdout.raw"
    projected, receipts = frames(path)
    families, report = validate_ledger(blocks, comparisons, controls, handoff, projected, receipts, policy, profile)
    index = {entry["height"]: entry for entry in lines(work / "inputs/corpus/prefix.index.jsonl")}
    bound = [identity(path), identity(work / "logs/primary-modern-primitives.stdin.raw"),
             identity(work / "frames/primary-modern-primitives.jsonl"),
             identity(work / "inputs/corpus/prefix.index.jsonl")]
    bound += [bound_raw(work, index[h]) for h in range(ACTIVATION - 2, CUTOFF)]
    bound += [bound_raw(work, controls[name]["control"]) for name in CONTROLS]
    report["sprout"]["deposit"] = funded_prefix(work, index, blocks, comparisons, report["sprout"], bound)
    for height in range(ACTIVATION - 2, CUTOFF):
        event = comparisons[height, "accepted"]
        for row in event["snapshots"]:
            path = work / "snapshots/primary" / f"{height:010d}-accepted" / row["source"] / "state.json"
            info = identity(path)
            require(info["sha256"] == row["snapshot"]["stateSha256"] and json.loads(path.read_bytes()) == event["state"],
                    f"{height}:{row['source']}: actual compared monetary metadata changed")
            bound.append(info)

    # Exercise the normal qualification predicate over omissions and substitutions of genuine observations.
    # The proof omission changes both copies of the receipt to reach the witness gate.
    omitted_height = ACTIVATION + 1
    raw = blocks[omitted_height]["rawSha256"]
    no_proof = [item for item in receipts[raw] if item["job"]["kind"] != 5]
    no_proof_event = {**blocks[omitted_height], "acceptedLedgerObservation": {
        **blocks[omitted_height]["acceptedLedgerObservation"], "primitiveReceipts": no_proof}}
    comparison = comparisons[ACTIVATION, "accepted"]
    no_deferred = {k: v for k, v in comparison["state"].items() if k != "deferredValueBalance"}
    omissions = {
        "zero-positive-contribution": (blocks, comparisons, controls, projected, receipts,
            {**policy, ACTIVATION: {**policy[ACTIVATION], "deferred": 0}}, None),
        "no-deferred-comparison": (blocks, {**comparisons, (ACTIVATION, "accepted"): {**comparison, "state": no_deferred}},
                                   controls, projected, receipts, policy, None),
        "no-original-sprout-proof": ({**blocks, omitted_height: no_proof_event}, comparisons, controls, projected,
                                     {**receipts, raw: no_proof}, policy, None),
        "no-cutoff-false-height-evidence": (
            blocks, comparisons, {k: v for k, v in controls.items() if k != ENDPOINT_FALSE_HEIGHT}, projected,
            receipts, policy, None),
    }

    def changed_same_block_projection(replacement: dict) -> tuple[dict, dict]:
        event = {**blocks[omitted_height], "acceptedLedgerObservation": {
            **blocks[omitted_height]["acceptedLedgerObservation"], "rawBoundProjection": replacement}}
        return {**blocks, omitted_height: event}, {**projected, raw: replacement}

    missing_signature = deepcopy(projected[raw])
    missing_signature["transactions"][SAME_BLOCK_WITNESS["txIndex"]]["inputs"][0]["scriptSig"] = ""
    missing_signature_blocks, missing_signature_projected = changed_same_block_projection(missing_signature)
    substituted_signature = deepcopy(projected[raw])
    script = substituted_signature["transactions"][SAME_BLOCK_WITNESS["txIndex"]]["inputs"][0]["scriptSig"]
    substituted_signature["transactions"][SAME_BLOCK_WITNESS["txIndex"]]["inputs"][0]["scriptSig"] = (
        script[:-2] + ("00" if script[-2:] != "00" else "01"))
    substituted_signature_blocks, substituted_signature_projected = changed_same_block_projection(substituted_signature)
    redistributed_fees = deepcopy(projected[raw])
    redistributed_fees["transactions"][SAME_BLOCK_WITNESS["txIndex"]]["outputs"][0]["value"] += 10_000
    redistributed_fees["transactions"][3]["outputs"][0]["value"] -= 10_000
    redistributed_fee_blocks, redistributed_fee_projected = changed_same_block_projection(redistributed_fees)

    failure_control = "nu6-malformed-sprout-proof"
    failure_raw = controls[failure_control]["control"]["rawSha256"]
    attempted = receipts[failure_raw]
    expected_kind = CONTROLS[failure_control][3]
    require(len(attempted) > 1 and attempted[-1]["job"]["kind"] == expected_kind and attempted[-1]["ok"] is False,
            "NU6 evidence cannot exercise the first-native-failure regression")
    injected_failure = {**attempted[0], "ok": False, "code": "injected_prior_failure"}

    def changed_control(name: str, *, outcome: str | None = None, stage: str | None = None) -> dict:
        control = controls[name]
        candidate = control["candidate"]
        original = candidate["response"]
        response = {**original, **({"outcome": outcome} if outcome is not None else {}),
                    **({"stage": stage} if stage is not None else {})}
        return {**controls, name: {**control, "candidate": {**candidate, "response": response}}}

    ordinary = "pre-nu6-overclaim"
    focused_omissions = {
        "no-signed-same-block-script-witness": (
            missing_signature_blocks, comparisons, controls, missing_signature_projected, receipts, policy,
            "signed same-block spend lacks its signature/public-key script witness"),
        "substituted-signed-same-block-script-witness": (
            substituted_signature_blocks, comparisons, controls, substituted_signature_projected, receipts, policy,
            "signed same-block spend has a substituted signature/public-key script witness"),
        "positive-fee-redistributed-away-from-signed-same-block-spend": (
            redistributed_fee_blocks, comparisons, controls, redistributed_fee_projected, receipts, policy,
            "signed same-block spend has no positive independently derived fee"),
        "earlier-native-failure-before-intended-control": (
            blocks, comparisons, controls, projected,
            {**receipts, failure_raw: [*attempted[:-1], injected_failure, attempted[-1]]}, policy,
            f"{failure_control}: expected native failure is not the first failure"),
        "false-height-credited-as-operational": (
            blocks, comparisons, changed_control(ENDPOINT_FALSE_HEIGHT, outcome="operational"), projected, receipts, policy,
            f"{ENDPOINT_FALSE_HEIGHT}: failed at the wrong rule or prevented the healthy original"),
        "unsupported-credited-as-consensus-rejection": (
            blocks, comparisons, changed_control(ordinary, outcome="unsupported"), projected, receipts, policy,
            f"{ordinary}: failed at the wrong rule or prevented the healthy original"),
        "operational-credited-as-consensus-rejection": (
            blocks, comparisons, changed_control(ordinary, outcome="operational"), projected, receipts, policy,
            f"{ordinary}: failed at the wrong rule or prevented the healthy original"),
        "unrelated-stage-credited-as-targeted-rejection": (
            blocks, comparisons, changed_control(ordinary, stage="finalize"), projected, receipts, policy,
            f"{ordinary}: failed at the wrong rule or prevented the healthy original"),
    }
    omissions.update(focused_omissions)
    report["omissionRejections"] = {}
    for name, (bs, cs, ns, ps, rs, rules, expected) in omissions.items():
        try:
            validate_ledger(bs, cs, ns, handoff, ps, rs, rules, profile)
        except ValueError as error:
            diagnostic = str(error)
            if expected is not None:
                require(diagnostic == expected,
                        f"{name}: regression reached {diagnostic!r} instead of its focused witness gate")
            report["omissionRejections"][name] = diagnostic
        else:
            raise ValueError(f"NU6 qualification passed with missing evidence: {name}")
    return families, report, bound
