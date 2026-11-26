"""Consume raw-bound historical qualification evidence; never count corpus claims."""
from __future__ import annotations

from collections import defaultdict
import json
from pathlib import Path
import subprocess

from observations import identity

NU5_WRONG_HEIGHT = ("nu5-false-pre-upgrade-height", "nu5-false-nu6-height")
MALFORMED = "nu5-malformed-sprout-groth16"
SPROUT_CONTROLS = (MALFORMED, "nu5-sprout-unknown-anchor", "nu5-sprout-authorization",
                   "nu5-sprout-repeated-nullifier")


def require(condition: bool, detail: str) -> None:
    if not condition:
        raise ValueError(detail)


def lines(path: Path):
    with path.open("rb") as stream:
        yield from map(json.loads, stream)


def frames(path: Path) -> tuple[dict, dict]:
    projected, receipts = {}, defaultdict(list)
    for frame in lines(path):
        if block := frame.get("block"):
            require(frame["outcome"] == "ok", "unsuccessful projection supplied a block")
            projected[block["rawSha256"]] = block
        for receipt in frame.get("receipts", ()):
            receipts[receipt["job"]["rawSha256"]].append(receipt)
    return projected, receipts


def zip212_coinbase(work: Path, activation: dict, canopy: int, control: dict) -> None:
    old = control["control"]
    require(control["height"] == canopy and old["target"] == "coinbase_plaintext_version"
            and control["candidate"]["response"]["reasonCode"] == "coinbase",
            "ZIP212 version-1 Sapling coinbase was not rejected at Canopy")
    _, canopy_receipts = frames(work / "logs/primary-primitives.stdout.raw")
    require(any(item["ok"] and item["job"]["kind"] == 10 and item["job"]["txIndex"] == 0
                and any(out["plaintextVersion"] == 1 for out in item["recoveredOutputs"])
                for item in canopy_receipts[old["rawSha256"]]),
            "Canopy ZIP212 control did not recover a version-1 coinbase plaintext")
    _, nu5_receipts = frames(work / "logs/primary-modern-primitives.stdout.raw")
    recovered = {item["job"]["kind"] for item in nu5_receipts[activation["rawSha256"]]
                 if item["ok"] and item["job"]["kind"] in (10, 14) and item["job"]["txIndex"] == 0
                 and item["recoveredOutputs"] and all(out["plaintextVersion"] == 2 for out in item["recoveredOutputs"])}
    require(recovered == {10, 14}, "NU5 activation lacks Sapling or Orchard version-2 coinbase recovery")


def nu5_controls(work: Path, blocks: dict, comparisons: dict, controls: dict, activation: int) -> dict:
    path = work / "logs/primary-modern-primitives.stdout.raw"
    projected, receipts = frames(path)
    required = set(NU5_WRONG_HEIGHT) | set(SPROUT_CONTROLS)
    require(required <= controls.keys(), "missing NU5 context or funded Sprout controls")
    for name in sorted(required):
        event = controls[name]
        control = event["control"]
        height, parent, raw = event["height"], control["parentHash"], control["rawSha256"]
        require(height == control["parentHeight"] + 1 and blocks[height - 1]["blockHash"] == parent
                and raw in projected and projected[raw]["parentHash"] == parent,
                f"{name}: no canonical projection tied to the accepted parent")
        before, after = (comparisons[height - 1, f"{name}-{label}"] for label in ("before", "after"))
        require(before["comparisonOutcome"] == after["comparisonOutcome"] == "identical"
                and before["state"] == after["state"] and before["state"]["tip"] == parent
                and [(row["source"], row["snapshot"]["componentSha256"]) for row in before["snapshots"]]
                == [(row["source"], row["snapshot"]["componentSha256"]) for row in after["snapshots"]],
                f"{name}: state changed across the rejected or unsupported candidate")
        response, peers = event["candidate"]["response"], event["references"]
        require(len(peers) == 1, f"{name}: expected one continuous Zebra reference")
        require(response["outcome"] == peers[0]["outcome"] == "rejected"
                and blocks[height]["candidate"]["outcome"] == "accepted"
                and all(peer["outcome"] == "accepted" for peer in blocks[height]["references"]),
                f"{name}: rejection did not leave both validators able to accept the original")
        if name in NU5_WRONG_HEIGHT:
            require(height == activation and response["stage"] == "prepare" and response["reasonCode"] == "bip34"
                    and not receipts.get(raw), f"{name}: did not reach the contextual coinbase-height check")
        bound_raw(work, control)
    malformed = controls[MALFORMED]["control"]
    attempted = receipts[malformed["rawSha256"]]
    require(bool(attempted), "malformed proof never reached its native job")
    bad = attempted[-1]
    proof_job = bad["job"]
    require(proof_job["kind"] == 5 and bad["ok"] is False and bad["code"] == "sprout_groth16"
            and bad["proofs"] == 1 and proof_job["height"] == controls[MALFORMED]["height"]
            and proof_job["parentHash"] == malformed["parentHash"]
            and proof_job["blockHash"] == projected[malformed["rawSha256"]]["hash"]
            and all(item["ok"] for item in attempted[:-1])
            and any(item["job"]["kind"] == 2 and item["job"]["txIndex"] == proof_job["txIndex"]
                    for item in attempted[:-1]), "malformed encoding did not fail after bound JoinSplit authorization")
    return {"projected": projected, "receipts": receipts, "malformed": malformed, "malformedReceipt": bad}


def bound_raw(work: Path, row: dict) -> dict:
    archive = (work / "inputs/corpus").resolve()
    path = (archive / row["path"]).resolve(strict=True)
    require(path.is_relative_to(archive), "historical raw path escapes retained corpus")
    actual = identity(path)
    require(actual["sha256"] == row["rawSha256"], "retained original/candidate bytes changed")
    return actual


def withdrawal_witness(block: dict, projected: dict, receipts: list[dict], *, parent: str, profile: str) -> tuple:
    """Require exactly one original positive V4 withdrawal and its native jobs."""
    require(projected.get("hash") == block["blockHash"] and projected.get("rawSha256") == block["rawSha256"]
            and projected.get("parentHash") == parent, "withdrawal projection is not for the accepted original")
    withdrawals = [(i, tx, js) for i, tx in enumerate(projected["transactions"]) if i and tx["version"] == 4
                   for js in tx["joinSplits"] if js["vpubNew"] > 0 and js["vpubOld"] == 0]
    require(len(withdrawals) == 1, "missing unique positive V4 Sprout withdrawal")
    tx_index, tx, js = withdrawals[0]
    require(len(tx["joinSplits"]) == 1 and not tx["inputs"] and len(tx["outputs"]) == 1
            and not tx["saplingSpends"] and not tx["saplingCommitments"] and tx["saplingBalance"] == 0,
            "funded Sprout withdrawal must have a single transparent recipient and no other inputs or pools")
    jobs = {}
    for item in receipts:
        job = item["job"]
        if not (job["kind"] in (2, 5) and job["txIndex"] == tx_index or job["kind"] == 8):
            continue
        require(job["kind"] not in jobs and item["ok"] is True
                and (job["height"], job["blockHash"], job["rawSha256"], job["parentHash"], job["profileSha256"])
                == (block["height"], block["blockHash"], block["rawSha256"], parent, profile),
                "foreign, unsuccessful or repeated required Sprout job")
        jobs[job["kind"]] = item
    require(jobs.keys() == {2, 5, 8} and jobs[5]["job"]["joinSplitIndex"] == 0 and jobs[5]["proofs"] == 1,
            "funded withdrawal lacks complete successful authorization/proof/anchor receipts")
    anchor = jobs[8]["anchorTrace"]
    require(len(anchor) == 1 and anchor[0]["txIndex"] == tx_index and anchor[0]["joinSplitIndex"] == 0
            and anchor[0]["inputRoot"] == js["anchor"], "withdrawal anchor trace omitted the actual JoinSplit")
    return tx_index, tx, js, jobs


def funded_sprout(work: Path, profile: dict, blocks: dict, comparisons: dict, controls: list[dict], observed: dict) -> tuple[dict, list[dict]]:
    index = {row["height"]: row for row in lines(work / "inputs/corpus/prefix.index.jsonl")}
    activations = profile["activations"]
    maturity = profile["coinbaseMaturity"]
    funding, withdrawal = maturity + 1, activations["nu5"] + 1
    require(maturity == 100 and funding < activations["canopy"], "no genuine pre-Canopy mature funding window")
    parent = blocks[withdrawal - 1]["blockHash"]
    block = blocks[withdrawal]
    projected = observed["projected"].get(block["rawSha256"], {})
    receipts = observed["receipts"].get(block["rawSha256"], [])
    first_comparison = comparisons[withdrawal, "accepted"]
    profile_digest = first_comparison["state"]["profileSha256"]
    tx_index, tx, js, jobs = withdrawal_witness(block, projected, receipts, parent=parent, profile=profile_digest)
    # Remove the genuine proof receipt and substitute a projected zero-value case independently.
    omitted = [item for item in receipts if item is not jobs[5]]
    zero = {**projected, "transactions": [dict(item) for item in projected["transactions"]]}
    zero["transactions"][tx_index]["joinSplits"] = [{**js, "vpubNew": 0}]
    omission_cases = {"missing-proof": (projected, omitted), "zero-withdrawal": (zero, receipts)}
    for name, (candidate, evidence) in omission_cases.items():
        try:
            withdrawal_witness(block, candidate, evidence, parent=parent, profile=profile_digest)
        except ValueError:
            continue
        raise ValueError(f"funded qualification accepted removal of real evidence: {name}")

    bound = [bound_raw(work, index[h]) for h in (1, funding, withdrawal)]
    bound.extend(bound_raw(work, case) for case in controls if case["name"] in (*SPROUT_CONTROLS, *NU5_WRONG_HEIGHT))
    pre_log = work / "logs/primary-primitives.stdout.raw"
    bound.append(identity(pre_log))
    funding_projection, _ = frames(pre_log)
    parsed_funding = funding_projection[blocks[funding]["rawSha256"]]
    require(parsed_funding["hash"] == blocks[funding]["blockHash"], "funding projection changed the accepted block")
    deposits = [(t, j) for t in parsed_funding["transactions"][1:] for j in t["joinSplits"] if j["vpubOld"] > 0]
    require(len(deposits) == 1, "missing unique original positive pre-Canopy Sprout deposit")
    deposit, funding_js = deposits[0]
    require(not deposit["outputs"] and len(deposit["inputs"]) == 1 and funding_js["vpubNew"] == 0,
            "mature coinbase was not directly shielded to Sprout")

    def snapshot(height: int, label: str, references: set[str]) -> dict:
        observation = comparisons[height, label]
        require(observation["comparisonOutcome"] == "identical" and observation["snapshotRetention"] == "fullRawSnapshots"
                and observation["state"]["tip"] == blocks[height]["blockHash"]
                and {row["source"] for row in observation["snapshots"]} >= {"candidate", *references},
                "funding, handoff or withdrawal did not have an independent identical snapshot")
        return observation["state"]

    pre = snapshot(funding - 1, "accepted", {"era-reference"})
    funded = snapshot(funding, "accepted", {"era-reference"})
    canopy = snapshot(activations["canopy"] - 1, "handoff_parent", {"canopy-reference"})
    nu5 = snapshot(withdrawal - 2, "accepted", {"canopy-reference"})
    previous = snapshot(withdrawal - 1, "accepted", {"canopy-reference"})
    after = snapshot(withdrawal, "accepted", {"canopy-reference"})
    pool = "sproutValueBalance"
    require(funded[pool] - pre[pool] == funding_js["vpubOld"] == js["vpubNew"]
            and funded[pool] == canopy[pool] == nu5[pool] == previous[pool]
            and previous[pool] - after[pool] == js["vpubNew"], "unexplained Sprout balance at funding, handoff or withdrawal")

    def component(height: int, name: str) -> list:
        path = work / "snapshots/primary" / f"{height:010d}-accepted/candidate/{name}.jsonl"
        actual = identity(path)
        candidate = next(row["snapshot"] for row in comparisons[height, "accepted"]["snapshots"] if row["source"] == "candidate")
        expected = next(row["sha256"] for row in candidate["componentSha256"] if row["component"] == name)
        require(actual["sha256"] == expected, f"compared snapshot component changed: {name} at {height}")
        bound.append(actual)
        return list(lines(path))

    origin = deposit["inputs"][0]
    coin = next((x for x in component(funding - 1, "utxos")
                 if (x["hash"], x["index"]) == (origin["prevHash"], origin["index"])), None)
    require(coin is not None and coin["coinbase"] and coin["originHeight"] == 1
            and funding - coin["originHeight"] == maturity and coin["value"] > funding_js["vpubOld"],
            "the Sprout deposit did not spend the original mature coinbase and pay a fee")
    require(not any((x["hash"], x["index"]) == (coin["hash"], coin["index"]) for x in component(funding, "utxos")),
            "mature funding UTXO was not spent")
    roots = {item["root"] for item in component(withdrawal - 1, "sproutAnchors")}
    old_nullifiers = set(component(withdrawal - 1, "sproutNullifiers"))
    new_nullifiers = set(component(withdrawal, "sproutNullifiers"))
    require(js["anchor"] == funded["sproutRoot"] and js["anchor"] in roots
            and not old_nullifiers.intersection(js["nullifiers"]) and new_nullifiers - old_nullifiers == set(js["nullifiers"]),
            "withdrawal did not use its funded anchor and install only fresh nullifiers")
    utxo = next((x for x in component(withdrawal, "utxos") if (x["hash"], x["index"]) == (tx["hash"], 0)), None)
    recipient = tx["outputs"][0]
    fee = js["vpubNew"] - recipient["value"]
    require(fee > 0 and utxo is not None and utxo["originHeight"] == withdrawal and not utxo["coinbase"]
            and utxo["originVersion"] == 4 and all(utxo[key] == recipient[key] for key in recipient),
            "withdrawal recipient/fee does not account for the positive Sprout debit")
    return {"height": withdrawal, "fundingHeight": funding, "fundingTxid": deposit["hash"], "fundingFee": coin["value"] - funding_js["vpubOld"],
            "blockHash": block["blockHash"], "rawSha256": block["rawSha256"], "parentHash": parent, "txid": tx["hash"], "txIndex": tx_index,
            "value": js["vpubNew"], "recipient": recipient, "fee": fee, "sproutBefore": previous[pool], "sproutAfter": after[pool],
            "anchor": js["anchor"], "nullifiers": js["nullifiers"], "fullStateEquality": True,
            "rejectedOmissions": list(omission_cases), "malformedRaw": observed["malformed"],
            "malformedReceipt": observed["malformedReceipt"]}, bound


def proof_provider_regression(provider: Path, profile: Path, work: Path, witness: dict) -> Path:
    """Re-send the original malformed projection and exact proof job to the real executable."""
    runtime = work / "runtime"
    raw = bound_raw(runtime, witness["malformedRaw"])
    failed = witness["malformedReceipt"]
    job = failed["job"]
    requests = [{"command": "project", "rawBlock": Path(raw["path"]).read_bytes().hex()},
                {"command": "execute", "jobs": [job]},
                {"command": "execute", "jobs": [{**job, "joinSplitIndex": 1}]},
                {"command": "execute", "jobs": [{**job, "parentHash": "00" * 32}]},
                {"command": "close"}]
    prefix = runtime / "inputs/corpus/prefix.index.jsonl"
    argv = [str(provider), "--primitives", "--profile", str(profile), "--prefix-index", str(prefix)]
    exchange = "".join(json.dumps({"schemaVersion": 2, **line}) + "\n" for line in requests)
    process = subprocess.run(argv, input=exchange, text=True, capture_output=True, timeout=90, check=False)
    path = work / "nu5-sprout-provider-regression.json"
    result = list(map(json.loads, process.stdout.splitlines()))
    with path.open("x") as out:
        json.dump({"executable": identity(provider, executable=True), "profile": identity(profile), "raw": raw,
                   "prefixIndex": identity(prefix), "argv": argv, "requests": requests, "responses": result,
                   "exitCode": process.returncode, "stderr": process.stderr}, out, indent=2)
    require(process.returncode == 0 and len(result) == len(requests), f"Sprout provider regression failed: {path}")
    projection, receipt, bad_index, bad_binding, closed = result
    require(projection["outcome"] == "ok" and projection["block"]["rawSha256"] == raw["sha256"]
            and receipt["outcome"] == "ok" and receipt["receipts"] == [failed] and closed["outcome"] == "closed",
            f"malformed original did not yield the exact failed provider receipt: {path}")
    for failure, reason in ((bad_index, "JoinSplit index out of range"),
                            (bad_binding, "primitive job does not bind projected profile/raw block/height")):
        require(failure["outcome"] == "operational" and failure["stage"] == "execute"
                and failure["code"] == reason and "receipts" not in failure,
                f"invalid context was treated as consensus invalidity: {path}")
    return path
