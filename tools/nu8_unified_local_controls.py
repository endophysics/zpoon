#!/usr/bin/env python3
"""Exercise the two production local worker entrypoints on retained originals."""
import argparse
import json
import os
from pathlib import Path

from bonsai_session import Session
from nu8_selection_scenarios import block_frame, header_hash, historical, require
from report_transport import identical


def same(got, expected, what):
    require(identical(got, expected), what)


def raw_source(candidate):
    return {"sourceHex": candidate["request"]["sourceHex"], "receivedAt": candidate["receivedAt"]}


def modern(root, name):
    raw = (root / f"{name}.raw").read_bytes()
    return block_frame(raw), header_hash(raw)


def local_open(row):
    fields = ("executionProfile", "joinSplitSignatureDeployment", "shaMode", "blakeMode", "sproutPhgrMode")
    same(tuple(row[k] for k in fields), ("local", "modern", "local", "local", "local"),
         "startup did not bind the selected execution authority")
    work = row["historicalLocalWork"]
    same(work["header"], row["height"], "local headers do not cover the installed startup prefix")
    require(work["scriptInputs"] > 0 and work["orchardRecovered"] > 0,
            "original startup did not reach Script and Orchard V2 recovery")


def local_modern(attempt):
    same((attempt["execution"], attempt["signatureDeployment"]), ("local", "modern"),
         "modern attempt left the selected authority")
    same(attempt["externalOperations"], [], "modern residual is not empty")
    same(attempt["shielded"], [], "native shielded exchange was reached")
    require("equihash" not in attempt and "localEquihash" in attempt, "header did not run locally")
    require(all(r["implementation"] == "lean-ironwood-v3" for r in attempt["recovery"]),
            "native recovery exchange was reached")


def crossing(worker, root, requests):
    current = worker.receive()
    local_open(current)
    same((current["status"], current["height"], current["phase"]), ("checked", 505, "historical"),
         "startup did not install the common historical predecessor")
    anchor = {"height": 505, "block": current["tip"]}
    recovery, scripts = set(), set()

    def send(op, status, *, full=False, **fields):
        nonlocal current
        current = worker.exchange_json({"op": op, "owner": current["owner"], "observe": full, **fields},
                                       capture=requests)
        same(current["status"], status, f"unexpected selector outcome: {op} {current['status']}")
        return current

    def admit(parent, source, height):
        rank = send("receive", "pending", parent=parent, notice=source)["rank"]
        row = send("check", "checked", rank=rank, block=source, budget=1)
        attempt, = row["attempts"]
        same(attempt["height"], height, "historical/modern dispatch used a different parent")
        if height < 600:
            same(attempt["externalJobs"], [], "historical attempt consumed external verdicts")
            recovery.update(k for k in attempt["receiptKinds"] if k in (10, 14, 17))
            if 1 in attempt["receiptKinds"]:
                scripts.add(height)
        else:
            local_modern(attempt)
        return rank

    def branch(family, modern_names):
        parent = 0
        for height, row in historical(root / f"{family}.jsonl", 506, 599).items():
            parent = admit(parent, raw_source(row), height)
        for height, name in enumerate(modern_names, 600):
            source, _ = modern(root, name)
            parent = admit(parent, source, height)
        return parent

    def plan(rank):
        ticket = send("plan", "checked")["ticket"]
        same((ticket["rank"], ticket["cut"]), (rank, 505), "wrong original common-ancestor cut")
        return ticket["owner"]

    send("policy", "checked", limits={"anchor": anchor, "retainedFrom": 505, "maxUndo": None})
    light = branch("light", ("live-h600", "live-h601"))
    incumbent = send("publish", "published", full=True, budget=96, ticket=plan(light))
    same((incumbent["height"], incumbent["progress"]), (601, 96), "light activation not installed")
    heavy = branch("heavy", ("heavy600-mixed",))
    checked = send("inspect", "checked", rank=heavy)["detail"]
    retired = plan(heavy)
    refused = send("publish", "blocked", full=True, budget=94, ticket=retired)
    same(refused["progress"], 94, "private historical prefix not reached")
    same(worker.outcome["committed"], False, "refused replacement unexpectedly published")
    for key in ("state", "monetary", "issued"):
        same(refused[key], incumbent[key], f"private refusal changed incumbent {key}")
    stale = send("publish", "stale", budget=95, ticket=retired)
    same(stale["attempts"], [], "stale plan reentered a checker")
    installed = send("publish", "published", full=True, budget=95, ticket=plan(heavy))
    same((installed["height"], installed["progress"], installed["tip"]),
         (600, 95, modern(root, "heavy600-mixed")[1]), "fresh greater-work mixed activation not installed")
    same(installed["state"], checked, "freshly replayed and privately checked states differ")
    before, last = installed["attempts"][:-1], installed["attempts"][-1]
    require(all(a["externalJobs"] == [] for a in before), "replacement reached a residual historical job")
    local_modern(last)
    same({r["version"] for r in last["localSapling"]}, {5, 6, 7}, "mixed activation did not check V5/V6/V7")
    require(scripts, "no original historical Script receipt was reached")
    same(installed["monetary"]["selected"]["tip"], installed["tip"], "monetary readback was not installed")
    return {"tip": installed["tip"], "cut": 505, "replayed": installed["progress"],
            "historicalScriptBlocks": len(scripts), "historicalRecovery": sorted(recovery)}


def charged(worker, root, requests):
    current = worker.receive()
    local_open(current)
    initial = current
    same((current["status"], current["height"]), ("initialized", 599), "wrong original batch predecessor")
    h600, _ = modern(root, "h600")
    h601, tip = modern(root, "h601")

    def send(op, status=None, *, generation=None, **fields):
        nonlocal current
        current = worker.exchange_json({"op": op, "session": current["session"],
                                        "generation": current["generation"] if generation is None else generation,
                                        **fields}, capture=requests, bind_acceptance=True)
        if status is not None:
            same(current["status"], status, f"unexpected acceptance outcome: {op} {current['status']}")
        return current

    # The final original H600 bytes belong before these two blocks. Their
    # second occurrence cannot extend the private H601 state; H601 has
    # already authorized the original funded two-Action spend by then.
    refused = send("switch", detach=[], blocks=[h600, h601, h600])
    require(refused["status"] != "ok", "foreign suffix published")
    same(refused["progress"], 2, "private funded spend not reached")
    same(refused["observed"], initial["observed"], "failed private suffix changed the installed state")
    same(refused["monetary"], initial["monetary"], "failed private suffix changed installed monetary coordinates")
    paid, = refused["batch"]["rows"]
    same((paid["sequence"], paid["mode"], paid["aggregate"], paid["individual"]),
         (0, "conditional", True, None), "private funded positive was not charged exactly once")
    require(refused["batch"]["entropy"] == "os-after-freeze", "production owner did not use live entropy")
    stale = send("switch", "stale", generation=initial["generation"], detach=[], blocks=[h600, h601])
    same(stale["attempts"], [], "stale continuation reentered the checker")
    same(stale["batch"]["rows"], [paid], "stale continuation changed the debit ledger")
    installed = send("switch", "ok", detach=[], blocks=[h600, h601])
    for attempt in installed["attempts"]:
        local_modern(attempt)
    same(installed["height"], 601, "fresh funded suffix not installed")
    same(installed["monetary"]["selected"]["tip"], tip, "wrong original funded spend installed")
    first, fresh = installed["batch"]["rows"]
    same(first, paid, "retry refunded or changed a consumed ticket")
    same((fresh["sequence"], fresh["aggregate"], fresh["individual"]), (1, True, None),
         "fresh conditional replay did not use a distinct ticket")
    require(fresh["generation"] > paid["generation"], "the retired source owner was revived")
    newest = installed["issued"][0]
    send("batchMode", "ok", mode="audit")
    audit = send("switch", "ok", detach=[newest], blocks=[h601])
    same(audit["observed"], installed["observed"], "individual audit disagrees with conditional installation")
    paid_again, fresh_again, checked = audit["batch"]["rows"]
    same((paid_again, fresh_again), (paid, fresh), "rewind reset prior charges")
    same((checked["sequence"], checked["mode"], list(checked["individual"])), (2, "audit", [True, True]),
         "strict audit did not check both original SpendAuth sites")
    same(audit["batch"]["pending"], 0, "funded owner left a pending ticket")
    return {"tip": tip, "privateTicket": paid["sequence"], "retryTicket": fresh["sequence"],
            "auditTicket": checked["sequence"]}


def historical_log(path):
    checks = phgr = 0
    with path.open() as stream:
        for line in stream:
            if not line.startswith("{"):
                continue
            row = json.loads(line)
            if row.get("executionProfile") != "local":
                continue
            same(row["receiptJobs"], [], "prefix or replacement reached an external historical job")
            checks += 1
            phgr += len(row["sproutPhgrProofs"])
    require(checks > 0, "missing historical local execution rows")
    return {"historicalChecks": checks, "historicalPhgrChecks": phgr}


def raw_tape(original, destination):
    """Reuse the exact original block/time sequence without captured receipts."""
    with original.open() as tape, destination.open("x") as outgoing:
        for i, line in enumerate(tape):
            row = json.loads(line)
            same((row["generation"], row["op"]), (i, "advance"), "foreign original prefix row")
            candidate, = row["blocks"]
            row["blocks"] = [raw_source(candidate)]
            outgoing.write(json.dumps(row, separators=(",", ":"), sort_keys=True) + "\n")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("role", choices=("crossing", "charged"))
    p.add_argument("--worker", type=Path, required=True)
    p.add_argument("--inputs", type=Path, required=True)
    p.add_argument("--genesis", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--step-timeout", type=float, default=3600)
    a = p.parse_args()
    a.output.mkdir()
    root = a.inputs.resolve()
    argv = [a.worker.resolve(), "--local-validator", a.genesis.resolve(), root / "profile.json",
            "--signature-deployment", "modern"]
    advance = (a.output / "raw-advance.jsonl").resolve()
    if a.role == "crossing":
        raw_tape(root / "replay.jsonl", advance)
        argv.extend((advance, "505"))
        run = crossing
    else:
        raw_tape(root / "advance.jsonl", advance)
        argv.extend(("--parallel", "2", "--spend-batch", "conditional", "4", "2", "2",
                     "--legacy-h600", advance))
        run = charged
    # No provider positional arguments or executable search path. All
    # original bytes and the schedule still go through the real worker.
    (a.output / "launch.json").write_text(json.dumps(list(map(str, argv))) + "\n")
    with (a.output / "stdin.jsonl").open("xb") as sent, Session(
            argv, env=dict(os.environ, PATH="", LEAN_NUM_THREADS="2"), timeout=None,
            step_timeout=a.step_timeout, stdout_path=a.output / "stdout.jsonl",
            stderr_path=a.output / "stderr.log") as worker:
        result = run(worker, root, sent)
        worker.finish()
    print(json.dumps({"role": a.role, **historical_log(a.output / "stderr.log"), **result}, sort_keys=True))


if __name__ == "__main__":
    main()
