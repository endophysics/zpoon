"""Exercise source-bound sigop checks on immutable historical block bytes.

The compatibility worker is used only to construct a parent and fresh native
receipts. The candidate and successor are validated by the raw mixed probe.
No captured native receipt is an input. Run separately for each corpus.
"""
from __future__ import annotations

import argparse
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path

from historical_capture import records, require
from historical_native_mutation import _provider_argv
from observations import identity
import mixed_block_reference as mixed
import script_sigops_reference as ref
from historical_v5_bytes import _strict_equal
from script_sigops_exchange import Exchanges, SCHEMA, wire
from script_sigops_jobs import context, execute, projection
from utxo_provenance_evidence import Corpus, check_snapshot
from utxo_provenance_reference import read_original, replay_original

# These manifests bind the profile, received time, every original block and
# the controls index, including the negative authorization and each successor.
MANIFESTS = {
    'configured-regtest-nu5': 'eeaf2e52efd63d350689225b5a302b4d5b357f82b99b70f22390b907e26ae9fd',
    'configured-regtest-nu61': '4273aa6f1ae2f9dd426b102a84f819cc1033c7616ed22edfddca3aee414d3c9c',
    'configured-regtest-nu7': 'a77127703ae86b6938835893967de62a5ea9058ca84bb77cc5a4e8c7f16e5842',
}
CASES = {
    ('configured-regtest-nu5', 34): ['header', 'authorization-first', 'unrelated'],
    ('configured-regtest-nu61', 396): ['header', 'script', 'offsetting', 'unrelated'],
    ('configured-regtest-nu61', 300): ['header', 'unrelated', 'invalid-script'],
    ('configured-regtest-nu7', 481): ['header', 'unrelated'],
}
CONTROL = 'nu61-old-v5-transparent-authorization'


def load_corpus(directory, profile, last):
    manifest_path = directory / "manifest.json"
    index_path = directory / "prefix.index.jsonl"
    manifest = json.loads(manifest_path.read_bytes())
    require(identity(manifest_path)['sha256'] == MANIFESTS.get(manifest['profileId']), 'substituted corpus manifest')
    profile_data = profile.read_bytes()
    require(sha256(profile_data).hexdigest() == manifest["profileSha256"], "profile hash differs")
    require(sha256(index_path.read_bytes()).hexdigest() == manifest["indexSha256"], "index hash differs")
    entries = [json.loads(line) for line in index_path.read_bytes().splitlines()]
    require(len(entries) > last and [row["height"] for row in entries] == list(range(len(entries))),
            "corpus index is incomplete or unordered")
    raw = []
    for entry in entries[:last + 1]:
        path = (directory / entry["path"]).resolve(strict=True)
        require(path.is_relative_to(directory.resolve()), "block path escapes corpus")
        block = path.read_bytes()
        require(sha256(block).hexdigest() == entry["rawSha256"], "original block hash differs")
        raw.append(block)
    return manifest, entries, raw, json.loads(profile_data)


def source_request(name, job, raw):
    return {"id": name, "job": job, "sourceHex": raw.hex(), "start": 0, "limit": len(raw),
            "parentHistoryRoot": None}


def source_counts(trace, height, receipts, projected=None):
    """Use independent whole-block boundaries and chronologically resolved coins.
    Read each absolute varbytes range again; no probe span or DTO is an input.
    """
    block = trace.blocks[height]
    scripts = [r for r in receipts if r["job"]["kind"] == 1]
    require(len(scripts) == len(block.transactions), "script job cardinality differs")
    rows, legacy = [], 0
    for i, (tx, receipt) in enumerate(zip(block.transactions, scripts, strict=True)):
        start, stop = tx.interval
        header = 20 if tx.format in ("v5", "v6") else 8 if tx.format in ("v3", "v4") else 4
        reader = mixed._Reader(block.raw, start + header, stop)
        previous = trace.contexts[height, i]
        context = [{"value": c.output[0], "scriptPubKey": c.output[1].hex()} for c in previous]
        require(receipt["job"]["txIndex"] == i and receipt["job"]["previousOutputs"] == context,
                "ordered prepared previous outputs differ from original creators")
        row = dict(index=i, inputs=[], outputs=[], p2sh=0)
        for label, width, expected in (("inputs", 36, tx.inputs), ("outputs", 8, tx.outputs)):
            require(reader.compact(label)[0] == len(expected), "wrong transparent vector length")
            for j in range(len(expected)):
                reader.take(width, label)
                size, _, pos = reader.compact(label)
                script = reader.take(size, label)
                item = dict(span=[pos, reader.at], legacy=ref.count(script, False))
                legacy += item["legacy"]
                if label == "inputs":
                    sequence = int.from_bytes(reader.take(4, "sequence"), "little")
                    if projected is not None:
                        dto = projected["transactions"][i]["inputs"][j]
                        _strict_equal([dto["scriptSig"], dto["sequence"]], [script.hex(), sequence],
                                      f"H{height}: original input {i}/{j}")
                    selected = ref.redeem(script, previous[j].output[1]) if i else None
                    item["redeem"] = selected
                    row["p2sh"] += (selected or {}).get("count", 0)
                row[label].append(item)
        require(receipt["sigops"] == row["p2sh"], "native Script count differs at a transaction")
        rows.append(row)
    require(receipts[0]["job"]["kind"] == 0 and receipts[0]["sigops"] == legacy and
            all(r["sigops"] == 0 for r in receipts[1:] if r["job"]["kind"] != 1), "native role count differs")
    return dict(transactions=rows, legacy=legacy, total=legacy + sum(row["p2sh"] for row in rows))


def prefix_projection(block):
    # Zebra's typed reader gives None for an absent version group. The
    # historical Lean DTO, like the era adapters, uses the numeric sentinel.
    for tx in block["transactions"]:
        if not tx["overwintered"]:
            require(tx["versionGroupId"] is None, "unexpected unflagged version group")
            tx["versionGroupId"] = 0
    return block


def history_frames(trace, receipts, received):
    # The NU5 H34 occurrence has a short enough prefix to exercise a second
    # actor whose only external state is the actual initialization.
    for height, final in enumerate(receipts, start=1):
        block = trace.blocks[height]
        yield dict(request=source_request(f"raw-{height}", height, block.raw),
                   receivedAt=received, finalize=final)


def check_history(rows, trace, frames, initial):
    require(len(frames) == 35 and len(rows) == 36, "incomplete raw checked history")
    _strict_equal(rows[0]["initialization"], initial, "raw initialization")
    for h, row in enumerate(rows[1:], start=1):
        frame = frames[h-1]
        receipts = frame["finalize"]["receipts"]
        require(row["status"] == "ok" and row["provider"] == "lean-staged", f"H{h}: raw history rejected")
        _strict_equal([row["request"], row["receivedAt"], row["before"], row["installed"]["height"],
                       row["installed"]["tip"], row["preparedJobs"], row["sigops"]],
                      [frame["request"], frame["receivedAt"], rows[h-1]["installed"], h, trace.blocks[h].block_hash,
                       [r["job"] for r in receipts], source_counts(trace, h, receipts)], f"H{h}: raw history")


def authorization_fault(block):
    # Final V5 binding-signature byte: same TxID and header, different
    # authorization leaf. The simultaneous poison must not take precedence.
    raw = bytearray(block.raw)
    raw[block.transactions[1].interval[1] - 1] ^= 1
    return bytes(raw)


def typed_refusal(result):
    require(set(result) == {"schemaVersion", "outcome", "stage", "reasonCode", "reason"}
            and result["outcome"] == "rejected" and result["stage"] == "parse"
            and result["reasonCode"] == "non_canonical_block" and result["reason"],
            "truncated original did not stop at native deserialization")


def refusal(name):
    if name == "invalid-script":
        return "complete", "historical-receipts"
    if name == "authorization-first":
        return "header", "combined-commitment"
    return "operational", "sigops_provider"


def state_summary(snapshot):
    state = snapshot[0]["state"]
    history = state["history"]
    return dict(height=state["height"], tip=state["tip"], profile=state["profileId"],
                profileSha256=state["profileSha256"], historyBranch=history["branchId"],
                historyRoot=history["root"], historyLeaves=history["leafCount"])


def schedule(args, io):
    """Single source of truth for live execution and independent saved replay."""
    corpus_dir = args.corpus.resolve(strict=True)
    profile = args.profile.resolve(strict=True)
    target = args.height
    require(target > 1, "target must have a replayed non-genesis parent")
    manifest, index, blocks, profile_data = load_corpus(corpus_dir, profile, target + 1)
    consensus = profile_data["consensus"]
    trace = replay_original(blocks, genesis=bytes.fromhex(consensus["genesis"]["rawHex"]),
                            maturity=consensus["subsidy"]["coinbaseMaturity"],
                            max_money=consensus["subsidy"]["maxMoney"])
    corpus = Corpus(manifest["profileId"], manifest["profileSha256"],
                    sha256((corpus_dir / "manifest.json").read_bytes()).hexdigest(),
                    consensus["activations"], trace, {})
    expected = CASES.get((manifest["profileId"], target))
    require(expected and args.invalid_control == (CONTROL if "invalid-script" in expected else None),
            "unsupported route or different negative control")
    env = {**os.environ, "ZPOON_HISTORY_BLAKE2B": str(args.blake.resolve(strict=True))}
    received = manifest["receivedAt"]
    prefix_frames = []
    finals = {}
    snapshots = {}
    invalid = None
    if args.invalid_control:
        controls_path = corpus_dir / "controls.index.jsonl"
        require(sha256(controls_path.read_bytes()).hexdigest() == manifest["controlsSha256"], "control index hash differs")
        matches = [json.loads(line) for line in controls_path.read_bytes().splitlines()
                   if json.loads(line).get("name") == args.invalid_control]
        require(len(matches) == 1, "invalid control is missing or duplicated")
        control = matches[0]
        require(control["parentHeight"] == target - 1 and control["parentHash"] == index[target - 1]["blockHash"]
                and control.get("targetedNativeKind") == 1, "control is not a script failure on this parent")
        path = (corpus_dir / control["path"]).resolve(strict=True)
        require(path.is_relative_to(corpus_dir), "control path escapes corpus")
        invalid_raw = path.read_bytes()
        require(sha256(invalid_raw).hexdigest() == control["rawSha256"], "control bytes differ")
    argv = _provider_argv(args.native.resolve(strict=True), profile, corpus_dir / "prefix.index.jsonl", None)
    activation = consensus["activations"]["nu5"]
    require(target >= activation, "target outside genuine NU5+ primitive domain")
    active = consensus["activations"]
    with (io.session("worker", [str(args.worker.resolve(strict=True))], env=env) as worker,
          io.session("prefix", [argv[0], "--sigops-prefix", *argv[2:]]) as early,
          io.session("native", argv) as native):
        early_hello, _ = early.call({**SCHEMA, "command": "hello"})
        _strict_equal(early_hello, dict(**SCHEMA, outcome="ok", prefixBlocks=activation,
                                       profileSha256=manifest["profileSha256"], sourcePin=manifest["sourcePin"]),
                      "prefix service identity")
        hello, _ = native.call({**SCHEMA, "command": "hello"})
        require(hello.get("outcome") == "ok" and hello.get("profileSha256") == manifest["profileSha256"]
                and hello.get("sourcePin") == manifest["sourcePin"] and hello["profileId"] == manifest["profileId"]
                and set(hello) == {"outcome", "profileSha256", "sourcePin", "profileId", "schemaVersion",
                                    "capabilities", "emptyOrchardRoot", "emptyOrchardFrontier"}, "native identity mismatch")
        genesis, _ = early.call({**SCHEMA, "command": "project", "rawBlock": blocks[0].hex()})
        genesis_block = projection(genesis, trace.blocks[0])
        genesis_job = {"kind": 0, "height": 0, "parentHash": genesis_block["parentHash"],
                       "blockHash": index[0]["blockHash"], "rawSha256": index[0]["rawSha256"],
                       "profileSha256": manifest["profileSha256"], "txIndex": 0, "joinSplitIndex": 0,
                       "previousOutputs": [], "sproutFrontier": "", "saplingFrontier": "",
                       "sproutAnchorTrees": [], "history": None}
        genesis_receipts = execute(early, worker, [genesis_job], genesis_block, 0, manifest, active, trace)
        init = {**SCHEMA, "command": "initialize", "profileId": manifest["profileId"],
                "profileSha256": manifest["profileSha256"], "consensus": consensus,
                "zebraCompatible": profile_data["network"]["zebraCompatible"],
                "block": prefix_projection(genesis_block), "receipt": genesis_receipts[0]}
        initial, _ = worker.call(init)
        _strict_equal(initial, dict(**SCHEMA, outcome="initialized", height=0, blockHash=index[0]["blockHash"]),
                      "genesis initialization")
        prefix_frames.append(wire(init))
        for height in range(1, target + 2):
            if args.invalid_control and height == target:
                # Unlike the bad authorization, this never reaches a Script helper.
                truncated, _ = native.call({**SCHEMA, "command": "project", "rawBlock": blocks[height][:-1].hex()})
                typed_refusal(truncated)
                projected_bad, _ = native.call({**SCHEMA, "command": "project", "rawBlock": invalid_raw.hex()})
                bad = projection(projected_bad, read_original(invalid_raw))
                prepare_bad = {**SCHEMA, "command": "prepare", "block": bad, "receivedAt": received}
                planned_bad, _ = worker.call(prepare_bad)
                require(planned_bad.get("outcome") == "prepared" and set(planned_bad) ==
                        {"schemaVersion", "outcome", "jobs"}, "invalid script did not reach native verification")
                bad_receipts = execute(native, worker, planned_bad["jobs"], bad, height, manifest, active, trace,
                                       invalid=True)
                invalid_final = {**SCHEMA, "command": "finalize", "receipts": bad_receipts}
                rejected, _ = worker.call(invalid_final)
                _strict_equal(rejected, dict(**SCHEMA, outcome="rejected", stage="finalize", reasonCode="native_invalid"),
                              "invalid Script rejection")
                retained, _ = worker.call({**SCHEMA, "command": "snapshot"})
                _strict_equal(retained, snapshots[target - 1], "invalid script altered compatibility parent")
                invalid = (invalid_raw, invalid_final, control)
            provider = early if height < activation else native
            projected, _ = provider.call({**SCHEMA, "command": "project", "rawBlock": blocks[height].hex()})
            block = projection(projected, trace.blocks[height])
            if height < activation:
                prefix_projection(block)
            require(block["rawSha256"] == index[height]["rawSha256"] and block["hash"] == index[height]["blockHash"],
                    f"H{height}: projection source mismatch")
            prepare = {**SCHEMA, "command": "prepare", "block": block, "receivedAt": received}
            prepared, _ = worker.call(prepare)
            require(prepared.get("outcome") == "prepared" and set(prepared) == {"schemaVersion", "outcome", "jobs"},
                    f"H{height}: prepare failed")
            receipts = execute(provider, worker, prepared["jobs"], block, height, manifest, active, trace)
            source_counts(trace, height, receipts, block)
            final = {**SCHEMA, "command": "finalize", "receipts": receipts}
            accepted, _ = worker.call(final)
            stage = accepted["historyStage"]
            require(isinstance(stage["rounds"], list), "missing history exchanges")
            wanted_stage = dict(**context(manifest["profileSha256"], height, block),
                                job=height + int(invalid is not None), mode="zip221-checked-v1",
                                backend=env["ZPOON_HISTORY_BLAKE2B"], rounds=stage["rounds"])
            _strict_equal(accepted, dict(**SCHEMA, outcome="accepted", height=height,
                                         blockHash=index[height]["blockHash"], historyStage=wanted_stage),
                          f"H{height}: worker acceptance")
            if height < target:
                prefix_frames.extend((wire(prepare), wire(final)))
            if height >= target - 1:
                snapshot, _ = worker.call({**SCHEMA, "command": "snapshot"})
                check_snapshot(snapshot, corpus, height)
                snapshots[height] = snapshot
            if height >= target or target == 34:
                finals[height] = final
    prefix = io.artifact("parent.jsonl", b"".join(prefix_frames))
    require(len(prefix_frames) <= 1024, "parent exceeds probe prefix bound")
    healthy, following = finals[target], finals[target + 1]
    receipts = healthy["receipts"]
    wanted = source_counts(trace, target, receipts)
    wanted_next = source_counts(trace, target + 1, following["receipts"])
    headers = [i for i, row in enumerate(receipts) if row["job"]["kind"] == 0]
    scripts = [i for i, row in enumerate(receipts) if row["job"]["kind"] == 1 and row["sigops"] > 0]
    unrelated = [i for i, row in enumerate(receipts) if row["job"]["kind"] not in (0, 1) and row["sigops"] == 0]
    require(len(headers) == 1, "expected one header count job")
    if args.require_p2sh:
        require(scripts, "fixture did not produce a nonzero successful P2SH receipt")
    if args.require_v6:
        require(any(tx.format == "v6" for tx in trace.blocks[target].transactions), "fixture has no genuine V6")
    require(any(tx.format == "v5" for tx in trace.blocks[target].transactions) or not args.require_v5,
            "fixture has no genuine V5")
    if manifest["profileId"] == "configured-regtest-nu61" and target == 396:
        require(index[target]["rawSha256"] == "9ca8b033c438600ad669e2346bc5fbbccca75f896627d46ffd39a827ca6b36cb"
                and trace.blocks[target].transactions[1].txid ==
                "d8923528bbd9327078e992fe7a4ea09f37fe16c53f9c01bc65bc88eadd0d15dd"
                and trace.contexts[target, 1][0].origin == (296, 0, 1, 2)
                and len(scripts) == 1 and unrelated and receipts[scripts[0]]["job"]["txIndex"] == 1
                and receipts[scripts[0]]["sigops"] == 1
                and receipts[scripts[0]]["job"]["previousOutputs"][0]["scriptPubKey"] ==
                "a91488ea2d5dfdab8e97678ad91594ecfd0f6badc84187",
                "mature lockbox P2SH occurrence or expected count differs")
    if manifest["profileId"] == "configured-regtest-nu5" and target == 34:
        require(index[target]["rawSha256"] == "e9b9c09f438ace5eb92b5f77580570c8bf0e5cae83a18cff0d027b1f47217a82"
                and [tx.format for tx in trace.blocks[target].transactions] == ["v5", "v5", "v4"]
                and len(trace.contexts[target, 2]) == 1
                and trace.contexts[target, 2][0].origin[:2] == (target, 1)
                and receipts[next(i for i, row in enumerate(receipts)
                                  if row["job"]["kind"] == 1 and row["job"]["txIndex"] == 2)]["job"]["previousOutputs"] ==
                    [{"value": trace.contexts[target, 2][0].output[0],
                      "scriptPubKey": trace.contexts[target, 2][0].output[1].hex()}],
                "historical same-block previous-output association differs")
    if manifest["profileId"] == "configured-regtest-nu7" and target == 481:
        require(index[target]["rawSha256"] == "96e6f1bec73898fc797461adb433f7d234af67009017ace7ecae5d5084378d85"
                and [tx.format for tx in trace.blocks[target].transactions] == ["v6", "v5"]
                and len(trace.blocks[target].transactions[1].inputs) == 0,
                "NU7 mixed V6/V5 original occurrence differs")
    variants = {"header": [(headers[0], 1)]}
    if target == 34:
        variants["authorization-first"] = [(headers[0], 1)]
        initial_frame = io.artifact("initialize.jsonl", wire(init))
        frames = list(history_frames(trace, finals.values(), received))
        command = [str(p.resolve(strict=True)) for p in (args.probe, args.sha, args.blake)]
        command += ["--sigops-history", str(initial_frame), "--note-tree", str(args.note.resolve(strict=True))]
        check_history(io.probe("raw-history", command, frames, [initial_frame]), trace, frames, initial)
    if scripts:
        variants["script"] = [(scripts[0], 1)]
        variants["offsetting"] = [(headers[0], 1), (scripts[0], -1)]
    if unrelated:
        variants["unrelated"] = [(unrelated[0], 1)]
    cases = [(name, changes, None) for name, changes in variants.items()]
    if invalid is not None:
        cases.append(("invalid-script", [], invalid))
    _strict_equal([name for name, _, _ in cases], expected, "required route cases")
    for name, changes, invalid_case in cases:
        poison = deepcopy(healthy) if invalid_case is None else invalid_case[1]
        for i, delta in changes:
            poison["receipts"][i]["sigops"] += delta
        if name == "offsetting":
            require(sum(r["sigops"] for r in poison["receipts"]) == sum(r["sigops"] for r in receipts),
                    "offsetting mutation did not preserve total")
        paths = []
        for label, frame in (("poison", poison), ("healthy", healthy), ("successor", following)):
            paths.append(io.artifact(f"{name}.{label}.jsonl", wire(frame)))
        requests = [source_request(f"{name}-{role}", job,
                                   invalid_case[0] if role == "poison" and invalid_case else blocks[height])
                    for role, job, height in
                    (("poison", 1, target), ("healthy", 2, target), ("successor", 3, target + 1))]
        if name == "authorization-first":
            requests[0]["sourceHex"] = authorization_fault(trace.blocks[target]).hex()
        argv = [str(args.probe.resolve(strict=True)), str(args.sha.resolve(strict=True)),
                str(args.blake.resolve(strict=True)), "--sigops-continuation", str(prefix), str(received),
                str(paths[0]), str(paths[1]), str(received), str(paths[2]), "--note-tree",
                str(args.note.resolve(strict=True))]
        rows = io.probe(name, argv, requests, [prefix, *paths])
        _strict_equal([r["request"] for r in rows], requests, f"{name}: probe request echo")
        require(all(r["provider"] == "lean-staged" and r["scope"] == "completion" for r in rows),
                f"{name}: different probe or validation stage")
        bad, good, next_ = rows
        require((bad.get("status"), bad.get("kind"), bad.get("code")) == ("refused", *refusal(name))
                and "next" not in bad and "nextSnapshot" not in bad, f"{name}: incorrect refusal")
        require(good["status"] == next_["status"] == "ok", f"{name}: continuation failed")
        _strict_equal([r["stateEquality"] for r in rows],
                      [dict(initialRetained=True, scheme="State.fields"),
                       dict(initialRetained=True, installed=True, scheme="State.fields"),
                       dict(consumedInstalled=True, installed=True, scheme="State.fields")],
                      f"{name}: checked publication and continuation")
        parent, installed, following_state = [state_summary(snapshots[h]) for h in range(target-1, target+2)]
        _strict_equal([r["restored"] for r in rows] + [bad["before"], good["before"], good["next"],
                                                       next_["before"], next_["next"]],
                      [parent, parent, installed, parent, parent, installed, installed, following_state],
                      f"{name}: state trace")
        for r, h in ((good, target), (next_, target+1)):
            _strict_equal([r["block"]["hash"], r["block"]["rawSha256"], r["span"]],
                          [index[h]["blockHash"], index[h]["rawSha256"], [0, len(blocks[h])]],
                          f"{name}: checked original H{h}")
        for stage, observed, h in (("poison", bad["beforeSnapshot"], target-1),
                                   ("retry", good["beforeSnapshot"], target-1),
                                   ("installed", good["nextSnapshot"], target),
                                   ("successor", next_["beforeSnapshot"], target),
                                   ("next", next_["nextSnapshot"], target+1)):
            _strict_equal(observed, snapshots[h], f"{name}: complete worker snapshot {stage}")
        counts = good["sigops"]
        _strict_equal([counts, next_["sigops"]], [wanted, wanted_next], "original field inventory")
        require(counts["legacy"] == receipts[headers[0]]["sigops"] and
                counts["total"] == sum(row["sigops"] for row in receipts), f"{name}: count inventory mismatch")
        require(sum(tx["p2sh"] for tx in counts["transactions"]) == sum(receipts[i]["sigops"] for i in scripts),
                f"{name}: P2SH inventory mismatch")
        if manifest["profileId"] == "configured-regtest-nu61" and target == 396:
            require(counts["transactions"][1]["inputs"][0]["redeem"] == {"start": 75, "stop": 112, "count": 1},
                    f"{name}: original redeem interval or contribution differs")
    report = {"profile": manifest["profileId"], "height": target, "original": index[target],
              "successor": index[target + 1], "cases": [name for name, _, _ in cases],
              "sigops": counts, "successorSigops": wanted_next, "invalidControl": None if invalid is None else invalid[2],
              "headerCount": receipts[headers[0]]["sigops"],
              "scriptCounts": [{"txIndex": receipts[i]["job"]["txIndex"], "count": receipts[i]["sigops"],
                                "previousOutputs": receipts[i]["job"]["previousOutputs"]} for i in scripts],
              "jobCounts": [{"kind": r["job"]["kind"], "txIndex": r["job"]["txIndex"], "sigops": r["sigops"]}
                            for r in receipts],
              "executables": [identity(p.resolve(strict=True), executable=True) for p in
                              (args.worker, args.native, args.probe, args.sha, args.blake, args.note)],
              "inputs": [identity(profile), identity(corpus_dir / "manifest.json"),
                         identity(corpus_dir / "prefix.index.jsonl")] +
                        [identity(corpus_dir / row["path"]) for row in index[:target + 2]],
              "sessions": io.sessions, "probes": io.probes}
    if invalid is not None:
        report["inputs"].extend((identity(corpus_dir / "controls.index.jsonl"),
                                 identity(corpus_dir / invalid[2]["path"])))
    return report


def run(args):
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    report = schedule(args, Exchanges(Path(__file__).resolve().parents[1], out))
    (out / "report.json").write_bytes(wire(report))
    check_evidence(out)
    return report


def check_evidence(directory):
    """Consume the complete saved schedule without executing any provider."""
    directory = Path(directory).resolve(strict=True)
    report, = records((directory / "report.json").read_bytes())
    profile, height = report["profile"], report["height"]
    expected = CASES.get((profile, height))
    require(expected and report["cases"] == expected, "missing, substituted or duplicate route cases")
    require([s["label"] for s in report["sessions"]] == ["native", "prefix", "worker"],
            "missing or duplicate sessions")
    worker, native, probe, sha, blake, note = [Path(row["path"]) for row in report["executables"]]
    require(native == note, "different native note backend")
    args = argparse.Namespace(corpus=Path(report["inputs"][1]["path"]).parent,
                              profile=Path(report["inputs"][0]["path"]), height=height, worker=worker,
                              native=native, probe=probe, sha=sha, blake=blake, note=note,
                              require_p2sh="script" in expected, require_v5="invalid-script" not in expected,
                              require_v6=profile == "configured-regtest-nu7",
                              invalid_control=CONTROL if "invalid-script" in expected else None)
    actual = schedule(args, Exchanges(Path(__file__).resolve().parents[1], directory, report))
    _strict_equal(report, actual, "retained route")
    return {"profile": profile, "height": height, "cases": sorted(expected)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-evidence", type=Path)
    for name in ("corpus", "profile", "worker", "native", "probe", "sha", "blake", "note", "output"):
        parser.add_argument("--" + name, type=Path)
    parser.add_argument("--height", type=int)
    parser.add_argument("--invalid-control", help="original control whose parent is height - 1")
    parser.add_argument("--require-p2sh", action="store_true")
    parser.add_argument("--require-v5", action="store_true")
    parser.add_argument("--require-v6", action="store_true")
    args = parser.parse_args()
    if args.check_evidence is not None:
        print(json.dumps(check_evidence(args.check_evidence), separators=(",", ":")))
    else:
        required = ("corpus", "profile", "worker", "native", "probe", "sha", "blake", "note", "output", "height")
        if any(getattr(args, name) is None for name in required):
            parser.error("missing required route arguments")
        print(json.dumps(run(args), separators=(",", ":")))


if __name__ == "__main__":
    main()
