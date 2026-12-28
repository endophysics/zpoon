#!/usr/bin/env python3
"""Capture/reconsume the selected PHGR history and V4 Sprout primitive rows.

Readback derives requests and semantic expectations from original bytes. It
never invokes a provider and never turns a process/transport error into a kill.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager, ExitStack
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess

from joinsplit_reference import PHGR_SHA256, branch_at, require, transaction
from sprout_tree_reference import Frontier, checked, construct, original
from v4_signature_digest_cases import parse_transaction
from utxo_provenance_reference import replay_original

LEGACY_PROFILE = "fdc2c7a4c93340ddddc08427f3b683fd06bfeda51f8e1b27e26fb544da0a9218"
LEGACY_INDEX = "c3869064be0385975830e940052d8d3d7230bf0405aa8310115cbb9f9878d498"
LEGACY_CONTROL = "498034f497bd3f6cabd04b2a3a39d78cafdbae6275246a28b8d2b4ebf859f4ef"
LEGACY_RECEIVED = 1794911646
FUNDED_PROFILE = "4a5eabbce4cc3cce7f7b97c21a8915efa2cbf72ca5d85cff3132ee23de96259b"
FUNDED_INDEX = "75d6b3e9afdfb8febbe0ca394d27e11d67ddd0cc8688e3d9dd3521397b82176c"
MIXED_PROFILE = "f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e"
MIXED_INDEX = "eae6b200fa65daa796c6a42e1547877b190cffb130de66de74213fb097a29135"
MIXED_RAW = "f03d4fd22342169f064deb3b9608309cd640d82b226dd759b958dcd25ac17f0c"
SOURCE_LEGACY = "0512e9eb00f97172346e0fac854625d59771e4f7"
SOURCE_ZEBRA = "534549fe6b4c851b4785515fd03380cbea9e1a23"
FORMATS = {"effective-v2": 2, "v3": 3, "v4": 4}
SCOPE = ("Configured PHGR compatibility only (not knowledge soundness); native V4 proof/signature "
         "comparison is distinct from mixed history installation.")


def wire(value) -> bytes:
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def equal(actual, expected, label: str) -> None:
    require(wire(actual) == wire(expected), label)


def digest(raw: bytes) -> str:
    return sha256(raw).hexdigest()


def identity(path: Path) -> dict:
    with path.open("rb") as stream:
        return {"bytes": path.stat().st_size, "sha256": file_digest(stream, "sha256").hexdigest()}


def load(path: Path):
    return json.loads(path.read_bytes())


def lines(raw: bytes) -> list[dict]:
    return [json.loads(row) for row in raw.splitlines()]


def frame(command: str, **fields) -> dict:
    return {"schemaVersion": 2, "command": command, **fields}


def stored(path: Path, raw: bytes, readback: bool) -> None:
    if readback:
        require(path.read_bytes() == raw, f"derived {path.name} differs")
    else:
        path.write_bytes(raw)


def select(value: dict, keys) -> dict:
    return {key: value[key] for key in keys}


class Exchange:
    def __init__(self, path: Path, request, reply, process):
        self.path, self.request, self.reply, self.process = path, request, reply, process

    def call(self, item: dict) -> dict:
        raw = wire(item)
        if self.process is None:
            require(self.request.readline() == raw, f"{self.path.name}: non-source request")
            answer = self.reply.readline()
        else:
            self.request.write(raw)
            self.process.stdin.write(raw)
            self.process.stdin.flush()
            answer = self.process.stdout.readline()
            self.reply.write(answer)
        require(bool(answer), f"{self.path.name}: missing response")
        res = json.loads(answer)
        equal(res.get("schemaVersion"), 2, f"{self.path.name}: wrong schema")
        return res


def executable(path: Path) -> dict:
    return {**identity(path), "type": subprocess.check_output(["file", "-b", str(path)], text=True).strip()}


@contextmanager
def session(root: Path, name: str, argv: list[str] | None, dependencies: dict, env: dict):
    path = root / name
    members = ("stdin.jsonl", "stdout.jsonl", "stderr")
    if argv is None:
        launch = load(path / "launch.json")
        equal(launch["streams"], {k: identity(path / k) for k in members}, f"{name}: displaced stream")
        equal(launch["dependencies"], dependencies, f"{name}: foreign bound dependencies")
        require(launch["exit"] == 0 and launch["executable"]["bytes"] > 0, f"{name}: no successful invocation")
        with (path / members[0]).open("rb") as request, (path / members[1]).open("rb") as reply:
            yield Exchange(path, request, reply, None)
            require(not request.read(1) and not reply.read(1), f"{name}: surplus exchanges")
        return
    path.mkdir()
    with ExitStack() as stack:
        request, reply, error = (stack.enter_context((path / k).open("xb")) for k in members)
        process = subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=error,
                                   env={**os.environ, **env})
        try:
            yield Exchange(path, request, reply, process)
            process.stdin.close()
            require(not process.stdout.read(1), f"{name}: surplus stdout after close")
            code = process.wait(timeout=10)
        finally:
            if process.returncode is None:
                process.kill()
                process.wait()
            process.stdin.close()
            process.stdout.close()
    (path / "launch.json").write_bytes(wire(dict(argv=argv, exit=code, environment=env, dependencies=dependencies,
        executable=executable(Path(argv[0])), streams={k: identity(path / k) for k in members})))
    require(code == 0, f"{name}: process did not close normally")


def project(provider: Exchange, raw: bytes, src: dict) -> dict:
    reply = provider.call(frame("project", rawBlock=raw.hex()))
    require(reply.get("outcome") == "ok", "native failed to project original bytes")
    projected = reply["block"]
    equal(select(projected, ("rawSha256", "parentHash", "hash")),
          {"rawSha256": src["rawSha256"], "parentHash": src["parentHash"], "hash": src["blockHash"]},
          "original block projection identity")
    for native, expected in zip(projected["transactions"], src["transactions"], strict=True):
        equal(select(native, ("hash", "joinSplits")), {"hash": expected["txid"], "joinSplits": expected["splits"]},
              "native projection changed selected JoinSplit")
    return projected


def expected_calls(src: dict, raw: bytes, activations: dict, height: int) -> dict:
    branch, revision = branch_at(activations, height)
    results = {}
    for tx, occurrence in zip(src["transactions"], src["occurrences"], strict=True):
        if not tx["splits"]:
            continue
        start, stop = occurrence["span"]
        result = transaction(raw[start:stop], FORMATS[tx["format"]], branch, revision)
        require(len(result["statements"]) == len(tx["splits"]), "foreign source statement inventory")
        results[tx["txIndex"]] = result
    return results


def job(src: dict, profile: str, height: int, kind: int, *, tx: int = 0, js: int = 0) -> dict:
    return {**select(src, ("rawSha256", "parentHash", "blockHash")), "profileSha256": profile,
            "height": height, "kind": kind, "txIndex": tx, "joinSplitIndex": js, "history": None,
            "previousOutputs": [], "saplingFrontier": "", "sproutFrontier": "", "sproutAnchorTrees": []}


def call_roles(cases: dict) -> list[tuple[int, int, int]]:
    roles = []
    for tx, row in cases.items():
        roles.append((2, tx, 0))
        kind = 3 if row["signature"]["format"] < 4 else 5
        roles.extend((kind, tx, i) for i in range(len(row["statements"])))
    return roles


def compare_call(receipt: dict, cases: dict) -> None:
    j = receipt["job"]
    kind, tx, js = (j[k] for k in ("kind", "txIndex", "joinSplitIndex"))
    row = cases[tx]
    require(receipt["ok"] is True and receipt["code"] == "ok", "not a successful cryptographic call")
    if kind == 2:
        require(js == 0 and not receipt.get("sproutProof"), "not one transaction authorization")
        equal(receipt.get("sproutSignature"), row["signature"], f"signature call {tx} differs from original")
    else:
        require(not receipt.get("sproutSignature") and receipt["proofs"] == 1, "not one JoinSplit proof")
        equal(receipt.get("sproutProof"), row["statements"][js]["observation"],
              f"proof call {tx}:{js} differs from original")


def executed(provider: Exchange, jobs: list[dict], cases: dict,
             failure: tuple[int, int, int, str] | None = None) -> list[dict]:
    answer = provider.call(frame("execute", jobs=jobs))
    require(answer.get("outcome") == "ok" and isinstance(answer.get("receipts"), list), "native execution not reached")
    receipts = answer["receipts"]
    limit = len(jobs) if failure is None else next(i + 1 for i, j in enumerate(jobs)
        if tuple(j[k] for k in ("kind", "txIndex", "joinSplitIndex")) == failure[:3])
    require(len(receipts) == limit, "missing, surplus or resumed native work after failure")
    for i, row in enumerate(receipts):
        j = jobs[i]
        equal(row["job"], j, "native result job association")
        if failure is not None and i + 1 == limit:
            equal(select(row, ("ok", "code")), {"ok": False, "code": failure[3]}, "wrong native rejection boundary")
            if j["kind"] in (3, 5):
                equal(row["proofs"], 1, "proof rejection did not attempt one proof")
        elif j["kind"] in (2, 3, 5):
            compare_call(row, cases)
        else:
            equal(select(row, ("ok", "code")), {"ok": True, "code": "ok"}, "earlier native work did not pass")
    return receipts


def state_steps(raw_blocks: list[bytes]) -> list[dict]:
    tree = Frontier().observe()
    anchors, nullifiers, balance = {tree["root"]: tree}, set(), 0
    steps = []
    for raw in raw_blocks:
        src = original(raw)
        change = construct(src, tree, list(anchors.values()), selection="replace")
        tree = change["global"]
        anchors[tree["root"]] = tree
        for tx in src["transactions"]:
            for js in tx["splits"]:
                balance += js["vpubOld"] - js["vpubNew"]
                nullifiers.update(js["nullifiers"])
        steps.append(dict(tree=tree, anchors=sorted(anchors.items()), nullifiers=sorted(nullifiers), balance=balance,
                          trace=[{k: v for k, v in row.items() if not k.endswith("LeafCount")} for row in change["trace"]]))
    return steps


def check_tree(receipts: list[dict], expected: dict) -> None:
    for row in receipts:
        if row["job"]["kind"] == 4:
            equal(select(row, ("sproutRoot", "sproutFrontier")),
                  {"sproutRoot": expected["tree"]["root"], "sproutFrontier": expected["tree"]["frontier"]}, "global Sprout append")
        elif row["job"]["kind"] == 8:
            equal(row["anchorTrace"], expected["trace"], "native ordered anchored trace")


def state_check(observed: dict, expected: dict, block_hash: str, profile: str, height: int) -> None:
    state = observed["snapshot"][0]["state"]
    tree = expected["tree"]
    equal(select(state, ("height", "tip", "profileSha256", "sproutRoot", "sproutFrontier", "sproutLeafCount", "sproutValueBalance")),
          dict(height=height, tip=block_hash, profileSha256=profile, sproutRoot=tree["root"],
               sproutFrontier=tree["frontier"], sproutLeafCount=tree["leafCount"], sproutValueBalance=expected["balance"]),
          "installed Sprout state differs from exact original history")
    equal(sorted(observed["maps"]["sproutAnchors"]), [list(pair) for pair in expected["anchors"]], "installed Sprout anchors")
    equal(sorted(observed["maps"]["sproutNullifiers"]), [[nf, nf] for nf in expected["nullifiers"]], "installed Sprout nullifiers")


def source_frame(raw: bytes, number: int, identifier: str, final: dict) -> dict:
    return dict(request=dict(id=identifier, job=number, sourceHex=raw.hex(), start=0, limit=len(raw),
                             parentHistoryRoot=None), receivedAt=LEGACY_RECEIVED, finalize=final)


def check_jobs(jobs: list[dict], src: dict, cases: dict, height: int, coins, previous: dict) -> None:
    kinds = [j["kind"] for j in jobs]
    require(kinds[0] == 0 and kinds.count(0) == 1, "missing/excessive header work")
    actual = [(j["kind"], j["txIndex"], j["joinSplitIndex"]) for j in jobs if j["kind"] in (2, 3, 5)]
    equal(actual, call_roles(cases), "missing/repeated or reordered source authorization/proof work")
    equal([j["txIndex"] for j in jobs if j["kind"] == 1], list(range(len(src["transactions"]))), "Script job scope")
    require(kinds.count(4) == 1 and kinds.count(8) == int(bool(cases)), "missing/repeated Sprout tree work")
    for j in jobs:
        expected = job(src, LEGACY_PROFILE, height, j["kind"], tx=j["txIndex"], js=j["joinSplitIndex"])
        if j["kind"] == 1:
            expected["previousOutputs"] = [{"value": c.output[0], "scriptPubKey": c.output[1].hex()}
                                           for c in coins[height, j["txIndex"]]]
        if j["kind"] in (4, 8):
            expected["sproutFrontier"] = previous["tree"]["frontier"]
        if j["kind"] == 8:
            # Anchor packets may carry all retained roots or the selected subset.
            # Validity of supplied representations does not prove ancestry; the
            # independent original fold must still identify every cache here.
            known = dict(previous["anchors"])
            supplied = j["sproutAnchorTrees"]
            require(len({x["root"] for x in supplied}) == len(supplied), "duplicated anchor input cache")
            for item in supplied:
                equal(item, select(known[item["root"]], ("root", "frontier")), "foreign input tree")
            expected["sproutAnchorTrees"] = supplied
        equal(j, expected, "prepared job differs from block/profile/parent-bound work")


def retained(packet: Path, argv: list[str] | None, name: str, requests: list[dict], init: Path, genesis: Path,
             providers: dict, *, expected_providers: dict | None = None) -> tuple[list[dict], list[dict]]:
    stdin = packet / f"{name}.stdin.jsonl"
    stdout, stderr = (packet / f"{name}.{suffix}" for suffix in ("stdout.jsonl", "stderr"))
    launch = packet / f"{name}.launch.json"
    stored(stdin, b"".join(map(wire, requests)), argv is None)
    env = {"LC_ALL": "C", "TZ": "UTC", "LEAN_NUM_THREADS": "1"}
    if argv is not None:
        with stdin.open("rb") as in_, stdout.open("xb") as out, stderr.open("xb") as err:
            process = subprocess.run(argv, stdin=in_, stdout=out, stderr=err, env={**os.environ, **env}, timeout=180)
        launch.write_bytes(wire(dict(argv=argv, environment=env, exit=process.returncode,
                                     executable=executable(Path(argv[0])), providers=providers,
                                     init=identity(init), genesis=identity(genesis), stdout=identity(stdout), stderr=identity(stderr))))
    record = load(launch)
    require(record["exit"] == 0 and record["executable"]["bytes"] > 0, f"{name} never finished")
    if expected_providers is not None:
        equal(record["providers"], expected_providers, f"{name}: provider binaries changed between baseline and mutation")
    equal(select(record, ("environment", "init", "genesis", "stdout", "stderr")),
          dict(environment=env, init=identity(init), genesis=identity(genesis), stdout=identity(stdout), stderr=identity(stderr)),
          f"{name}: foreign retained record")
    return lines(stdout.read_bytes()), lines(stderr.read_bytes())


def legacy(packet: Path, options=None) -> dict:
    live = options is not None
    if live:
        packet.mkdir(parents=True, exist_ok=False)
        (packet / "blocks").mkdir()
        for h in range(104):
            rel = Path(f"blocks/{h:010}.raw")
            shutil.copyfile(options.corpus / rel, packet / rel)
        for file in ("prefix.index.jsonl", "manifest.json"):
            shutil.copyfile(options.corpus / file, packet / file)
        shutil.copyfile(options.corpus / "controls/malformed-phgr.raw", packet / "malformed-phgr.raw")
        shutil.copyfile(options.profile, packet / "profile.json")
    index_file, profile, invalid_path = (packet / name for name in ("prefix.index.jsonl", "profile.json", "malformed-phgr.raw"))
    equal(identity(index_file)["sha256"], LEGACY_INDEX, "foreign original prefix index")
    equal(identity(profile)["sha256"], LEGACY_PROFILE, "foreign pre-Overwinter profile")
    index, invalid = lines(index_file.read_bytes()), invalid_path.read_bytes()
    require(len(index) == 104 and digest(invalid) == LEGACY_CONTROL, "foreign legacy PHGR control inventory")
    deployment = load(profile)
    consensus = deployment["consensus"]
    raws = [(packet / f"blocks/{h:010}.raw").read_bytes() for h in range(len(index))]
    for h, raw in enumerate(raws):
        require(index[h]["height"] == h and digest(raw) == index[h]["rawSha256"], "changed PHGR prefix bytes")
    maturity, max_money = (consensus["subsidy"][k] for k in ("coinbaseMaturity", "maxMoney"))
    normal = replay_original(raws, genesis=raws[0], maturity=maturity, max_money=max_money)
    counter = replay_original([*raws[:101], invalid], genesis=raws[0], maturity=maturity, max_money=max_money)
    states = state_steps(raws)
    expect_dir = packet / "expected"
    if live:
        expect_dir.mkdir()
    legacy_argv = [str(options.legacy), "primitives", "--profile", str(profile), "--params", str(options.params)] if live else None
    lean_argv = [str(options.worker)] if live else None
    launch_env = {"LC_ALL": "C", "TZ": "UTC", "LEAN_NUM_THREADS": "1"}
    branch_frames = []
    vk_info = {"bytes": 1449, "sha256": PHGR_SHA256}
    if live:
        equal(identity(options.params / "sprout-verifying.key"), vk_info, "foreign legacy verifying key")
    with session(packet, "legacy-native", legacy_argv,
                 {"profile": identity(profile), "sourcePin": SOURCE_LEGACY, "verifyingKey": vk_info}, launch_env) as native, \
         session(packet, "historical-worker", lean_argv, {"profile": identity(profile)}, launch_env) as worker:
        answer = native.call(frame("hello"))
        require(answer.get("outcome") == "ok" and answer.get("profileSha256") == LEGACY_PROFILE, "legacy worker profile")
        src = original(raws[0])
        block = project(native, raws[0], src)
        receipt, = executed(native, [job(src, LEGACY_PROFILE, 0, 0)], {})
        init = frame("initialize", profileId=deployment["profileId"], profileSha256=LEGACY_PROFILE,
                     consensus=consensus, zebraCompatible=deployment["network"]["zebraCompatible"], block=block, receipt=receipt)
        equal(worker.call(init), {"schemaVersion": 2, "outcome": "initialized", "height": 0, "blockHash": src["blockHash"]}, "genesis not installed")
        init_path, genesis = packet / "initialize.jsonl", packet / "blocks/0000000000.raw"
        stored(init_path, wire(init), not live)
        schedule = [(h, raws[h], False) for h in range(1, len(raws))]
        schedule.insert(100, (101, invalid, True))
        for number, (height, raw, bad) in enumerate(schedule, 1):
            src = original(raw)
            name = "malformed-phgr" if bad else f"original-{height}"
            block = project(native, raw, src)
            calls = expected_calls(src, raw, consensus["activations"], height)
            response = worker.call(frame("prepare", block=block, receivedAt=LEGACY_RECEIVED))
            require(response.get("outcome") == "prepared", f"{name}: wrong prepare stage: {response}")
            jobs = response["jobs"]
            check_jobs(jobs, src, calls, height, (counter if bad else normal).contexts, states[height - 1])
            receipts = executed(native, jobs, calls, (3, 1, 0, "phgr") if bad else None)
            if calls:
                stored(expect_dir / (name + ".json"), wire(calls), not live)
            if bad:
                require(any(r["job"]["kind"] == 2 and r["ok"] is True for r in receipts[:-1]), "PHGR sibling did not verify signature first")
            else:
                check_tree(receipts, states[height])
            final = frame("finalize", receipts=receipts)
            result = worker.call(final)
            want = (dict(outcome="rejected", stage="finalize", reasonCode="native_invalid") if bad else
                    dict(outcome="accepted", height=height, blockHash=index[height]["blockHash"]))
            equal(select(result, want), want, f"{name}: wrong completed outcome")
            branch_frames.append(source_frame(raw, number, name, final))
        for peer in (native, worker):
            equal(peer.call(frame("close")), {"schemaVersion": 2, "outcome": "closed"}, "worker did not close")
    valid = [item for item in branch_frames if item["request"]["id"] != "malformed-phgr"]
    bad, = [item for item in branch_frames if item["request"]["id"] == "malformed-phgr"]
    advance = [dict(op="advance", generation=h - 1, observe=h in (100, 101, 102), blocks=[valid[h - 1]])
               for h in range(1, 103)]
    requests = advance + [dict(op="switch", generation=102, observe=True, undo=[102, 101, 100], blocks=[valid[99], bad]),
                          dict(op="advance", generation=104, observe=True, blocks=[valid[102]])]
    # Controller's first issued generation is 1; selectHandles uses those
    # issued IDs, not corpus heights guessed from rejected sibling ordinals.
    branch_argv = ([str(options.branch), str(options.sha), str(options.blake), str(options.note_worker), str(init_path),
                    "native", "--local-sprout", "--local-equihash", str(genesis)] if live else None)
    providers = {k: executable(getattr(options, k)) for k in ("sha", "blake", "note_worker")} if live else {}
    answers, diagnostics = retained(packet, branch_argv, "retained", requests, init_path, genesis, providers)
    require(len(answers) == len(requests) + 1 and answers[0]["status"] == "initialized", "missing retained initialization/replies")
    state_check(answers[0]["state"], states[0], index[0]["blockHash"], LEGACY_PROFILE, 0)
    for height, answer in enumerate(answers[1:103], 1):
        equal(select(answer, ("status", "height", "tip", "head")),
              dict(status="ok", height=height, tip=index[height]["blockHash"], head=height), "retained original not installed")
        if height in (100, 101, 102):
            state_check(answer["state"], states[height], index[height]["blockHash"], LEGACY_PROFILE, height)
    rejected, continued = answers[-2:]
    equal(select(rejected, ("status", "progress", "code", "generation")),
          dict(status="refused", progress=1, code="finish", generation=104),
          "replacement did not reject at actual finish after checking H100")
    published = ("state", "height", "tip", "head", "occurrence")
    equal(select(rejected, published), select(answers[102], published), "retained state changed after real PHGR failure")
    require(continued["status"] == "ok", "healthy continuation after rejected replacement failed")
    state_check(continued["state"], states[103], index[103]["blockHash"], LEGACY_PROFILE, 103)
    completions = [row["sproutCompletion"] for row in diagnostics if row.get("finished") and row.get("sproutCompletion", {}).get("trace")]
    equal(completions, [{**states[h]["tree"], "trace": states[h]["trace"]} for h in (101, 102)], "actual changed mixed finisher Sprout traces")
    return dict(scope=SCOPE, height=103, source=SOURCE_LEGACY, installed=[101, 102], rejected="malformed-phgr after signature",
                retained="failed replacement retained H102 full state; accepted H103")


def primitive(packet: Path, lane: str, options=None) -> dict:
    live = options is not None
    if live:
        packet.mkdir(parents=True, exist_ok=False)
        shutil.copyfile(options.profile, packet / "profile.json")
    profile = packet / "profile.json"
    profile_sha = identity(profile)["sha256"]
    policy = load(profile)["consensus"]["activations"]
    env = {"LC_ALL": "C", "TZ": "UTC", "LEAN_NUM_THREADS": "1"}
    dependencies = {"profile": identity(profile)}
    if lane == "phgr":
        require(profile_sha == LEGACY_PROFILE, "foreign legacy primitive profile")
        names = ("H101", "malformed-phgr", "H102")
        paths = ("blocks/0000000101.raw", "controls/malformed-phgr.raw", "blocks/0000000102.raw")
        pins = ("1273d3b2b06f6864c4bfc91c37cd385a9c3ae27e1ebc5e9e52cea5fa970727df",
                LEGACY_CONTROL, "8b07016f5bc7d2ec838121cae5a2527df4f589e11ac920706c0ea72759fe84d6")
        heights = (101, 101, 102)
        failures = (None, (3, 1, 0, "phgr"), None)
        dependencies |= {"sourcePin": SOURCE_LEGACY, "verifyingKey": {"bytes": 1449, "sha256": PHGR_SHA256}}
        argv = None
        if live:
            equal(identity(options.params / "sprout-verifying.key"), dependencies["verifyingKey"], "foreign legacy verifying key")
            argv = [str(options.provider), "primitives", "--profile", str(profile), "--params", str(options.params)]
    elif lane == "funded":
        equal(profile_sha, FUNDED_PROFILE, "foreign funded profile")
        positive = "funded-nu5-h109"
        names = (positive, "nu5-malformed-sprout-groth16", "nu5-sprout-authorization", f"{positive}-retry")
        paths = ("blocks/0000000109.raw", "controls/nu5-malformed-sprout-groth16.raw",
                 "controls/nu5-sprout-authorization.raw", "blocks/0000000109.raw")
        pins = ("491d233ec456cbb70b7c62d07fe72f70a353ea976405428a881ef7d474c5460f",
                "44589e83d01a60605235e18c4f5157de4e49a108e61e1c7ea7d9854c6b54140f",
                "e4b50ab04a865594963d9e9e4a359f97af05e7ddfc2ba9995f6d5470ea82f425",
                "491d233ec456cbb70b7c62d07fe72f70a353ea976405428a881ef7d474c5460f")
        heights = (109,) * 4
        # The exact occurrence comes from the independently parsed source below.
        failures = (None, (5, None, 0, "sprout_groth16"), (2, None, 0, "joinsplit_signature"), None)
        dependencies["sourcePin"] = SOURCE_ZEBRA
        if live:
            shutil.copyfile(options.corpus / "prefix.index.jsonl", packet / "prefix.index.jsonl")
        prefix_index = packet / "prefix.index.jsonl"
        dependencies["prefixIndex"] = identity(prefix_index)
        equal(dependencies["prefixIndex"]["sha256"], FUNDED_INDEX, "foreign funded prefix index")
        argv = ([str(options.provider), "--primitives", "--profile", str(profile), "--prefix-index", str(prefix_index)]
                if live else None)
    else:
        raise ValueError(f"unknown primitive lane: {lane}")
    raws = {}
    for name, path, pin in zip(names, paths, pins, strict=True):
        target = packet / (name + ".raw")
        if live:
            shutil.copyfile(options.corpus / path, target)
        raw = target.read_bytes()
        equal(digest(raw), pin, f"{name}: foreign source bytes")
        raws[name] = raw
    selectors, expected = {}, {}
    with session(packet, "calls", argv, dependencies, env) as native:
        hello = native.call(frame("hello"))
        require(hello.get("outcome") == "ok" and hello.get("profileSha256") == profile_sha, "foreign primitive hello")
        phgr_tree = Frontier()
        for name, height, failure in zip(names, heights, failures, strict=True):
            raw = raws[name]
            src = original(raw)
            project(native, raw, src)
            calls = expected_calls(src, raw, policy, height)
            tx, = calls
            if failure is not None:
                failure = (failure[0], tx, failure[2], failure[3])
            jobs = [job(src, profile_sha, height, k, tx=i, js=j) for k, i, j in call_roles(calls)]
            if lane == "phgr" and failure is None:
                parent = phgr_tree.observe()
                trace = job(src, profile_sha, height, 8)
                trace["sproutFrontier"] = parent["frontier"]
                trace["sproutAnchorTrees"] = [select(parent, ("root", "frontier"))]
                append = job(src, profile_sha, height, 4)
                append["sproutFrontier"] = parent["frontier"]
                jobs.extend((trace, append))
            receipts = executed(native, jobs, calls, failure)
            if lane == "phgr" and failure is None:
                tree = construct(src, parent, [parent], selection="replace")
                tree = {"tree": tree["global"], "trace": [{k: v for k, v in row.items() if not k.endswith("LeafCount")}
                                                          for row in tree["trace"]]}
                check_tree(receipts, tree)
                phgr_tree = phgr_tree.append(tuple(bytes.fromhex(leaf["value"])[::-1] for leaf in src["leaves"]))
            selectors[name] = [(r["job"]["kind"], r["job"]["txIndex"], r["job"]["joinSplitIndex"], r["code"]) for r in receipts]
            expected[name] = calls
        equal(native.call(frame("close")), {"schemaVersion": 2, "outcome": "closed"}, "primitive provider did not close")
    stored(packet / "expected.json", wire(expected), not live)
    return dict(scope="Primitive-only independent original-byte comparison; no state installation", lane=lane, cases=selectors)


def mixed(packet: Path, options=None) -> dict:
    live = options is not None
    if live:
        packet.mkdir(parents=True, exist_ok=False)
        component = options.component
        for path, target in ((options.profile, "profile.json"), (options.block, "original.raw"),
                             (component / "joinsplits.bin", "joinsplits.bin"),
                             (component / "joinsplit-pubkey.bin", "joinsplit-pubkey.bin"),
                             (component / "component.json", "component.json")):
            shutil.copyfile(path, packet / target)
    profile = packet / "profile.json"
    profile_sha = identity(profile)["sha256"]
    equal(profile_sha, MIXED_PROFILE, "foreign mixed profile")
    policy = load(profile)["consensus"]["activations"]
    height = 431
    require(branch_at(policy, height) == (0x37A5165B, "canopy"), "foreign mixed era")
    raw = (packet / "original.raw").read_bytes()
    equal(digest(raw), MIXED_RAW, "foreign mixed original")
    source = original(raw)
    calls = expected_calls(source, raw, policy, height)
    tx_index, = calls
    call = calls[tx_index]
    sapling = call["sapling"]
    require(sapling and sapling["spends"] + sapling["outputs"] > 0 and len(call["statements"]) == 3,
            "not the same transaction with three Sprout descriptions and a Sapling bundle")
    start, stop = source["occurrences"][tx_index]["span"]
    tx = parse_transaction(raw[start:stop])
    key = (packet / "joinsplit-pubkey.bin").read_bytes()
    equal(tx.join_split_pubkey.hex(), key.hex(), "mixed signature uses a different transaction key")
    equal((b"\x03" + b"".join(tx.join_splits)).hex(), (packet / "joinsplits.bin").read_bytes().hex(),
          "mixed transaction does not carry the generated proof component")
    component = load(packet / "component.json")
    parent = checked(component["parent"]).observe()
    require(parent["leafCount"] == 8 and component["anchorWire"] == bytes.fromhex(parent["root"])[::-1].hex(),
            "foreign mixed parent frontier")
    tree = construct(source, parent, [parent])
    rows = tree["trace"]
    require(len(rows) == 3 and rows[0]["inputRoot"] == rows[1]["inputRoot"] == parent["root"]
            and rows[2]["inputRoot"] == rows[0]["outputRoot"] != rows[1]["outputRoot"]
            and rows[2]["outputRoot"] != tree["global"]["root"],
            "mixed case must select a nonadjacent interstitial and separate the global result")
    equal(call["statements"], component["statements"], "mixed case source originally generated statements")
    # Keep wire framing intact to reach the actual verifier. Neither modified
    # block is a new history; the original header is deliberately not rerun.
    sig_at = start + tx.join_split_authorization_start + 32
    no_auth = raw[:sig_at] + bytes(64) + raw[sig_at + 64:]
    proof_at = start + tx.join_split_starts[2] + 304
    copied = raw[:proof_at] + tx.join_splits[0][304:496] + raw[proof_at + 192:]
    scheme = (("mixed", raw, None), ("one-authorization-zeroed", no_auth, (2, tx_index, 0, "joinsplit_signature")),
              ("copied-proof-correct-ordinal", copied, (5, tx_index, 2, "sprout_groth16")))
    results = {}
    argv = [str(options.provider), "--primitives", "--profile", str(profile)] if live else None
    dependencies = {"profile": identity(profile), "sourcePin": SOURCE_ZEBRA}
    if live:
        shutil.copyfile(options.prefix_index, packet / "prefix.index.jsonl")
    dependencies["prefixIndex"] = identity(packet / "prefix.index.jsonl")
    equal(dependencies["prefixIndex"]["sha256"], MIXED_INDEX, "foreign mixed prefix index")
    if live:
        argv += ["--prefix-index", str(packet / "prefix.index.jsonl")]
    with session(packet, "calls", argv, dependencies, {"LC_ALL": "C", "TZ": "UTC", "LEAN_NUM_THREADS": "1"}) as provider:
        hello = provider.call(frame("hello"))
        require(hello.get("outcome") == "ok" and hello.get("profileSha256") == profile_sha, "foreign mixed primitive hello")
        for name, candidate, failure in scheme:
            src = original(candidate)
            project(provider, candidate, src)
            expected = expected_calls(src, candidate, policy, height)
            jobs = [job(src, profile_sha, height, k, tx=i, js=j) for k, i, j in call_roles(expected)
                    if candidate != copied or k != 2]
            if failure is None:
                trace, append = (job(src, profile_sha, height, k) for k in (8, 4))
                trace["sproutAnchorTrees"] = [select(parent, ("root", "frontier"))]
                trace["sproutFrontier"] = append["sproutFrontier"] = parent["frontier"]
                jobs.extend((trace, append))
            receipts = executed(provider, jobs, expected, failure)
            if failure is None:
                check_tree(receipts, {"tree": tree["global"], "trace": [
                    {k: v for k, v in row.items() if not k.endswith("LeafCount")} for row in rows]})
            results[name] = dict(rawSha256=digest(candidate), calls=expected,
                                 codes=[r["code"] for r in receipts])
            if failure:
                stored(packet / (name + ".raw"), candidate, not live)
        equal(provider.call(frame("close")), {"schemaVersion": 2, "outcome": "closed"}, "mixed primitive provider did not close")
    stored(packet / "expected.json", wire(results), not live)
    return dict(scope="Primitive-only fixture and controls; accepted mixed ancestry separately owned by V4Cases",
                height=height, transactionIndex=tx_index, caseCodes={name: row["codes"] for name, row in results.items()})


SWAP_ORIGINAL = b"  let out := nf0.appendWireBytes out\n  let out := nf1.appendWireBytes out\n"
SWAP_MUTANT = b"  let out := nf1.appendWireBytes out\n  let out := nf0.appendWireBytes out\n"


def mutation(packet: Path, baseline: Path, options=None) -> dict:
    live = options is not None
    if live:
        packet.mkdir(parents=True, exist_ok=False)
        for src, name in ((options.original_source, "Inputs.baseline.lean"), (options.mutant_source, "Inputs.mutant.lean"),
                          (options.build_record, "build.json"), (options.build_log, "build.log")):
            shutil.copyfile(src, packet / name)
    baseline_source, changed = ((packet / f"Inputs.{name}.lean").read_bytes() for name in ("baseline", "mutant"))
    require(baseline_source.count(SWAP_ORIGINAL) == 1 and changed == baseline_source.replace(SWAP_ORIGINAL, SWAP_MUTANT),
            "coupled mutation changed something other than hSig nullifier order")
    build = load(packet / "build.json")
    equal(select(build, ("originalSource", "mutatedSource", "log", "exit")),
          dict(originalSource=identity(packet / "Inputs.baseline.lean"), mutatedSource=identity(packet / "Inputs.mutant.lean"),
               log=identity(packet / "build.log"), exit=0), "mutant compiled-source identity")
    base_launch = load(baseline / "retained.launch.json")
    if not live:
        for field, name in (("baselineBuild", "baseline-build.json"), ("linkResponse", "pedersen_branch.rsp"),
                            ("linkTrace", "pedersen_branch.trace")):
            equal(build[field], identity(packet / name), "compiled mutation " + field)
        baseline_exe = load(packet / "baseline-build.json")["programs"]["pedersen_branch"]
        equal(select(baseline_exe, ("bytes", "sha256")), select(base_launch["executable"], ("bytes", "sha256")),
              "baseline retained actor was not selected build")
    base_answers = lines((baseline / "retained.stdout.jsonl").read_bytes())
    base_requests = lines((baseline / "retained.stdin.jsonl").read_bytes())
    # The mutant gets byte-identical receipts and sources through the genuine
    # H101 deposit. Its last request retries valid H100 on the still-published
    # path after detaching just H100. No claim is made that the mutant can
    # accept any JoinSplit transaction; the unchanged actor is that control.
    retry = dict(op="switch", generation=101, observe=True, undo=[100], blocks=[base_requests[99]["blocks"][0]])
    requests = base_requests[:101] + [retry]
    init = baseline / "initialize.jsonl"
    genesis = baseline / "blocks/0000000000.raw"
    argv, providers = None, {}
    if live:
        providers = {k: executable(getattr(options, k)) for k in ("sha", "blake", "note_worker")}
        argv = [str(options.branch), str(options.sha), str(options.blake), str(options.note_worker), str(init),
                "native", "--local-sprout", "--local-equihash", str(genesis)]
    answers, diagnostics = retained(packet, argv, "mutant", requests, init, genesis, providers,
                                    expected_providers=base_launch["providers"])
    mutant = load(packet / "mutant.launch.json")["executable"]
    equal(build["executable"], mutant, "mutant run is not the compiled mutated executable")
    require(base_launch["executable"]["sha256"] != mutant["sha256"], "mutant reused baseline executable")
    equal(answers[:101], base_answers[:101], "compiled mutant diverged before first hSig load")
    require(len(answers) == 103 and base_answers[101]["status"] == "ok" and diagnostics[-2].get("finished") is False,
            "mutation did not reach actual changed finisher")
    require(base_answers[101]["state"]["snapshot"][0]["state"]["sproutValueBalance"] == 500000000,
            "unmodified expectation does not include accepted H101 deposit")
    refused, healthy = answers[-2:]
    equal(select(refused, ("status", "code", "progress", "generation")),
          dict(status="refused", code="joinsplit-inputs", progress=0, generation=101),
          "changed hSig plan did not reach proof-input semantic comparison")
    equal(refused["state"], base_answers[100]["state"], "source mutation published failed result")
    equal(select(healthy, ("status", "code", "height", "generation", "progress", "state")),
          dict(status="ok", code="ok", height=100, generation=102, progress=1, state=base_answers[100]["state"]),
          "checked no-JoinSplit replacement did not recover from compiled mutant refusal")
    return dict(control="compiled hSig nullifier-order swap", unchangedExpectedHeight=101,
                actual="joinsplit-inputs", publishedHeight=100, healthyRetry=100)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    produce = sub.add_parser("legacy")
    produce.add_argument("packet", type=Path)
    for name in ("corpus", "profile", "legacy", "params", "worker", "branch", "sha", "blake", "note-worker"):
        produce.add_argument("--" + name, type=lambda s: Path(s).resolve(), required=True)
    readback = sub.add_parser("read-legacy")
    readback.add_argument("packet", type=Path)
    native = sub.add_parser("primitive")
    native.add_argument("lane", choices=("phgr", "funded"))
    native.add_argument("packet", type=Path)
    for name in ("provider", "profile", "corpus"):
        native.add_argument("--" + name, type=lambda s: Path(s).resolve(), required=True)
    native.add_argument("--params", type=lambda s: Path(s).resolve())
    read_native = sub.add_parser("read-primitive")
    read_native.add_argument("lane", choices=("phgr", "funded"))
    read_native.add_argument("packet", type=Path)
    mixed_live = sub.add_parser("mixed")
    mixed_live.add_argument("packet", type=Path)
    for name in ("provider", "profile", "component", "block"):
        mixed_live.add_argument("--" + name, type=lambda s: Path(s).resolve(), required=True)
    mixed_live.add_argument("--prefix-index", type=lambda s: Path(s).resolve(), required=True)
    mixed_read = sub.add_parser("read-mixed")
    mixed_read.add_argument("packet", type=Path)
    mutant = sub.add_parser("mutation")
    mutant.add_argument("packet", type=Path)
    mutant.add_argument("baseline", type=Path)
    for name in ("branch", "sha", "blake", "note-worker", "original-source", "mutant-source", "build-record", "build-log"):
        mutant.add_argument("--" + name, type=lambda s: Path(s).resolve(), required=True)
    mutant_read = sub.add_parser("read-mutation")
    mutant_read.add_argument("packet", type=Path)
    mutant_read.add_argument("baseline", type=Path)
    args = parser.parse_args()

    def timeout(*_):
        raise TimeoutError("qualification timed out; no semantic result")

    signal.signal(signal.SIGALRM, timeout)
    signal.alarm(300)
    try:
        if args.mode in ("primitive", "read-primitive"):
            result = primitive(args.packet.resolve(), args.lane, args if args.mode == "primitive" else None)
        elif args.mode in ("mixed", "read-mixed"):
            result = mixed(args.packet.resolve(), args if args.mode == "mixed" else None)
        elif args.mode in ("mutation", "read-mutation"):
            result = mutation(args.packet.resolve(), args.baseline.resolve(), args if args.mode == "mutation" else None)
        else:
            result = legacy(args.packet.resolve(), args if args.mode == "legacy" else None)
        print(json.dumps(result, sort_keys=True))
    finally:
        signal.alarm(0)


if __name__ == "__main__":
    main()
