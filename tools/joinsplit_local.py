#!/usr/bin/env python3
"""Capture/reconsume the selected local JoinSplit checkpoint, not a history campaign.

The original macOS receipt streams are authenticated before replay. New Lean
observations compare against independent wire readers and retained installed
state. The primitive lane does not prepare a block or attest to a proof.
"""
from __future__ import annotations

import argparse
from hashlib import file_digest, sha256
from itertools import chain, islice
import json
from pathlib import Path
import os
import platform
import shutil
import subprocess
import sys
from time import monotonic_ns

# Isolated Python deliberately omits the script directory from sys.path.
if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from joinsplit_reference import branch_at, require, transaction
from mixed_block_reference import _header, evaluate
from sprout_tree_reference import Frontier, construct, original as original_sprout, read as read_frontier

MANIFESTS = {
    "sprout": "71d5d6a1b13c9045ffbacd373edd9ee2e78e4fb0743c1d259d8721ef1e35c6eb",
    "v4": "87f5fd0af363f49a68bd0346a47461042af635f73e8da7bf20a09e0b1ce857e8",
}
MEMBERS = {
    "sprout": (
        "legacy-installed/initialize.jsonl", "legacy-installed/profile.json",
        "legacy-installed/retained.stdin.jsonl", "legacy-installed/retained.stdout.jsonl",
        "legacy-installed/retained.launch.json", "mixed-primitives/one-authorization-zeroed.raw",
        "mixed-primitives/calls/launch.json", "mixed-primitives/calls/stdin.jsonl",
        "mixed-primitives/calls/stdout.jsonl",
    ),
    "v4": (
        "original/profile.json", "fixture/blocks/0000000431.raw",
        "checked/attempts.jsonl", "checked/initialize.jsonl", "checked/launches.json",
    ),
}
TOOLS = ("JoinSplitLocal.lean", "joinsplit_local.py", "joinsplit_reference.py", "mixed_block_reference.py",
         "observations.py", "source_identity.py", "sprout_cases.py", "sprout_tree_reference.py",
         "upgrade_identities.py", "v3_cases.py", "v3_signature_digest_cases.py", "v4_cases.py",
         "v4_signature_digest_cases.py", "zip229_reference.py", "zip244_reference.py")
SELECTED = {"original-101": (101, "legacy", 2, "sodium1015"),
            "original-102": (102, "legacy", 2, "sodium1015"),
            "h101": (101, "modern", 4, "sodium1018-zcash-patches"),
            "h106": (106, "modern", 4, "zip215"),
            "h431": (431, "modern", 4, "zip215")}
PURE_OK = {"status": "ok", "completionEqual": True, "stateEqual": True, "headerEqual": True}
ENV = {"LC_ALL": "C", "TZ": "UTC", "LEAN_NUM_THREADS": "1", "RAYON_NUM_THREADS": "2"}
PROVIDER_NAMES = {"sha": "sha256-batch", "blake": "blake2b256-batch", "note": "historical-canopy-reference"}


def wire(row):
    return (json.dumps(row, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def load(path):
    return json.loads(path.read_bytes())


def rows(path):
    with path.open("rb") as stream:
        yield from map(json.loads, stream)


def write(path, records):
    with path.open("xb") as stream:
        stream.writelines(map(wire, records))


def identity(path):
    with path.open("rb") as stream:
        return {"bytes": path.stat().st_size, "sha256": file_digest(stream, "sha256").hexdigest()}


def exact(actual, expected, label):
    require(actual == expected, label)


def fields(row, *keys):
    return {key: row[key] for key in keys}


def block_projection(raw, digest):
    end, header = _header(raw, 0, len(raw))
    block_hash = sha256(sha256(memoryview(raw)[:end]).digest()).digest()[::-1].hex()
    return dict(hash=block_hash, parentHash=header["parentHash"], rawSha256=digest, rawSize=len(raw))


def block_job_source(projection):
    return dict(blockHash=projection["hash"], **fields(projection, "parentHash", "rawSha256"))


def manifest(packet, role):
    path = packet / role / "manifest.json"
    exact(identity(path)["sha256"], MANIFESTS[role], f"{role}: foreign original manifest")
    manifest = load(path)
    if role == "v4":
        return manifest["artifacts"]
    return {item["path"]: fields(item, "bytes", "sha256") for item in manifest["artifacts"]["present"]}


def originals(packet, source=None):
    if source is not None:
        (packet / "sprout").mkdir()
        (packet / "v4").mkdir()
    for role, base in (("sprout", "sprout"), ("v4", "v4/checked-qualification")):
        dest = packet / role
        if source is not None:
            shutil.copyfile(source / base / "manifest.json", dest / "manifest.json")
        sealed = manifest(packet, role)
        for name in MEMBERS[role]:
            path = dest / name
            if source is not None:
                path.parent.mkdir(parents=True, exist_ok=True)
                original = source / base / ("evidence" if role == "sprout" else "") / name
                shutil.copyfile(original, path)
            exact(identity(path), sealed[name], f"{role}: changed original {name}")


def source_plan(frame, profile, height, format_):
    request = frame["request"]
    raw = bytes.fromhex(request["sourceHex"])
    exact([request["start"], request["limit"], request["parentHistoryRoot"]], [0, len(raw), None],
          "not a complete original block")
    block = evaluate(request)
    occurrences = [occ for occ, tx in zip(block["occurrences"], block["block"]["transactions"], strict=True)
                   if tx["joinSplits"]]
    occurrence, = occurrences
    exact(occurrence["format"], {2: "effective-v2", 4: "v4"}[format_], "foreign transaction format")
    start, stop = occurrence["span"]
    branch, revision = branch_at(load(profile)["consensus"]["activations"], height)
    expected = transaction(raw[start:stop], format_, branch, revision)
    owner = {"height": height, "txIndex": occurrence["ordinal"], "blockHash": block["block"]["hash"],
             "parentHash": block["block"]["parentHash"], "rawSha256": sha256(raw).hexdigest(),
             "profileSha256": identity(profile)["sha256"]}
    return expected, owner, occurrence


def source_receipts(frame, expected, owner, format_):
    receipts = frame["finalize"]["receipts"]
    signature, = [r for r in receipts if r["job"]["kind"] == 2]
    exact(fields(signature, "ok", "code", "proofs", "sproutSignature"),
          {"ok": True, "code": "ok", "proofs": 0, "sproutSignature": expected["signature"]},
          "original transaction signature observation")
    proof_kind = 3 if format_ == 2 else 5
    proofs = [r for r in receipts if r["job"]["kind"] == proof_kind]
    for index, (receipt, statement) in enumerate(zip(proofs, expected["statements"], strict=True)):
        exact(fields(receipt, "ok", "code", "proofs", "sproutProof"),
              {"ok": True, "code": "ok", "proofs": 1, "sproutProof": statement["observation"]},
              "original proof statement observation")
        exact(receipt["job"]["joinSplitIndex"], index, "wrong proof ordinal")
    for receipt in [signature, *proofs]:
        exact(fields(receipt["job"], *owner), owner, "foreign signature/proof job")
    return signature


def legacy_frames(packet):
    path = packet / "sprout/legacy-installed/retained.stdin.jsonl"
    for row in islice(rows(path), 102):
        frame, = row["blocks"]
        yield frame


def modern_frames(packet, selected_only=False):
    for row in rows(packet / "v4/checked/attempts.jsonl"):
        name = row["request"]["id"]
        if selected_only:
            if name in SELECTED:
                yield row
            continue
        if name.startswith("h") and name[1:].isdecimal():
            yield row
            if name == "h107":
                break


def control_failed(frame, kind, code):
    receipts = frame["finalize"]["receipts"]
    exact([receipts[-1]["job"]["kind"], receipts[-1]["ok"], receipts[-1]["code"]],
          [kind, False, code], "not the original non-signature rejection")
    require(all(row["ok"] is True for row in receipts[:-1]), "non-signature control did not reach its target")
    return frame


def supplied(frame, native):
    name = frame["request"]["id"]
    live = native.get(name)
    if live is None:
        return frame
    completion = frame["finalize"]
    receipts = [live.get(r["job"]["kind"], r) for r in completion["receipts"]]
    return frame | {"finalize": completion | {"receipts": receipts}}


def frames(packet, lane, native, negative):
    if lane == "legacy":
        original = [supplied(frame, native) for frame in legacy_frames(packet)]
        bad, = [block for row in rows(packet / "sprout/legacy-installed/retained.stdin.jsonl")
                if row["op"] == "switch" for block in row["blocks"] if block["request"]["id"] == "malformed-phgr"]
        frame = original[100]
        receipts = frame["finalize"]["receipts"]
        auth, = [i for i, row in enumerate(receipts) if row["job"]["kind"] == 2]
        # Counterfactual answer to the very same operation. The exact ordered
        # reached prefix and tuple stay associated; this is not a native run.
        changed = receipts[:auth] + [receipts[auth] | {"ok": False, "code": "joinsplit_signature"}]
        mismatch = frame | {"request": frame["request"] | {"id": "provider-mismatch"},
                            "finalize": frame["finalize"] | {"receipts": changed}}
        schedule = [*original[:100], mismatch]
        if negative is not None:
            schedule.append(negative)
        schedule.extend([control_failed(bad, 3, "phgr"), *original[100:]])
    else:
        schedule = (supplied(frame, native) for frame in modern_frames(packet))
    for ordinal, frame in enumerate(schedule, 1):
        request = frame["request"] | {"job": ordinal}
        completion = frame["finalize"]
        if lane == "modern":
            # Keep every proof, non-JoinSplit operation, ordering and value;
            # the opt-in local consumer supplies exactly the missing auth rows.
            completion = completion | {"receipts": [r for r in completion["receipts"] if r["job"]["kind"] != 2]}
        yield frame | {"request": request, "finalize": completion}


def plans(packet):
    roots = {"legacy": packet / "sprout/legacy-installed", "modern": packet / "v4/original"}
    targets = {}
    for frame in chain(legacy_frames(packet), modern_frames(packet, selected_only=True)):
        name = frame["request"]["id"]
        if name not in SELECTED:
            continue
        height, lane, format_, adapter = SELECTED[name]
        expected, owner, occurrence = source_plan(frame, roots[lane] / "profile.json", height, format_)
        signature = source_receipts(frame, expected, owner, format_)
        targets[name] = dict(input=fields(expected["signature"], "revision", "publicKey", "signature", "sighash",
                                          "branchId", "format") | {"adapter": adapter},
                             owner=owner, occurrence=occurrence, job=signature["job"],
                             receipts=frame["finalize"]["receipts"],
                             jobs=[r["job"] for r in frame["finalize"]["receipts"]])
        if name in ("h101", "h106"):
            tree_row, = [r for r in frame["finalize"]["receipts"] if r["job"]["kind"] == 4]
            tree = read_frontier(bytes.fromhex(tree_row["sproutFrontier"])).observe()
            exact(tree["root"], tree_row["sproutRoot"], f"original {name} tree root")
            targets[name]["tree"] = tree
        if name == "h106":
            exact([r["job"]["kind"] for r in frame["finalize"]["receipts"]],
                  [0, 1, 6, 10, 1, 6, 1, 2, 5, 8, 4, 7, 9], "Canopy V4 mixed authorization inventory")
        if name == "h431":
            exact(frame["request"]["sourceHex"], (packet / "v4/fixture/blocks/0000000431.raw").read_bytes().hex(),
                  "foreign V4 fixture source")
            exact([r["job"]["kind"] for r in frame["finalize"]["receipts"]],
                  [0, 1, 1, 2, 5, 5, 5, 6, 8, 4, 7, 12, 16, 13, 9], "V4 mixed authorization inventory")
    exact(targets.keys(), SELECTED.keys(), "missing source case")
    return targets


def primitive_cases(packet, targets):
    h101, h102, canopy, v4 = (targets[key]["input"] for key in ("original-101", "original-102", "h106", "h431"))
    base = packet / "sprout/mixed-primitives"
    raw = (base / "one-authorization-zeroed.raw").read_bytes()
    source = dict(id="zero-joinsplit-signature", job=0, sourceHex=raw.hex(), start=0, limit=len(raw),
                  parentHistoryRoot=None)
    value, owner, _ = source_plan({"request": source}, packet / "v4/original/profile.json", 431, 4)
    negative = fields(value["signature"], *[key for key in v4 if key != "adapter"]) | {"adapter": v4["adapter"]}
    exact(negative, v4 | {"signature": "00" * 64}, "V4 control changed more than original signature")
    sent = list(rows(base / "calls/stdin.jsonl"))
    got = list(rows(base / "calls/stdout.jsonl"))
    exact(sent[3], {"schemaVersion": 2, "command": "project", "rawBlock": raw.hex()}, "original negative source frame")
    rejected, = got[4]["receipts"]
    exact(rejected["job"], sent[4]["jobs"][0], "original negative job echo")
    exact(fields(rejected["job"], *owner), owner, "foreign original negative job")
    exact(fields(rejected, "ok", "code"), {"ok": False, "code": "joinsplit_signature"}, "original V4 signature negative")
    # The previously observed H102 digest is a different 32-byte message for
    # the exact H101 key/signature; no block or proof is changed by this test.
    return [("phgr-h101", h101, True), ("phgr-wrong-message", h101 | {"sighash": h102["sighash"]}, False),
            ("phgr-zero-signature", h101 | {"signature": "00" * 64}, False), ("phgr-h102", h102, True),
            ("canopy-h106", canopy, True),
            ("canopy-h106-legacy-operation", canopy | {"adapter": "sodium1018-zcash-patches",
                                                      "revision": "pre-canopy"}, False),
            ("post-canopy-v4-h431", v4, True), ("post-canopy-v4-zero-signature", negative, False),
            ("post-canopy-v4-healthy-retry", v4, True)]


def stream_identity(path):
    return {name: identity(path / name) for name in ("stdin.jsonl", "stdout.jsonl", "stderr")}


LINUX_SOURCE = {"legacy": "0512e9eb00f97172346e0fac854625d59771e4f7",
                "modern": "6d856869e9c4cb9e6f3332db6fb04b956bb9fd3d"}


def rejected_legacy(packet, target, raw, jobs, receipts):
    """The actual verifier-negative sibling, not a toggled positive or stale header."""
    original, = [f for f in legacy_frames(packet) if f["request"]["id"] == "original-101"]
    old = bytes.fromhex(original["request"]["sourceHex"])
    _, stop = target["occurrence"]["span"]
    # Effective V2: the transaction ends with the signature. The controlled
    # regtest fixture refreshes only the Merkle root, nonce and solution.
    exact([len(raw), raw[:36], raw[68:108], raw[177:]],
          [len(old), old[:36], old[68:108], old[177:stop-64] + bytes(64) + old[stop:]],
          "negative changed more than H101 signature and dependent header fields")
    request = original["request"] | {"id": "invalid-101", "sourceHex": raw.hex()}
    frame = original | {"request": request, "finalize": original["finalize"] | {"receipts": receipts}}
    expected, owner, _ = source_plan(frame, packet / PROFILES["legacy"], 101, 2)
    changed = fields(owner, "blockHash", "rawSha256")
    exact(jobs, [job | changed for job in target["jobs"]], "foreign negative candidate jobs")
    exact([row["ok"] for row in receipts], [True, True, True, False], "wrong negative reached prefix")
    exact(fields(receipts[-1], "proofs", "sproutSignature"), dict(proofs=0, sproutSignature=expected["signature"]),
          "wrong negative signature observation")
    exact(expected["signature"], target["receipts"][3]["sproutSignature"] | {"signature": "00" * 64},
          "H101 signing input changed")
    return frame


def linux_compare(packet, lane, targets):
    """Read the actual native exchange, not a local verdict renamed Linux."""
    path = packet / "linux" / lane
    if not path.exists():
        return {}, {"status": "not supplied"}, None
    launch = load(path / "launch.json")
    exact([launch["exit"], launch["architecture"], launch["streams"], launch["sourcePin"]],
          [0, "x86_64", stream_identity(path), LINUX_SOURCE[lane]], f"{lane}: foreign or failed Linux launch")
    profile = identity(packet / PROFILES[lane])
    exact(fields(launch, "host", "platform", "profile", "command"),
          dict(host="agent-linux", platform="Linux", profile=profile, command="compare-signatures"),
          f"{lane}: foreign signature comparison deployment")
    exact(launch["argv"][-6:-4], [launch["executable"]["path"], launch["command"]], "wrong comparison command")
    exchange = zip(rows(path / "stdin.jsonl"), rows(path / "stdout.jsonl"), strict=True)

    def step(command, case, *payload):
        label = f"{lane}: Linux comparison inventory: {case} {command}"
        pair = next(exchange, None)
        require(pair is not None, "missing " + label)
        sent, got = pair
        exact(sent.keys(), {"command", "schemaVersion", *payload}, label)
        exact([sent["command"], sent["schemaVersion"], got["schemaVersion"]], [command, 2, 2], label)
        return sent, got

    def hello(case):
        _, got = step("hello", case)
        exact(fields(got, "outcome", "sourcePin", "profileSha256"),
              dict(outcome="ok", sourcePin=LINUX_SOURCE[lane], profileSha256=profile["sha256"]),
              "Linux source or deployment mismatch")

    def project(case):
        sent, got = step("project", case, "rawBlock")
        raw = bytes.fromhex(sent["rawBlock"])
        digest = sha256(raw).hexdigest()
        if case in targets:
            exact(digest, targets[case]["owner"]["rawSha256"],
                  f"{lane}: Linux comparison inventory: {case} project source")
        if case == "h431":
            exact(got["outcome"], "operational", "H431 projection capability")
            require(got["code"].startswith("rawBlock parse failed: Unknown transaction format"),
                    "unexpected H431 projection diagnostic")
            return
        projection = block_projection(raw, digest)
        label = f"{lane}: {case}: Linux projected block identity differs from original"
        exact(got["outcome"], "ok", label)
        exact(fields(got["block"], *projection), projection, label)
        return raw, block_job_source(projection) | {"profileSha256": profile["sha256"]}

    def execute(case, source, jobs=None, failure=None):
        sent, got = step("execute", case, "jobs")
        if jobs is not None:
            exact(sent["jobs"], jobs, f"{lane}: Linux comparison inventory: {case} jobs")
        for job in sent["jobs"]:
            exact(fields(job, *source), source, f"{case}: Linux job differs from projected original")
        receipts = got["receipts"]
        require(got["outcome"] == "ok" and bool(receipts), f"{case}: Linux call did not execute")
        reached = len(receipts)
        exact([r["job"] for r in receipts], sent["jobs"][:reached], f"{case}: Linux receipt/job association")
        if failure is None:
            exact([r["ok"] for r in receipts], [True] * len(sent["jobs"]), f"{case}: Linux positive did not complete")
        else:
            exact([r["ok"] for r in receipts], [True] * (reached - 1) + [False], f"{case}: wrong Linux refusal prefix")
            exact(receipts[-1]["code"], failure, f"{case}: wrong Linux refusal")
        return sent["jobs"], receipts

    compare = (2, 8) if lane == "legacy" else (2, 5, 8, 4)
    consume = (2,) if lane == "legacy" else (5, 8, 4)

    def positive(name, source):
        target = targets[name]
        want = [r for r in target["receipts"] if r["job"]["kind"] in compare]
        jobs = target["jobs"] if lane == "legacy" else [r["job"] for r in want]
        _, receipts = execute(name, source, jobs)
        selected = [r for r in receipts if r["job"]["kind"] in compare]
        exact(selected, want, "Linux signature, trace or other selected observations differ from original jobs")
        return {r["job"]["kind"]: r for r in selected if r["job"]["kind"] in consume}

    # The complete retained session, including deployment hello, refusal(s),
    # recovery, and capability boundary. No unmatched frame can be ignored.
    hello("initial")
    negative = None
    supplied_rows = {}
    if lane == "legacy":
        raw, source = project("invalid-101")
        jobs, receipts = execute("invalid-101", source, failure="joinsplit_signature")
        negative = rejected_legacy(packet, targets["original-101"], raw, jobs, receipts)
        for name in ("original-101", "original-102"):
            _, source = project(name)
            supplied_rows[name] = positive(name, source)
    else:
        _, source = project("h101")
        positive("h101", source)
        hello("canopy")
        _, source = project("h106")
        positive("h106", source)
        target = targets["h106"]
        height = target["owner"]["height"] - 1
        _, (signature,) = execute("h106 pre-Canopy", source, [target["job"] | {"height": height}], "joinsplit_signature")
        frame, = [f for f in modern_frames(packet, selected_only=True) if f["request"]["id"] == "h106"]
        expected, _, _ = source_plan(frame, packet / PROFILES[lane], height, 4)
        exact(fields(signature, "proofs", "sproutSignature"), dict(proofs=0, sproutSignature=expected["signature"]),
              "wrong pre-Canopy operation")
        trace, = [job for job in target["jobs"] if job["kind"] == 8]
        _, (refusal,) = execute("h106 missing anchor", source, [trace | {"sproutAnchorTrees": []}], "sprout_anchor")
        exact(refusal["anchorTrace"], [], "H106 missing anchor produced a trace")
        supplied_rows["h106"] = positive("h106", source)
        project("h431")
        sent, got = step("execute", "h431", "jobs")
        exact(sent["jobs"], [targets["h431"]["job"]], "foreign H431 capability probe")
        exact([got["outcome"], got["code"], got.get("receipts")],
              ["operational", "historical zcashd primitives stop at NU5", None], "not the H431 capability boundary")
    _, got = step("close", "final")
    exact(got["outcome"], "closed", "Linux actor did not close")
    require(next(exchange, None) is None, "Linux actor emitted additional frames after close")
    result = dict(status="fresh Linux observation, independently reconsumed", executable=launch["executable"],
                  sourcePin=LINUX_SOURCE[lane], host=launch["host"], architecture=launch["architecture"],
                  consumed={name: list(rows) for name, rows in supplied_rows.items()},
                  refusalConsumed=[0, 1, 1, 2] if negative is not None else [],
                  separatelyAgreed=["h101 and h106 signatures (locally supplied instead)"] if lane == "modern" else [],
                  outsideScope=["H431: 4.1.1 cannot project or execute that later-era block"] if lane == "modern" else [])
    return supplied_rows, result, negative


def run(path, argv, inputs, cwd, dependencies, *, timeout=180):
    path.mkdir()
    write(path / "stdin.jsonl", inputs)
    started = monotonic_ns()
    with (path / "stdin.jsonl").open("rb") as i, (path / "stdout.jsonl").open("xb") as o, (path / "stderr").open("xb") as e:
        result = subprocess.run(argv, stdin=i, stdout=o, stderr=e, cwd=cwd, env={**os.environ, **ENV}, timeout=timeout)
    write(path / "launch.json", [dict(argv=argv, cwd=str(cwd), os=platform.system(), arch=platform.machine(),
                                      elapsedNs=monotonic_ns() - started,
                                      environment=ENV, exit=result.returncode, executable=identity(Path(argv[0])),
                                      dependencies=dependencies, streams=stream_identity(path))])
    exact(result.returncode, 0, f"{path.name}: actor did not finish (see stderr)")


def check_launch(path, dependencies, executable):
    launch = load(path / "launch.json")
    exact(fields(launch, "exit", "streams", "environment", "dependencies", "executable"),
          dict(exit=0, streams=stream_identity(path), environment=ENV, dependencies=dependencies, executable=executable),
          f"{path.name}: not the bound successful invocation")
    return launch


def old_states(packet, targets):
    from joinsplit_qualification import read_legacy_fixture

    states = {}
    original = packet / "sprout/legacy-installed"
    command_count = sum(1 for _ in rows(original / "retained.stdin.jsonl"))
    for row in read_legacy_fixture(original / "retained.stdout.jsonl", command_count):
        name = f"original-{row['height']}"
        if name in targets and row["status"] == "ok":
            state = row["state"]["snapshot"][0]["state"]
            states[name] = dict(root=state["sproutRoot"], frontier=state["sproutFrontier"], leafCount=state["sproutLeafCount"])
    return states | {name: targets[name]["tree"] for name in ("h101", "h106")}


def check_installed_sprout(frame, report, raw, owner, current):
    name = frame["request"]["id"]
    receipts = [r for r in frame["finalize"]["receipts"] if r["job"]["kind"] in (4, 8)]
    tree = report["sproutCompletion"]
    exact([job for job in report["preparedJobs"] if job["kind"] in (4, 8)],
          [r["job"] for r in receipts], f"{name}: displaced Sprout append or trace job")
    scope = owner | dict(txIndex=0, joinSplitIndex=0, sproutFrontier=current["frontier"])
    for receipt in receipts:
        exact(fields(receipt["job"], *scope), scope, f"{name}: foreign block-scoped Sprout receipt")
    append, = [r for r in receipts if r["job"]["kind"] == 4]
    traces = [r for r in receipts if r["job"]["kind"] == 8]
    if not traces:
        exact(tree["trace"], [], f"{name}: installed Sprout trace without a kind-8 job")
        expected = current
    else:
        # Kind 8 is block-scoped; each event, not the job, names its JoinSplit.
        receipt, = traces
        exact(tree["trace"], receipt["anchorTrace"],
              f"{name}: installed Sprout trace differs from associated kind-8 response")
        source = original_sprout(raw)
        for tx in source["transactions"]:
            if tx["splits"]:
                i = tx["txIndex"]
                exact(report["occurrences"][i], source["occurrences"][i], f"{name}: displaced trace transaction")
                exact(report["block"]["transactions"][i]["joinSplits"], tx["splits"],
                      f"{name}: changed public JoinSplit inputs")

        anchors = [anchor | {"leafCount": read_frontier(bytes.fromhex(anchor["frontier"])).count}
                   for anchor in receipt["job"]["sproutAnchorTrees"]]
        built = construct(source, current, anchors, selection="replace")
        trace = [fields(row, "txIndex", "joinSplitIndex", "inputRoot", "inputFrontier", "outputRoot", "outputFrontier")
                 for row in built["trace"]]
        require(bool(trace), f"{name}: kind-8 job without original JoinSplits")
        exact(fields(receipt, "ok", "code", "anchorTrace"), {"ok": True, "code": "ok", "anchorTrace": trace},
              f"{name}: kind-8 response differs from ordered original JoinSplits")
        expected = built["global"]

    exact(fields(append, "ok", "code", "sproutRoot", "sproutFrontier"),
          dict(ok=True, code="ok", sproutRoot=expected["root"], sproutFrontier=expected["frontier"]),
          f"{name}: kind-4 response differs from original append")
    exact(fields(tree, *expected), expected, f"{name}: installed Sprout current tree differs from original append")
    return expected


def check_history(packet, lane, targets, dependencies, state, executable, native, negative, provider_paths):
    path = packet / lane
    launch = check_launch(path, dependencies, executable)
    mode = "compare" if lane == "legacy" else "local"
    modes = {"sproutMode": "local", "joinSplitSignatureMode": mode}
    command, sha, blake, sprout, initialize, note_flag, note, join_split, authority = launch["argv"]
    exact([Path(command).name, sprout, Path(initialize).name, note_flag, join_split, authority],
          ["redjubjub_history", "--local-sprout", "initialize.jsonl", "--note-tree",
           f"--{mode}-joinsplit-signature", lane], f"{lane}: wrong executable route")
    for slot, argument in (("sha", sha), ("blake", blake), ("note", note)):
        route = Path(provider_paths[slot]).parts
        exact(Path(argument).parts[-len(route):], route, f"{lane}: wrong historical {slot} provider route")
    replies = iter(rows(path / "stdout.jsonl"))
    genesis = next(replies)
    exact(fields(genesis, *modes), modes, f"{lane}: wrong reported genesis modes")
    before, modern = genesis["installed"], genesis["modern"]
    original_genesis = load(packet / INITIALIZE[lane])["block"]["hash"]
    profile = dependencies["profile"]["sha256"]
    state_keys = ("height", "tip", "profileSha256")
    initial = dict(height=0, tip=original_genesis, profileSha256=profile)
    exact([genesis["initialization"]["outcome"], fields(before, *state_keys), fields(modern, *state_keys)],
          ["initialized", initial, initial], "not the original genesis session")
    current = Frontier().observe()
    refused = {"provider-mismatch": ("provider", "joinsplit-signature-disagreement"),
               "invalid-101": ("complete", "joinsplit-signature"),
               "malformed-phgr": ("complete", "historical-receipts")}
    observations = []
    for want, sent, got in zip(frames(packet, lane, native, negative), rows(path / "stdin.jsonl"), replies, strict=True):
        name = want["request"]["id"]
        exact(sent, want, f"{name}: displaced original request/receipts")
        exact(fields(got, *modes), modes, f"{name}: wrong reported history modes")
        exact(fields(got, "request", "receivedAt", "before", "provider"),
              fields(want, "request", "receivedAt") | {"before": before, "provider": "lean-staged"},
              f"{name}: misplaced source/result")
        if name in refused:
            exact([got["status"], got["kind"], got["code"]], ["refused", *refused[name]], f"{name}: wrong failure boundary")
            exact([got["retained"], got["installed"], got["modern"]], [True, before, modern], f"{name}: published on failure")
            require("sproutCompletion" not in got, f"{name}: refused block reported Sprout completion")
            if name in ("provider-mismatch", "invalid-101"):
                exact(got["pureFinish"], {"status": "staged-refused"}, "signature gate did not stop before completion")
                target = targets["original-101"]
                ordinal = target["owner"]["txIndex"]
                terminal = sent["finalize"]["receipts"][-1]
                changed = fields(terminal["job"], "blockHash", "rawSha256")
                exact(got["preparedJobs"], [job | changed for job in target["jobs"]], "foreign signature refusal")
                exact([got["ordinal"], got["detail"]], [ordinal, {"txIndex": ordinal, "adapter": "sodium1015",
                    **fields(terminal["sproutSignature"], "revision", "publicKey", "signature", "sighash")}],
                    "signature refusal attributed to a different operation")
            observations.append(dict(id=name, status="refused", kind=got["kind"], code=got["code"]))
            continue
        raw = bytes.fromhex(want["request"]["sourceHex"])
        projection = block_projection(raw, sha256(raw).hexdigest())
        exact(fields(got["block"], *projection), projection, f"{name}: projected block identity differs from original")
        installed = dict(height=before["height"] + 1, tip=projection["hash"], profileSha256=profile)
        owner = block_job_source(projection) | fields(installed, "height", "profileSha256")
        job = want["finalize"]["receipts"][0]["job"]
        exact(fields(job, *owner), owner, f"{name}: header job differs from original continuation")
        exact([got["status"], projection["parentHash"], fields(got["installed"], *state_keys),
               fields(got["modern"], *state_keys)],
              ["ok", before["tip"], installed, installed], f"{name}: original not installed")
        current = check_installed_sprout(want, got, raw, owner, current)
        before, modern = got["installed"], got["modern"]
        if name not in targets:
            continue
        plan = targets[name]
        original = state[name]
        exact(got["preparedJobs"], plan["jobs"], f"{name}: changed prepared inventory")
        exact(got["occurrences"][plan["owner"]["txIndex"]], plan["occurrence"], f"{name}: wrong transaction occurrence")
        observation, = got["joinSplitSignatures"]
        exact(observation, {"txIndex": plan["owner"]["txIndex"], **plan["input"]},
              f"{name}: wrong local authorization inputs or authority")
        exact(got["pureFinish"], PURE_OK, f"{name}: no pure/staged completion equality")
        tree = got["sproutCompletion"]
        exact(fields(tree, "root", "frontier", "leafCount"), original,
              f"{name}: changed installed Sprout state")
        observations.append(dict(id=name, status="installed", height=before["height"], source=plan["owner"]))
    return dict(observed=observations, final=fields(before, "height", "tip", "profileSha256"),
                elapsedNs=launch["elapsedNs"], os=launch["os"], arch=launch["arch"])


INITIALIZE = {"legacy": "sprout/legacy-installed/initialize.jsonl", "modern": "v4/checked/initialize.jsonl"}
PROFILES = {"legacy": "sprout/legacy-installed/profile.json", "modern": "v4/original/profile.json"}


def dependencies(packet, name):
    runtime = load(packet / "runtime.json")
    if name == "primitive":
        return {"build": identity(packet / "build.json"), "client": identity(packet / "tools/JoinSplitLocal.lean")}
    linux = packet / "linux" / name / "launch.json"
    return {"build": identity(packet / "build.json"), "providers": runtime["providers"],
            "initialize": identity(packet / INITIALIZE[name]), "profile": identity(packet / PROFILES[name]),
            **({"linux": identity(linux)} if linux.is_file() else {})}


def check(packet, *, provider_paths=PROVIDER_NAMES):
    originals(packet)
    targets = plans(packet)
    cases = primitive_cases(packet, targets)
    path = packet / "primitive"
    runtime = load(packet / "runtime.json")
    build = load(packet / "build.json")
    exact([build["target"], build["sha256"]], ["redjubjub_history", runtime["actor"]["sha256"]],
          "linked executable differs from coherent-cut build")
    primitive = check_launch(path, dependencies(packet, "primitive"), runtime["lake"])
    _, offline, env, lean, mode, source = primitive["argv"]
    exact([offline, env, lean, mode, Path(source).name], ["--offline", "env", "lean", "--run", "JoinSplitLocal.lean"],
          "wrong isolated Lean entrypoint")
    for (name, value, valid), sent, got in zip(cases, rows(path / "stdin.jsonl"), rows(path / "stdout.jsonl"), strict=True):
        want = {"id": name, **value}
        exact(sent, want, f"{name}: probe input is not source-derived")
        exact(got["request"], want, f"{name}: wrong operation echo")
        require(got["valid"] is valid, f"{name}: associated operation gave wrong result")
    states = old_states(packet, targets)
    original_legacy = load(packet / "sprout/legacy-installed/retained.launch.json")
    original_v4 = load(packet / "v4/checked/launches.json")
    result = {"scope": "Focused fresh Lean execution with authenticated original macOS ancillary receipts; no proof generation",
              "sourceRevision": build["revision"], "toolchain": build["toolchain"],
              "retained": {"legacy": original_legacy["executable"], "v4": fields(original_v4, "arch", "executables")},
              "primitive": dict(os=primitive["os"], arch=primitive["arch"], elapsedNs=primitive["elapsedNs"],
                                verdicts={name: valid for name, _, valid in cases}),
              "linuxComparisons": {}}
    for lane in ("legacy", "modern"):
        native, provenance, negative = linux_compare(packet, lane, targets)
        result["linuxComparisons"][lane] = provenance
        result[lane] = check_history(packet, lane, targets, dependencies(packet, lane), states,
                                     runtime["actor"], native, negative, provider_paths)
    return result


def prepare_capture(options):
    packet = options.packet
    packet.mkdir(parents=True, exist_ok=False)
    originals(packet, options.inputs)
    shutil.copyfile(options.build, packet / "build.json")
    (packet / "tools").mkdir()
    for name in TOOLS:
        shutil.copyfile(Path(__file__).with_name(name), packet / "tools" / name)
    client = packet / "tools/JoinSplitLocal.lean"
    argv = {name: str(getattr(options, name)) for name in ("actor", "sha", "blake", "note", "lake")}
    runtime = {name: identity(Path(path)) for name, path in argv.items()}
    build = load(packet / "build.json")
    exact([build["target"], build["sha256"]], ["redjubjub_history", runtime["actor"]["sha256"]],
          "linked executable differs from coherent-cut build")
    write(packet / "runtime.json", [dict(actor=runtime["actor"], lake=runtime["lake"],
                                         providers={name: runtime[name] for name in ("sha", "blake", "note")})])
    targets = plans(packet)
    cases = primitive_cases(packet, targets)
    run(packet / "primitive", [argv["lake"], "--offline", "env", "lean", "--run", str(client)],
        (dict(id=name, **value) for name, value, _ in cases), options.project, dependencies(packet, "primitive"))
    return targets, argv


def capture_history(options, name, targets, argv):
    packet = options.packet
    source = getattr(options, f"linux_{name}")
    if source is not None:
        dest = packet / "linux" / name
        dest.mkdir(parents=True)
        for artifact in ("launch.json", "stdin.jsonl", "stdout.jsonl", "stderr"):
            shutil.copyfile(source / artifact, dest / artifact)
    native, _, negative = linux_compare(packet, name, targets)
    mode = "compare" if name == "legacy" else "local"
    command = [argv["actor"], argv["sha"], argv["blake"], "--local-sprout", str(packet / INITIALIZE[name]),
               "--note-tree", argv["note"], f"--{mode}-joinsplit-signature", name]
    run(packet / name, command, frames(packet, name, native, negative), options.project, dependencies(packet, name))


def capture(options):
    targets, argv = prepare_capture(options)
    for name in ("legacy", "modern"):
        capture_history(options, name, targets, argv)
    return check(options.packet)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest="mode", required=True)
    live = sub.add_parser("capture", help="run the linked coherent-cut CLI on authenticated fixture inputs")
    offline = sub.add_parser("read", help="read exact associated observations without a checkout or executables")
    for parser in (live, offline):
        parser.add_argument("packet", type=lambda path: Path(path).resolve())
    for name in ("inputs", "build", "actor", "sha", "blake", "note", "lake"):
        live.add_argument("--" + name, type=lambda path: Path(path).absolute(), required=True)
    live.add_argument("--project", type=lambda path: Path(path).absolute(), required=True,
                      help="Lean root of the linked coherent checkout")
    for name in ("legacy", "modern"):
        live.add_argument("--linux-" + name, type=lambda path: Path(path).resolve(strict=True),
                          help=f"Linux {name} compare-signatures exchange (raw streams plus launch.json)")
    options = cli.parse_args()
    print(wire(capture(options) if options.mode == "capture" else check(options.packet)).decode(), end="")


if __name__ == "__main__":
    main()
