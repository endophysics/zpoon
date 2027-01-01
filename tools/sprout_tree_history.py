#!/usr/bin/env python3
"""One combined changed-actor execution, reusing explicitly pinned prior receipts."""
from __future__ import annotations

from copy import deepcopy
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import shutil
import subprocess

from branch_sessions import BranchRows, legacy_fixture_rows
from historical_reports import REPORT_FIELDS
from report_transport import wire_equal
from sprout_tree_cases import require
from sprout_tree_reference import Frontier, construct, original

ORIGIN_STDIN = "5de87b22621824ce85a4d8008512dad34c53465a2d318b5fcd683e2c25b70ab0"
ORIGIN_STDOUT = "c44923cddd5bd0691b28ae3ebb51f1f51cef18447fe929855aa9e1ac772186f0"
PROFILE = "f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e"
ORIGINAL_ACTOR_SOURCE = "efb2352d302fdd790ce6655b9494d5f99e19fc38"
FULL_STATE = ("snapshot", "modern", "nsmRaw", "saplingActive")
MODE = "local"
AUDIT = "101,106,108"
POISON_CURRENT = "h106-last-interstitial-as-global"
POISON_TRACE = "h106-independent-output-frontier"
PURE = {"status": "ok", "completionEqual": True, "stateEqual": True, "headerEqual": True}


def wire(obj: object) -> bytes:
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def read_json(path: Path):
    return json.loads(path.read_bytes())


def identity(path: Path) -> dict:
    from hashlib import file_digest
    with path.open("rb") as stream:
        return {"sha256": file_digest(stream, "sha256").hexdigest(), "bytes": stream.tell()}


def rows(path: Path) -> list[dict]:
    with path.open("rb") as source:
        return [json.loads(line) for line in source]


def select(row: dict, keys) -> dict:
    return {key: row[key] for key in keys}


def equal(actual, expected, label: str) -> None:
    require(wire_equal(actual, expected), label)


def archive_reader(root: Path):
    path = root / "prior/history.py"
    spec = spec_from_file_location("prior_combined_history", path)
    require(spec is not None and spec.loader is not None, "missing prior readback implementation")
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def copy_origins(origin: Path, root: Path) -> None:
    prior = root / "prior"
    prior.mkdir(parents=True)
    for name in ("history.py", "actors.json", "deployment.json", "manifest.json", "initialize.jsonl", "genesis.raw"):
        shutil.copyfile(origin / name, prior / name)
    for name in ("stdin", "stdout", "stderr", "calls", "launch.json"):
        shutil.copyfile(origin / "joint" / name, prior / ("joint." + name))
    # The current material includes older source/worker origins, not only the wrapper's identity.
    old = prior / "source-observations"
    old.mkdir()
    for name in ("joint.launch.json", "native-source-closure.json", "native-compiler.json",
                 "hash-backends.json", "hash-build-inputs.json"):
        shutil.copyfile(origin / "prior" / name, old / name)


def origins(root: Path) -> tuple[dict, list[dict], dict[str, dict]]:
    prior = root / "prior"
    launch = read_json(prior / "joint.launch.json")
    equal(identity(prior / "deployment.json"), launch["deployment"], "prior deployment identity")
    for stream in ("stdin", "stdout", "stderr", "calls"):
        equal(identity(prior / ("joint." + stream)), launch["streams"][stream], "prior full stream: " + stream)
    require(launch["streams"]["stdin"]["sha256"] == ORIGIN_STDIN
            and launch["streams"]["stdout"]["sha256"] == ORIGIN_STDOUT, "stale prior history streams")
    require(launch["exit"] == 0, "prior joint actor did not finish")
    [init] = rows(prior / "initialize.jsonl")
    genesis = original((prior / "genesis.raw").read_bytes())
    require(init["profileSha256"] == PROFILE and genesis["blockHash"] == init["block"]["hash"],
            "prior initialization/genesis original differs")
    require(not genesis["leaves"], "unexpected genesis JoinSplit")
    frames = rows(prior / "joint.stdin")
    prior_rows = rows(prior / "joint.stdout")
    require(len(prior_rows) == len(frames) + 1 and len(frames) == 111, "prior bounded history schedule differs")
    for item, observed in zip(frames, prior_rows[1:], strict=True):
        equal(item["request"], observed["request"], "prior raw request/response association")
    return prior_rows[0], frames, {row["request"]["id"]: row for row in prior_rows[1:]}


def swapped(frame: dict, *, trace: bool) -> dict:
    modified = deepcopy(frame)
    receipts = modified["finalize"]["receipts"]
    [append] = [row for row in receipts if row["job"]["kind"] == 4]
    [trace_receipt] = [row for row in receipts if row["job"]["kind"] == 8]
    row = trace_receipt["anchorTrace"][-1]
    require(append["sproutRoot"] != row["outputRoot"] and append["sproutFrontier"] != row["outputFrontier"],
            "genuine H106 does not distinguish global from interstitial")
    if trace:
        row["outputFrontier"] = append["sproutFrontier"]
    else:
        append["sproutRoot"], append["sproutFrontier"] = row["outputRoot"], row["outputFrontier"]
    return modified


def schedule(frames: list[dict]) -> tuple[list[dict], list[dict]]:
    positives = {row["request"]["id"]: row for row in frames if row["request"]["id"].startswith("original-")}
    equal(list(positives), [f"original-{i}" for i in range(1, 109)], "wrong original history inventory")
    h106 = positives["original-106"]
    joint = []
    for frame in frames:
        if frame is h106:
            for label, trace in ((POISON_CURRENT, False), (POISON_TRACE, True)):
                variant = swapped(frame, trace=trace)
                variant["request"]["id"] = label
                joint.append(variant)
        joint.append(deepcopy(frame))
    for n, frame in enumerate(joint, 1):
        frame["request"]["job"] = n
    # The branch accepts the originals through H106. The failed switch works
    # from H104, completes the genuine speculative H105, then disagrees late
    # on H106. The successful retry publishes through H107, before this
    # retained actor would require the NU5 native Orchard note-tree backend.
    block = lambda h: positives[f"original-{h}"]
    retained = [dict(op="advance", generation=h-1, observe=h in (101, 105, 106), blocks=[block(h)])
                for h in range(1, 107)]
    retained.extend([
        dict(op="switch", generation=106, observe=True, undo=[106, 105], blocks=[block(105), swapped(h106, trace=False)]),
        dict(op="switch", generation=108, observe=True, undo=[106, 105], blocks=[block(h) for h in range(105, 108)]),
    ])
    return joint, retained


def session(root: Path, lane: str, actor: Path, sha: Path, deployment: Path, schedule_: list[dict]) -> None:
    folder = root / lane
    folder.mkdir()
    inputs = folder / "stdin"
    with inputs.open("xb") as stream:
        for frame in schedule_:
            stream.write(wire(frame))
    old = archive_reader(root)
    provider = {}
    for name, script in old.MONITORS.items():
        path = root / name
        if path.exists():
            equal(path.read_text(), script, "unmatched supplied monitor")
        else:
            path.write_text(script)
            path.chmod(0o755)
        provider[name] = str(path)
    init, genesis = (str(root / "prior" / name) for name in ("initialize.jsonl", "genesis.raw"))
    default_args = [str(actor), provider["sha-monitor"], provider["blake-monitor"]]
    if lane == "joint":
        argv = [*default_args, "--local-redjubjub", "--sinsemilla-history", "--concrete-sha-history", "--local-pedersen",
                "--local-recovery", "--local-script", "--local-sprout", init, "--note-tree", provider["native-monitor"],
                "--local-equihash", genesis, "--blake-audit", AUDIT]
    else:
        argv = [*default_args, provider["native-monitor"], init, "local", "--local-sprout", "--local-recovery",
                "--local-script", "--local-equihash", genesis]
    calls = folder / "calls"
    calls.touch(exist_ok=False)
    env = {"LC_ALL": "C", "TZ": "UTC", "LEAN_NUM_THREADS": "2", "HISTORY_LANE": lane,
           "HISTORY_CALLS": str(calls), "HISTORY_SHA": str(sha)}
    with inputs.open("rb") as in_, (folder / "stdout").open("xb") as out, (folder / "stderr").open("xb") as err:
        completed = subprocess.run(argv, stdin=in_, stdout=out, stderr=err, env={**os.environ, **env}, timeout=600, check=False)
    (folder / "launch.json").write_bytes(wire({"argv": argv, "exit": completed.returncode, "cwd": str(Path.cwd()),
        "environment": env, "actor": identity(actor), "legacySha": identity(sha), "deployment": identity(deployment),
        "streams": {name: identity(folder / name) for name in ("stdin", "stdout", "stderr", "calls")}}))
    require(completed.returncode == 0, lane + ": worker failed")


def snapshot_entries(snapshot: dict, component: str):
    return (entry for page in snapshot["snapshot"] if page.get("component") == component for entry in page["entries"])


def retained_snapshot(snapshot: dict, expected: dict, anchors: dict, nullifiers: set, balance: int,
                      label: str, *, retained: bool = False) -> None:
    head = snapshot["snapshot"][0]["state"]
    equal({"root": head["sproutRoot"], "frontier": head["sproutFrontier"], "leafCount": head["sproutLeafCount"]},
          expected, label + ": installed global Sprout tree")
    equal(head["sproutValueBalance"], balance, label + ": Sprout value balance from original JoinSplits")
    values = list(snapshot_entries(snapshot, "sproutAnchors"))
    fetched = {row["root"]: row for row in values}
    require(len(fetched) == len(values), label + ": duplicate published Sprout key")
    equal(fetched, anchors, label + ": retained anchors, no interstitial leakage")
    equal(sorted(snapshot_entries(snapshot, "sproutNullifiers")), sorted(nullifiers),
          label + ": global ordered nullifier membership")
    if retained:
        equal(snapshot["maps"]["sproutAnchors"], sorted([root, tree] for root, tree in anchors.items()),
              label + ": retained keyed Sprout payload")
        equal(snapshot["maps"]["sproutNullifiers"], sorted([nullifier, nullifier] for nullifier in nullifiers),
              label + ": retained keyed Sprout nullifiers")


def compact_snapshot(snapshot: dict) -> dict:
    head = snapshot["snapshot"][0]["state"]
    history = head["history"]
    return {**select(head, ("height", "profileSha256", "saplingValueBalance", "tip")),
            "profile": head["profileId"], "historyBranch": history["branchId"] if history else None,
            "historyLeaves": history["leafCount"] if history else None, "historyRoot": history["root"] if history else None,
            "saplingTree": {"active": snapshot["saplingActive"], "root": head["saplingRoot"],
                            "frontier": head["saplingFrontier"], "leafCount": head["saplingLeafCount"]}}


def check_retained_extras(snapshot: dict, init: dict, label: str) -> None:
    head = snapshot["snapshot"][0]["state"]
    equal(snapshot["profile"], select(init, ("consensus", "profileId", "profileSha256", "zebraCompatible")),
          label + ": original profile")
    work = snapshot["headerWork"]
    equal([len(work), str(sum(work))], [head["height"] + 1, head["chainWork"]], label + ": retained header work")
    maps = snapshot["maps"]
    equal(maps["prefix"], [[row["height"], row] for row in snapshot_entries(snapshot, "prefix")],
          label + ": retained keyed prefix")
    equal(maps["utxos"], [[[row["hash"], row["index"]], row] for row in snapshot_entries(snapshot, "utxos")],
          label + ": retained keyed UTXOs")
    for role in ("saplingAnchors", "saplingNullifiers"):
        equal(maps[role], [[value, value] for value in snapshot_entries(snapshot, role)], label + ": retained keyed " + role)
    modern = snapshot["modern"]
    for role, count in modern["counts"].items():
        entries = [[pair["key"], pair["value"]] for page in modern["pages"] if page["component"] == role
                   for pair in page["entries"]]
        equal([maps[role], len(entries)], [entries, count], label + ": retained keyed " + role)


def verify_launch(root: Path, lane: str, schedule_: list[dict], source_revision: str) -> None:
    folder = root / lane
    launch = read_json(folder / "launch.json")
    equal(launch["exit"], 0, lane + ": unsuccessful actor")
    for name in ("stdin", "stdout", "stderr", "calls"):
        equal(launch["streams"][name], identity(folder / name), lane + ": changed observed stream " + name)
    equal(rows(folder / "stdin"), schedule_, lane + ": changed scheduled cases")
    equal(launch["deployment"], identity(root / "deployment.json"), lane + ": stale actor deployment")
    deployment = read_json(root / "deployment.json")
    measured_path = root / "actor-build.json"
    equal(deployment["build"], identity(measured_path), lane + ": changed actor build evidence")
    measured = read_json(measured_path)
    equal(deployment["source"], measured["sourceRevision"], lane + ": actor revision does not match build")
    equal(deployment["source"], source_revision, lane + ": stale actor source")
    title = "redjubjub_history" if lane == "joint" else "pedersen_branch"
    equal(launch["actor"], deployment["actors"][title], lane + ": foreign current worker")
    equal(launch["actor"], measured["workers"][title]["binary"], lane + ": actor does not match measured build")
    sha = launch["environment"]["HISTORY_SHA"]
    equal(launch["legacySha"], deployment["legacySha"], lane + ": foreign supporting SHA worker")
    require(Path(sha).name == "sha256-batch" and Path(launch["argv"][0]).name == title, lane + ": wrong worker role")
    expected = (["sha-monitor", "blake-monitor", "--local-redjubjub", "--sinsemilla-history", "--concrete-sha-history",
                 "--local-pedersen", "--local-recovery", "--local-script", "--local-sprout", "initialize.jsonl", "--note-tree",
                 "native-monitor", "--local-equihash", "genesis.raw", "--blake-audit", AUDIT] if lane == "joint" else
                ["sha-monitor", "blake-monitor", "native-monitor", "initialize.jsonl", "local", "--local-sprout",
                 "--local-recovery", "--local-script", "--local-equihash", "genesis.raw"])
    equal([Path(arg).name for arg in launch["argv"][1:]], expected, lane + ": wrong invocation")
    calls = (folder / "calls").read_text().splitlines()
    require(not calls if lane == "joint" else bool(calls) and set(calls) == {"sha "}, lane + ": undeclared fallback")


def legacy_retained(path, plan):
    require(len(plan) <= 110, 'legacy Sprout fixture command limit')
    capture = legacy_fixture_rows(path, rows=len(plan) + 1, frame_bytes=4 * 1024**2, total_bytes=16 * 1024**2)
    require(len(capture) == len(plan) + 1, 'incomplete archived Sprout fixture')
    return capture


def verify(root: Path, *, source_revision: str = ORIGINAL_ACTOR_SOURCE,
           boundary_deployment: Path | None = None) -> dict:
    old = archive_reader(root)
    genesis, frames, before = origins(root)
    joint_plan, retained_plan = schedule(frames)
    for lane, plan in (("joint", joint_plan), ("retained", retained_plan)):
        verify_launch(root, lane, plan, source_revision)
    equal((root / "joint/stderr").read_bytes().hex(), "", "unexpected joint diagnostics")
    init, *joint = rows(root / "joint/stdout")
    equal(select(init, ("initialization", "installed", "modern")), select(genesis, ("initialization", "installed", "modern")),
          "changed joint genesis")
    modes = {**old.MODES, "auditHeights": [101, 106, 108], "sproutMode": MODE}
    equal(select(init, modes), modes, "missing combined local Sprout mode")
    state = Frontier().observe()
    anchors, nullifiers = {state["root"]: state}, set()
    [initialization] = rows(root / "prior/initialize.jsonl")
    balance = 0
    cuts = {0: (state, dict(anchors), set(nullifiers), balance)}
    full_by_height = {}

    def full_snapshot(snapshot, cut, compact, modern, label, prior=None):
        retained_snapshot(snapshot, *cut, label)
        equal([compact_snapshot(snapshot), snapshot["modern"]], [compact, modern], label + ": compact state projections")
        if prior is not None:
            equal(select(snapshot, FULL_STATE), select(prior, FULL_STATE), label + ": pinned prior full state")
        height = compact["height"]
        if height in full_by_height:
            equal(select(snapshot, FULL_STATE), select(full_by_height[height], FULL_STATE), label + ": overlapping joint full state")
        else:
            full_by_height[height] = snapshot

    by_height, previous_installed, previous_modern = {}, init["installed"], init["modern"]
    for frame, report in zip(joint_plan, joint, strict=True):
        label = frame["request"]["id"]
        equal(select(report, modes), modes, label + ": mode fallback")
        supplied = [row["job"] for row in frame["finalize"]["receipts"]]
        jobs = before[label]["preparedJobs"] if label == "h108-clean-negative" else supplied
        equal(supplied, jobs[:len(supplied)], label + ": not an exact native job prefix")
        equal(select(report, ("request", "receivedAt", "provider", "before", "equihashCheck", "preparedJobs")),
              {"request": frame["request"], "receivedAt": frame["receivedAt"], "provider": "lean-staged", "before": previous_installed,
               "equihashCheck": "ok", "preparedJobs": jobs}, label + ": source/job binding")
        has_full = label in {"original-101", "original-106", "original-108"} or not label.startswith("original-")
        equal([key in report for key in ("fullBefore", "fullInstalled")], [has_full, has_full],
              label + ": full state observation roster")
        if has_full:
            full_snapshot(report["fullBefore"], cuts[previous_installed["height"]], previous_installed, previous_modern,
                          label + " before", before.get(label, {}).get("fullBefore"))
        if not label.startswith("original-"):
            equal([report["installed"], report["modern"], report["fullBefore"], report["status"], report["retained"]],
                  [previous_installed, previous_modern, report["fullInstalled"], "refused", True], label + ": failed attempt published")
            require("sproutCompletion" not in report, label + ": refusal reported an accepted tree")
            if label in (POISON_CURRENT, POISON_TRACE):
                code = "sprout-current-comparison" if label == POISON_CURRENT else "sprout-trace-comparison"
                equal([report["kind"], report["code"], report["pureFinish"]], ["provider", code, {"status": "staged-refused"}],
                      label + ": did not reach actual late comparator")
            else:
                prev = before[label]
                equal(select(report, ("kind", "code", "detail")), select(prev, ("kind", "code", "detail")),
                      label + ": historical Script/late refusal changed")
            continue
        h = int(label.rsplit("-", 1)[1])
        expected = before[label]
        equal([report["status"], report["pureFinish"], report["scriptCheck"]["pure"], report["scriptCheck"]["staged"]],
              ["ok", PURE, "ok", "ok"], label + ": pure/staged actual completion")
        common = ("installed", "modern", "block", "occurrences", "scriptTrace", "saplingRecovered", "ironwoodRecovered", "equihashCheck")
        equal(select(report, common), select(expected, common), label + ": original effects or reached Script diverged")
        equal(report["scriptCheck"]["checked"], report["scriptTrace"], label + ": detached Script check")
        raw = bytes.fromhex(frame["request"]["sourceHex"])
        source = original(raw)
        equal([source["blockHash"], source["parentHash"], source["rawSha256"]],
              [report["block"]["hash"], previous_installed["tip"], report["block"]["rawSha256"]], label + ": original history identity")
        built = construct(source, state, list(anchors.values()), selection="replace")
        trace = [{k: v for k, v in row.items() if not k.endswith("LeafCount")} for row in built["trace"]]
        receipts = frame["finalize"]["receipts"]
        trees = [r for r in receipts if r["job"]["kind"] == 4]
        anchor_jobs = [r for r in receipts if r["job"]["kind"] == 8]
        require(len(trees) == 1 and len(anchor_jobs) == bool(trace), label + ": wrong prior native Sprout roles")
        equal([trees[0]["ok"], trees[0]["job"]["sproutFrontier"], trees[0]["sproutRoot"], trees[0]["sproutFrontier"]],
              [True, state["frontier"], built["global"]["root"], built["global"]["frontier"]], label + ": native append inputs/result differ")
        if trace:
            equal([anchor_jobs[0]["ok"], anchor_jobs[0]["anchorTrace"]], [True, trace], label + ": native trace differs")
        state = built["global"]
        anchors[state["root"]] = state
        for tx in source["transactions"]:
            for js in tx["splits"]:
                balance += js["vpubOld"] - js["vpubNew"]
                for n in js["nullifiers"]:
                    require(n not in nullifiers, label + ": Sprout freshness was rewound")
                    nullifiers.add(n)
        equal(report["sproutCompletion"], {**state, "trace": trace}, label + ": independently computed local completion")
        cuts[h] = (state, dict(anchors), set(nullifiers), balance)
        if has_full:
            full_snapshot(report["fullInstalled"], cuts[h], report["installed"], report["modern"],
                          label + " installed", expected.get("fullInstalled"))
        by_height[h] = report
        previous_installed, previous_modern = report["installed"], report["modern"]
    h101, h106, h108 = (by_height[h] for h in (101, 106, 108))
    hashed, verified = (event for event in old.authorized_events(h101["scriptTrace"]) if event["kind"] in {"hash", "verify"})
    equal([hashed["algorithm"], hashed["opcode"], verified["kind"], verified["opcode"], verified["result"]],
          ["hash160", 169, "verify", 172, True], "H101 actual original reached HASH160/CHECKSIG")
    old.signing(h101["scriptCheck"], verified["digest"], h101["request"]["job"])
    equal([len(h108[k]) for k in ("redJubjub", "redPallas", "saplingTreeTrace", "noteTreeTrace", "saplingRecoveryLocal", "recoveryKeysLocal")],
          [1, 1, 96, 64, 2, 5], "H108 actual local mode composition")
    require(all(row["match"] is True and row["local"] == row["supplied"] for row in h108["recoveryKeysLocal"]), "H108 local recovery differs")
    require(h106["sproutCompletion"]["root"] != h106["sproutCompletion"]["trace"][-1]["outputRoot"],
            "genuine H106 lost Sprout current/trace separation")

    def published(row, h, observed, label, *, common=None):
        snapshot = row["state"]
        retained_snapshot(snapshot, *cuts[h], label, retained=True)
        equal([compact_snapshot(snapshot), snapshot["modern"]], [observed["installed"], observed["modern"]],
              label + ": compact state projections")
        if common is not None:
            equal(select(snapshot, FULL_STATE), select(common, FULL_STATE), label + ": common full historical and modern state")
        check_retained_extras(snapshot, initialization, label)

    retained = (legacy_retained(root / "retained/stdout", retained_plan)
                if source_revision == ORIGINAL_ACTOR_SOURCE else BranchRows(root / "retained/stdout", retained_plan))
    start = retained[0]
    equal([start["height"], start["tip"], start["generation"], start["head"], start["occurrence"]],
          [0, init["installed"]["tip"], 0, None, None], "retained genesis")
    published(start, 0, init, "retained genesis")
    ordinary, failed, healthy = retained[1:-2], retained[-2], retained[-1]
    equal(len(ordinary), 106, "retained bounded acceptance inventory")

    def occurrence(row, frame, issued, label):
        request = frame["request"]
        equal([row["head"], row["occurrence"]],
              [issued, {"issued": issued, "receivedAt": frame["receivedAt"], "sourceHex": request["sourceHex"]}],
              label + ": retained original occurrence")

    for h, (row, plan) in enumerate(zip(ordinary, retained_plan[:106], strict=True), 1):
        equal([row["status"], row["height"], row["tip"], row["generation"], row["progress"], row["issued"]],
              ["ok", h, by_height[h]["installed"]["tip"], h, 1, []], f"retained H{h} original advance")
        if plan["observe"]:
            occurrence(row, plan["blocks"][0], h, f"retained H{h}")
            published(row, h, by_height[h], f"retained H{h}", common=full_by_height[h])
        else:
            equal([row["head"], row["occurrence"], row["state"]], [h, None, None], f"retained H{h}: compact observation")
    equal(select(failed, ("state", "height", "tip", "head", "occurrence")),
          select(ordinary[-1], ("state", "height", "tip", "head", "occurrence")), "failed switch changed retained state")
    equal([failed["status"], failed["code"], failed["progress"], failed["generation"], failed["issued"], failed["pending"]],
          ["refused", "sprout-current-comparison", 1, 108, [], None], "failed switch did not refuse after genuine speculative H105")
    equal([healthy["status"], healthy["code"], healthy["height"], healthy["tip"], healthy["progress"], healthy["generation"]],
          ["ok", "ok", 107, by_height[107]["installed"]["tip"], 3, 111], "healthy checked replacement not published")
    occurrence(healthy, retained_plan[-1]["blocks"][-1], 111, "healthy retained replacement")
    published(healthy, 107, by_height[107], "healthy retained replacement", common=h108["fullBefore"])
    diagnostics = rows(root / "retained/stderr")
    expected_heights = [*range(1, 107), 105, -106, 105, 106, 107]
    for h, report in zip(expected_heights, diagnostics, strict=True):
        equal([report["scriptMode"], report["sproutMode"], report["scriptTrace"], report["finished"]],
              ["combined", "local", by_height[abs(h)]["scriptTrace"], h > 0], f"retained original H{h} checked work")
        if h < 0:
            require("sproutCompletion" not in report, "failed speculative completion was advertised as accepted")
        else:
            equal(report["sproutCompletion"], by_height[h]["sproutCompletion"], f"retained original H{h} completion")
    by_id = {frame["request"]["id"]: frame for frame in frames}
    initial = root / "retained-nu5-provider-boundary"
    launch = read_json(initial / "launch.json")
    equal(launch["exit"], 0, "provider boundary actor process failed")
    for role in ("stdin", "stdout", "stderr", "calls"):
        equal(launch["streams"][role], identity(initial / role), "provider boundary stream changed: " + role)
    verified_launch = read_json(root / "retained/launch.json")
    equal([Path(arg).name for arg in launch["argv"]], [Path(arg).name for arg in verified_launch["argv"]],
          "provider boundary invocation differs")
    if boundary_deployment is None:
        equal(select(launch, ("actor", "legacySha", "argv", "deployment")),
              select(verified_launch, ("actor", "legacySha", "argv", "deployment")), "provider boundary used a foreign actor")
    else:
        original_deployment = read_json(boundary_deployment)
        equal([launch["deployment"], launch["actor"], launch["legacySha"], original_deployment["source"]],
              [identity(boundary_deployment), original_deployment["actors"]["pedersen_branch"],
               original_deployment["legacySha"], ORIGINAL_ACTOR_SOURCE], "foreign archived provider boundary producer")
        equal(verified_launch["legacySha"], original_deployment["legacySha"], "changed supporting SHA worker")
    longer = deepcopy(retained_plan)
    longer[-1]["blocks"].append(by_id["original-108"])
    equal(rows(initial / "stdin"), longer, "provider boundary differs from the original H108 attempt")
    calls = (initial / "calls").read_text().splitlines()
    require(calls.count("native --note-tree-lines") == 1 and set(calls) == {"sha ", "native --note-tree-lines"},
            "provider boundary must reach just the NU5 note-tree monitor in addition to legacy SHA")
    legacy_boundary = boundary_deployment is not None or source_revision == ORIGINAL_ACTOR_SOURCE
    observed = (legacy_retained(initial / "stdout", longer)
                if legacy_boundary else BranchRows(initial / "stdout", longer))
    for actual, expected in zip(observed[:-1], retained[:-1], strict=True):
        if legacy_boundary:
            expected = {k: v for k, v in expected.items() if k not in REPORT_FIELDS | {"stage"}}
        equal(actual, expected, "provider boundary changed the original retained prefix")
    provider = observed[-1]
    equal(select(provider, ("state", "height", "tip", "head", "occurrence")),
          select(failed, ("state", "height", "tip", "head", "occurrence")), "boundary refusal published a private branch")
    equal([provider["status"], provider["code"], provider["progress"], provider["generation"]],
          ["refused", "provider", 3, 112], "boundary refusal did not reach actual H108 native helper")
    return {"jointAccepted": 108, "jointRefused": 5, "retainedReplacementHeight": 107, "h106": h106["sproutCompletion"],
            "retainedH108": "blocked-at-note-tree-monitor", "h108HistoryLeaves": h108["installed"]["historyLeaves"],
            "scope": "fresh current actors; pinned prior native receipts"}


def main() -> None:
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--origin", type=Path)
    parser.add_argument("--joint", type=Path)
    parser.add_argument("--retained", type=Path)
    parser.add_argument("--sha", type=Path)
    parser.add_argument("--deployment", type=Path)
    parser.add_argument("--lane", choices=("joint", "retained"))
    args = parser.parse_args()
    root = args.root.resolve()
    if args.origin is not None:
        copy_origins(args.origin.resolve(), root)
    if args.lane:
        actor = getattr(args, args.lane).resolve(strict=True)
        sha = args.sha.resolve(strict=True)
        deployment = root / "deployment.json"
        if args.deployment is not None:
            data = args.deployment.read_bytes()
            if deployment.exists():
                equal(json.loads(data), read_json(deployment), "selected deployment changed between runs")
            else:
                deployment.write_bytes(data)
        _, frames, _ = origins(root)
        plans = dict(zip(("joint", "retained"), schedule(frames), strict=True))
        session(root, args.lane, actor, sha, deployment, plans[args.lane])
    elif args.origin is None:
        print(wire(verify(root)).decode(), end="")


if __name__ == "__main__":
    main()
