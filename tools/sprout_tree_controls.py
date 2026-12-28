#!/usr/bin/env python3
"""Read an independently relocated packet and challenge its semantic reader."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from sprout_tree_history import equal, identity, read_json, wire
from sprout_tree_read import inventory
from sprout_tree_cases import require


def replace_line(path, alter):
    stream = path.read_bytes().splitlines(keepends=True)
    count = 0
    for index, line in enumerate(stream):
        item = json.loads(line)
        if alter(item):
            stream[index] = wire(item)
            count += 1
    require(count == 1, "control did not alter exactly one observation")
    with path.open("wb") as out:
        out.writelines(stream)


def substitute(item):
    found = item.get("receipts", [])
    if len(found) != 1:
        return False
    receipt = found[0]
    trace = receipt["anchorTrace"]
    if receipt["job"]["kind"] != 8 or len(trace) != 7:
        return False
    old, source = trace[-1], trace[0]
    trace[-1] = {**source, "txIndex": old["txIndex"], "joinSplitIndex": old["joinSplitIndex"]}
    return True


def contradict(item):
    if item.get("request", {}).get("id") != "original-106":
        return False
    completion = item["sproutCompletion"]
    last = completion["trace"][-1]
    require(completion["root"] != last["outputRoot"], "H106 does not distinguish its roots")
    completion.update(root=last["outputRoot"], frontier=last["outputFrontier"])
    return True


def contradict_balance(item):
    if item.get("request", {}).get("id") != "original-106":
        return False
    state = item["fullInstalled"]["snapshot"][0]["state"]
    require(state["sproutValueBalance"] == 999990000, "wrong H106 balance baseline")
    state["sproutValueBalance"] += 1
    return True


def contradict_work(item):
    if item.get("status") != "ok" or item.get("height") != 107:
        return False
    state = item["state"]["snapshot"][0]["state"]
    require(state["chainWork"] == "1851", "wrong healthy H107 chain work baseline")
    state["chainWork"] = "1850"
    return True


def contradict_stream(root: Path, stream: str, alter) -> None:
    path = root / stream
    replace_line(path, alter)
    launch = path.parent / "launch.json"
    record = read_json(launch)
    record["streams"][path.name] = identity(path)
    launch.write_bytes(wire(record))


def controls(root: Path, seal: str, output: Path) -> None:
    output.mkdir()

    def run(case, path, selected, failure=None):
        argv = [sys.executable, "-I", "-S", "-B", str(path / "tools/sprout_tree_bootstrap.py"), str(path), "--seal", selected]
        process = subprocess.run(argv, capture_output=True, timeout=30, cwd=path.parent, env={"PATH": "", "LC_ALL": "C"}, check=False)
        folder = output / case
        folder.mkdir()
        (folder / "stdout").write_bytes(process.stdout)
        (folder / "stderr").write_bytes(process.stderr)
        (folder / "run.json").write_bytes(wire({"argv": argv, "exit": process.returncode, "seal": selected,
                                              "changedManifest": selected != seal, "expectedRefusal": failure}))
        if failure is None:
            require(process.returncode == 0, "relocated unchanged positive failed: " + process.stderr.decode())
        else:
            require(process.returncode != 0 and failure in process.stderr.decode(),
                    case + ": control survived or reached the wrong check: " + process.stderr.decode())

    def challenge(case, mutate, reason):
        with tempfile.TemporaryDirectory(prefix="sprout-qualification-control-") as temp:
            detached = Path(temp) / "packet"
            shutil.copytree(root, detached)
            manifest = detached / "manifest.json"
            original = read_json(manifest)
            mutate(detached)
            manifest.write_bytes(wire({**original, "files": inventory(detached)}))
            selected = identity(manifest)["sha256"]
            require(selected != seal, case + ": normalized seal did not change")
            run(case, detached, selected, reason)

    equal(identity(root / "manifest.json")["sha256"], seal, "unexpected control source")
    with tempfile.TemporaryDirectory(prefix="sprout-qualification-positive-") as temp:
        detached = Path(temp) / "packet"
        shutil.copytree(root, detached)
        run("relocated-positive", detached, seal)
    challenge("missing-role", lambda p: (p / "zebra/stdout.jsonl").unlink(), "zebra/stdout.jsonl")

    def stale(p):
        path = p / "history/actor-source/lean/Zcash/Pools/Sprout/NoteTree/Codec.lean"
        path.write_bytes(path.read_bytes() + b"\n")

    challenge("stale-source", stale, "measured actor source changed: lean/Zcash/Pools/Sprout/NoteTree/Codec.lean")
    challenge("equal-count-substitution", lambda p: replace_line(p / "zebra/stdout.jsonl", substitute),
              "branch-global-separated: semantic disagreement kind 8")

    joint, retained = "history/joint/stdout", "history/retained/stdout"
    challenge("contradictory-installed-result", lambda p: contradict_stream(p, joint, contradict),
              "original-106: independently computed local completion")
    challenge("contradictory-installed-balance", lambda p: contradict_stream(p, joint, contradict_balance),
              "original-106 installed: Sprout value balance from original JoinSplits")
    challenge("contradictory-retained-work", lambda p: contradict_stream(p, retained, contradict_work),
              "healthy retained replacement: common full historical and modern state")
    if read_json(root / "manifest.json")["schema"] == "sprout-tree-qualification/2":
        def false_comparator_success(p):
            path = p / "lean-no-work/stdout"
            launch = path.parent / "launch.json"
            record = read_json(launch)
            result = read_json(path)
            equal(result["comparisons"][-1], "sprout-current-comparison", "wrong no-work echo baseline")
            result["comparisons"][-1] = "ok"
            path.write_bytes(wire(result))
            record["outputs"]["stdout"] = identity(path)["sha256"]
            launch.write_bytes(wire(record))
        challenge("contradictory-no-work-echo", false_comparator_success,
                  "Lean no-work writer comparison or exact cache preservation differs")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("seal")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    controls(args.root.resolve(), args.seal, args.output.resolve())


if __name__ == "__main__":
    main()
