#!/usr/bin/env python3
"""Replay only the selected accepted Action leaves and functional controls."""

import argparse
import os
import shutil
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
from campaign import (CONTROLS, EXECUTABLE_ROLES, HISTORICAL, HISTORICAL_ROOT_FILES, PREFIX, SPLIT, campaign_records,
                      campaign_result, control_request, decode, encode, event, historical_context,
                      historical_execute, historical_job, historical_project, read_json, require, sha,
                      write_json)


def execute(command, requests, case, label, captured=False, test_control=None):
    env = dict(os.environ, RAYON_NUM_THREADS="3")
    for key in ("ZPOON_NATIVE_CAPTURE", "ZPOON_NATIVE_CONTROL"):
        env.pop(key, None)
    if captured:
        env["ZPOON_NATIVE_CAPTURE"] = "1"
    if test_control is not None:
        env["ZPOON_NATIVE_CONTROL"] = test_control
    source = b"".join(map(encode, requests))
    res = subprocess.run(command, input=source, capture_output=True, timeout=30, env=env)
    (case / f"{label}.request.jsonl").write_bytes(source)
    (case / f"{label}.reply.jsonl").write_bytes(res.stdout)
    (case / f"{label}.stderr").write_bytes(res.stderr)
    require(res.returncode == 0, f"{case.name}: worker failed; see {label}.stderr")
    events = [decode(line[len(PREFIX):]) for line in res.stderr.splitlines() if line.startswith(PREFIX)]
    if captured:
        (case / f"{label}.boundary.jsonl").write_bytes(b"".join(map(encode, events)))
    replies = list(map(decode, res.stdout.splitlines()))
    require(len(replies) == len(requests), f"{case.name}: incomplete worker replies")
    return replies, events


def historical(args, out):
    for name in HISTORICAL_ROOT_FILES:
        shutil.copyfile(args.corpus / name, out / f"historical-{name}")
    shutil.copyfile(args.profile, out / "historical-profile.json")
    shutil.copyfile(args.historical_acceptance, out / "historical-acceptance.json")
    profile_sha, index, negatives = historical_context(out)
    command_args = ["--primitives", "--profile", args.profile, "--prefix-index", args.corpus / "prefix.index.jsonl"]
    release = [args.historical_original, *command_args]
    capture = [args.historical_capture, *command_args]
    for name, spec in HISTORICAL.items():
        entry = negatives[name] if spec.corpus_control else index[spec.height]
        raw = (args.corpus / entry["path"]).read_bytes()
        if spec.stage == "signature":
            raw = raw[:binding_end - 64] + bytes(64) + raw[binding_end:]
        case = out / name
        case.mkdir()
        (case / "block.raw").write_bytes(raw)
        project = historical_project(raw)
        [projection], _ = execute(release, [project], case, "projection")
        requests = [project]
        if spec.stage != "parse":
            require(projection["outcome"] == "ok", f"{name}: expected historical projection before dispatch")
            requests.append(historical_execute(historical_job(spec, projection["block"], profile_sha)))
            execute(release, requests, case, "unmodified")
        _, events = execute(capture, requests, case, "captured", True)
        if name == "h424-v6-ironwood-one":
            binding_end = event(events, "occurrence")["bundle"][1]
        elif name == "h420-ironwood-one-coinbase":
            one = event(events, "proof")
    return one


def split(args, out):
    worker = args.worker_artifacts
    requests = {}
    for name, spec in SPLIT.items():
        case = out / name
        case.mkdir()
        for source, dest in [
            (worker / "Campaign" / f"{spec.campaign}.json", "acceptance.json"),
            (worker / "Campaign" / f"{spec.campaign}.request.json", "acceptance.request.json"),
            (worker / "MixedFixtures" / f"{spec.block}.raw", "block.raw"),
        ]:
            shutil.copyfile(source, case / dest)
        attempt, = read_json(case / "acceptance.json")["attempts"]
        occurrence, = [leaf for leaf in attempt["shielded"] if leaf["request"]["pool"] in ("orchard", "ironwood")]
        request = occurrence["request"]
        execute([args.v7_original], [request], case, "unmodified")
        execute([args.v7_capture], [request], case, "captured", True)
        requests[name] = request
    return requests


def controls(args, out, baseline, other, one):
    for name, spec in CONTROLS.items():
        request = control_request(name, baseline, other, one)
        case = out / name
        case.mkdir()
        if spec.instrumentation is None:
            execute([args.v7_original], [request], case, "unmodified")
        exe = args.v7_control if spec.instrumentation else args.v7_capture
        execute([exe], [request], case, "captured", True, spec.instrumentation)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for option in ("worker-artifacts", "corpus", "profile", "historical-acceptance", "historical-original", "historical-capture",
                   "v7-original", "v7-capture", "v7-control", "output"):
        p.add_argument("--" + option, required=True, type=lambda s: Path(s).resolve())
    args = p.parse_args()
    out = args.output
    out.mkdir()
    one = historical(args, out)
    requests = split(args, out)
    controls(args, out, requests["v7-h601-ironwood"], requests["v7-h602-ironwood-disabled-spends"]["bundle"], one)
    identities = {}
    for role in EXECUTABLE_ROLES:
        exe = getattr(args, role)
        identities[role] = {"sha256": sha(exe.read_bytes()),
                            "file": subprocess.check_output(["file", "-b", exe], text=True).strip()}
    write_json(out / "executables.json", identities)
    campaign_records(out, produce=True)
    write_json(out / "result.json", campaign_result())


if __name__ == "__main__":
    main()
