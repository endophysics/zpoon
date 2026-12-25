#!/usr/bin/env python3
"""Stage, execute, and verify causal historical RedPallas evidence."""

import argparse
from contextlib import ExitStack
from copy import deepcopy
import json
from os import link
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from history_reader import ARTIFACTS, COMMANDS, LIMITS, PROGRAMS, REPORT, reconsume, verify
from history_plan import SWAP, attempts, audit_signature_equations, native_schedule, variants
from history_source import (LAST, SOURCE_FILES, coverage, frame, identity, load, provenance, require, stage, wire)
from history_cases import CampaignError
from history_qualification import Child
from orchard_action_reference import ReferenceError


def command(actor, programs):
    return [str(programs.get(arg, arg)) for arg in COMMANDS[actor]]


def run_capture(output, programs, actor, plan, timeout):
    request_path = output / f"{actor}.stdin.raw"
    with request_path.open("wb") as request:
        for attempt in plan:
            request.write(wire(attempt.message))
    with (request_path.open("rb") as sent, (output / f"{actor}.stdout.raw").open("wb") as received,
          (output / f"{actor}.stderr.raw").open("wb") as diagnostics):
        completed = subprocess.run(command(actor, programs), cwd=output, stdin=sent, stdout=received,
                                   stderr=diagnostics, timeout=timeout, check=False)
    require(completed.returncode == 0, f"{actor} exited {completed.returncode}; see {actor}.stderr.raw")


def run(args, output):
    require(not (output / REPORT).exists(), "sealed report already exists; use a new staged output")
    history = load(output)
    items = variants(history)
    audit_signature_equations(history, items)
    programs = {name: getattr(args, name).resolve(strict=True) for name in PROGRAMS}
    program_ids = {name: identity(path) for name, path in programs.items()}
    with ExitStack() as stack:
        native = Child(stack, output, "items", command("native", programs), output, args.native_timeout)
        observed = native_schedule(lambda request: frame(native.exchange(wire(request))[0]), history, items)
        native.finish()
    run_capture(output, programs, "default", attempts(history, items, observed, local=False), args.probe_timeout)
    run_capture(output, programs, "local", attempts(history, items, observed, local=True), args.probe_timeout)
    files = {name: identity(output / name) for name in ARTIFACTS}
    require(all(files[name]["bytes"] == 0 for name in files if name.endswith(".stderr.raw")),
            "capture emitted diagnostics; inspect *.stderr.raw")
    result = reconsume(output, history)
    report = {"schemaVersion": 1, "provenance": provenance(), "programs": program_ids, "commands": COMMANDS,
              "artifacts": files, "limits": LIMITS, "outcomes": result}
    (output / REPORT).write_bytes(wire(report))
    return result


def plan(output):
    history = load(output)
    items = variants(history)
    return {"through": LAST, "sourceCoverage": coverage(history),
            "nativeCandidates": [{"id": case.label, "height": case.height,
                                  "actionItems": len(case.bundles), "invalidSites": case.invalid}
                                 for case in items]}


def attack(output):
    """Repair the manifests of altered artifacts, then call the ordinary reader."""
    verify(output)
    original = frame((output / REPORT).read_bytes())
    rejected = []

    def challenge(label, transforms, change_report, reason):
        with TemporaryDirectory(prefix="history-reader-", dir=output.parent) as temp:
            shadow = Path(temp)
            report = deepcopy(original)
            for name in (*SOURCE_FILES, *ARTIFACTS):
                if name in transforms:
                    transforms[name](output / name, shadow / name)
                    report["artifacts"][name] = identity(shadow / name)
                else:
                    link(output / name, shadow / name)
            change_report(report)
            (shadow / REPORT).write_bytes(wire(report))
            try:
                verify(shadow)
            except CampaignError as exc:
                require(reason in str(exc), f"{label}: wrong semantic boundary ({exc})")
                rejected.append({"case": label, "refusal": str(exc)})
            else:
                raise CampaignError(f"reader accepted resealed attack: {label}")

    # Remove the final queried family (project and all its execute requests)
    # in both directions. Keep close, so the log still looks wire-complete.
    with (output / "items.stdin.raw").open("rb") as stream:
        native_requests = [frame(line) for line in stream]
    last_project = max(i for i, request in enumerate(native_requests) if request["command"] == "project")
    omitted = range(last_project, len(native_requests) - 1)

    def omit(source, destination):
        with source.open("rb") as incoming, destination.open("wb") as outgoing:
            for i, line in enumerate(incoming):
                if i not in omitted:
                    outgoing.write(line)

    challenge("omit-native-negative-family", {"items.stdin.raw": omit, "items.stdout.raw": omit},
              lambda report: report["outcomes"]["nativeItems"].pop(), "native schedule exchange")

    def substitute(source, destination):
        changed = 0
        with source.open("rb") as incoming, destination.open("wb") as outgoing:
            for line in incoming:
                # This marker locates the attack target only; the reader
                # independently validates the decoded original and every row.
                if b'"original-413"' in line:
                    row = frame(line)
                    if row.get("request", {}).get("id") == "original-413":
                        left, right = row["redPallas"]
                        right["actionAuthorization"] = left["actionAuthorization"]
                        line = wire(row)
                        changed += 1
                outgoing.write(line)
        require(changed == 1, "reader substitution did not target exactly one successful row")

    challenge("substitute-equal-size-authorization", {"local.stdout.raw": substitute}, lambda _report: None,
              "local original-413: exact signature inventory/readback")
    def omit_outcome(report):
        local = report["outcomes"]["local"]
        local["witnesses"] = [row for row in local["witnesses"] if row["id"] != SWAP]

    challenge("omit-refusal-outcome", {}, omit_outcome, "omitted or substituted historical outcome inventory")
    return {"pristine": "verified", "resealedAttacksRejected": rejected}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    staging = commands.add_parser("stage", help="pin and slice the issued causal history inputs")
    staging.add_argument("--issued", type=Path, required=True)
    staging.add_argument("--pins", type=Path, required=True)
    commands.add_parser("plan", help="rederive the scoped original and changed input matrix")
    execution = commands.add_parser("run", help="capture fresh native, default and opt-in actors")
    for name in PROGRAMS:
        execution.add_argument(f"--{name}", type=Path, required=True)
    execution.add_argument("--native-timeout", type=float, default=120.0)
    execution.add_argument("--probe-timeout", type=float, default=600.0)
    commands.add_parser("verify", help="reconsume a captured directory without binaries or original paths")
    commands.add_parser("challenge-reader", help="test the reader against resealed semantic attacks")
    for subcommand in commands.choices.values():
        subcommand.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    try:
        if args.mode == "stage":
            result = stage(args.issued.resolve(strict=True), args.pins.resolve(strict=True), output)
        elif args.mode == "plan":
            result = plan(output)
        elif args.mode == "run":
            require(args.native_timeout > 0 and args.probe_timeout > 0, "timeouts must be positive")
            result = run(args, output)
        elif args.mode == "verify":
            result = verify(output)
        else:
            result = attack(output)
    except (CampaignError, ReferenceError, OSError, subprocess.SubprocessError, KeyError, TypeError, ValueError) as exc:
        parser.exit(1, f"history: {exc}\n")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
