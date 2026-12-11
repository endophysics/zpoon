"""Exercise the actual note-tree transport with one deliberately bad reply."""
from __future__ import annotations

import json
import os
import shlex
import subprocess
import sys
from pathlib import Path

from historical_note_tree_reference import EMPTY_ROOT, Q, observe_native
from observations import identity
from offline_config import strict_json
from qualification import require, run_process

ECHO_FAULTS = {"job": 3, "round": 1, "candidate": "ab" * 32, "parent": "ab" * 32,
               "rawSha256": "ab" * 32, "pool": "orchard", "position": 0, "phase": "parent"}
FAULTS = {**dict.fromkeys(ECHO_FAULTS, "association"), "omit": "cardinality", "repeat": "cardinality",
          "duplicate-key": "malformedReply", "noncanonical": "malformedReply", "eof": "transportFailure",
          "exceptional": None}

# Frozen from the two independently cold original executions in the pinned
# linux-remediated capsule; the producing run also checks the live SDK.
REQUEST = {
    "parentFrontier": "00",
    "leaves": ["02" + "00" * 31, "00" * 32],
    "pool": "ironwood",
    "parentRoot": EMPTY_ROOT,
    "parentCount": 0,
}
EXPECTED = {
    "count": 2,
    "frontier": "010100000000000000020000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000",
    "position": 1,
    "root": "1b740e1adb9c1dbe58e28a6522d5d918dd31db21ffb4d293fe231366df2d461b",
}


def same_json(left, right):
    """Compare JSON values without Python's bool/int or int/float coercion."""
    return json.dumps(left, sort_keys=True, separators=(",", ":"), allow_nan=False) == \
        json.dumps(right, sort_keys=True, separators=(",", ":"), allow_nan=False)


def compact(row):
    return json.dumps(row, separators=(",", ":"), ensure_ascii=True)


def proxy():
    executable = os.environ["ZPOON_NOTE_FAULT_NATIVE"]
    fault = os.environ["ZPOON_NOTE_FAULT_CASE"]
    witness = Path(os.environ["ZPOON_NOTE_FAULT_WITNESS"])
    with witness.open("a", encoding="utf-8") as events:
        events.write(compact({"pid": os.getpid(), "event": "start"}) + "\n")
        events.flush()
        with subprocess.Popen([executable, "--note-tree-lines"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              text=True, encoding="ascii") as child:
            for line in sys.stdin:
                request, = json.loads(line)
                child.stdin.write(line)
                child.stdin.flush()
                reply = child.stdout.readline()
                if not reply:
                    raise RuntimeError("reference terminated before fault injection")
                if request["job"] == 1 and request["phase"] == "next" and request["level"] == 31:
                    events.write(compact({"pid": os.getpid(), "event": "injection", "fault": fault,
                                          "sent": request, "original": json.loads(reply)}) + "\n")
                    events.flush()
                    if fault == "eof":
                        sys.stdout.close()
                        break
                    row, = json.loads(reply)
                    if fault in ECHO_FAULTS:
                        row["request"][fault] = ECHO_FAULTS[fault]
                        reply = compact([row])
                    elif fault == "omit":
                        reply = "[]"
                    elif fault == "repeat":
                        reply = compact([row, row])
                    elif fault == "duplicate-key":
                        reply = reply.rstrip()[:-2] + ',"\\u0072esult":null}]'
                    else:
                        row["result"] = None if fault == "exceptional" else Q.to_bytes(32, "little").hex()
                        reply = compact([row])
                print(reply.rstrip("\n"), flush=True)
            child.stdin.close()
            if child.wait(timeout=5):
                raise RuntimeError("reference failed during a wire control")


def verify_exchange(fault, request, poisoned, healthy, events, expected, validate_trace) -> str:
    """Reconsume the late fault and its healthy retry without opening a native session."""
    diagnostic = FAULTS[fault]
    require(type(events) is list and len(events) == (2 if diagnostic is None else 3),
            f"{fault}: wrong witness event count")
    start, injection = events[:2]
    require(type(start) is dict and set(start) == {"pid", "event"} and
            start["event"] == "start" and type(start["pid"]) is int and start["pid"] > 0 and
            type(injection) is dict and set(injection) == {"pid", "event", "fault", "sent", "original"} and
            type(injection["pid"]) is int and injection["pid"] == start["pid"] and
            injection["event"] == "injection" and injection["fault"] == fault,
            f"{fault}: malformed injection witness")
    require(type(healthy) is dict and set(healthy) == {"result", "trace"} and
            same_json(healthy["result"], expected),
            f"{fault}: healthy follow-up did not match pinned tree")
    validate_trace(request, healthy["trace"], job=2, result=healthy["result"], label=f"{fault}: healthy")
    final = healthy["trace"][-1]
    sent = final["request"] | {"job": 1}
    original = [{"request": sent, "result": final["replies"][0]["result"]}]
    require(sent["phase"] == "next" and sent["level"] == 31 and sent["pool"] == "ironwood" and
            sent["position"] == 1 and same_json(injection["sent"], sent) and
            same_json(injection["original"], original),
            f"{fault}: injection differs from final healthy round")
    if diagnostic is None:
        require(type(poisoned) is dict and set(poisoned) == {"result", "trace"} and
                same_json(poisoned["result"], expected | {"root": "00" * 32}),
                "mathematical exception was not interpreted as node zero")
        validate_trace(request, poisoned["trace"], job=1, result=poisoned["result"],
                       label=f"{fault}: exceptional")
        require(same_json(poisoned["trace"][-1], {"request": sent, "replies": [{"request": sent, "result": None}]}),
                f"{fault}: exceptional reply is not at the injection occurrence")
        prefix = poisoned["trace"][:-1]
    else:
        restart = events[2]
        require(type(restart) is dict and set(restart) == {"pid", "event"} and
                restart["event"] == "start" and type(restart["pid"]) is int and
                restart["pid"] > 0 and restart["pid"] != start["pid"] and
                type(poisoned) is dict and set(poisoned) == {"error", "trace"} and
                poisoned["error"] == "Zcash.Validation.Historical.NoteTreeStaged.Error." + diagnostic,
                f"{fault}: wrong refusal or failed stream was not retired")
        prefix = poisoned["trace"]
    expected_prefix = []
    for row in healthy["trace"][:-1]:
        message = row["request"] | {"job": 1}
        expected_prefix.append({"request": message, "replies": [{"request": message,
                                                                 "result": row["replies"][0]["result"]}]})
    require(same_json(prefix, expected_prefix),
            f"{fault}: accepted work before fault differs from the unchanged control")
    return "exceptional-zero" if diagnostic is None else diagnostic + "/restart"


def run(root, output, worker, executable, validate_trace):
    component = {"parentFrontier": REQUEST["parentFrontier"], "leaves": REQUEST["leaves"]}
    expected = observe_native(executable, component)
    require(same_json(expected, EXPECTED) and
            same_json(observe_native(executable, {"leaves": []})["root"], REQUEST["parentRoot"]),
            "wire: live SDK differs from frozen tree")
    request = REQUEST
    request_file = output / "wire-requests.jsonl"
    request_file.write_text((compact(request) + "\n") * 2, encoding="utf-8")
    launcher = output / "wire-provider"
    launcher.write_text(f"#!/bin/sh\nexec {shlex.quote(sys.executable)} -B {shlex.quote(str(Path(__file__).resolve()))} \"$@\"\n",
                        encoding="utf-8")
    launcher.chmod(0o755)
    actual = output / "wire-launches.json"
    cases, launches, artifacts = [], [], [identity(request_file), identity(launcher, executable=True)]
    for fault in FAULTS:
        witness = output / f"wire-{fault}.jsonl"
        env = {**os.environ, "ZPOON_NOTE_FAULT_NATIVE": str(executable), "ZPOON_NOTE_FAULT_CASE": fault,
               "ZPOON_NOTE_FAULT_WITNESS": str(witness)}
        _, stdout, _ = run_process(root, output, "wire-" + fault, [str(worker), str(launcher)], launches,
                                    stdin=request_file, timeout=5, env=env)
        poisoned, healthy = (strict_json(row, f"{fault}: worker output")
                             for row in Path(stdout).read_text().splitlines())
        events = [strict_json(row, f"{fault}: witness") for row in witness.read_text().splitlines()]
        outcome = verify_exchange(fault, request, poisoned, healthy, events, expected, validate_trace)
        cases.append({"id": "wire/" + fault, "scope": "Lean supplied-state component",
                      "executions": 1, "outcome": outcome})
        artifacts.extend([identity(witness), launches[-1]["stdout"], launches[-1]["stderr"]])
    actual.write_text(compact(launches) + "\n", encoding="utf-8")
    artifacts.append(identity(actual))
    return cases, artifacts


if __name__ == "__main__":
    proxy()
