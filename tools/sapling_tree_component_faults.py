"""Fault the actual Sapling compression transport and continue in one worker.

An echoed wrong canonical result is intentionally accepted by association;
its mismatch against the independent tree is a different, primitive-truth issue.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import shlex
import subprocess
import sys

from qualification import require
import sapling_tree_reference as ref

ECHO = {"job": 3, "round": 0, "pool": "orchard", "phase": "parent", "level": 30,
        "left": ref.raw_node(7).hex(), "right": ref.raw_node(8).hex(), "position": 99}
FAULTS = {**{name: "association" for name in ECHO}, "stale-session": "association",
          "foreign": "association", "omit": "cardinality",
          "extra": "cardinality", "duplicate-key": "malformedReply", "noncanonical": "malformedReply",
          "eof": "transportFailure", "wrong-node": None}


def compact(value):
    return json.dumps(value, separators=(",", ":"), sort_keys=True)


def proxy():
    path, fault, witness = (os.environ[key] for key in ("SAPLING_TREE_NATIVE", "SAPLING_TREE_FAULT", "SAPLING_TREE_WITNESS"))
    with open(witness, "a", encoding="utf-8") as events:
        def log(row):
            events.write(compact(row | {"pid": os.getpid()}) + "\n")
            events.flush()
        log({"event": "start"})
        previous = None
        child = subprocess.Popen([path, "--sapling-tree-lines"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                 text=True, encoding="ascii")
        try:
            for line in sys.stdin:
                request, = json.loads(line)
                child.stdin.write(line)
                child.stdin.flush()
                response = child.stdout.readline()
                if not response:
                    raise RuntimeError("reference stopped before injection")
                original_wire = response.rstrip()
                original = json.loads(response)
                # Stop in the middle of the dependency chain for association faults.
                # A well-formed lie targets the final result so its effect is observable.
                target = 31 if fault == "wrong-node" else 17
                if request["job"] == 1 and request["phase"] == "next" and request["level"] == target:
                    row = original[0]
                    if fault in ECHO:
                        row["request"][fault] = ECHO[fault]
                        response = compact([row])
                    elif fault == "stale-session":
                        row["request"]["job"] = 0
                        response = compact([row])
                    elif fault == "foreign":
                        response = compact(previous)
                    elif fault == "omit":
                        response = "[]"
                    elif fault == "extra":
                        response = compact([row, row])
                    elif fault == "duplicate-key":
                        response = response.rstrip()[:-2] + ',"\\u0072esult":"' + row["result"] + '"}]'
                    elif fault == "noncanonical":
                        row["result"] = ref.Q.to_bytes(32, "little").hex()
                        response = compact([row])
                    elif fault == "wrong-node":
                        old = int.from_bytes(bytes.fromhex(row["result"]), "little")
                        row["result"] = ref.raw_node((old + 1) % ref.Q).hex()
                        response = compact([row])
                    log({"event": "injection", "fault": fault, "request": request,
                         "original": original_wire, "wire": "" if fault == "eof" else response.rstrip()})
                    if fault == "eof":
                        break
                previous = json.loads(response) if fault != "duplicate-key" else original
                print(response.rstrip(), flush=True)
        finally:
            child.stdin.close()
            if child.wait(timeout=10):
                raise RuntimeError("reference fault proxy failed")


def control_request(initial):
    return {"parentFrontier": "000000", "parentCount": 0, "parentRoot": initial,
            "initialRoot": initial, "leaves": [ref.raw_node(0).hex(), ref.raw_node(1).hex()]}


def run(output, worker, native, initial):
    output = Path(output)
    launcher = output / "sapling-fault-provider"
    launcher.write_text("#!/bin/sh\nexec " + shlex.quote(sys.executable) + " -B " +
                        shlex.quote(str(Path(__file__).resolve())) + ' "$@"\n', encoding="utf-8")
    launcher.chmod(0o755)
    query = control_request(initial)
    input_path = output / "transport.inputs.jsonl"
    input_path.write_text((compact(query) + "\n") * 2, encoding="utf-8")
    paths = [input_path, launcher]
    for fault in FAULTS:
        witness = output / f"transport-{fault}.witness.jsonl"
        stdout = output / f"transport-{fault}.outputs.jsonl"
        stderr = output / f"transport-{fault}.stderr.log"
        env = os.environ | {"SAPLING_TREE_NATIVE": str(native), "SAPLING_TREE_FAULT": fault,
                            "SAPLING_TREE_WITNESS": str(witness)}
        with input_path.open("rb") as src, stdout.open("xb") as dst, stderr.open("xb") as err:
            subprocess.run([str(worker), str(launcher)], stdin=src, stdout=dst, stderr=err, env=env,
                           check=True, timeout=30)
        paths.extend((witness, stdout, stderr))
    return paths


def check_evidence(output, initial, expected, primitives):
    from historical_v5_bytes import _strict_equal, _strict_load
    from sapling_tree_component import _rows, audit_trace

    query = control_request(initial)
    _strict_equal(list(_rows(output / "transport.inputs.jsonl")), [query, query], "transport inputs")
    for fault, diagnostic in FAULTS.items():
        label = f"transport/{fault}"
        events = list(_rows(output / f"transport-{fault}.witness.jsonl"))
        failed, healthy = _rows(output / f"transport-{fault}.outputs.jsonl")
        require(len(events) == (2 if diagnostic is None else 3), label + ": inventory")
        start, injection = events[:2]
        require(start["event"] == "start" and injection["event"] == "injection" and
                start["pid"] == injection["pid"] and injection["fault"] == fault,
                label + ": injection witness")
        # Both invocations pass preflight. Backend retirement replaces the
        # process, not the worker's monotonically increasing job allocator.
        require(set(healthy) == {"result", "trace"}, label + ": continuation")
        trace = healthy["trace"]
        _strict_equal(audit_trace(query, trace, 2, primitives=primitives), expected, label + " schedule")
        _strict_equal(healthy["result"], expected, label + " result")

        # Two leaves from empty: 32 empty rounds, then 32 next-root rounds.
        # Only after validating all of job 2 can we use its identical data
        # dependencies to specify the successful prefix of job 1.
        level = 31 if fault == "wrong-node" else 17
        target = ref.DEPTH + level
        wanted = trace[target]["request"] | {"job": 1}
        require(wanted["phase"] == "next" and wanted["level"] == level, label + ": wrong injection site")
        _strict_equal(injection["request"], wanted, label + " injection request")
        result = trace[target]["replies"][0]["result"]
        original = [{"request": wanted, "result": result}]
        _strict_equal(_strict_load(injection["original"], label), original, label + " original reply")
        wire = injection["wire"]
        if fault == "duplicate-key":
            duplicate = injection["original"][:-2] + ',"\\u0072esult":"' + result + '"}]'
            require(wire == duplicate, label + ": wrong duplicate key")
        elif fault == "eof":
            require(wire == "", label + ": unexpected reply")
        else:
            if fault in ECHO or fault == "stale-session":
                delta = {fault: ECHO[fault]} if fault in ECHO else {"job": 0}
                changed = [{"request": wanted | delta, "result": result}]
            elif fault == "foreign":
                previous = trace[target - 1]
                changed = [{"request": previous["request"] | {"job": 1},
                            "result": previous["replies"][0]["result"]}]
            elif fault == "omit":
                changed = []
            elif fault == "extra":
                changed = original * 2
            elif fault == "noncanonical":
                changed = [{"request": wanted, "result": ref.Q.to_bytes(32, "little").hex()}]
            elif fault == "wrong-node":
                node = int.from_bytes(bytes.fromhex(result), "little")
                changed = [{"request": wanted, "result": ref.raw_node((node + 1) % ref.Q).hex()}]
            else:
                raise ValueError(label + ": unspecified wire fault")
            _strict_equal(_strict_load(wire, label), changed, label + " injected wire")

        prefix = failed["trace"]
        if diagnostic is None:
            # Exact association accepts this canonical lie. It must actually
            # reach the final node, not merely accompany a different root.
            _strict_equal(prefix[-1], {"request": wanted, "replies": changed}, label + " consumed wire")
            actual = audit_trace(query, prefix, 1)
            _strict_equal(failed["result"], actual, label + " computed result")
            require(set(failed) == {"result", "trace"} and actual["root"] != expected["root"],
                    label + ": wrong canonical result did not change root")
            prefix = prefix[:-1]
        else:
            require(set(failed) == {"error", "trace"} and diagnostic in failed["error"] and
                    events[2]["event"] == "start" and events[2]["pid"] != start["pid"],
                    label + ": refusal or session retirement")
        require(len(prefix) == target, label + ": dependent work or missing prefix")
        for i, event in enumerate(prefix):
            sent = trace[i]["request"] | {"job": 1}
            reply = {"request": sent, "result": trace[i]["replies"][0]["result"]}
            _strict_equal(event, {"request": sent, "replies": [reply]}, f"{label} prefix {i}")


if __name__ == "__main__":
    proxy()
