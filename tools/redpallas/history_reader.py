"""Reconsume captures by re-deriving requests, cases and publication obligations."""

from collections.abc import Iterator
from pathlib import Path

from history_plan import Attempt, attempts, audit_signature_equations, native_schedule, variants
from history_source import (INITIALIZE, LAST, SELECTED, History, coverage, frame, hash_bytes, identity, load,
                            provenance, require, same, state_projection, wire)

REPORT = "report.json"
# native.* is the immutable issued slice, items.* the fresh exchanges.
ACTORS = ("items", "default", "local")
ARTIFACTS = tuple(f"{actor}.{channel}.raw" for actor in ACTORS for channel in ("stdin", "stdout", "stderr"))
PROGRAMS = ("native", "sha", "blake", "probe", "local")
COMMANDS = {
    "native": ["native", "--primitives", "--profile", "profile.json", "--prefix-index", "checkpoint-index.jsonl"],
    "default": ["probe", "sha", "blake", "--script-history", INITIALIZE, "--note-tree", "native"],
    "local": ["local", "sha", "blake", "--redpallas-history", INITIALIZE, "--note-tree", "native"],
}
LIMITS = [
    "Issued original inputs and state projections are not fresh executions.",
    "Fresh native calls are scoped Action Items and four V5/V6 coinbase recovery jobs; they do not install a block or split proof and signature verdicts.",
    "No rebound non-Action receipt or injected comparison verdict is a fresh provider claim.",
    "The opt-in route still requires associated native proof Items; no provider-independent liveness claim.",
    "Program byte identities support external build custody; an editable manifest does not authenticate execution.",
]
PURE = {"status": "ok", "completionEqual": True, "stateEqual": True, "headerEqual": True}
# These result fields are independent of replay sequence numbers in the trace.
ACCEPTANCE = ("authorizationRoot", "transactionRoot", "combined", "block", "occurrences", "branch", "headerRule")


def records(output: Path, actor: str, channel: str) -> Iterator[dict]:
    with (output / f"{actor}.{channel}.raw").open("rb") as stream:
        for line in stream:
            yield frame(line)


def take(stream: Iterator[dict], label: str) -> dict:
    value = next(stream, None)
    require(value is not None, f"{label}: missing frame")
    return value


def done(stream: Iterator[dict], label: str) -> None:
    require(next(stream, None) is None, f"{label}: surplus frame")


def check_native(output: Path, history: History, items):
    requests = records(output, "items", "stdin")
    replies = records(output, "items", "stdout")
    exchange = 0

    def call(expected):
        nonlocal exchange
        exchange += 1
        label = f"native schedule exchange {exchange} ({expected['command']})"
        same(take(requests, label), expected, f"{label}: request")
        return take(replies, label)

    observed = native_schedule(call, history, items)
    done(requests, "native schedule stdin")
    done(replies, "native schedule stdout")
    return observed


def check_probe(output: Path, history: History, plan: list[Attempt], actor: str,
                baseline: dict[int, str] | None = None):
    local = actor == "local"
    sent, received = records(output, actor, "stdin"), records(output, actor, "stdout")
    init = take(received, f"{actor} initialization")
    same(state_projection(init), history.states[0], f"{actor} initialized published genesis")
    installed, modern = init["installed"], init["modern"]
    accepted = {}
    witnessed = []
    for number, attempt in enumerate(plan, 1):
        label = f"{actor} {attempt.label}"
        request = take(sent, label)
        same(request, attempt.message, f"{label}: exact planned input")
        row = take(received, label)
        same([row["provider"], row["request"], row["receivedAt"], row["before"], row["preparedJobs"]],
             ["lean-staged", request["request"], request["receivedAt"], installed, attempt.prepared],
             f"{label}: original input, parent and complete prepared job association")
        require(all(type(row[name]) is list for name in ("trace", "historyTrace", "noteTreeTrace")),
                f"{label}: missing staged traces")
        require(installed["height"] == attempt.height - 1, f"{label}: noncausal attempted height")
        if not local:
            require("redPallas" not in row and "pureFinish" not in row, f"{label}: default route changed verifier mode")
        elif attempt.kind != "association" or row.get("redPallas"):
            same(row.get("redPallas"), attempt.reports, f"{label}: exact signature inventory/readback")
        if attempt.kind is None:
            same(state_projection(row), history.states[attempt.height], f"{label}: accepted publication")
            projection = hash_bytes(wire([row[field] for field in ACCEPTANCE]))
            if local:
                same(row.get("pureFinish"), PURE, f"{label}: pure staged finisher agreement")
                same(projection, baseline[attempt.height], f"{label}: default and local accepted result")
            accepted[attempt.height] = projection
            installed, modern = row["installed"], row["modern"]
        else:
            same([row["status"], row["kind"], row["code"], row["retained"], row["installed"], row["modern"]],
                 ["refused", attempt.kind, attempt.code, True, installed, modern],
                 f"{label}: exact refusal disposition and unchanged published parent")
            if attempt.detail is not None:
                same(row["detail"], attempt.detail, f"{label}: source signature refusal coordinate")
            require(not row["historyTrace"] and not row["noteTreeTrace"] and
                    (row.get("pureFinish") or {}).get("status") != "ok" and not any(field in row for field in ACCEPTANCE[:5]),
                    f"{label}: refusal reached post-gate publication work")
        if attempt.kind or attempt.height in SELECTED:
            evidence = {"id": attempt.label, "sequence": number, "height": attempt.height, "status": row["status"],
                        "parentTip": row["before"]["tip"], "installedTip": row["installed"]["tip"],
                        "inputOrigin": attempt.input_origin}
            if attempt.kind:
                evidence.update(kind=row["kind"], code=row["code"])
                if attempt.detail is not None:
                    evidence["detail"] = row["detail"]
            elif local:
                evidence["pureFinish"] = row["pureFinish"]
            witnessed.append(evidence)
    done(sent, f"{actor} request inventory")
    done(received, f"{actor} reply inventory")
    same(sorted(accepted), list(range(1, LAST + 1)), f"{actor} accepted original/continuation inventory")
    return accepted, {"acceptedOriginals": len(accepted), "attempts": len(plan), "tip": installed["tip"], "witnesses": witnessed}


def reconsume(output: Path, history: History) -> dict:
    items = variants(history)
    independent = audit_signature_equations(history, items)
    native = check_native(output, history, items)
    local_plan = attempts(history, items, native, local=True)
    baseline, default = check_probe(output, history, attempts(history, items, native, local=False), "default")
    _, local = check_probe(output, history, local_plan, "local", baseline)
    return {"through": LAST, "sourceCoverage": coverage(history), "independentEquations": independent,
            "nativeItems": [{"id": case.label, "jobs": [{"txIndex": receipt["job"]["txIndex"],
                                                        "pool": receipt["actionAuthorization"]["pool"], "ok": receipt["ok"]}
                                                       for receipt in native[case.label]]} for case in items],
            "default": default, "local": local}


def verify(output: Path) -> dict:
    report = frame((output / REPORT).read_bytes())
    same(sorted(report), sorted(("schemaVersion", "provenance", "programs", "commands", "artifacts", "limits", "outcomes")),
         "historical report shape")
    same([report["schemaVersion"], report["provenance"], report["commands"], report["limits"]],
         [1, provenance(), COMMANDS, LIMITS], "historical report provenance and command schedule")
    same(sorted(report["programs"]), sorted(PROGRAMS), "program inventory")
    for name, program in report["programs"].items():
        digest = program["sha256"]
        require(set(program) == {"sha256", "bytes"} and type(program["bytes"]) is int and program["bytes"] > 0 and
                type(digest) is str and len(digest) == 64 and all(ch in "0123456789abcdef" for ch in digest),
                f"invalid program identity: {name}")
    same(sorted(report["artifacts"]), sorted(ARTIFACTS), "historical artifact inventory")
    for name in ARTIFACTS:
        same(identity(output / name), report["artifacts"][name], f"historical artifact identity: {name}")
        if name.endswith(".stderr.raw"):
            require(report["artifacts"][name]["bytes"] == 0, f"unexpected diagnostics: {name}")
    outcomes = reconsume(output, load(output))
    same(report["outcomes"], outcomes, "omitted or substituted historical outcome inventory")
    return outcomes
