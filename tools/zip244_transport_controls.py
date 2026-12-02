"""Later-layer ZIP 244 transport controls, independent of gate wiring.

``run`` deliberately receives the gate's JSONL executor, independently computed
layer builder, and Lean comparator.  This keeps the transport experiments in the
same receipt protocol as the qualification gate without importing that gate.
"""
from __future__ import annotations

from copy import deepcopy
import json
import os
from pathlib import Path
from typing import Any, Callable, Protocol

from qualification import QualificationError, require
from zip244_fault_backend import STAGED_FAULTS


Json = dict[str, Any]


class JsonlRunner(Protocol):
    """Gate JSONL invocation retaining command and request-file evidence."""

    def __call__(self, root: Path, output: Path, label: str, argv: list[str], requests: list[Json],
                 commands: list[Json], artifacts: list[Json], *, env: dict[str, str] | None = None) -> list[Json]: ...


class LayerBuilder(Protocol):
    """Independent height-ordered staged request/reply transcript builder."""

    def __call__(self, tree: Json, request: Json) -> list[Json]: ...


class LeanComparator(Protocol):
    """Strict independent comparison of one Lean staged observation."""

    def __call__(self, request: Json, observed: Json, expected: Json) -> None: ...


TRANSPORT_TARGET_ID = "zip244-literal-00-sighash-all"
REPLAY_SOURCE_ID = "transport-replay-same-original"
INTERMEDIATE_TARGET = {"layer": 1, "stage": "v5Orchard", "ordinal": 3}
REPLAY_TARGET = {"layer": 1, "stage": "v5TransparentSignature", "ordinal": 0}
FINAL_TARGET = {"layer": 3, "stage": "v5Signature", "ordinal": 0}
REPLAY_SOURCE = {
    "id": REPLAY_SOURCE_ID,
    "sameInputOrdinal": 0,
    "sameJobAndOccurrence": True,
    "capturedFrom": REPLAY_TARGET,
}

# The gate queries this single reviewed list instead of counting whichever
# experiments happened to run.  Selectors are absolute for the source-bound
# fixtures above, and ``run`` verifies the independent tree still has them.
MANDATORY_CONTROLS: tuple[Json, ...] = (
    {"id": "staged-positive-multilayer", "kind": "positive", "target": INTERMEDIATE_TARGET},
    {"id": "intermediate-stale", "kind": "association", "fault": "stale", "target": INTERMEDIATE_TARGET},
    {"id": "intermediate-missing", "kind": "association", "fault": "missing", "target": INTERMEDIATE_TARGET},
    {"id": "intermediate-duplicate", "kind": "association", "fault": "duplicate", "target": INTERMEDIATE_TARGET},
    {"id": "intermediate-reordered", "kind": "association", "fault": "reordered", "target": INTERMEDIATE_TARGET},
    {"id": "intermediate-wrong-association", "kind": "association", "fault": "wrong-association",
     "target": INTERMEDIATE_TARGET},
    {"id": "intermediate-replay-distinct-signing-request", "kind": "association", "fault": "replay",
     "target": REPLAY_TARGET, "replaySource": REPLAY_SOURCE},
    {"id": "final-wrong-association", "kind": "association", "fault": "wrong-association", "target": FINAL_TARGET},
    {"id": "intermediate-exact-echo-wrong-digest", "kind": "independent-comparison",
     "fault": "exact-echo-wrong-digest", "target": INTERMEDIATE_TARGET},
    {"id": "final-exact-echo-wrong-digest", "kind": "independent-comparison",
     "fault": "exact-echo-wrong-digest", "target": FINAL_TARGET},
)
MANDATORY_CONTROL_IDS = tuple(control["id"] for control in MANDATORY_CONTROLS)


def mandatory_controls() -> tuple[Json, ...]:
    """Return immutable reviewed requirements without sharing mutable records."""
    return tuple(deepcopy(control) for control in MANDATORY_CONTROLS)


def _equal(actual: object, expected: object, path: str) -> None:
    """Strict JSON equality for evidence already parsed by the gate's JSONL helper."""
    if type(actual) is not type(expected):
        raise QualificationError(f"{path}: JSON type differs")
    if isinstance(expected, dict):
        require(set(actual) == set(expected), f"{path}: JSON key set differs")
        for key in expected:
            _equal(actual[key], expected[key], f"{path}.{key}")
    elif isinstance(expected, list):
        require(len(actual) == len(expected), f"{path}: JSON array length differs")
        for ordinal, (found, wanted) in enumerate(zip(actual, expected, strict=True)):
            _equal(found, wanted, f"{path}[{ordinal}]")
    else:
        require(actual == expected, f"{path}: JSON value differs")


def _selector(control: Json) -> tuple[int, int, str]:
    target = control["target"]
    require(isinstance(target, dict), f"{control['id']}: missing selector")
    layer, ordinal, stage = target.get("layer"), target.get("ordinal"), target.get("stage")
    require(type(layer) is int and layer >= 0 and type(ordinal) is int and ordinal >= 0 and isinstance(stage, str),
            f"{control['id']}: invalid selector")
    return layer, ordinal, stage


def _request_at(layers: list[Json], selector: tuple[int, int, str], label: str) -> Json:
    layer, ordinal, stage = selector
    require(layer < len(layers), f"{label}: selected layer is absent")
    requests = layers[layer].get("requests")
    require(isinstance(requests, list) and ordinal < len(requests), f"{label}: selected request is absent")
    request = requests[ordinal]
    require(isinstance(request, dict) and request.get("stage") == stage,
            f"{label}: selected stage does not match the reviewed selector")
    require(sum(item.get("stage") == stage for item in requests if isinstance(item, dict)) == 1,
            f"{label}: selected stage is not unique in its layer")
    return request


def _reply_at(layers: list[Json], selector: tuple[int, int, str], label: str) -> Json:
    layer, ordinal, _ = selector
    require(layer < len(layers), f"{label}: selected reply layer is absent")
    replies = layers[layer].get("replies")
    require(isinstance(replies, list) and ordinal < len(replies) and isinstance(replies[ordinal], dict),
            f"{label}: selected reply is absent")
    return replies[ordinal]


def _transparent_index(request: Json, label: str) -> int:
    signing = request.get("signing")
    require(request.get("operation") == "signature" and isinstance(signing, dict)
            and signing.get("target") == "transparent" and type(signing.get("inputIndex")) is int,
            f"{label}: expected transparent signing request")
    return signing["inputIndex"]


def _require_execution(commands: list[Json], before: int, label: str) -> None:
    require(len(commands) == before + 1 and isinstance(commands[-1], dict),
            f"{label}: JSONL runner did not record exactly one subprocess")
    executions = commands[-1].get("executions")
    require(type(executions) is int and executions > 0, f"{label}: subprocess has no positive execution count")


def _exchange(root: Path, output: Path, worker: Path, target: Json, label: str, commands: list[Json],
              artifacts: list[Json], jsonl: JsonlRunner, environment: dict[str, str]) -> Json:
    before = len(commands)
    observed = jsonl(root, output, label, [str(worker), str(root / "tools/zip244_fault_backend.py")], [target],
                     commands, artifacts, env=environment)
    _require_execution(commands, before, label)
    require(len(observed) == 1 and isinstance(observed[0], dict), f"{label}: one object response required")
    return observed[0]


def _environment(fault: str, selector: tuple[int, int, str], replay: Json | None = None) -> dict[str, str]:
    _, ordinal, stage = selector
    environment = os.environ | {
        "ZPOON_ZIP244_TRANSPORT_FAULT": fault,
        "ZPOON_ZIP244_TRANSPORT_STAGE": stage,
        "ZPOON_ZIP244_TRANSPORT_ORDINAL": str(ordinal),
    }
    if replay is not None:
        environment["ZPOON_ZIP244_TRANSPORT_REPLAY_REPLY"] = json.dumps(replay, separators=(",", ":"))
    return environment


def _assert_refusal(observed: Json, target: Json, expected_layers: list[Json], selector: tuple[int, int, str],
                    expected_code: str, label: str) -> Json:
    layer, _, _ = selector
    require(observed.get("status") == "refused" and observed.get("provider") == "lean-staged"
            and observed.get("kind") == "transport" and observed.get("code") == expected_code,
            f"{label}: expected transport/{expected_code} refusal")
    _equal(observed.get("request"), target, f"{label}.request")
    trace = observed.get("layers")
    require(isinstance(trace, list) and len(trace) == layer + 1,
            f"{label}: dependent dispatch followed the poisoned layer")
    _equal(trace[:layer], expected_layers[:layer], f"{label}.prior-trace")
    _equal(trace[layer].get("requests"), expected_layers[layer]["requests"], f"{label}.poisoned-requests")
    require(trace[layer].get("replies") != expected_layers[layer]["replies"],
            f"{label}: provider did not poison the intended layer")
    return trace[layer]


def _assert_association_fault(fault: str, poisoned: Json, expected: Json, selector: tuple[int, int, str],
                              replay: Json | None, label: str) -> None:
    _, ordinal, _ = selector
    replies, expected_replies = poisoned.get("replies"), expected["replies"]
    require(isinstance(replies, list), f"{label}: poisoned replies are absent")
    if fault == "stale":
        require(len(replies) == len(expected_replies), f"{label}: stale reply changed cardinality")
        wanted = deepcopy(expected_replies[ordinal])
        wanted["job"] -= 1
        _equal(replies[ordinal], wanted, f"{label}.stale-reply")
    elif fault == "missing":
        _equal(replies, expected_replies[:ordinal] + expected_replies[ordinal + 1:], f"{label}.missing-reply")
    elif fault == "duplicate":
        sibling = ordinal + 1 if ordinal + 1 < len(expected_replies) else ordinal - 1
        require(len(replies) == len(expected_replies), f"{label}: duplicate changed cardinality")
        _equal(replies[ordinal], expected_replies[sibling], f"{label}.duplicate-reply")
        _equal(replies[ordinal], replies[sibling], f"{label}.duplicate-pair")
    elif fault == "reordered":
        sibling = ordinal + 1 if ordinal + 1 < len(expected_replies) else ordinal - 1
        require(len(replies) == len(expected_replies), f"{label}: reorder changed cardinality")
        _equal(replies[ordinal], expected_replies[sibling], f"{label}.reordered-reply")
        _equal(replies[sibling], expected_replies[ordinal], f"{label}.reordered-sibling")
    elif fault == "wrong-association":
        wanted = deepcopy(expected_replies[ordinal])
        wire = wanted["input"]
        require(isinstance(wire, str) and len(wire) >= 2, f"{label}: selected input cannot distinguish association")
        wanted["input"] = (bytes.fromhex(wire)[0] ^ 1).to_bytes(1, "big").hex() + wire[2:]
        _equal(replies[ordinal], wanted, f"{label}.wrong-association-reply")
    elif fault == "replay":
        require(replay is not None, f"{label}: replay source was not captured")
        _equal(replies[ordinal], replay, f"{label}.replayed-reply")
    else:
        raise QualificationError(f"{label}: unrecognized association fault {fault}")


def _comparison_refusal(compare_lean: LeanComparator, request: Json, observed: Json, expected: Json,
                        path: str, label: str) -> str:
    try:
        compare_lean(request, observed, expected)
    except QualificationError as error:
        diagnostic = str(error)
        require(path in diagnostic, f"{label}: independent comparator missed first poisoned node: {diagnostic}")
        return diagnostic
    raise QualificationError(f"{label}: independent comparator accepted a false digest")


def _record(control: Json, **evidence: object) -> Json:
    return {**deepcopy(control), **evidence}


def run(root: Path, output: Path, worker: Path, target: Json, expected: Json,
        commands: list[Json], artifacts: list[Json], *, jsonl: JsonlRunner,
        layers: LayerBuilder, compare_lean: LeanComparator) -> list[Json]:
    """Run reviewed intermediate/final transport controls through the staged worker.

    Two actual executions use the same job, original occurrence, input, and
    context but distinct signing-request IDs. Capture the second truthful
    reply and replay it unchanged at the first request's intermediate layer.
    """
    require(target.get("id") == TRANSPORT_TARGET_ID, "transport target identity changed")
    serial = target.get("request")
    require(type(serial) is int, "transport signing request has no ordinal")
    replay_target = {**target, "id": REPLAY_SOURCE_ID, "request": serial + 1}
    replay_expected = {**expected, "request": replay_target}
    require(_transparent_index(target, "transport target") == REPLAY_SOURCE["sameInputOrdinal"],
            "replay target has lost its required input ordinal")
    expected_layers = layers(expected["tree"], target)
    replay_layers = layers(replay_expected["tree"], replay_target)
    intermediate = _selector(next(control for control in MANDATORY_CONTROLS if control["id"] == "intermediate-stale"))
    replay_selector = _selector(next(control for control in MANDATORY_CONTROLS
                                     if control["id"] == "intermediate-replay-distinct-signing-request"))
    final = _selector(next(control for control in MANDATORY_CONTROLS if control["id"] == "final-exact-echo-wrong-digest"))
    _request_at(expected_layers, intermediate, "intermediate target")
    _request_at(expected_layers, replay_selector, "replay target")
    _request_at(expected_layers, final, "final target")
    require(len(expected_layers) >= 4 and len(expected_layers[intermediate[0]]["requests"]) >= 2,
            "transport target no longer has a multi-slot intermediate layer")
    _request_at(replay_layers, replay_selector, "replay source")
    require(_reply_at(expected_layers, intermediate, "intermediate target")["job"] > 0,
            "stale control needs a positive target job")

    positive_environment = _environment("truthful", intermediate)
    before = len(commands)
    truthful = jsonl(root, output, "transport-staged-truthful",
                    [str(worker), str(root / "tools/zip244_fault_backend.py")], [target, replay_target],
                    commands, artifacts, env=positive_environment)
    _require_execution(commands, before, "transport-staged-truthful")
    require(len(truthful) == 2 and all(isinstance(row, dict) for row in truthful),
            "transport-staged-truthful: expected both observations")
    target_truthful, replay_truthful = truthful
    compare_lean(target, target_truthful, expected)
    compare_lean(replay_target, replay_truthful, replay_expected)
    require(len(target_truthful["layers"]) >= 3, "positive staged transcript is too shallow")
    captured_replay = deepcopy(_reply_at(replay_truthful["layers"], replay_selector, "replay capture"))
    _equal(captured_replay, _reply_at(replay_layers, replay_selector, "replay source expected"), "replay-capture")
    original_reply = _reply_at(expected_layers, replay_selector, "replay recipient")
    _equal(captured_replay, {**original_reply, "request": serial + 1}, "replay-isolated-request-association")

    controls = [_record(MANDATORY_CONTROLS[0], outcome="independent-comparison-agrees",
                        traceLayers=len(target_truthful["layers"]),
                        truth="independent-reference-comparison; checked association alone is not truth")]
    for control in (row for row in MANDATORY_CONTROLS if row["kind"] == "association"):
        fault = control["fault"]
        selector = _selector(control)
        require(fault in STAGED_FAULTS and STAGED_FAULTS[fault] != "independent-comparison",
                f"{control['id']}: malformed mandatory association fault")
        observed = _exchange(root, output, worker, target, f"transport-{control['id']}", commands, artifacts, jsonl,
                             _environment(fault, selector, captured_replay if fault == "replay" else None))
        poisoned = _assert_refusal(observed, target, expected_layers, selector, STAGED_FAULTS[fault], control["id"])
        _assert_association_fault(fault, poisoned, expected_layers[selector[0]], selector,
                                  captured_replay if fault == "replay" else None, control["id"])
        controls.append(_record(control, outcome={"kind": "transport", "code": STAGED_FAULTS[fault]},
                                priorTraceLayers=selector[0], noDependentDispatch=True,
                                poisonedRequests=deepcopy(poisoned["requests"]),
                                poisonedReplies=deepcopy(poisoned["replies"])))

    for control in (row for row in MANDATORY_CONTROLS if row["kind"] == "independent-comparison"):
        selector = _selector(control)
        layer, ordinal, _ = selector
        expected_reply = _reply_at(expected_layers, selector, control["id"])
        observed = _exchange(root, output, worker, target, f"transport-{control['id']}", commands, artifacts, jsonl,
                             _environment("exact-echo-wrong-digest", selector))
        require(observed.get("status") == "ok" and isinstance(observed.get("layers"), list)
                and len(observed["layers"]) == len(expected_layers),
                f"{control['id']}: exact echo did not pass association through its selected layer")
        _equal(observed["layers"][:layer], expected_layers[:layer], f"{control['id']}.prior-trace")
        reply = _reply_at(observed["layers"], selector, control["id"])
        wanted = deepcopy(expected_reply)
        digest = wanted["digest"]
        require(isinstance(digest, str) and len(digest) >= 2, f"{control['id']}: digest cannot be poisoned")
        wanted["digest"] = (bytes.fromhex(digest)[0] ^ 1).to_bytes(1, "big").hex() + digest[2:]
        _equal(reply, wanted, f"{control['id']}.exact-echo")
        path = f".layers[{layer}].replies[{ordinal}].digest"
        diagnostic = _comparison_refusal(compare_lean, target, observed, expected, path, control["id"])
        controls.append(_record(control, outcome="independent-comparison-mismatch", intendedPath=path,
                                diagnostic=diagnostic, poisonedReply=deepcopy(reply)))

    require(tuple(control["id"] for control in controls) == MANDATORY_CONTROL_IDS,
            "staged transport control set does not match the reviewed mandatory list")
    return controls
