"""Reviewed ZIP 244 transport obligations and their subprocess evidence."""
from __future__ import annotations

from collections import Counter
import hashlib
import json
import os
from pathlib import Path
from typing import Any, NamedTuple, Protocol

from historical_v5_bytes import _dump, _strict_load
from observations import identity
from qualification import QualificationError, require, run_process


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

    def __call__(self, request: Json, observed: Json, expected: Json | tuple[str, str]) -> object: ...


class Selector(NamedTuple):
    layer: int
    ordinal: int
    stage: str

    def record(self) -> Json:
        return self._asdict()


class Obligation(NamedTuple):
    id: str
    kind: str
    expected: str
    target: Selector | None = None
    fault: str | None = None
    invocation: str | None = None

    @property
    def command(self) -> str:
        return self.invocation or f"transport-{self.id}"


LEAF_TARGET_ID = "zip244-mode-nonzero-sighash-all"
LATER_TARGET_ID = "zip244-literal-00-sighash-all"
REPLAY_SOURCE_ID = "transport-replay-same-original"
LEAF_TARGET = Selector(0, 0, "v5Header")
INTERMEDIATE_TARGET = Selector(1, 3, "v5Orchard")
REPLAY_TARGET = Selector(1, 0, "v5TransparentSignature")
FINAL_TARGET = Selector(3, 0, "v5Signature")

# Reviewed independently of the fault provider's dispatch table. The runner
# may omit work; only matched execution and checked outcomes earn credit.
_LEAF = (
    *(Obligation(fault, "association", code, LEAF_TARGET, fault) for fault, code in (
        ("job", "request-mismatch"), ("occurrence", "request-mismatch"),
        ("request", "request-mismatch"), ("index", "request-mismatch"),
        ("stage", "request-mismatch"), ("personalization", "request-mismatch"),
        ("input", "request-mismatch"), ("reordered", "request-mismatch"),
        ("missing", "wrong-cardinality"), ("duplicate", "request-mismatch"),
        ("surplus", "wrong-cardinality"), ("wrong-width", "digest-width"),
    )),
    Obligation("exact-echo-wrong-digest", "independent-comparison",
               "independent-comparison-mismatch", LEAF_TARGET, "exact-echo-wrong-digest"),
)
_BUDGET = Obligation("message-budget", "resource", "input-limit")
_PRIMITIVES = (
    Obligation("blake2b-512-truncation", "primitive-parameter", "distinguished", invocation="primitive-parameters"),
    Obligation("personalization-as-prefix", "primitive-parameter", "distinguished", invocation="primitive-parameters"),
    Obligation("display-order", "primitive-parameter", "distinguished", invocation="primitive-parameters"),
)
_POSITIVE = Obligation("staged-positive-multilayer", "positive", "independent-comparison-agrees",
                       INTERMEDIATE_TARGET, invocation="transport-staged-truthful")
_LATER = (
    Obligation("intermediate-stale", "association", "request-mismatch", INTERMEDIATE_TARGET, "stale"),
    Obligation("intermediate-missing", "association", "wrong-cardinality", INTERMEDIATE_TARGET, "missing"),
    Obligation("intermediate-duplicate", "association", "request-mismatch", INTERMEDIATE_TARGET, "duplicate"),
    Obligation("intermediate-reordered", "association", "request-mismatch", INTERMEDIATE_TARGET, "reordered"),
    Obligation("intermediate-wrong-association", "association", "request-mismatch",
               INTERMEDIATE_TARGET, "wrong-association"),
    Obligation("intermediate-replay-distinct-signing-request", "association", "request-mismatch",
               REPLAY_TARGET, "replay"),
    Obligation("final-wrong-association", "association", "request-mismatch", FINAL_TARGET, "wrong-association"),
    Obligation("intermediate-exact-echo-wrong-digest", "independent-comparison",
               "independent-comparison-mismatch", INTERMEDIATE_TARGET, "exact-echo-wrong-digest"),
    Obligation("final-exact-echo-wrong-digest", "independent-comparison",
               "independent-comparison-mismatch", FINAL_TARGET, "exact-echo-wrong-digest"),
)
MANDATORY_CONTROLS = (*_LEAF, _BUDGET, *_PRIMITIVES, _POSITIVE, *_LATER)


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


def _request_at(layers: list[Json], selector: Selector, label: str) -> Json:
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


def _reply_at(layers: list[Json], selector: Selector, label: str) -> Json:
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


def _expected_outcome(control: Obligation) -> Json | str:
    if control.kind in ("association", "resource"):
        return {"kind": "transport" if control.kind == "association" else "resource", "code": control.expected}
    return control.expected


def _metadata(control: Obligation) -> Json:
    row: Json = {"id": control.id, "kind": control.kind, "command": control.command}
    if control.target is not None:
        row["target"] = control.target.record()
    if control.fault is not None:
        row["fault"] = control.fault
    return row


def validate_coverage(controls: list[Json], commands: list[Json]) -> None:
    """Reconcile the fixed obligations and their retained command associations before credit."""
    required = {control.id: control for control in MANDATORY_CONTROLS}
    require(all(isinstance(row, dict) and isinstance(row.get("id"), str) for row in controls),
            "ZIP244 transport obligation record has no checked ID")
    seen = Counter(row["id"] for row in controls)
    missing, unexpected = required.keys() - seen.keys(), seen.keys() - required.keys()
    duplicate = {identifier for identifier, count in seen.items() if count > 1}
    require(not (missing or duplicate or unexpected), "ZIP244 transport obligations differ: "
            f"missing={sorted(missing)}, duplicate={sorted(duplicate)}, unexpected={sorted(unexpected)}")

    labels = {control.command for control in MANDATORY_CONTROLS}
    steps = [step for step in commands if step.get("label") in labels]
    invocations = Counter(step["label"] for step in steps)
    require(invocations == dict.fromkeys(labels, 1),
            "ZIP244 transport command evidence differs: "
            f"missing={sorted(labels - invocations.keys())}, "
            f"duplicate={sorted(label for label, count in invocations.items() if count > 1)}")
    for step in steps:
        label = step["label"]
        _equal(step.get("exitCode"), 0, f"{label}.exitCode")
        _equal(step.get("executions"), 2 if label == _POSITIVE.command else 1, f"{label}.executions")
        require(all(isinstance(step.get(stream), dict) and isinstance(step[stream].get("sha256"), str)
                    for stream in ("stdin", "stdout", "stderr")), f"{label}: missing command transcript binding")
    for row in controls:
        control = required[row["id"]]
        wanted = {**_metadata(control), "outcome": _expected_outcome(control)}
        actual = {key: row.get(key) for key in wanted}
        _equal(actual, wanted, f"{control.id}.transport-obligation")


def _jsonl_exchange(root: Path, output: Path, label: str, argv: list[str], targets: list[Json],
                    commands: list[Json], artifacts: list[Json], *, jsonl: JsonlRunner,
                    env: dict[str, str] | None = None) -> list[Json]:
    before = len(commands)
    observed = jsonl(root, output, label, argv, targets, commands, artifacts, env=env)
    require(len(commands) == before + 1 and commands[-1].get("label") == label,
            f"{label}: JSONL runner did not record its invocation")
    require(len(observed) == len(targets) and all(isinstance(row, dict) for row in observed),
            f"{label}: wrong number of object responses")
    return observed


def _environment(fault: str, selector: Selector, replay: Json | None = None) -> dict[str, str]:
    environment = os.environ.copy()
    stage = "ZPOON_ZIP244_TRANSPORT_STAGE"
    ordinal = "ZPOON_ZIP244_TRANSPORT_ORDINAL"
    environment["ZPOON_ZIP244_TRANSPORT_FAULT"] = fault
    environment.pop("ZPOON_ZIP244_TRANSPORT_REPLAY_REPLY", None)
    if selector.layer == 0:
        # The provider's original batch edits differ from targeted edits.
        environment.pop(stage, None)
        environment.pop(ordinal, None)
    else:
        environment.update({stage: selector.stage, ordinal: str(selector.ordinal)})
    if replay is not None:
        environment["ZPOON_ZIP244_TRANSPORT_REPLAY_REPLY"] = json.dumps(replay, separators=(",", ":"))
    return environment


def _flipped_first_byte(wire: str) -> str:
    # The low bit of the first byte is the low bit of the second hex digit.
    return wire[0] + format(int(wire[1], 16) ^ 1, "x") + wire[2:]


def _association_replies(control: Obligation, truthful: list[Json], replay: Json | None) -> list[Json]:
    fault, selector = control.fault, control.target
    assert selector is not None
    ordinal = selector.ordinal
    selected = truthful[ordinal]
    expected = list(truthful)
    if fault in ("job", "occurrence", "request", "index"):
        expected[ordinal] = {**selected, fault: selected[fault] + 1}
    elif fault == "stage":
        expected[ordinal] = {**selected, "stage": "v5Auth"}
    elif fault in ("personalization", "input", "wrong-association"):
        field = "input" if fault == "wrong-association" else fault
        expected[ordinal] = {**selected, field: _flipped_first_byte(selected[field])}
    elif fault == "stale":
        require(selected["job"] > 0, f"{control.id}: stale reply needs a positive job")
        expected[ordinal] = {**selected, "job": selected["job"] - 1}
    elif fault == "missing":
        del expected[-1 if selector.layer == 0 else ordinal]
    elif fault == "surplus":
        expected.append(truthful[-1])
    elif fault == "wrong-width":
        expected[ordinal] = {**selected, "digest": selected["digest"][2:]}
    elif fault in ("duplicate", "reordered"):
        require(len(truthful) >= 2, f"{control.id}: selected reply has no sibling")
        sibling = ordinal + 1 if ordinal + 1 < len(truthful) else ordinal - 1
        if fault == "reordered":
            expected[ordinal], expected[sibling] = truthful[sibling], selected
        elif selector.layer == 0:
            expected[sibling] = selected
        else:
            expected[ordinal] = truthful[sibling]
    elif fault == "replay":
        require(replay is not None, f"{control.id}: replay source was not captured")
        expected[ordinal] = replay
    else:
        raise QualificationError(f"{control.id}: unknown reviewed association fault {fault}")
    require(expected != truthful, f"{control.id}: required fault does not distinguish its source")
    return expected


def _check_association(control: Obligation, request: Json, observed: Json, truthful: list[Json],
                       replay: Json | None) -> Json:
    assert control.target is not None
    layer = control.target.layer
    trace = observed.get("layers")
    require(isinstance(trace, list) and len(trace) == layer + 1,
            f"{control.id}: fault-evidence must end at the poisoned layer without dependent dispatch")
    requests = truthful[layer]["requests"]
    replies = _association_replies(control, truthful[layer]["replies"], replay)
    _equal(observed, {"layers": [*truthful[:layer], {"requests": requests, "replies": replies}],
                      "request": request, "provider": "lean-staged", "status": "refused",
                      "kind": "transport", "code": control.expected}, f"{control.id}.fault-evidence")
    return {**_metadata(control), "outcome": {"kind": observed["kind"], "code": observed["code"]},
            "priorTraceLayers": layer, "noDependentDispatch": True,
            "poisonedRequests": trace[layer]["requests"], "poisonedReplies": trace[layer]["replies"]}


def _false_digest_tree(tree: Json, stage: str, digest: str) -> Json:
    # The reviewed false-digest targets are the signature root and its
    # direct children. The root preimage is their ordered digest concat.
    if tree["stage"] == stage:
        return {**tree, "digest": digest}
    children = tree["children"]
    require(tree["stage"] == "v5Signature" and sum(child["stage"] == stage for child in children) == 1
            and tree["input"] == "".join(child["digest"] for child in children),
            "false-digest target no longer has the reviewed signature-root dependency")
    updated = [{**child, "digest": digest} if child["stage"] == stage else child for child in children]
    message = "".join(child["digest"] for child in updated)
    root = hashlib.blake2b(bytes.fromhex(message), digest_size=32, person=bytes.fromhex(tree["personalization"]))
    return {**tree, "children": updated, "input": message, "digest": root.hexdigest()}


def _check_false_digest(control: Obligation, request: Json, observed: Json, expected: Json,
                        truthful: list[Json], compare_lean: LeanComparator) -> Json:
    assert control.target is not None
    layer, ordinal, stage = control.target
    old = _reply_at(truthful, control.target, control.id)["digest"]
    require(len(old) == 64, f"{control.id}: expected a 32-byte digest to distinguish")
    tree = _false_digest_tree(expected["tree"], stage, _flipped_first_byte(old))
    # Association must pass and the entire transcript must be consistent
    # with exactly one false digest, including siblings and dependent work.
    try:
        compare_lean(request, observed, {**expected, "tree": tree, "digest": tree["digest"]})
    except QualificationError as error:
        raise QualificationError(f"{control.id}.fault-evidence: {error}") from error

    path = f".layers[{layer}].replies[{ordinal}].digest"
    try:
        compare_lean(request, observed, expected)
    except QualificationError as error:
        diagnostic = str(error)
        require(path in diagnostic and diagnostic.endswith("JSON value differs"),
                f"{control.id}: independent comparator missed first poisoned node: {diagnostic}")
    else:
        raise QualificationError(f"{control.id}: independent comparator accepted a false digest")
    return {**_metadata(control), "outcome": "independent-comparison-mismatch", "intendedPath": path,
            "diagnostic": diagnostic, "poisonedReply": observed["layers"][layer]["replies"][ordinal]}


def _run_fault(root: Path, output: Path, worker: Path, control: Obligation, target: Json, expected: Json,
               truthful: list[Json], commands: list[Json], artifacts: list[Json], *, jsonl: JsonlRunner,
               compare_lean: LeanComparator, replay: Json | None = None) -> Json:
    assert control.target is not None and control.fault is not None
    _request_at(truthful, control.target, control.id)
    observed, = _jsonl_exchange(root, output, control.command, [str(worker), str(root / "tools/zip244_fault_backend.py")],
                                [target], commands, artifacts, jsonl=jsonl,
                                env=_environment(control.fault, control.target, replay))
    if control.kind == "association":
        return _check_association(control, target, observed, truthful, replay)
    return _check_false_digest(control, target, observed, expected, truthful, compare_lean)


def _primitive_controls(root: Path, output: Path, backend: Path, commands: list[Json],
                        artifacts: list[Json]) -> list[Json]:
    person, raw = b"ZTxIdHeadersHash", bytes.fromhex("15770080ff")
    request = {"job": 98, "occurrence": 17, "stage": "primitive", "index": 0,
               "personalization": person.hex(), "input": raw.hex()}
    request_file = output / "primitive-parameters.request.json"
    _dump(request_file, [request])
    _, stdout, _ = run_process(root, output, "primitive-parameters", [str(backend)], commands,
                               timeout=20, stdin=request_file)
    commands[-1].update(executions=1, scope="BLAKE2b-256 primitive parameter witness", observationLevel="component")
    artifacts.append(identity(request_file))
    digest = hashlib.blake2b(raw, digest_size=32, person=person).digest()
    _equal(_strict_load(Path(stdout).read_text(), "primitive-parameters"),
           [{**request, "digest": digest.hex()}], "primitive-parameters")
    alternatives = {
        "blake2b-512-truncation": hashlib.blake2b(raw, digest_size=64, person=person).digest()[:32],
        "personalization-as-prefix": hashlib.blake2b(person + raw, digest_size=32).digest(),
        "display-order": digest[::-1],
    }
    controls = []
    for control in _PRIMITIVES:
        alternative = alternatives[control.id]
        require(digest != alternative, f"{control.id}: primitive parameter witness did not distinguish")
        controls.append({**_metadata(control), "outcome": "distinguished", "digest": digest.hex(),
                         "distinguishedFrom": alternative.hex()})
    return controls


def run_original(root: Path, output: Path, worker: Path, backend: Path, target: Json, expected: Json,
                 commands: list[Json], artifacts: list[Json], *, jsonl: JsonlRunner,
                 layers: LayerBuilder, compare_lean: LeanComparator) -> list[Json]:
    require(target["id"] == LEAF_TARGET_ID, "leaf transport fixture identity changed")
    truthful = layers(expected["tree"], target)
    header = _request_at(truthful, LEAF_TARGET, "leaf fixture")
    require(len(truthful[0]["requests"]) >= 2 and header.get("request") is not None and header["input"],
            "leaf transport fixture needs two ordered replies, a signing ordinal and a nonempty message")
    controls = [_run_fault(root, output, worker, control, target, expected, truthful, commands, artifacts,
                           jsonl=jsonl, compare_lean=compare_lean) for control in _LEAF]
    limited, = _jsonl_exchange(root, output, _BUDGET.command, [str(worker), str(backend), "--max-input-bytes", "0"],
                                [target], commands, artifacts, jsonl=jsonl)
    compare_lean(target, limited, ("resource", _BUDGET.expected))
    controls.append({**_metadata(_BUDGET), "outcome": {"kind": limited["kind"], "code": limited["code"]}})
    controls.extend(_primitive_controls(root, output, backend, commands, artifacts))
    return controls


def run_later(root: Path, output: Path, worker: Path, target: Json, expected: Json, commands: list[Json],
              artifacts: list[Json], *, jsonl: JsonlRunner, layers: LayerBuilder,
              compare_lean: LeanComparator) -> list[Json]:
    require(target["id"] == LATER_TARGET_ID, "later transport fixture identity changed")
    serial = target.get("request")
    require(type(serial) is int and _transparent_index(target, "transport target") == 0,
            "transport replay requires a signing serial and input ordinal zero")
    replay_target = {**target, "id": REPLAY_SOURCE_ID, "request": serial + 1}
    replay_expected = {**expected, "request": replay_target}
    truthful = layers(expected["tree"], target)
    _request_at(truthful, INTERMEDIATE_TARGET, "intermediate target")
    _request_at(truthful, REPLAY_TARGET, "replay target")
    _request_at(truthful, FINAL_TARGET, "final target")

    target_truthful, replay_truthful = _jsonl_exchange(
        root, output, _POSITIVE.command, [str(worker), str(root / "tools/zip244_fault_backend.py")],
        [target, replay_target], commands, artifacts, jsonl=jsonl, env=_environment("truthful", INTERMEDIATE_TARGET))
    compare_lean(target, target_truthful, expected)
    compare_lean(replay_target, replay_truthful, replay_expected)
    captured = _reply_at(replay_truthful["layers"], REPLAY_TARGET, "replay capture")
    recipient = _reply_at(truthful, REPLAY_TARGET, "replay recipient")
    _equal(captured, {**recipient, "request": serial + 1}, "replay-isolated-request-association")
    controls = [{**_metadata(_POSITIVE), "outcome": "independent-comparison-agrees",
                 "traceLayers": len(target_truthful["layers"]),
                 "truth": "independent-reference-comparison; checked association alone is not truth"}]
    for control in _LATER:
        evidence = _run_fault(root, output, worker, control, target, expected, truthful, commands, artifacts,
                              jsonl=jsonl, compare_lean=compare_lean, replay=captured if control.fault == "replay" else None)
        if control.fault == "replay":
            evidence["replaySource"] = {"id": REPLAY_SOURCE_ID, "sameInputOrdinal": 0,
                                        "sameJobAndOccurrence": True, "capturedFrom": REPLAY_TARGET.record()}
        controls.append(evidence)
    return controls
