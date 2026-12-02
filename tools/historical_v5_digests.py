"""Independent ZIP 244 qualification: bounded original bytes, full trees, and final native results."""
from __future__ import annotations

from collections import defaultdict
from copy import deepcopy
from dataclasses import asdict, dataclass
import hashlib
import json
import os
from pathlib import Path
import struct
from typing import Any

from historical_v5_bytes import _dump, _expect_refusal, _strict_equal, _strict_load
from integrity import read_contract
from observations import identity, source_closure
from qualification import PartialQualification, require, run_process, run_unittest_controls
import v5_cases
import zip244_cases as fixed
import zip244_inventory as inventory
import zip244_reference as reference
import zip244_signed_values as signed
import zip244_transport_controls as transport
from zip244_fault_backend import FAULTS
from zip244_observations import Binding, Lane, ObservationProgress, binding, reconcile_plan

Json = dict[str, Any]
GATE = "v5-zip244-digests"
TARGET = "historical_v5_digest_probe"
FAMILIES = {
    "zip244-frozen-literals", "zip244-effect-tree", "zip244-authorization-tree", "zip244-signing-modes",
    "zip244-invalid-context", "zip244-source-occurrence", "zip244-branch-format", "zip244-previous-outputs",
    "zip244-signed-previous-outputs",
    "zip244-shielded-source-shapes", "zip244-context-binding", "zip244-staged-transport",
    "zip244-native-shared-domain", "zip244-native-refusals", "zip244-implementation-mutations",
    "zip244-coupled-mutations", "zip244-inventory-controls", "zip244-noncanonical-compact",
    "zip244-native-comparator-controls",
    "zip244-prepared-success", "zip244-prepared-mutations", "zip244-probe-admission",
    "zip244-prepared-context-omissions",
    "zip244-prepared-shielded-uses", "zip244-prepared-shielded-refusals", "zip244-prepared-shielded-mutations",
}
SCOPE = ("V5 original effects, authorization fields and explicit signing context; independent messages, "
         "compiled Lean primitive calls and production Zebra final digests; not Script or consensus admission")
# The reference decodes the complete bounded V5 source before checking these
# contextual prerequisites. Only the reviewed reference/interface pairs are
# admissible; neither a source nor an operational error can stand in for one.
_LEAN_REFUSALS = {
    ("context", "undefined-hash-type"): ("context", "hash-type"),
    ("context", "hash-type-width"): ("context", "hash-type"),
    ("context", "single-missing-output"): ("context", "single-output"),
    ("context", "previous-output-count"): ("context", "context-length"),
    ("context", "input-index"): ("context", "input-index"),
    ("context", "previous-output-value"): ("context", "previous-output-value"),
    # The probe uses one error for both dummy-input and no-input targets.
    ("context", "transparent-target"): ("context", "coinbase-target"),
    # The exact reader reports source framing errors at its wire boundary.
    ("source", "noncanonical-compact"): ("wire", "malformed"),
    ("source", "not-v5"): ("wire", "not-v5"),
    ("wire", "trailing-bytes"): ("wire", "trailing-bytes"),
}


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[Json]:
    del assets, archives
    pin = fixed.pin_metadata()
    paths = (pin["path"], "Cargo.lock", "vendor/zebra/Cargo.lock", "requirements/vendor-zebra.json",
             "requirements/current-contract.json",
             "atlas/source/zcash-zips-source/zips/zip-0244.rst", "atlas/source/zcash-zips-source/zips/zip-0225.rst",
             "atlas/source/zcash-zips-source/protocol/protocol.tex", "crates/offline-native/tests/nu63_digest_vectors.rs")
    found = [identity(root / path) for path in paths]
    require(found[0]["sha256"] == pin["sha256"], "wrong frozen ZIP 244 vector file")
    return found


def _reject_fixture_refusal_override(case: Json) -> None:
    require("leanRefusal" not in case, f"{case['id']}: fixture cannot set a Lean refusal")


def _reference(case: Json) -> Json | tuple[str, str]:
    _reject_fixture_refusal_override(case)
    request = case["request"]
    try:
        answer = reference.evaluate(request)
    except reference.ReferenceError as refusal:
        declared = case.get("expectedRefusal")
        require(isinstance(declared, dict), f"{case['id']}: reference refused a declared raw success: {refusal}")
        _strict_equal({"kind": refusal.kind, "code": refusal.code}, declared, f"{case['id']}.reference-refusal")
        key = (refusal.kind, refusal.code)
        require(key in _LEAN_REFUSALS, f"{case['id']}: no reviewed Lean refusal for {key}")
        if key == ("context", "previous-output-value") and case["id"] in signed.SIGNED_VALUE_CASE_IDS:
            return signed.lean_refusal(case, key)
        return _LEAN_REFUSALS[key]
    require("expectedRefusal" not in case, f"{case['id']}: reference accepted a declared refusal")
    if metadata := case.get("expected"):
        _strict_equal({"classification": answer["classification"], "digest": answer["digest"],
                       "domain": {"rootStage": answer["tree"]["stage"],
                                  "personalization": answer["tree"]["personalization"]}}, metadata,
                      f"{case['id']}.fixture")
    if literal := case.get("literal"):
        _strict_equal(answer["digest"], literal["digest"], f"{case['id']}.frozen-literal")
    return answer


def _shape(tree: Json) -> Json:
    return {"stage": tree["stage"], "personalization": tree["personalization"],
            "children": [_shape(child) for child in tree["children"]]}


def _layers(tree: Json, request: Json) -> list[Json]:
    # Independent height-ordered frontier: each node becomes ready exactly
    # one round after its last child. DFS fixes the traversal order within a round.
    levels: dict[int, list[Json]] = defaultdict(list)
    signing = request["signing"]
    index = signing["inputIndex"] if signing and signing["target"] == "transparent" else 0
    scope = {"job": request["job"], "occurrence": request["occurrence"], "index": index}
    if request["request"] is not None:
        scope["request"] = request["request"]

    def visit(node: Json) -> int:
        level = 1 + max((visit(child) for child in node["children"]), default=0)
        levels[level].append(node)
        return level

    maximum = visit(tree)
    result = []
    for level in range(1, maximum + 1):
        requests = [{**scope, **{key: node[key] for key in ("stage", "personalization", "input")}}
                    for node in levels[level]]
        result.append({"requests": requests, "replies": [{**message, "digest": node["digest"]}
                      for message, node in zip(requests, levels[level], strict=True)]})
    return result


def _refused(request: Json, provider: str, reason: tuple[str, str]) -> Json:
    return {"request": request, "provider": provider, "status": "refused", "kind": reason[0], "code": reason[1]}


def compare_lean(request: Json, observed: Json, expected: Json | tuple[str, str]) -> Binding:
    if isinstance(expected, tuple):
        required = {**_refused(request, "lean-staged", expected), "layers": []}
    else:
        # Put the exact transcript first so a well-associated but false digest
        # fails at the primitive response that introduced it, not just at root.
        required = {"layers": _layers(expected["tree"], request), "tree": _shape(expected["tree"]),
                    **{key: expected[key] for key in ("request", "status", "classification", "source", "digest")},
                    "provider": "lean-staged"}
    _strict_equal(observed, required, f"{request['id']}.lean")
    return binding(request, "lean-staged")


@dataclass(frozen=True)
class NativeRequirement:
    applicable: bool
    refusal: tuple[str, str] | None
    basis: str


_EXTRA_SHARED = {"outputs-only-id", "outputs-only-shielded", "nu5-empty-id", "nu62-empty-id"}
_SHARED_SIGNING = {"zip244-previous-script-compact-252", "zip244-previous-script-compact-253",
                   "zip244-p2sh-outer-scriptpubkey"}


def _native_requirement(case: Json, expected: Json | tuple[str, str], typed: dict[str, Json]) -> NativeRequirement:
    identifier, request = case["id"], case["request"]
    refusal = None
    declaration: Json = {"expectation": "inapplicable"}
    basis = "raw-only witness; no production API comparison is claimed"
    if identifier in signed.SIGNED_VALUE_CASE_IDS:
        policy = signed.native_policy_details(case, expected)
        require(not policy.applicable or isinstance(expected, dict),
                f"{identifier}: a typed signed-value case lies outside raw context validity")
        declaration, refusal, basis = policy.declaration(), policy.refusal, policy.basis
    elif identifier in typed:
        # The independent registry pins the bounded authored source and the
        # Zebra predicate for each of these reader-domain witnesses.
        declaration = typed[identifier]
        require(isinstance(expected, dict), f"{identifier}: native reader witness did not decode as raw V5")
        basis = declaration["predicate"]
        if declaration["expectation"] == "refused":
            refusal = ("typed-reader", "rejected")
    elif identifier in _EXTRA_SHARED:
        declaration = {"expectation": "success"}
        basis = "reviewed original V5 presence or known-branch control"
    elif ((isinstance(expected, dict) and identifier.startswith("zip244-literal-")) or
          identifier.startswith("zip244-mode-nonzero-") or identifier in _SHARED_SIGNING):
        declaration = {"expectation": "success", "kind": "zebra-production"}
        basis = "pinned digest or reviewed signing-context witness on a typed source"
    elif expected == ("wire", "trailing-bytes"):
        refusal = ("source-fidelity", "trailing-bytes")
        declaration = {"expectation": "refused", "kind": refusal[0], "code": refusal[1]}
        basis = "bounded interval exceeds the independently decoded V5 stop"
    elif isinstance(expected, tuple) and expected[0] == "context":
        # The reference code was checked against independent evaluation.
        # The actual JSON types determine Zebra typed request eligibility.
        reference_code = case["expectedRefusal"]["code"]
        signing = request["signing"]
        if reference_code == "hash-type-width" and type(signing["hashType"]) is not int:
            declaration["predicate"] = "JSON lexical/type edge"
            basis = "boolean or fractional tag cannot be decoded as a Zebra integer"
        elif reference_code == "input-index" and type(signing["inputIndex"]) is not int:
            declaration["predicate"] = "JSON boolean is not an integer"
            basis = "boolean index cannot be decoded as a Zebra integer"
        elif reference_code in {"undefined-hash-type", "hash-type-width", "single-missing-output",
                                "previous-output-count", "input-index", "transparent-target"}:
            code = expected[1]
            if reference_code == "transparent-target":
                source = reference.parse(bytes.fromhex(request["sourceHex"]), request["start"], request["limit"])
                code = "coinbase-target" if reference.classification(source) == "coinbase" else "signing-context"
                reference_code = code
            refusal = ("observer-precondition", code)
            declaration = {"expectation": "refused", "kind": refusal[0], "code": reference_code}
            basis = "well-formed bounded V5 source and typed request; intended observer guard"
    elif identifier.startswith("mixed-"):
        basis = "the native API consumes a transaction interval, not the original block occurrence"
    elif expected in (("wire", "malformed"), ("wire", "not-v5")):
        basis = "reviewed raw wire refusal; no typed V5 comparison is claimed"
    _strict_equal(case.get("native"), declaration, f"{identifier}.native applicability")
    return NativeRequirement(declaration["expectation"] != "inapplicable", refusal, basis)


def _native_success(expected: Json) -> Json:
    return {**{key: expected[key] for key in ("request", "status", "classification", "source", "digest")},
            "provider": "zebra-production"}


def compare_native(request: Json, observed: Json, expected: Json | tuple[str, str],
                   refusal: tuple[str, str] | None) -> Binding:
    provider = "zebra-production"
    label = f"{request['id']}.zebra"
    if refusal is None:
        require(isinstance(expected, dict), f"{label}: native success lies outside its raw domain")
        required = _native_success(expected)
    else:
        required = _refused(request, provider, refusal)
    _strict_equal(observed.get("status"), required["status"], f"{label}.status")
    _strict_equal(observed, required, label)
    return binding(request, provider)


def _jsonl(root: Path, output: Path, label: str, argv: list[str], requests: list[Json],
           commands: list[Json], artifacts: list[Json], *, env: dict[str, str] | None = None,
           lane: Lane | None = None) -> list[Json]:
    request_file = output / f"{label}.requests.jsonl"
    with request_file.open("x", encoding="utf-8") as out:
        for request in requests:
            out.write(json.dumps(request, separators=(",", ":"), allow_nan=False) + "\n")
    artifacts.append(identity(request_file))
    if lane is not None:
        # Audit what is actually on stdin, not an earlier in-memory list.
        with request_file.open(encoding="utf-8") as supplied:
            lane.check_dispatch(_strict_load(line, label) for line in supplied)
    require(requests, f"{label}: empty evidence batch")
    command_index = len(commands)
    lines = []
    try:
        _, stdout, _ = run_process(root, output, label, argv, commands, stdin=request_file, timeout=180, env=env)
    finally:
        if lane is not None and len(commands) > command_index:
            # run_process records launched invocations even if the child
            # subsequently exits unsuccessfully or times out.
            command = commands[command_index]
            command["attemptedRequests"] = len(requests)
            captured = command["stdout"]
            lines = Path(captured["path"]).read_bytes().splitlines()
            lane.record_execution(captured, len(lines))
    if lane is not None:
        rows = lane.record_return(_strict_load(line.decode("utf-8"), label) for line in lines)
    else:
        rows = [_strict_load(line, label) for line in Path(stdout).read_text().splitlines()]
        require(len(rows) == len(requests) and all(isinstance(row, dict) for row in rows),
                f"{label}: missing, surplus, or non-object response")
    commands[command_index].update(executions=len(rows), scope=SCOPE, observationLevel="component")
    return rows


def _source_cases(root: Path, rows: list[Json]) -> tuple[list[Json], list[Json], list[tuple[str, str, bool]],
                                                          list[tuple[Json, tuple[str, str]]]]:
    old = {case["id"]: case for case in v5_cases.cases(root)}
    extra, blocks, pairs, wrong = [], [], [], []
    no_inputs = {"target": "shielded", "inputIndex": None, "hashType": None, "previousOutputs": []}
    asymmetric = old["v5-asymmetric-multi"]
    orig_raw = asymmetric["raw"]
    orig_start, orig_stop = asymmetric["input"]["start"], asymmetric["expected"]["source"]["stop"]
    shielded = {**no_inputs, "previousOutputs": fixed._previous_context(
        len(reference.parse(orig_raw, orig_start, orig_stop).inputs), long_script=True)}

    def add(out: list[Json], name: str, family: str, raw: bytes, *, start: int = 0, limit: int | None = None,
            op: str = "txid", signing: Json | None = None, occurrence: int = 0, native: bool = False) -> Json:
        job = 100_000 + len(extra) + len(blocks)
        request = {"id": name, "job": job, "occurrence": occurrence, "request": job if signing is not None else None,
                   "start": start, "limit": len(raw) if limit is None else limit, "sourceHex": raw.hex(),
                   "operation": op, "signing": signing}
        row = {"id": name, "family": family, "request": request,
               "native": {"expectation": "success" if native else "inapplicable"}}
        out.append(row)
        return row

    empty = old["v5-presence-all-absent"]["raw"]
    # Outputs-only still hashes an active transparent parent with empty
    # prevout/sequence children, then uses the TxID-equivalent shielded path.
    output_only = empty[:20] + b"\x00\x01" + struct.pack("<q", 73) + b"\x01\x51\0\0\0"
    add(extra, "outputs-only-id", "zip244-effect-tree", output_only, native=True)
    add(extra, "outputs-only-shielded", "zip244-shielded-source-shapes", output_only,
        op="signature", signing=no_inputs, native=True)
    pairs.append(("outputs-only-id", "outputs-only-shielded", True))
    add(extra, "nu5-empty-id", "zip244-branch-format", empty, native=True)
    newer = empty[:8] + struct.pack("<I", 0x5437F330) + empty[12:]
    add(extra, "nu62-empty-id", "zip244-branch-format", newer, native=True)
    pairs.append(("nu5-empty-id", "nu62-empty-id", False))

    seed = old["v5-mixed-v1-effective-v2-v3-v4-two-v5"]
    known = seed["blockTransactions"]
    header = seed["raw"][:known[0]["location"][0] - 1]
    txs = [bytes.fromhex(tx["wireHex"]) for tx in known]
    require(known[2]["classification"] == "v3" and known[4]["classification"] == "v4" and len(txs) == 6,
            "mixed V5/V3/V4 witness has lost its neighbors")
    sibling = txs[3][:12] + bytes((txs[3][12] ^ 1,)) + txs[3][13:]
    mixed = v5_cases._mixed_case("zip244-multiple-v5", header, [*txs[:5], sibling, txs[3], txs[5]], 3,
                                {"kind": "synthetic-source-occurrence"})
    for occurrence in mixed["v5Occurrences"]:
        start, stop = occurrence["location"]
        signing = no_inputs if occurrence["index"] == 7 else shielded
        for op, context in (("txid", None), ("authorization", None), ("signature", signing)):
            row = add(blocks, f"mixed-{occurrence['index']}-{op}", "zip244-source-occurrence", mixed["raw"],
                      start=start, limit=stop, occurrence=occurrence["index"], op=op, signing=context)
            row["request"]["job"] = 100_000  # All operations belong to the same original block.
    for op in ("txid", "authorization", "signature"):
        pairs.extend(((f"mixed-3-{op}", f"mixed-5-{op}", op == "authorization"),
                      (f"mixed-3-{op}", f"mixed-6-{op}", True),
                      (f"mixed-3-{op}", f"mixed-7-{op}", False)))
    good = blocks[0]["request"]
    wrong.extend((({**good, "id": "mixed-wrong-v5-range", "occurrence": 5}, ("occurrence", "source-interval")),
                  ({**good, "id": "mixed-right-range-v3-index", "occurrence": 2}, ("occurrence", "not-v5")),
                  ({**good, "id": "mixed-right-range-no-occurrence", "occurrence": 99}, ("occurrence", "not-v5"))))
    # These first-party raw encodings are rejection witnesses, not V6 support.
    v6 = struct.pack("<II", 0x80000006, 0xD884B698) + empty[8:]
    for fmt, raw in (("v4", txs[4]), ("v6", v6)):
        row = add(extra, f"no-v5-digest-for-{fmt}", "zip244-branch-format", raw)
        row["expectedRefusal"] = {"kind": "source", "code": "not-v5"}

    for op, signing in (("txid", None), ("authorization", None), ("signature", shielded)):
        add(extra, f"asymmetric-base-{op}", "zip244-authorization-tree", orig_raw, start=orig_start,
            limit=orig_stop, op=op, signing=signing)
    by_id = {row["id"]: row for row in rows}
    for left, identifier, auth_only in inventory.REQUIRED_DISTINGUISHING_PAIRS:
        if left != "asymmetric-base-txid" or identifier not in by_id:
            continue
        case = by_id[identifier]
        pairs.append(("asymmetric-base-txid", case["id"], auth_only))
        raw = bytes.fromhex(case["request"]["sourceHex"])
        for op, signing in (("authorization", None), ("signature", shielded)) if auth_only else (("authorization", None),):
            label = f"{case['id']}-{op}"
            add(extra, label, "zip244-authorization-tree", raw, start=orig_start, limit=orig_stop, op=op, signing=signing)
            pairs.append((f"asymmetric-base-{op}", label, auth_only == (op == "signature")))
    previous = shielded["previousOutputs"]
    changed_amount = [{**previous[0], "value": previous[0]["value"] + 1}, *previous[1:]]
    changed_script = [{**previous[0], "scriptPubKey": "51"}, *previous[1:]]
    vectors = (row["previousOutputs"] for row in fixed.zebra_vectors(root))
    foreign_coins = next(coins for coins in vectors if len(coins) == len(previous) and coins != previous)
    for label, inputs in (("reordered", list(reversed(previous))), ("duplicated", [previous[0]] * len(previous)),
                          ("unselected-amount", changed_amount), ("unselected-script", changed_script),
                          ("other-transaction", foreign_coins)):
        add(extra, f"shielded-context-{label}", "zip244-previous-outputs", orig_raw, start=orig_start, limit=orig_stop,
            op="signature", signing={**shielded, "previousOutputs": inputs})
        pairs.append(("asymmetric-base-signature", f"shielded-context-{label}", False))
    # Use the same independently generated previous-output vector before the
    # substitution in each ACP/non-ACP pair, not a separately supplied selected output.
    for tag in (1, 0x81):
        add(extra, f"context-base-{tag}", "zip244-previous-outputs", orig_raw, start=orig_start, limit=orig_stop, op="signature",
            signing={"target": "transparent", "inputIndex": 1, "hashType": tag, "previousOutputs": previous})
    for left, identifier, preserved in inventory.REQUIRED_DISTINGUISHING_PAIRS:
        if left.startswith("context-base-") and identifier in by_id:
            pairs.append((left, identifier, preserved))
    for label, raw in (("no-inputs", empty), ("coinbase", fixed.zebra_vectors(root)[1]["tx"])):
        target = {"target": "transparent", "inputIndex": 0, "hashType": 1, "previousOutputs": []}
        row = add(extra, f"transparent-refused-{label}", "zip244-invalid-context", raw, op="signature", signing=target)
        row["native"] = {"expectation": "refused", "kind": "observer-precondition",
                         "code": "coinbase-target" if label == "coinbase" else "signing-context"}
        row["expectedRefusal"] = {"kind": "context", "code": "transparent-target"}
    return extra, blocks, pairs, wrong


def _comparator_control(cases: list[Json]) -> Json:
    case = next(case for case in cases if case["id"] == "zip244-literal-00-txid")
    expected = _reference(case)
    require(isinstance(expected, dict), "frozen comparator control unexpectedly refused")
    observed = {"layers": _layers(expected["tree"], case["request"]), "tree": _shape(expected["tree"]),
                **{key: expected[key] for key in ("request", "status", "classification", "source", "digest")},
                "provider": "lean-staged"}
    observed["digest"] = "00" * 32
    diagnostic = _expect_refusal(lambda: compare_lean(case["request"], observed, expected),
                                 "lean-comparator-digest-binding")
    require(diagnostic.endswith(".digest: JSON value differs"),
            f"lean comparator control reached the wrong comparison: {diagnostic}")
    return {"id": "lean-comparator-digest-binding", "outcome": "rejected", "diagnostic": diagnostic}


def _refusal_override_control(cases: list[Json]) -> Json:
    identifier = "zip244-refusal-policy-override"
    case = next(case for case in cases if case["id"] == "zip244-literal-00-invalid-single")
    poison = {**case, "leanRefusal": ("wire", "malformed")}
    try:
        _reference(poison)
    except ValueError as error:
        require(str(error).endswith(": fixture cannot set a Lean refusal"),
                f"{identifier}: wrong refusal boundary: {error}")
        return {"id": identifier, "outcome": "rejected", "diagnostic": str(error)}
    raise ValueError(f"{identifier}: expected refusal of fixture override")


def _native_comparator_controls(cases: dict[str, Json], expected: dict, domain: dict[str, NativeRequirement]) -> list[Json]:
    literal = "zip244-literal-00-txid"
    signed = "zip244-mode-nonzero-sighash-all"
    rejected = "zip244-literal-00-invalid-single"
    proper = _native_success(expected[literal])
    proper_signed = _native_success(expected[signed])
    reason = domain[rejected].refusal
    require(all(domain[identifier].applicable and domain[identifier].refusal is None for identifier in (literal, signed))
            and domain[rejected].applicable and reason == ("observer-precondition", "single-output"),
            "native comparator witnesses lack their reviewed domain")
    refusal = _refused(cases[rejected]["request"], "zebra-production", reason)
    context_changed = deepcopy(proper_signed["request"])
    context_changed["signing"]["previousOutputs"][0]["value"] += 1
    checks = (
        ("digest-binding", literal, {**proper, "digest": "00" * 32}, ".digest"),
        ("foreign-source-echo", literal,
         {**proper, "request": cases["zip244-literal-01-txid"]["request"]}, ".request.id"),
        ("foreign-context-echo", signed, {**proper_signed, "request": context_changed},
         ".request.signing.previousOutputs[0].value"),
        ("source-interval", literal, {**proper, "source": {**proper["source"], "stop": proper["source"]["stop"] - 1}},
         ".source.stop"),
        ("classification", literal, {**proper, "classification": "coinbase"}, ".classification"),
        ("unexpected-success", rejected, {**proper, "request": refusal["request"]}, ".status"),
        ("wrong-refusal-layer", rejected, {**refusal, "kind": "typed-reader", "code": "rejected"}, ".kind"),
        ("unexpected-resource-limit", rejected, {**refusal, "kind": "resource", "code": "source-length"}, ".kind"),
    )
    controls = []
    for name, identifier, changed, marker in checks:
        label = f"native-comparator-{name}"
        diagnostic = _expect_refusal(lambda: compare_native(cases[identifier]["request"], changed, expected[identifier],
                                                            domain[identifier].refusal), label)
        require(f".zebra{marker}" in diagnostic and diagnostic.endswith(": JSON value differs"),
                f"{label}: wrong comparison boundary: {diagnostic}")
        controls.append({"id": label, "outcome": "rejected", "diagnostic": diagnostic})
    for identifier, observation in ((literal, proper), (signed, proper_signed), (rejected, refusal)):
        request = cases[identifier]["request"]
        compared = compare_native(request, observation, expected[identifier], domain[identifier].refusal)
        require(compared == binding(request, "zebra-production"), f"{identifier}: truthful comparator control omitted")
    return controls


_CASE_FAMILIES = {
    "zip244-frozen-literal": "zip244-frozen-literals",
    "zip244-raw-corpus": "zip244-effect-tree", "zip244-ciphertext-boundaries": "zip244-effect-tree",
    "zip244-auth-exclusions": "zip244-authorization-tree", "zip244-auth-framing": "zip244-authorization-tree",
    "zip244-effect-inclusions": "zip244-effect-tree", "zip244-native-domain": "zip244-effect-tree",
    "zip244-invalid-hash-tags": "zip244-invalid-context", "zip244-invalid-single": "zip244-invalid-context",
    "zip244-unusual-json-integers": "zip244-invalid-context", "zip244-trailing-source": "zip244-branch-format",
    "zip244-context-substitution": "zip244-previous-outputs", "zip244-script-distinction": "zip244-previous-outputs",
    "zip244-previous-output-framing": "zip244-previous-outputs",
}

def _transport(root: Path, output: Path, worker: Path, backend: Path, target: Json, expected: Json,
               commands: list[Json], artifacts: list[Json]) -> list[Json]:
    controls = []
    fault_provider = root / "tools/zip244_fault_backend.py"
    for fault, code in FAULTS.items():
        observed, = _jsonl(root, output, f"transport-{fault}", [str(worker), str(fault_provider)],
                           [target], commands, artifacts, env=os.environ | {"ZPOON_ZIP244_TRANSPORT_FAULT": fault})
        if fault == "exact-echo-wrong-digest":
            require(observed.get("status") == "ok" and observed["digest"] != expected["digest"]
                    and len(observed["layers"]) >= 3, "false digest did not propagate through checked associations")
            diagnostic = _expect_refusal(lambda: compare_lean(target, observed, expected), fault)
            require(".layers[0].replies[0].digest" in diagnostic, "wrong digest not detected by independent leaf comparison")
        else:
            trace = observed.get("layers")
            require(isinstance(trace, list) and len(trace) == 1, f"{fault}: made a dependent call after a bad batch")
            _strict_equal(observed, {**_refused(target, "lean-staged", ("transport", code)), "layers": trace}, fault)
            _strict_equal(trace[0]["requests"], _layers(expected["tree"], target)[0]["requests"], f"{fault}.first-batch")
            diagnostic = code
        controls.append({"id": fault, "outcome": diagnostic})
    limited, = _jsonl(root, output, "transport-message-budget", [str(worker), str(backend), "--max-input-bytes", "0"],
                      [target], commands, artifacts)
    compare_lean(target, limited, ("resource", "input-limit"))
    controls.append({"id": "message-budget", "outcome": "resource-before-exchange"})

    person, raw = b"ZTxIdHeadersHash", bytes.fromhex("15770080ff")
    request = {"job": 98, "occurrence": 17, "stage": "primitive", "index": 0,
               "personalization": person.hex(), "input": raw.hex()}
    request_file = output / "primitive-parameters.request.json"
    _dump(request_file, [request])
    _, stdout, _ = run_process(root, output, "primitive-parameters", [str(backend)], commands, timeout=20, stdin=request_file)
    commands[-1].update(executions=1, scope=SCOPE, observationLevel="component")
    artifacts.append(identity(request_file))
    expected_bytes = hashlib.blake2b(raw, digest_size=32, person=person).digest()
    _strict_equal(_strict_load(Path(stdout).read_text(), "primitive-parameters"),
                  [{**request, "digest": expected_bytes.hex()}], "primitive-parameters")
    wrong = {"blake2b-512-truncation": hashlib.blake2b(raw, digest_size=64, person=person).digest()[:32],
             "personalization-as-prefix": hashlib.blake2b(person + raw, digest_size=32).digest(),
             "display-order": expected_bytes[::-1]}
    require(expected_bytes not in wrong.values(), "primitive parameter witness does not distinguish an incorrect construction")
    controls.extend({"id": key, "outcome": "distinguished"} for key in wrong)
    return controls


def run(root: Path, output: Path, arguments) -> tuple[dict, list, list]:
    progress = ObservationProgress()
    partial = getattr(arguments, "partial_qualification", None) or PartialQualification()
    partial.report = progress.snapshot
    commands, artifacts = partial.cases, partial.artifacts
    fixtures = fixed.qualification_cases(root)
    extra, blocks, pairs, wrong_blocks = _source_cases(root, fixtures)
    raw_cases = fixtures + extra
    for job, case in enumerate(raw_cases):
        case["request"] = {**case["request"], "job": job}
    cases = raw_cases + blocks
    progress.generated = tuple(binding(request, "lean-staged") for request in
                               [case["request"] for case in cases] + [request for request, _ in wrong_blocks])
    progress.last_established = "generated"
    progress.phase = "inventory"
    inventory_report = inventory.validate(root, cases, pairs, wrong_blocks)
    progress.last_established = "inventory"
    progress.phase = "provider-plan"
    inventory_controls = inventory.exercise_controls(root, cases, pairs, wrong_blocks)
    comparator_controls = [_comparator_control(cases), _refusal_override_control(cases)]
    by_id = {case["id"]: case for case in cases}
    required = set(inventory_report["requiredCases"])
    wrong_ids = inventory.required_wrong_block_ids()
    block_ids = {identifier for identifier in required - wrong_ids if identifier.startswith("mixed-")}
    expected = {identifier: _reference(case) for identifier, case in by_id.items()}
    typed = inventory_report["typedNativeCases"]
    native_domain = {identifier: _native_requirement(case, expected[identifier], typed)
                     for identifier, case in by_id.items()}
    native_controls = _native_comparator_controls(by_id, expected, native_domain)
    native_domain.update({identifier: NativeRequirement(False, None, "original block occurrence refusal; no native lane")
                          for identifier in wrong_ids})
    applicability = {identifier: entry.applicable for identifier, entry in native_domain.items()}
    native_ids = {identifier for identifier, eligible in applicability.items() if eligible}
    lanes = {
        "lean-zip244-exact": Lane("lean-zip244-exact", "lean-staged", required - block_ids - wrong_ids,
                                 (case["request"] for case in cases if case["id"] not in block_ids)),
        "lean-zip244-block": Lane("lean-zip244-block", "lean-staged", block_ids,
                                 (case["request"] for case in cases if case["id"] in block_ids)),
        "lean-zip244-block-refusals": Lane("lean-zip244-block-refusals", "lean-staged", wrong_ids,
                                          (request for request, _ in wrong_blocks)),
        "zebra-zip244": Lane("zebra-zip244", "zebra-production", required & native_ids,
                             (case["request"] for case in cases if case["id"] in native_ids)),
    }
    reconcile_plan(progress.generated, (lane for lane in lanes.values() if lane.provider == "lean-staged"),
                   lanes["zebra-zip244"], applicability)
    progress.lanes = lanes
    progress.last_established = "reconciled-plan"
    progress.phase = "controls-before-dispatch"

    worker = root / "lean/.lake/build/bin" / TARGET
    backend = arguments.blake_backend.resolve(strict=True)
    zebra = arguments.zebra_zip244.resolve(strict=True)
    executable_bindings = [identity(path, executable=True) for path in (worker, backend, zebra)]
    inputs = input_identities(root, None, None)
    before = source_closure(root)
    contract = read_contract(root / "requirements/current-contract.json")["digest"]
    require(os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256", contract) == contract,
            "ZIP244 selected contract differs from the external expectation")
    inventory_report.update(sourceSha256=before, contractSha256=contract)
    counts = dict.fromkeys(FAMILIES, 0)
    counts["zip244-inventory-controls"] = len(inventory_controls) + len(comparator_controls)
    counts["zip244-native-comparator-controls"] = len(native_controls)
    for family, script in (("zip244-inventory-controls", "zip244_inventory_controls.py"),
                           ("zip244-inventory-controls", "zip244_semantic_obligations.py"),
                           ("zip244-inventory-controls", "zip244_prepared_controls.py"),
                           ("zip244-noncanonical-compact", "v5_zip244_reference.py")):
        results, recorded, files = run_unittest_controls(root, output, gate=GATE, tests=(script,), family=family)
        counts[family] += results[family]
        commands.extend(recorded)
        artifacts.extend(files)
    progress.phase = "workers"
    actual = {}
    for label, batch, options in (("lean-zip244-exact", raw_cases, []),
                                  ("lean-zip244-block", blocks, ["--block-source"])):
        lane = lanes[label]
        progress.active_lane = lane
        responses = _jsonl(root, output, label, [str(worker), str(backend), *options],
                           [case["request"] for case in batch], commands, artifacts, lane=lane)
        for case, response in zip(batch, responses, strict=True):
            identifier = case["id"]
            lane.record_comparison(compare_lean(case["request"], response, expected[identifier]))
            actual[identifier] = response
            family = _CASE_FAMILIES.get(case["family"], case["family"])
            require(identifier not in required or family in counts, f"{identifier}: missing curated evidence family")
            if family in counts:
                counts[family] += 1
    label = "lean-zip244-block-refusals"
    progress.active_lane = lanes[label]
    refusals = _jsonl(root, output, label, [str(worker), str(backend), "--block-source"],
                      [request for request, _ in wrong_blocks], commands, artifacts, lane=lanes[label])
    for (request, reason), observed in zip(wrong_blocks, refusals, strict=True):
        lanes[label].record_comparison(compare_lean(request, observed, reason))
        counts["zip244-source-occurrence"] += 1
    for left, right, preserved in pairs:
        require((actual[left]["digest"] == actual[right]["digest"]) is preserved,
                f"{left}/{right}: original-field or context distinguishing relation failed")
    signed.validate_actual_cases(actual)
    # Equal transaction bytes still have different source association. For
    # distinct bytes, repairing the transport coordinates also must not hide
    # a sibling's substituted interior messages and digests.
    occurrence_controls = []
    for receiving, fix_coordinates, marker in ((5, True, ".layers[0].requests[0].input"),
                                                (6, False, ".layers[0].requests[0].occurrence")):
        recipient = f"mixed-{receiving}-txid"
        foreign = deepcopy(actual[recipient])
        donor = actual["mixed-3-txid"]
        foreign.update({key: deepcopy(donor[key]) for key in ("layers", "tree", "digest")})
        if fix_coordinates:
            for layer in foreign["layers"]:
                for message in layer["requests"] + layer["replies"]:
                    message["occurrence"] = receiving
        diagnostic = _expect_refusal(lambda: compare_lean(foreign["request"], foreign, expected[recipient]),
                                     f"foreign-occurrence-tree-{receiving}")
        require(marker in diagnostic and diagnostic.endswith("JSON value differs"),
                f"foreign occurrence control did not reach its intended comparison: {diagnostic}")
        occurrence_controls.append({"id": recipient, "result": diagnostic})
    counts["zip244-source-occurrence"] += len(occurrence_controls)

    native_cases = [case for case in cases if case["id"] in native_ids]
    native_lane = lanes["zebra-zip244"]
    progress.active_lane = native_lane
    native = _jsonl(root, output, native_lane.label, [str(zebra)], [case["request"] for case in native_cases],
                    commands, artifacts, lane=native_lane)
    for case, observed in zip(native_cases, native, strict=True):
        identifier = case["id"]
        refusal = native_domain[identifier].refusal
        native_lane.record_comparison(compare_native(case["request"], observed, expected[identifier], refusal))
        family = "zip244-native-shared-domain" if refusal is None else "zip244-native-refusals"
        counts[family] += 1
    lane_records = {label: lane.finish() for label, lane in lanes.items()}
    progress.active_lane = None
    progress.last_established = "worker-comparisons"
    progress.phase = "transport-controls"
    native_by_boundary: dict[str, list[str]] = defaultdict(list)
    for row in lane_records[native_lane.label]["independentlyCompared"]:
        reason = native_domain[row["case"]].refusal
        native_by_boundary["success" if reason is None else reason[0]].append(row["case"])

    witness = next(case for case in cases if case["id"] == "zip244-mode-nonzero-sighash-all")
    controls = _transport(root, output, worker, backend, witness["request"], expected[witness["id"]], commands, artifacts)
    targeted = next(case for case in cases if case["id"] == transport.TRANSPORT_TARGET_ID)
    later_controls = transport.run(root, output, worker, targeted["request"], expected[targeted["id"]],
                                   commands, artifacts, jsonl=_jsonl, layers=_layers, compare_lean=compare_lean)
    require(tuple(row["id"] for row in later_controls) == transport.MANDATORY_CONTROL_IDS,
            "ZIP244 later dependency-layer experiments did not execute as required")
    controls.extend(later_controls)
    counts["zip244-staged-transport"] = len(controls)
    lake = os.environ.get("ZPOON_LAKE", "lake")
    run_process(root / "lean", output, "zip244-historical-proof-build",
                [lake, "build", "Zcash.Validation.Historical.V5PreparedEndpointProofs",
                 "Zcash.Transaction.SignatureDigest.V5.NoninterferenceProofs"], commands, timeout=120)
    commands[-1].update(executions=1, scope=SCOPE, observationLevel="component")
    progress.phase = "prepared-controls"
    import zip244_prepared_controls as prepared
    prepared_report, prepared_commands, prepared_files = prepared.run(root, output / "prepared")
    context_checks = prepared_report["contextChecks"]
    require(len(context_checks) == len(prepared.CONTEXT_GUARDS) and
            all(row == {"id": identifier, "expected": outcome, "outcome": outcome, "passed": True} and
                row["passed"] is True
                for row, (identifier, outcome) in zip(context_checks, prepared.CONTEXT_GUARDS, strict=True)),
            "ZIP244 executable historical prefix outcomes differ")
    context_omission = prepared_report["contextOmission"]
    require(context_omission["id"] == prepared.CONTEXT_OMISSION_ID and
            context_omission["outcome"] == "receipt-rejected" and context_omission["compiledModules"] == 1 and
            len(context_omission["commands"]) == 2 and
            all(step["exitCode"] == 0 for step in context_omission["commands"]) and
            "context guard IDs do not match" in context_omission["diagnostic"],
            "ZIP244 compiled prefix omission did not reach the receipt consumer")
    counts["zip244-prepared-context-omissions"] = 1
    require(prepared_report["aggregateUseOverlap"] == ["zip244-prepared-coinbase-sapling-binding"] and
            tuple(row["id"] for row in prepared_report["mutations"]) == prepared.MUTATION_IDS and
            all(row["outcome"] == "semantic-mismatch" for row in prepared_report["mutations"]),
            "ZIP244 public prepared signing controls were skipped or did not reach their intended boundary")
    counts["zip244-context-binding"] += len(context_checks)
    counts["zip244-prepared-mutations"] = len(prepared.MUTATION_IDS) - len(prepared.PREPARED_USE_MUTATION_IDS)
    for field, names, expected_outcome, family in (
        ("successes", prepared.SUCCESS_FIXTURES, "accepted", "zip244-prepared-success"),
        ("useGuards", prepared.PREPARED_USE_GUARDS, "accepted", "zip244-prepared-shielded-uses"),
        ("useNegativeGuards", prepared.PREPARED_USE_NEGATIVE_GUARDS, "missing-authorization",
         "zip244-prepared-shielded-refusals"),
    ):
        rows = prepared_report[field]
        require(tuple(row["id"] for row in rows) == tuple(names) and
                all(row["passed"] is True and row["expected"] == row["outcome"] == expected_outcome for row in rows),
                f"ZIP244 compiled prepared shielded evidence omitted or changed {field}")
        counts[family] = len(rows)
    counts["zip244-prepared-success"] -= len(prepared_report["aggregateUseOverlap"])
    use_mutations = prepared_report["useMutations"]
    require(tuple(row["id"] for row in use_mutations) == prepared.PREPARED_USE_MUTATION_IDS and
            all(row["outcome"] == "semantic-mismatch" and row["checks"] and row["diagnostics"]
                for row in use_mutations), "ZIP244 compiled shielded-use mutants were skipped or failed at the wrong boundary")
    counts["zip244-prepared-shielded-mutations"] = len(use_mutations)
    commands.extend(prepared_commands)
    artifacts.extend(prepared_files)
    progress.last_established = "prepared-controls"
    progress.phase = "admission-controls"

    import zip244_admission_controls as admission
    admission_dir = output / "admission"
    admission_counts, admission_commands, admission_files = admission.run(root, admission_dir, backend, lake=lake)
    require(admission_counts == {"zip244-admission": len(admission.CASE_IDS)}, "ZIP244 bounded admission omitted a control")
    counts["zip244-probe-admission"] = admission_counts["zip244-admission"]
    commands.extend(admission_commands)
    artifacts.extend(admission_files)
    progress.last_established = "admission-controls"
    progress.phase = "digest-mutations"

    from zip244_mutations import COUPLED_IDS, IMPLEMENTATION_IDS, run as run_mutations
    mutations, evidence = run_mutations(root, output / "mutations")
    specific_mutations = {"effect-empty-message-zero-byte", "effect-transparent-child-zero-digest",
                          "authorization-sapling-arrays-swapped", "authorization-sapling-per-spend-interleaved",
                          "signing-previous-output-range", "signing-previous-output-twos-complement"}
    require(len(COUPLED_IDS) >= 4 and specific_mutations <= set(IMPLEMENTATION_IDS) and
            tuple(row["id"] for row in mutations) == COUPLED_IDS + IMPLEMENTATION_IDS and
            all(row["outcome"] == "semantic-mismatch" and row["diagnostics"] for row in mutations) and
            all(row["proofTargets"] and row["rebuildModules"] for row in mutations[:len(COUPLED_IDS)]),
            "ZIP244 semantic experiments were skipped or did not fail their frozen witnesses")
    counts["zip244-coupled-mutations"] = len(COUPLED_IDS)
    counts["zip244-implementation-mutations"] = len(IMPLEMENTATION_IDS)
    artifacts.extend(evidence)
    require(all(count > 0 for count in counts.values()), "ZIP244 required evidence family is missing")
    require(source_closure(root) == before and input_identities(root, None, None) == inputs and
            [identity(path, executable=True) for path in (worker, backend, zebra)] == executable_bindings,
            "ZIP244 source, vectors, or executables changed during qualification")
    comparison = output / "zip244-comparison.json"
    _dump(comparison, {"schemaVersion": 3, "gate": GATE, "scope": SCOPE,
                       "sourceSha256": before, "contractSha256": contract,
                       "boundInputs": inputs, "executables": executable_bindings, "families": counts,
                       "inventory": inventory_report, "inventoryControls": inventory_controls,
                       "observationPlan": {"generated": [asdict(entry) for entry in progress.generated],
                                           "lanes": lane_records,
                                           "nativeDomain": {identifier: asdict(entry)
                                                            for identifier, entry in native_domain.items()}},
                       "nativeComparisonsByBoundary": native_by_boundary,
                       "comparatorControls": comparator_controls, "nativeComparatorControls": native_controls,
                       "fixtures": cases, "reference": expected, "lean": actual,
                       "zebra": native, "blockRefusals": refusals, "distinguishingPairs": pairs,
                       "signedValuePairs": signed.SIGNED_VALUE_PAIRS,
                       "foreignOccurrenceControls": occurrence_controls, "transportControls": controls,
                       "prepared": prepared_report, "admission": identity(admission_dir / "report.json"),
                       "mutations": mutations})
    artifacts.append(identity(comparison))
    return counts, commands, artifacts
