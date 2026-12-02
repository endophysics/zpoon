"""Independent ZIP 244 qualification: bounded original bytes, full trees, and final native results."""
from __future__ import annotations

from collections import defaultdict
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import struct
from typing import Any

from historical_v5_bytes import _dump, _expect_refusal, _strict_equal, _strict_load
from observations import identity, source_closure
from qualification import require, run_process, run_unittest_controls
import v5_cases
import zip244_cases as fixed
import zip244_inventory as inventory
import zip244_reference as reference
import zip244_transport_controls as transport
from zip244_fault_backend import FAULTS

Json = dict[str, Any]
GATE = "v5-zip244-digests"
TARGET = "historical_v5_digest_probe"
FAMILIES = {
    "zip244-frozen-literals", "zip244-effect-tree", "zip244-authorization-tree", "zip244-signing-modes",
    "zip244-invalid-context", "zip244-source-occurrence", "zip244-branch-format", "zip244-previous-outputs",
    "zip244-shielded-use-sites", "zip244-context-binding", "zip244-staged-transport",
    "zip244-native-shared-domain", "zip244-native-refusals", "zip244-implementation-mutations",
    "zip244-coupled-mutations", "zip244-inventory-controls", "zip244-noncanonical-compact",
    "zip244-prepared-success", "zip244-prepared-mutations", "zip244-probe-admission",
}
SCOPE = ("V5 original effects, authorization fields and explicit signing context; independent messages, "
         "compiled Lean primitive calls and production Zebra final digests; not Script or consensus admission")
CONTEXT_CODES = {
    "undefined-hash-type": "hash-type", "hash-type-width": "hash-type",
    "single-missing-output": "single-output", "previous-output-count": "context-length",
    "previous-output-value": "previous-output-value", "input-index": "input-index",
}


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[Json]:
    del assets, archives
    pin = fixed.pin_metadata()
    paths = (pin["path"], "Cargo.lock", "vendor/zebra/Cargo.lock", "requirements/vendor-zebra.json",
             "atlas/source/zcash-zips-source/zips/zip-0244.rst", "atlas/source/zcash-zips-source/zips/zip-0225.rst",
             "atlas/source/zcash-zips-source/protocol/protocol.tex", "crates/offline-native/tests/nu63_digest_vectors.rs")
    found = [identity(root / path) for path in paths]
    require(found[0]["sha256"] == pin["sha256"], "wrong frozen ZIP 244 vector file")
    return found


def _reference(case: Json) -> Json | tuple[str, str]:
    request = case["request"]
    try:
        answer = reference.evaluate(request)
    except reference.ReferenceError as refusal:
        declared = case.get("expectedRefusal")
        require(isinstance(declared, dict), f"{case['id']}: reference refused a declared raw success: {refusal}")
        _strict_equal({"kind": refusal.kind, "code": refusal.code}, declared, f"{case['id']}.reference-refusal")
        return case.get("leanRefusal", (refusal.kind, CONTEXT_CODES.get(refusal.code, refusal.code)))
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


def compare_lean(request: Json, observed: Json, expected: Json | tuple[str, str]) -> None:
    if isinstance(expected, tuple):
        required = {**_refused(request, "lean-staged", expected), "layers": []}
    else:
        # Put the exact transcript first so a well-associated but false digest
        # fails at the primitive response that introduced it, not just at root.
        required = {"layers": _layers(expected["tree"], request), "tree": _shape(expected["tree"]),
                    **{key: expected[key] for key in ("request", "status", "classification", "source", "digest")},
                    "provider": "lean-staged"}
    _strict_equal(observed, required, f"{request['id']}.lean")


def compare_native(case: Json, observed: Json, expected: Json | tuple[str, str]) -> None:
    request, native = case["request"], case["native"]
    provider = "zebra-production"
    if native["expectation"] == "success":
        require(isinstance(expected, dict), f"{case['id']}: native success lies outside its raw domain")
        required = {key: expected[key] for key in ("request", "status", "classification", "source", "digest")}
        required["provider"] = provider
    elif native["kind"] in {"observer-precondition", "source-fidelity"}:
        code = CONTEXT_CODES.get(native["code"], native["code"]) if native["kind"] == "observer-precondition" else native["code"]
        required = _refused(request, provider, (native["kind"], code))
    else:
        require(native["kind"] == "typed-reader" and native.get("predicate") and native.get("source")
                and isinstance(expected, dict), f"{case['id']}: ungrounded native typed-reader exclusion")
        # The pinned production reader uses one undifferentiated refusal here.
        # Keep each separately anchored source predicate in the evidence.
        required = _refused(request, provider, ("typed-reader", "rejected"))
    _strict_equal(observed, required, f"{case['id']}.zebra")


def _jsonl(root: Path, output: Path, label: str, argv: list[str], requests: list[Json],
           commands: list[Json], artifacts: list[Json], *, env: dict[str, str] | None = None) -> list[Json]:
    require(requests, f"{label}: empty evidence batch")
    request_file = output / f"{label}.requests.jsonl"
    with request_file.open("x", encoding="utf-8") as out:
        for request in requests:
            out.write(json.dumps(request, separators=(",", ":"), allow_nan=False) + "\n")
    _, stdout, _ = run_process(root, output, label, argv, commands, stdin=request_file, timeout=180, env=env)
    artifacts.append(identity(request_file))
    commands[-1].update(executions=len(requests), scope=SCOPE, observationLevel="component")
    rows = [_strict_load(line, label) for line in Path(stdout).read_text().splitlines()]
    require(len(rows) == len(requests) and all(isinstance(row, dict) for row in rows),
            f"{label}: missing, surplus, or non-object response")
    return rows


def _source_cases(root: Path, rows: list[Json]) -> tuple[list[Json], list[Json], list[tuple[str, str, bool]],
                                                          list[tuple[Json, tuple[str, str]]]]:
    old = {case["id"]: case for case in v5_cases.cases(root)}
    extra, blocks, pairs, wrong = [], [], [], []
    no_inputs = {"target": "shielded", "inputIndex": None, "hashType": None, "previousOutputs": []}
    ordinary = next(row for row in rows if row["id"] == "zip244-shielded-ordinary-with-transparent-inputs")
    shielded = ordinary["request"]["signing"]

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
    add(extra, "outputs-only-shielded", "zip244-shielded-use-sites", output_only,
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
        try:
            reference.evaluate(row["request"])
        except reference.ReferenceError as error:
            row["expectedRefusal"] = {"kind": error.kind, "code": error.code}
            row["leanRefusal"] = ("wire", "not-v5")
        else:
            raise ValueError(f"reference admitted {fmt} to the ZIP244 grammar")

    asymmetric = old["v5-asymmetric-multi"]
    orig_raw = asymmetric["raw"]
    start, stop = asymmetric["input"]["start"], asymmetric["expected"]["source"]["stop"]
    for op, signing in (("txid", None), ("authorization", None), ("signature", shielded)):
        add(extra, f"asymmetric-base-{op}", "zip244-authorization-tree", orig_raw, start=start,
            limit=stop, op=op, signing=signing)
    for case in rows:
        if case["family"] not in {"zip244-auth-exclusions", "zip244-effect-inclusions"}:
            continue
        auth_only = case["family"] == "zip244-auth-exclusions"
        pairs.append(("asymmetric-base-txid", case["id"], auth_only))
        raw = bytes.fromhex(case["request"]["sourceHex"])
        for op, signing in (("authorization", None), ("signature", shielded)) if auth_only else (("authorization", None),):
            label = f"{case['id']}-{op}"
            add(extra, label, "zip244-authorization-tree", raw, start=start, limit=stop, op=op, signing=signing)
            pairs.append((f"asymmetric-base-{op}", label, auth_only == (op == "signature")))
    previous = shielded["previousOutputs"]
    changed_amount = [{**previous[0], "value": previous[0]["value"] + 1}, *previous[1:]]
    changed_script = [{**previous[0], "scriptPubKey": "51"}, *previous[1:]]
    vectors = (row["previousOutputs"] for row in fixed.zebra_vectors(root))
    foreign_coins = next(coins for coins in vectors if len(coins) == len(previous) and coins != previous)
    for label, inputs in (("reordered", list(reversed(previous))), ("duplicated", [previous[0]] * len(previous)),
                          ("unselected-amount", changed_amount), ("unselected-script", changed_script),
                          ("other-transaction", foreign_coins)):
        add(extra, f"shielded-context-{label}", "zip244-previous-outputs", orig_raw, start=start, limit=stop,
            op="signature", signing={**shielded, "previousOutputs": inputs})
        pairs.append(("asymmetric-base-signature", f"shielded-context-{label}", False))
    # Use the same independently generated previous-output vector before the
    # substitution in each ACP/non-ACP pair, not a separately supplied selected output.
    for tag in (1, 0x81):
        add(extra, f"context-base-{tag}", "zip244-previous-outputs", orig_raw, start=start, limit=stop, op="signature",
            signing={"target": "transparent", "inputIndex": 1, "hashType": tag, "previousOutputs": previous})
    for row in rows:
        if row["family"] == "zip244-context-substitution":
            tag = row["request"]["signing"]["hashType"]
            preserved = row["metadata"]["expectedRelation"] == "signature-preserves-unselected-ACP"
            pairs.append((f"context-base-{tag}", row["id"], preserved))
    for label, raw in (("no-inputs", empty), ("coinbase", fixed.zebra_vectors(root)[1]["tx"])):
        target = {"target": "transparent", "inputIndex": 0, "hashType": 1, "previousOutputs": []}
        row = add(extra, f"transparent-refused-{label}", "zip244-invalid-context", raw, op="signature", signing=target)
        row["native"] = {"expectation": "refused", "kind": "observer-precondition",
                         "code": "coinbase-target" if label == "coinbase" else "signing-context"}
        row["expectedRefusal"] = {"kind": "context", "code": "transparent-target"}
        row["leanRefusal"] = ("context", "coinbase-target")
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
    fixtures = fixed.qualification_cases(root)
    extra, blocks, pairs, wrong_blocks = _source_cases(root, fixtures)
    raw_cases = fixtures + extra
    cases = raw_cases + blocks
    inventory_report = inventory.validate(root, cases, pairs, wrong_blocks)
    inventory_controls = inventory.exercise_controls(root, cases, pairs, wrong_blocks)
    comparator_controls = [_comparator_control(cases)]

    worker = root / "lean/.lake/build/bin" / TARGET
    backend = arguments.blake_backend.resolve(strict=True)
    zebra = arguments.zebra_zip244.resolve(strict=True)
    executable_bindings = [identity(path, executable=True) for path in (worker, backend, zebra)]
    inputs = input_identities(root, None, None)
    before = source_closure(root)
    for job, case in enumerate(raw_cases):
        case["request"]["job"] = job
    commands, artifacts = [], []
    counts = dict.fromkeys(FAMILIES, 0)
    counts["zip244-inventory-controls"] = len(inventory_controls) + len(comparator_controls)
    for family, script in (("zip244-inventory-controls", "zip244_inventory_controls.py"),
                           ("zip244-noncanonical-compact", "v5_zip244_reference.py")):
        results, recorded, files = run_unittest_controls(root, output, gate=GATE, tests=(script,), family=family)
        counts[family] += results[family]
        commands.extend(recorded)
        artifacts.extend(files)
    expected = {case["id"]: _reference(case) for case in cases}
    actual = {}
    for label, batch, options in (("lean-zip244-exact", raw_cases, []),
                                  ("lean-zip244-block", blocks, ["--block-source"])):
        responses = _jsonl(root, output, label, [str(worker), str(backend), *options],
                           [case["request"] for case in batch], commands, artifacts)
        for case, response in zip(batch, responses, strict=True):
            identifier = case["id"]
            compare_lean(case["request"], response, expected[identifier])
            actual[identifier] = response
            counts[_CASE_FAMILIES.get(case["family"], case["family"])] += 1
    refusals = _jsonl(root, output, "lean-zip244-block-refusals", [str(worker), str(backend), "--block-source"],
                      [request for request, _ in wrong_blocks], commands, artifacts)
    for (request, reason), observed in zip(wrong_blocks, refusals, strict=True):
        compare_lean(request, observed, reason)
        counts["zip244-source-occurrence"] += 1
    for left, right, preserved in pairs:
        require((actual[left]["digest"] == actual[right]["digest"]) is preserved,
                f"{left}/{right}: original-field or context distinguishing relation failed")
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

    native_cases = [case for case in cases if case["native"]["expectation"] != "inapplicable"]
    native = _jsonl(root, output, "zebra-zip244", [str(zebra)], [case["request"] for case in native_cases],
                    commands, artifacts)
    for case, observed in zip(native_cases, native, strict=True):
        compare_native(case, observed, expected[case["id"]])
        family = "zip244-native-shared-domain" if observed["status"] == "ok" else "zip244-native-refusals"
        counts[family] += 1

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
    import zip244_prepared_controls as prepared
    prepared_report, prepared_commands, prepared_files = prepared.run(root, output / "prepared")
    require(prepared_report["successes"] == prepared.SUCCESS_FIXTURES and
            prepared_report["contextChecks"] == prepared.CONTEXT_FIXTURES and
            tuple(row["id"] for row in prepared_report["mutations"]) == prepared.MUTATION_IDS and
            all(row["outcome"] == "semantic-mismatch" for row in prepared_report["mutations"]),
            "ZIP244 public prepared signing controls were skipped or did not reach their intended boundary")
    counts["zip244-prepared-success"] = len(prepared_report["successes"])
    counts["zip244-context-binding"] += len(prepared_report["contextChecks"])
    counts["zip244-prepared-mutations"] = len(prepared_report["mutations"])
    commands.extend(prepared_commands)
    artifacts.extend(prepared_files)

    import zip244_admission_controls as admission
    admission_dir = output / "admission"
    admission_counts, admission_commands, admission_files = admission.run(root, admission_dir, backend, lake=lake)
    require(admission_counts == {"zip244-admission": len(admission.CASE_IDS)}, "ZIP244 bounded admission omitted a control")
    counts["zip244-probe-admission"] = admission_counts["zip244-admission"]
    commands.extend(admission_commands)
    artifacts.extend(admission_files)

    from zip244_mutations import COUPLED_IDS, IMPLEMENTATION_IDS, run as run_mutations
    mutations, evidence = run_mutations(root, output / "mutations")
    specific_mutations = {"effect-empty-message-zero-byte", "effect-transparent-child-zero-digest",
                          "authorization-sapling-arrays-swapped", "authorization-sapling-per-spend-interleaved"}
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
    _dump(comparison, {"schemaVersion": 1, "gate": GATE, "scope": SCOPE, "sourceSha256": before,
                       "boundInputs": inputs, "executables": executable_bindings, "families": counts,
                       "inventory": inventory_report, "inventoryControls": inventory_controls,
                       "comparatorControls": comparator_controls, "fixtures": cases, "reference": expected, "lean": actual,
                       "zebra": native, "blockRefusals": refusals, "distinguishingPairs": pairs,
                       "foreignOccurrenceControls": occurrence_controls, "transportControls": controls,
                       "prepared": prepared_report, "admission": identity(admission_dir / "report.json"),
                       "mutations": mutations})
    artifacts.append(identity(comparison))
    return counts, commands, artifacts
