"""Bounded ZIP 143 signature-digest qualification.

The Python reference owns byte parsing, preimage selection, and expected BLAKE2b
transcripts.  Lean owns the staged candidate; the Rust helper only evaluates
personalized BLAKE2b requests; the pinned zcashd observer only invokes its
``SignatureHash`` entry point.  No expected digest is sent to either process.
"""
from __future__ import annotations

from collections import defaultdict
from collections.abc import Callable
from copy import deepcopy
import json
import os
import re
from pathlib import Path
import sys
from typing import Any

import v3_signature_digest_cases as fixed
from observations import identity
from qualification import QualificationError, require, run_process


Json = dict[str, Any]
GATE = "historical-v3-signature-digest"
TARGET = "historical_v3_signature_digest_probe"
PROFILE = "profiles/zcash-historical-mainnet-v2.json"
FAMILIES = {
    "zip143-literal-vectors",
    fixed.PORTABLE_FAMILY,
    "zip143-portable-zebra",
    "zip143-independent-reference",
    "zip143-all-raw-byte-tags",
    "zip143-upper-word-tags",
    "zip143-mode-selection",
    "zip143-empty-components",
    "zip143-no-input-joinsplits",
    "zip143-script-compactsize",
    "zip143-signed-amounts",
    "zip143-joinsplit-selection",
    "blake2b256-primitives",
    "original-v3-block-contexts",
    "lean-staged-digest-traces",
    "blake2b256-parameterization-controls",
    "native-signaturehash-observations",
    "digest-comparison-controls",
    "zip143-wrong-constructions",
    "zip143-false-provider-comparisons",
    "batch-transport-controls",
    "zip143-coupled-controls",
    "signature-digest-typed-refusals",
}
SCOPE = (
    "ZIP 143 V3 raw digest calculation over exact bounded transaction bytes and explicit raw contexts. "
    "Original-block contexts labelled synthetic are not historical spent-output, script, admission, "
    "proof, PoW, Merkle, or authorization observations."
)
SOURCE_LOCATORS = {
    "zip143": "https://zips.z.cash/zip-0143",
    "zebraVectors": "zebra-test/src/zip0143.rs",
    "portableZebra": "Zebra 7.1.0 zebra-chain 16.0.0 Transaction::sighash using zcash_primitives 0.31.0",
    "zcashd": "src/script/interpreter.cpp:SignatureHash; src/primitives/transaction.h:CTransaction::SerializationOp; src/serialize.h:Serialize(int32_t); src/amount.h:CAmount",
    "primitive": "blake2b_simd::Params::hash_length(32).personal(exact16).hash(message)",
}
ORDINARY_MODULES = ("Tests.V3SignatureDigestCoupled",)


def _dump(path: Path, value: object) -> None:
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, sort_keys=True, separators=(",", ":"))
        stream.write("\n")


def _exact(actual: object, expected: object) -> bool:
    return json.dumps(actual, sort_keys=True, separators=(",", ":")) == json.dumps(
        expected, sort_keys=True, separators=(",", ":")
    )


def validate_lean_digest(actual: object, expected: Json, label: str) -> None:
    require(_exact(actual, expected), f"{label}: Lean result or complete BLAKE2b transcript differs")


def validate_primitive(actual: object, expected: Json, label: str) -> None:
    require(_exact(actual, expected), f"{label}: primitive BLAKE2b known answer or trace differs")


def validate_native_digest(actual: object, expected: Json, label: str) -> None:
    require(_exact(actual, expected), f"{label}: native SignatureHash context, serialization, or digest differs")


def _expect_comparison_rejection(validate: Callable[[object, Json, str], None], actual: Json,
                                 expected: Json, label: str) -> str:
    try:
        validate(actual, expected, label)
    except QualificationError as error:
        return str(error)
    raise QualificationError(f"{label}: comparator accepted the changed observation")


def _parsed(path: Path, label: str) -> object:
    try:
        return json.loads(path.read_bytes())
    except (OSError, json.JSONDecodeError) as error:
        raise ValueError(f"{label}: stdout is not JSON: {error}") from error


def _run_json(root: Path, output: Path, label: str, argv: list[str], value: object,
              commands: list[Json], artifacts: list[Json], *, timeout: int = 60,
              env: dict[str, str] | None = None) -> object:
    request = output / f"{label}.request.json"
    _dump(request, value)
    _, stdout, _ = run_process(root, output, label, argv, commands, timeout=timeout, stdin=request, env=env)
    response = _parsed(Path(stdout), label)
    require(commands and commands[-1]["label"] == label, f"{label}: missing process receipt")
    commands[-1]["executions"] = len(value) if isinstance(value, list) else 1
    parsed = output / f"{label}.parsed.json"
    _dump(parsed, response)
    artifacts.extend((identity(request), identity(parsed)))
    return response


def _context(case: Json) -> Json:
    return deepcopy(case["context"])


def _lean_request(case: Json, job: int) -> Json:
    occurrence = case["transactionIndex"]
    request: Json = {"kind": "digest", "job": job, "occurrence": occurrence,
                     "context": _context(case)}
    if case["span"] is None:
        request["bytes"] = case["tx"].hex()
    else:
        request.update(kind="block", bytes=case["block"].hex())
    return request


def _digest_expected(case: Json, job: int) -> Json:
    start, stop = case["span"] if case["span"] is not None else (0, len(case["tx"]))
    return {"status": "ok", "result": {"digest": case["expected"]["digest"], "start": start, "stop": stop},
            "trace": fixed.trace(job, case["transactionIndex"], case["tx"], case["context"])}


def _primitive_batch_request(cases: list[Json], job: int, occurrence: int = 0) -> Json:
    return {"kind": "primitive", "job": job, "occurrence": occurrence,
            "messages": [{"personalization": case["personalization"], "input": case["input"]} for case in cases]}


def _primitive_batch_expected(cases: list[Json], job: int, occurrence: int = 0) -> Json:
    requests = [{"job": job, "occurrence": occurrence, "stage": "primitive", "index": index,
                 "personalization": case["personalization"], "input": case["input"]}
                for index, case in enumerate(cases)]
    digests = [case["digest"] for case in cases]
    return {"status": "ok", "result": {"digests": digests},
            "trace": [{"requests": requests,
                       "replies": [{**request, "digest": digest}
                                   for request, digest in zip(requests, digests, strict=True)]}]}


def _native_context(case: Json) -> Json:
    return {"transactionIndex": case["transactionIndex"], **_context(case)}


def _native_expected(case: Json) -> Json:
    return {"transactionIndex": case["transactionIndex"], **_context(case), "status": "ok",
            "serialized": {"wireHex": case["tx"].hex(), "bytes": len(case["tx"])},
            "digest": case["expected"]["digest"]}


def _authority() -> Json:
    return {"sourcePin": fixed.NATIVE_PIN, "sourceLocator": SOURCE_LOCATORS["zcashd"]}


def _native_refusals(case: Json) -> list[Json]:
    raw = case["block"]
    basic = {"branchId": 0x5BA81B19, "rawHashType": 1, "target": {"kind": "none"}}
    return [
        {"id": "native-transaction-index", "raw": raw,
         "context": {"transactionIndex": 1, **basic}, "kind": "context", "code": "transaction-index"},
        {"id": "native-input-index", "raw": raw,
         "context": {"transactionIndex": 0, "branchId": 0x5BA81B19, "rawHashType": 1,
                     "target": {"kind": "transparent", "index": 99, "scriptCode": "", "amount": 0}},
         "kind": "context", "code": "input-index"},
        {"id": "native-amount-range", "raw": raw,
         "context": {"transactionIndex": 0, "branchId": 0x5BA81B19, "rawHashType": 1,
                     "target": {"kind": "transparent", "index": 0, "scriptCode": "", "amount": 1 << 63}},
         "kind": "context", "code": "amount"},
        {"id": "native-script-resource", "raw": raw,
         "context": {"transactionIndex": 0, "branchId": 0x5BA81B19, "rawHashType": 1,
                     "target": {"kind": "transparent", "index": 0, "scriptCode": "00" * 100_001, "amount": 0}},
         "kind": "resource", "code": "script-code-limit"},
    ]


def _native_refusal_expected(item: Json) -> Json:
    return {**item["context"], "status": "refused", "kind": item["kind"], "code": item["code"]}



def _native_non_v3(root: Path) -> Json:
    mixed = next(item for item in fixed.v3_cases.cases(root) if item["id"] == "mixed-v1-raw3-v3")
    return {"raw": mixed["raw"], "context": {
        "transactionIndex": 0, "branchId": 0x5BA81B19, "rawHashType": 1, "target": {"kind": "none"},
    }}


def _run_native(root: Path, output: Path, assets: Path, cases: list[Json], commands: list[Json],
                artifacts: list[Json]) -> tuple[list[Json], list[Json]]:
    groups: dict[bytes, list[Json]] = defaultdict(list)
    for case in cases:
        groups[case["block"]].append(case)
    first = next(item for item in cases if item["id"] == "mode-all")
    refusals = _native_refusals(first)
    request = output / "native-signature-digest-requests.jsonl"
    ordered_groups = list(groups.values())
    with request.open("x", encoding="utf-8") as stream:
        stream.write(json.dumps({"schemaVersion": 2, "command": "hello"}, separators=(",", ":")) + "\n")
        for group in ordered_groups:
            stream.write(json.dumps({"schemaVersion": 2, "command": "project", "rawBlock": group[0]["block"].hex(),
                                     "signatureDigestContexts": [_native_context(case) for case in group]},
                                    separators=(",", ":")) + "\n")
        stream.write(json.dumps({"schemaVersion": 2, "command": "project", "rawBlock": first["block"].hex(),
                                 "signatureDigestContexts": [item["context"] for item in refusals]},
                                separators=(",", ":")) + "\n")
        non_v3 = _native_non_v3(root)
        stream.write(json.dumps({"schemaVersion": 2, "command": "project", "rawBlock": non_v3["raw"].hex(),
                                 "signatureDigestContexts": [non_v3["context"]]},
                                separators=(",", ":")) + "\n")
        # A noncanonical block is an outer native protocol/wire failure, not a
        # fabricated per-context SignatureHash refusal.
        stream.write(json.dumps({"schemaVersion": 2, "command": "project",
                                 "rawBlock": (first["block"] + b"\x00").hex()},
                                separators=(",", ":")) + "\n")
        stream.write(json.dumps({"schemaVersion": 2, "command": "close"}, separators=(",", ":")) + "\n")
    profile = root / PROFILE
    native = assets / "bin/historical-era-legacy"
    _, stdout, _ = run_process(root, output, "pinned-zcashd-zip143-signaturehash",
                               [str(native), "primitives", "--profile", str(profile),
                                "--params", str(assets / "parameters")], commands, timeout=120, stdin=request)
    responses = [json.loads(line) for line in Path(stdout).read_text(encoding="utf-8").splitlines()]
    require(len(responses) == len(ordered_groups) + 5, "native ZIP 143 response count differs")
    hello, *projected, close = responses
    profile_json = json.loads(profile.read_bytes())
    pin, = [item for item in profile_json["sources"] if item["role"] == "phgr"]
    require(hello.get("outcome") == "ok" and hello.get("sourcePin") == pin["revision"]
            and close == {"schemaVersion": 2, "outcome": "closed"},
            "native ZIP 143 hello/close differs from pinned authority")
    positive_projects = projected[:len(ordered_groups)]
    rejected, non_v3_observed, outer_wire = projected[len(ordered_groups):]
    compared: list[Json] = []
    for group, observed in zip(ordered_groups, positive_projects, strict=True):
        require(observed.get("outcome") == "ok" and _exact(observed.get("signatureDigestAuthority"), _authority()),
                "native ZIP 143 authority binding differs")
        actual = observed.get("signatureDigests")
        require(isinstance(actual, list) and len(actual) == len(group), "native SignatureHash result count differs")
        for case, item in zip(group, actual, strict=True):
            expected = _native_expected(case)
            validate_native_digest(item, expected, case["id"])
            compared.append({"case": case["id"], "observation": item, "expected": expected})
    require(rejected.get("outcome") == "ok" and _exact(rejected.get("signatureDigestAuthority"), _authority()),
            "native ZIP 143 refusal authority binding differs")
    actual_refusals = rejected.get("signatureDigests")
    expected_refusals = [_native_refusal_expected(item) for item in refusals]
    require(_exact(actual_refusals, expected_refusals), "native ZIP 143 typed refusals differ")
    expected_non_v3 = {**non_v3["context"], "status": "refused", "kind": "wire", "code": "version"}
    require(non_v3_observed.get("outcome") == "ok"
            and _exact(non_v3_observed.get("signatureDigestAuthority"), _authority())
            and _exact(non_v3_observed.get("signatureDigests"), [expected_non_v3]),
            "parseable non-V3 native context did not report the typed version refusal")
    require(outer_wire.get("outcome") == "operational" and isinstance(outer_wire.get("code"), str)
            and outer_wire["code"] and "signatureDigests" not in outer_wire,
            "noncanonical native block did not remain an outer wire-protocol refusal")
    require(commands and commands[-1]["label"] == "pinned-zcashd-zip143-signaturehash",
            "native ZIP 143 process receipt is missing")
    commands[-1]["executions"] = len(compared) + len(actual_refusals) + 2
    parsed = output / "native-signature-digest-parsed.json"
    _dump(parsed, {"hello": hello, "projects": projected, "close": close})
    artifacts.extend((identity(request), identity(parsed)))
    return compared, [
        *({"id": item["id"], "actual": actual, "expected": expected}
          for item, actual, expected in zip(refusals, actual_refusals, expected_refusals, strict=True)),
        {"id": "native-non-v3-version", "actual": non_v3_observed["signatureDigests"][0],
         "expected": expected_non_v3},
        {"id": "native-noncanonical-outer-wire", "actual": outer_wire,
         "expected": {"outcome": "operational", "scope": "outer-wire"}},
    ]


def _run_portable_zebra(root: Path, output: Path, zebra: Path, cases: list[Json], commands: list[Json],
                        artifacts: list[Json]) -> list[Json]:
    # Pass only the raw transaction and signing context, never the literal digest.
    requests = [{"id": case["id"], "tx": case["tx"].hex(), **_context(case)} for case in cases]
    require(len(requests) == 9, "portable ZIP 143 typed comparison needs all nine fixtures")
    actual = _run_json(root, output, "portable-zebra-zip143", [str(zebra)], requests, commands, artifacts)
    require(isinstance(actual, list) and len(actual) == len(requests),
            "portable ZIP 143 Zebra response count differs")
    compared = []
    for request, case, response in zip(requests, cases, actual, strict=True):
        expected = {**request, "digest": case["literalDigest"], "typedReaderSuccess": True}
        require(_exact(response, expected),
                f"{case['id']}: Zebra typed import/context or ZIP 143 digest differs")
        compared.append({"case": case["id"], "observation": response, "expected": expected})
    return compared


def _flip_hex(value: str) -> str:
    require(bool(value), "comparison control needs a nonempty hex field")
    return f"{int(value[0], 16) ^ 1:x}" + value[1:]


def _changed_observation(label: str, validate: Callable[[object, Json, str], None],
                         observed: Json, expected: Json, path: tuple[str | int, ...],
                         change: Callable, *, case: str) -> Json:
    changed = deepcopy(observed)
    parent = changed
    for key in path[:-1]:
        parent = parent[key]
    old = parent[path[-1]]
    replacement = change(old)
    require(not _exact(old, replacement), f"{label}: control did not change its selected field")
    parent[path[-1]] = replacement
    diagnostic = _expect_comparison_rejection(validate, changed, expected, label)
    return {"id": label, "case": case, "validator": validate.__name__, "field": list(path),
            "original": old, "replacement": replacement, "outcome": "comparisonMismatch",
            "diagnostic": diagnostic}


def _isolated_comparison_controls(lean: Json, native: Json) -> list[Json]:
    """Change one field in each already bound mode-all observation."""
    validate_lean_digest(lean["actual"], lean["expected"], "unchanged Lean control")
    validate_native_digest(native["observation"], native["expected"], "unchanged native control")
    controls = []
    for label, field in (
        ("lean-returned-digest-only", ("result", "digest")),
        ("lean-final-trace-digest-only", ("trace", -1, "replies", 0, "digest")),
        ("lean-component-message-only", ("trace", 0, "requests", 0, "input")),
        ("lean-component-personalization-only", ("trace", 0, "requests", 0, "personalization")),
    ):
        controls.append(_changed_observation(label, validate_lean_digest, lean["actual"], lean["expected"],
                                             field, _flip_hex, case=lean["case"]))
    for label, field, change in (
        ("native-digest-only", ("digest",), _flip_hex),
        ("native-context-only", ("branchId",), lambda branch: branch ^ 1),
        ("native-serialization-only", ("serialized", "wireHex"), _flip_hex),
    ):
        controls.append(_changed_observation(label, validate_native_digest, native["observation"],
                                             native["expected"], field, change, case=native["case"]))
    return controls


def _fault_wrapper(path: Path, backend: Path) -> None:
    """Keep the live process boundary while substituting deliberately bad replies."""
    script = f'''#!{sys.executable}
import hashlib
import json
import os
import subprocess
import sys
BACKEND = {str(backend.resolve(strict=True))!r}
MODE = os.environ["ZPOON_BLAKE2B_FAULT"]
payload = sys.stdin.buffer.read()
completed = subprocess.run([BACKEND], input=payload, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
sys.stderr.buffer.write(completed.stderr)
if completed.returncode:
    sys.stdout.buffer.write(completed.stdout)
    raise SystemExit(completed.returncode)
if MODE == "malformed-json":
    sys.stdout.buffer.write(b"{{")
    raise SystemExit(0)
if MODE == "process-failure":
    raise SystemExit(75)
rows = json.loads(completed.stdout)
if MODE == "omission":
    del rows[-1]
elif MODE == "duplicate":
    rows[-1] = dict(rows[0])
elif MODE == "reordered":
    rows.reverse()
elif MODE == "unexpected":
    rows.append(dict(rows[0], index=len(rows)))
elif MODE == "job":
    rows[0]["job"] += 1
elif MODE == "occurrence":
    rows[0]["occurrence"] += 1
elif MODE == "stage":
    rows[0]["stage"] = "final"
elif MODE == "index":
    rows[0]["index"] += 1
elif MODE == "personalization":
    rows[0]["personalization"] = "00" * 16
elif MODE == "message":
    rows[0]["input"] = "00"
elif MODE == "digest-width":
    rows[0]["digest"] = "00"
elif MODE == "false-digest":
    rows[0]["digest"] = "00" * 32
elif MODE == "false-final-digest":
    for row in rows:
        if row["stage"] == "final":
            row["digest"] = "00" * 32
elif MODE in ("blake2b64-truncated", "blake2b-prefix-personalization"):
    for row in rows:
        person = bytes.fromhex(row["personalization"])
        message = bytes.fromhex(row["input"])
        if MODE == "blake2b64-truncated":
            digest = hashlib.blake2b(message, digest_size=64, person=person).digest()[:32]
        else:
            digest = hashlib.blake2b(person + message, digest_size=32).digest()
        row["digest"] = digest.hex()
else:
    raise RuntimeError("unknown fault mode")
sys.stdout.write(json.dumps(rows, separators=(",", ":")))
'''
    path.write_text(script, encoding="utf-8")
    path.chmod(0o700)


def _transport_controls(root: Path, output: Path, worker: Path, wrapper: Path, commands: list[Json],
                        artifacts: list[Json], primitives: list[Json], literal: Json,
                        native_literal: Json) -> tuple[list[Json], list[Json]]:
    request = _primitive_batch_request(primitives, 90_000, 7)
    expectations = {
        "omission": ("protocol", "wrongCardinality"), "duplicate": ("protocol", "requestMismatch"),
        "reordered": ("protocol", "requestMismatch"), "unexpected": ("protocol", "wrongCardinality"),
        "job": ("protocol", "requestMismatch"), "occurrence": ("protocol", "requestMismatch"),
        "stage": ("protocol", "requestMismatch"), "index": ("protocol", "requestMismatch"),
        "personalization": ("protocol", "requestMismatch"), "message": ("protocol", "requestMismatch"),
        "digest-width": ("protocol", "digestWidth"), "malformed-json": ("protocol", "malformedReply"),
        "process-failure": ("backend", "processFailure"),
    }
    controls = []
    for mode, (kind, code) in expectations.items():
        actual = _run_json(root, output, f"transport-{mode}", [str(worker), str(wrapper)], request, commands, artifacts,
                           env={**os.environ, "ZPOON_BLAKE2B_FAULT": mode})
        require(isinstance(actual, dict) and actual.get("status") == "refused" and actual.get("kind") == kind
                and actual.get("code") == code and isinstance(actual.get("trace"), list),
                f"transport {mode}: expected {kind}/{code}, got {actual}")
        controls.append({"id": mode, "expected": {"kind": kind, "code": code}, "actual": actual})
    false = _run_json(root, output, "transport-false-digest", [str(worker), str(wrapper)], request, commands, artifacts,
                      env={**os.environ, "ZPOON_BLAKE2B_FAULT": "false-digest"})
    baseline = _primitive_batch_expected(primitives, request["job"], request["occurrence"])
    changed = deepcopy(baseline)
    changed["result"]["digests"][0] = "00" * 32
    changed["trace"][0]["replies"][0]["digest"] = "00" * 32
    require(_exact(false, changed), "well-formed false primitive reply did not pass association with only its digest altered")
    false_controls = [{"id": "well-formed-false-digest", "outcome": "independentComparisonMismatch",
                       "actual": false, "diagnostic": _expect_comparison_rejection(
                           validate_primitive, false, baseline, "well-formed-false-digest")}]
    literal_job = 90_001
    literal_actual = _run_json(root, output, "transport-false-final-literal", [str(worker), str(wrapper)],
                               _lean_request(literal, literal_job), commands, artifacts,
                               env={**os.environ, "ZPOON_BLAKE2B_FAULT": "false-final-digest"})
    literal_expected = _digest_expected(literal, literal_job)
    mutated_expected = deepcopy(literal_expected)
    mutated_expected["result"]["digest"] = "00" * 32
    mutated_expected["trace"][-1]["replies"][0]["digest"] = "00" * 32
    require(_exact(literal_actual, mutated_expected)
            and literal["literalDigest"] == literal["expected"]["digest"] == native_literal["digest"],
            "false final reply did not pass association with only its digest altered, or literal/native binding differs")
    false_controls.append({"id": "well-formed-false-final-literal", "outcome": "independentLiteralPythonNativeMismatch",
                           "literalDigest": literal["literalDigest"], "actual": literal_actual,
                           "diagnostic": _expect_comparison_rejection(
                               validate_lean_digest, literal_actual, literal_expected, "well-formed-false-final-literal")})
    return controls, false_controls


def _primitive_parameter_controls(root: Path, output: Path, worker: Path, wrapper: Path,
                                  cases: list[Json], commands: list[Json], artifacts: list[Json]) -> list[Json]:
    """Each wrong parameter setting passes association but disagrees with all fixed answers."""
    controls = []
    for job, mode in enumerate(("blake2b64-truncated", "blake2b-prefix-personalization"), 90_010):
        request = _primitive_batch_request(cases, job)
        expected = _primitive_batch_expected(cases, job)
        actual = _run_json(root, output, mode, [str(worker), str(wrapper)], request, commands, artifacts,
                           env={**os.environ, "ZPOON_BLAKE2B_FAULT": mode})
        require(isinstance(actual, dict) and actual.get("status") == "ok" and isinstance(actual.get("result"), dict),
                f"{mode}: wrong parameterization was not accepted structurally")
        wrong = actual["result"].get("digests")
        require(isinstance(wrong, list) and len(wrong) == len(cases) and all(
            isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest) and digest != case["digest"]
            for case, digest in zip(cases, wrong, strict=True)), f"{mode}: not a distinct raw32 for every known answer")
        mutated = deepcopy(expected)
        mutated["result"]["digests"] = wrong
        for reply, digest in zip(mutated["trace"][0]["replies"], wrong, strict=True):
            reply["digest"] = digest
        require(_exact(actual, mutated), f"{mode}: more than digest bytes changed")
        diagnostic = _expect_comparison_rejection(validate_primitive, actual, expected, mode)
        controls.append({"id": mode, "outcome": "cryptographicDisagreement",
                         "knownAnswers": len(cases), "actual": actual, "expected": expected,
                         "diagnostic": diagnostic})
    return controls


def _typed_refusals(root: Path, output: Path, worker: Path, backend: Path, commands: list[Json],
                    artifacts: list[Json]) -> list[Json]:
    observed = []
    for number, item in enumerate(fixed.typed_refusals()):
        request = {"kind": "digest", "job": 80_000 + number, "occurrence": 0, "bytes": item["raw"].hex(),
                   "context": item["context"]}
        actual = _run_json(root, output, f"typed-{item['id']}", [str(worker), str(backend)], request, commands, artifacts)
        expected = {"status": "refused", "kind": item["kind"], "code": item["code"], "trace": []}
        require(_exact(actual, expected), f"{item['id']}: typed runtime refusal differs")
        observed.append({"id": item["id"], "actual": actual})
    limits = [
        ("job-limit", {"kind": "primitive", "job": 1 << 64, "occurrence": 0, "messages": []},
         {"status": "refused", "kind": "resource", "code": "jobLimit", "trace": []}),
        ("primitive-input-limit", {"kind": "primitive", "job": 80_100, "occurrence": 0,
         "messages": [{"personalization": fixed.PERSONALIZATIONS["prevouts"].hex(),
                       "input": "00" * (16 * 1024 * 1024 + 1)}]},
         {"status": "refused", "kind": "resource", "code": "inputLimit", "trace": []}),
    ]
    for identifier, request, expected in limits:
        actual = _run_json(root, output, f"typed-{identifier}", [str(worker), str(backend)], request,
                           commands, artifacts, timeout=120)
        require(_exact(actual, expected), f"{identifier}: typed runtime resource refusal differs")
        observed.append({"id": identifier, "actual": actual})
    return observed


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[Json]:
    return fixed.input_identities(root, assets, archives)


def run(root: Path, output: Path, arguments) -> tuple[dict, list, list]:
    assets, archives = arguments.inputs, arguments.source_archives
    worker, backend = Path(arguments.worker), Path(arguments.blake_backend)
    zebra = Path(arguments.zebra_zip143)
    frozen = input_identities(root, assets, archives)
    worker_id, backend_id = identity(worker, executable=True), identity(backend, executable=True)
    native = assets / "bin/historical-era-legacy"
    native_id = identity(native, executable=True)
    zebra_id = identity(zebra, executable=True)
    fixed.static_check(root)
    positive = fixed.qualification_cases(root)
    primitives = fixed.primitive_cases()
    commands: list[Json] = []
    artifacts: list[Json] = []
    families = {name: 0 for name in FAMILIES}
    compared: list[Json] = []
    lake = os.environ.get("ZPOON_LAKE", "lake")
    run_process(root / "lean", output, "ordinary-v3-signature-digest",
                [lake, "build", *ORDINARY_MODULES, TARGET], commands, timeout=120)
    commands[-1].update(executions=1, modules=list(ORDINARY_MODULES), scope=SCOPE, observationLevel="ordinary")
    families["zip143-coupled-controls"] += 1
    static = output / "zip143-independent-reference.json"
    _dump(static, {"vectorSources": [identity(root / path) for path in (fixed.V3_VECTOR, fixed.PORTABLE_VECTOR)],
                   "positiveCases": len(positive), "primitiveKnownAnswers": len(primitives),
                   "reference": "direct V3 parser plus hashlib.blake2b"})
    artifacts.append(identity(static))
    families["zip143-independent-reference"] += len(positive) + len(primitives)

    sweep = [case for case in positive if case["family"] == "zip143-all-raw-byte-tags"]
    ordinary = [case for case in positive if case["family"] != "zip143-all-raw-byte-tags"]
    for job, case in enumerate(ordinary):
        actual = _run_json(root, output, f"lean-digest-{job:03d}", [str(worker), str(backend)],
                           _lean_request(case, job), commands, artifacts, timeout=120)
        expected = _digest_expected(case, job)
        validate_lean_digest(actual, expected, case["id"])
        families[case["family"]] += 1
        families["lean-staged-digest-traces"] += 1
        compared.append({"case": case["id"], "actual": actual, "expected": expected})

    sweep_jobs = {case["id"]: 10_000 + number for number, case in enumerate(sweep)}
    actual_sweep = _run_json(root, output, "lean-digest-all-raw-byte-tags", [str(worker), str(backend)],
                             [_lean_request(case, sweep_jobs[case["id"]]) for case in sweep], commands, artifacts, timeout=120)
    expected_sweep = [_digest_expected(case, sweep_jobs[case["id"]]) for case in sweep]
    require(isinstance(actual_sweep, list) and len(actual_sweep) == len(sweep),
            "raw hash-tag response count differs")
    for case, actual, expected in zip(sweep, actual_sweep, expected_sweep, strict=True):
        validate_lean_digest(actual, expected, case["id"])
    families["zip143-all-raw-byte-tags"] += len(sweep)
    families["lean-staged-digest-traces"] += len(sweep)
    compared.append({"case": "all-raw-byte-tags", "actual": actual_sweep, "expected": expected_sweep})

    for number, case in enumerate(primitives):
        job = 20_000 + number
        actual = _run_json(root, output, f"lean-primitive-{number:02d}", [str(worker), str(backend)],
                           _primitive_batch_request([case], job), commands, artifacts)
        expected = _primitive_batch_expected([case], job)
        validate_primitive(actual, expected, case["id"])
        families["blake2b256-primitives"] += 1
        compared.append({"case": case["id"], "actual": actual, "expected": expected})

    native_compared, native_refused = _run_native(root, output, assets, positive, commands, artifacts)
    families["native-signaturehash-observations"] += len(native_compared)
    families["signature-digest-typed-refusals"] += len(native_refused)
    portable = [case for case in positive if case["family"] == fixed.PORTABLE_FAMILY]
    zebra_compared = _run_portable_zebra(root, output, zebra, portable, commands, artifacts)
    families["zip143-portable-zebra"] += len(zebra_compared)
    lean_by_case = {row["case"]: row for row in compared}
    native_by_case = {row["case"]: row for row in native_compared}
    wrong = fixed.wrong_digest_constructions(positive)
    require(len(wrong) == len({row["id"] for row in wrong}), "wrong-construction cases are not distinct")
    controls = _isolated_comparison_controls(lean_by_case["mode-all"], native_by_case["mode-all"])
    for item in wrong:
        paired = lean_by_case[item["case"]]
        controls.append(_changed_observation(item["id"], validate_lean_digest, paired["actual"],
                                             paired["expected"], ("result", "digest"),
                                             lambda _: item["candidateDigest"], case=item["case"]))
    families["digest-comparison-controls"] += len(controls)
    families["zip143-wrong-constructions"] += len(wrong)
    literal = next(case for case in positive if case["literalDigest"] is not None)
    wrapper = output / "blake2b256-fault.py"
    _fault_wrapper(wrapper, backend)
    artifacts.append(identity(wrapper, executable=True))
    transport, false = _transport_controls(root, output, worker, wrapper, commands, artifacts,
                                           primitives[:2], literal, native_by_case[literal["id"]]["observation"])
    families["batch-transport-controls"] += len(transport)
    families["zip143-false-provider-comparisons"] += len(false)
    parameters = _primitive_parameter_controls(root, output, worker, wrapper, primitives, commands, artifacts)
    families["blake2b256-parameterization-controls"] += len(parameters)
    typed = _typed_refusals(root, output, worker, backend, commands, artifacts)
    families["signature-digest-typed-refusals"] += len(typed)

    for bound in frozen:
        require(identity(Path(bound["path"])) == bound, "a ZIP 143 input changed while qualifying")
    for bound in (worker_id, backend_id, native_id, zebra_id):
        require(identity(Path(bound["path"]), executable=True) == bound,
                "a ZIP 143 executable changed while qualifying")
    comparison = output / "historical-v3-signature-digest-comparison.json"
    _dump(comparison, {"schemaVersion": 1, "gate": GATE, "scope": SCOPE, "sourceLocators": SOURCE_LOCATORS,
                       "boundInputs": frozen, "executables": [worker_id, backend_id, native_id, zebra_id],
                       "portableVectors": portable[0]["provenance"], "portableZebraObservations": zebra_compared,
                       "portableReference": {case["id"]: case["expected"] for case in portable},
                       "ordinaryModules": list(ORDINARY_MODULES), "observations": compared,
                       "nativeObservations": native_compared, "nativeRefusals": native_refused,
                       "comparisonControls": controls, "wrongDigestConstructions": wrong,
                       "transportControls": transport, "falseProviderComparisons": false, "typedRefusals": typed,
                       "blakeParameterizationControls": parameters,
                       "commands": commands})
    artifacts.append(identity(comparison))
    return families, commands, artifacts
