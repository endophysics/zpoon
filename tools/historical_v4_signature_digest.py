"""Qualify ZIP 243 over original, bounded V4 bytes, not transaction admission."""
from __future__ import annotations

from collections import defaultdict
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path

import v4_signature_digest_cases as fixed
from historical_v3_signature_digest import TARGET
from observations import identity
from qualification import require, run_process
from signature_digest_comparison import (
    Json, _changed_observation, _dump, _exact, _expect_comparison_rejection,
    _fault_wrapper, _flip_hex, _run_json, validate_lean_digest, validate_native_digest,
)

GATE = "historical-v4-signature-digest"
PROFILE = "profiles/zcash-historical-mainnet-v2.json"
SOURCE_LOCATOR = "src/script/interpreter.cpp:SignatureHash; src/primitives/transaction.h:CTransaction::SerializationOp; src/serialize.h:Serialize(int32_t); src/amount.h:CAmount"
ORDINARY = ("Tests.V4SignatureDigestCoupled", "Tests.V4SignatureDigestContext",
            "Tests.HistoricalPolicy", "Tests.HistoricalSourceDomain")
FAMILIES = {
    "zebra-zip243-literal", "v4-canonical-modes", "v4-raw-hash-types", "v4-single",
    "v4-upper-word-tags", "v4-published-source-discrepancy",
    "v4-sapling-structure", "v4-signed-balance", "v4-absent-sapling-balance",
    "v4-signed-spent-amounts",
    "v4-included-fields", "v4-excluded-signatures", "v4-joinsplits", "v4-scripts",
    "v4-transaction-wide", "v4-source-context", "v4-epochs", "v4-portable-vectors",
    fixed.RAW_NO_INPUT_FAMILY,
    "v4-staged-transcripts", "v4-zcashd-signaturehash", "v4-zebra-typed-reader",
    "v4-native-domain-refusals", "v4-wire-context-resource-refusals",
    "v4-isolated-comparison-controls", "v4-provider-protocol-refusals",
    "v4-wrong-constructions", "v4-blake2b-parameterization-controls", "v4-compiled-witnesses",
    "v4-false-provider-comparisons",
    "v4-blake2b-primitive-cases",
}
SCOPE = ("Exact V4 source intervals and explicit contexts. Lean chooses ZIP 243 messages; "
         "the Rust process only hashes personalized inputs. Pinned zcashd supplies historical "
         "pre-Canopy evidence and Zebra supplies later-branch evidence within its typed domain. "
         "No script, proof, signature, Merkle, or admission validation is credited.")


def _request(case: Json, job: int) -> Json:
    request = {"kind": "digest", "version": 4, "job": job, "occurrence": case["transactionIndex"],
               "bytes": case["tx"].hex(), "context": case["context"]}
    if case["span"] is not None:
        request.update(kind="block", bytes=case["block"].hex())
    return request


def _stage_receipt(entries: list[Json], job: int, occurrence: int) -> Json:
    requests = [{"job": job, "occurrence": occurrence, **{key: entry[key] for key in (
        "stage", "index", "personalization", "input")}} for entry in entries]
    return {"requests": requests, "replies": [{**request, "digest": entry["digest"]}
            for request, entry in zip(requests, entries, strict=True)]}


def _staged_expected(case: Json, job: int) -> Json:
    reference = case["expected"]
    occurrence = case["transactionIndex"]
    start, stop = case["span"] or (0, len(case["tx"]))
    trace = ([_stage_receipt(reference["components"], job, occurrence)] if reference["components"] else [])
    trace.append(_stage_receipt([reference["final"]], job, occurrence))
    return {"status": "ok", "result": {"digest": reference["digest"], "start": start, "stop": stop}, "trace": trace}


def _native_context(case: Json) -> Json:
    return {"transactionIndex": case["transactionIndex"], **case["context"]}


def _expect_native(case: Json, request: Json, provider: str) -> Json:
    raw = case["tx"]
    serialized = {"wireHex": raw.hex(), "bytes": len(raw)} if provider == "zcashd" else raw.hex()
    policy = case.get(f"{provider}Policy")
    result = dict(request)
    if policy:
        result.update(status="refused", **policy)
    else:
        result.update(status="ok", digest=case["expected"]["digest"])
    decoded = policy is None or policy["kind"] != "source"
    if provider == "zebra":
        result["typedReaderSuccess"] = decoded
    elif decoded:
        result["rawSerializationMatch"] = True
    if decoded:
        result["serialized"] = serialized
    if policy and policy["code"] == "serialization-normalized":
        normalized = case[f"{provider}Normalized"]
        if provider == "zebra":
            result.update(typedReaderSuccess=True, serialized=normalized.hex())
        else:
            result.update(rawSerializationMatch=False, serialized={"wireHex": normalized.hex(), "bytes": len(normalized)})
    return result


def _compared(case: Json, actual: object, expected: Json, provider: str) -> Json:
    validate_native_digest(actual, expected, f"{provider}/{case['id']}")
    return {"case": case["id"], "observation": actual, "expected": expected}


def _run_zcashd(root: Path, output: Path, inputs: Path, executable: Path, cases: list[Json],
               commands: list[Json], artifacts: list[Json]) -> list[Json]:
    grouped = defaultdict(list)
    for case in cases:
        grouped[case["block"]].append(case)
    projects = [(raw, group) for raw, group in grouped.items()]
    request = output / "zcashd-zip243.requests.jsonl"
    with request.open("x", encoding="utf-8") as stream:
        def write(row: Json) -> None:
            stream.write(json.dumps({"schemaVersion": 2, **row}, separators=(",", ":")) + "\n")
        write({"command": "hello"})
        for raw, group in projects:
            write({"command": "project", "rawBlock": raw.hex(), "signatureDigestVersion": 4,
                   "signatureDigestContexts": [_native_context(case) for case in group]})
        write({"command": "close"})
    profile = root / PROFILE
    native, = (source for source in json.loads(profile.read_bytes())["sources"] if source["role"] == "phgr")
    _, stdout, _ = run_process(root, output, "pinned-zcashd-zip243-signaturehash",
        [str(executable), "primitives", "--profile", str(profile), "--params", str(inputs / "parameters")],
        commands, timeout=120, stdin=request)
    rows = [json.loads(line) for line in Path(stdout).read_text(encoding="utf-8").splitlines()]
    require(len(rows) == len(projects) + 2, "zcashd response count differs")
    hello, *responses, close = rows
    require(hello.get("outcome") == "ok" and hello.get("sourcePin") == native["revision"]
            and close == {"schemaVersion": 2, "outcome": "closed"}, "zcashd session authority or close differs")
    authority = {"sourcePin": native["revision"], "sourceLocator": SOURCE_LOCATOR, "signatureDigestVersion": 4}
    verified = []
    for (_, group), response in zip(projects, responses, strict=True):
        require(response.get("outcome") == "ok" and _exact(response.get("signatureDigestAuthority"), authority),
                f"zcashd ZIP 243 authority or outer decoding differs at {group[0]['id']}")
        observed = response.get("signatureDigests")
        require(isinstance(observed, list) and len(observed) == len(group), "zcashd did not return every ordered context")
        for case, actual in zip(group, observed, strict=True):
            verified.append(_compared(case, actual, _expect_native(case, _native_context(case), "zcashd"), "zcashd"))
    commands[-1]["executions"] = len(verified)
    parsed = output / "zcashd-zip243.parsed.json"
    _dump(parsed, {"hello": hello, "authority": authority, "projects": responses, "close": close})
    artifacts.extend((identity(request), identity(parsed)))
    return verified


def _run_zebra(root: Path, output: Path, executable: Path, cases: list[Json], commands: list[Json],
               artifacts: list[Json]) -> list[Json]:
    verified = []
    for begin in range(0, len(cases), 64):
        pending = cases[begin:begin + 64]
        requests = [{"id": case["id"], "tx": case["tx"].hex(), **case["context"]} for case in pending]
        rows = _run_json(root, output, f"zebra-zip243-{begin:03d}", [str(executable)], requests, commands, artifacts)
        require(isinstance(rows, list) and len(rows) == len(pending), "Zebra did not return every ordered context")
        for case, request, actual in zip(pending, requests, rows, strict=True):
            verified.append(_compared(case, actual, _expect_native(case, request, "zebra"), "zebra"))
    return verified


def _isolated_controls(lean: Json, zcashd: Json, zebra: Json) -> list[Json]:
    controls = []
    validate_lean_digest(lean["observation"], lean["expected"], "unchanged ZIP 243 Lean control")
    for label, field in (
        ("lean-result-digest", ("result", "digest")),
        ("lean-final-trace-digest", ("trace", -1, "replies", 0, "digest")),
        ("lean-component-payload", ("trace", 0, "requests", -1, "input")),
        ("lean-component-personalization", ("trace", 0, "requests", -1, "personalization")),
        ("lean-component-digest", ("trace", 0, "replies", -1, "digest")),
    ):
        controls.append(_changed_observation(label, validate_lean_digest, lean["observation"], lean["expected"],
                                             field, _flip_hex, case=lean["case"]))
    for name, row, wire in (("zcashd", zcashd, ("serialized", "wireHex")), ("zebra", zebra, ("serialized",))):
        validate_native_digest(row["observation"], row["expected"], f"unchanged ZIP 243 {name} control")
        for label, field, modify in (
            ("digest", ("digest",), _flip_hex), ("original-serialization", wire, _flip_hex),
            ("branch", ("branchId",), lambda value: value ^ 1),
            ("raw-hash-word", ("rawHashType",), lambda value: value ^ 0x80000000),
            ("target-index", ("target", "index"), lambda value: value + 1),
            ("spent-amount", ("target", "amount"), lambda value: value + 1),
            ("script-code", ("target", "scriptCode"), _flip_hex),
        ):
            controls.append(_changed_observation(f"{name}-{label}", validate_native_digest, row["observation"],
                                                 row["expected"], field, modify, case=row["case"]))
        flag = "typedReaderSuccess" if name == "zebra" else "rawSerializationMatch"
        controls.append(_changed_observation(f"{name}-source-acceptance", validate_native_digest,
            row["observation"], row["expected"], (flag,), lambda value: not value, case=row["case"]))
    return controls


def _no_input_normalization_control(raw_case: Json, zebra_all: Json) -> Json:
    request = {"id": raw_case["id"], "tx": raw_case["tx"].hex(), **raw_case["context"]}
    # Test the success comparator too: even with identical source and
    # requested context, reporting the ALL digest cannot qualify.
    expected = _expect_native({**raw_case, "zebraPolicy": None}, request, "zebra")
    return _changed_observation(
        "zebra-no-input-normalized-all-digest", validate_native_digest, expected, expected,
        ("digest",), lambda _: zebra_all["observation"]["digest"], case=raw_case["id"])


_SLOT = {"prevouts": 8, "sequence": 40, "outputs": 72, "joinSplits": 104,
         "saplingSpends": 136, "saplingOutputs": 168}


def _wrong_constructions(cases: list[Json], observed: dict[str, Json]) -> list[Json]:
    checked = []
    by_id = {case["id"]: case for case in cases}
    for candidate in fixed.wrong_digest_constructions(cases):
        row = observed[candidate["case"]]
        case = by_id[candidate["case"]]
        job = row["observation"]["trace"][0]["requests"][0]["job"]
        changed = _staged_expected({**case, "expected": candidate["candidate"]}, job)
        diagnostic = _expect_comparison_rejection(validate_lean_digest, changed, row["expected"], candidate["id"])
        checked.append({**candidate, "outcome": "comparisonMismatch", "diagnostic": diagnostic,
                        "observation": changed, "expected": row["expected"]})
    return checked


def _parameter_expected(case: Json, job: int, mode: str) -> Json:
    wrong = deepcopy(case)
    reference = wrong["expected"]
    preimage = bytearray.fromhex(reference["final"]["input"])

    def wrong_digest(entry: Json) -> str:
        person = bytes.fromhex(entry["personalization"])
        message = bytes.fromhex(entry["input"])
        if mode == "blake2b64-truncated":
            return hashlib.blake2b(message, digest_size=64, person=person).digest()[:32].hex()
        return hashlib.blake2b(person + message, digest_size=32).hexdigest()

    for entry in reference["components"]:
        entry["digest"] = wrong_digest(entry)
        offset = _SLOT[entry["stage"]]
        preimage[offset:offset + 32] = bytes.fromhex(entry["digest"])
    reference["final"]["input"] = preimage.hex()
    reference["digest"] = reference["final"]["digest"] = wrong_digest(reference["final"])
    return _staged_expected(wrong, job)


def _provider_controls(root: Path, output: Path, worker: Path, backend: Path, case: Json,
                       commands: list[Json], artifacts: list[Json]) -> tuple[list[Json], list[Json], Json]:
    wrapper = output / "zip243-provider-fault"
    _fault_wrapper(wrapper, backend)
    protocols = []
    job = 90_000
    request = _request(case, job)
    good = _staged_expected(case, job)
    require(len(good["trace"][0]["requests"]) == 6, "transport fixture must exercise all six V4 components")
    for mode, code in (("duplicate", "requestMismatch"), ("omission", "wrongCardinality"),
                       ("reordered", "requestMismatch"), ("stage", "requestMismatch"),
                       ("occurrence", "requestMismatch"), ("index", "requestMismatch"),
                       ("job", "requestMismatch"), ("personalization", "requestMismatch"),
                       ("message", "requestMismatch"), ("digest-width", "digestWidth")):
        actual = _run_json(root, output, f"v4-provider-{mode}", [str(worker), str(wrapper)], request,
                            commands, artifacts, env={**os.environ, "ZPOON_BLAKE2B_FAULT": mode})
        require(isinstance(actual, dict) and actual.get("status") == "refused" and actual.get("kind") == "protocol"
                and actual.get("code") == code and len(actual.get("trace", ())) == 1
                and _exact(actual["trace"][0].get("requests"), good["trace"][0]["requests"]),
                f"{mode}: malformed/refused reply did not reach the checked V4 component association")
        protocols.append({"id": mode, "expectedCode": code, "actual": actual})
    parameters = []
    for mode in ("blake2b64-truncated", "blake2b-prefix-personalization"):
        actual = _run_json(root, output, f"v4-provider-{mode}", [str(worker), str(wrapper)], request,
                           commands, artifacts, env={**os.environ, "ZPOON_BLAKE2B_FAULT": mode})
        wrong = _parameter_expected(case, job, mode)
        validate_lean_digest(actual, wrong, f"{mode}: structurally associated wrong algorithm")
        require(wrong["result"]["digest"] != good["result"]["digest"], "wrong primitive unexpectedly agrees")
        diagnostic = _expect_comparison_rejection(validate_lean_digest, actual, good, mode)
        parameters.append({"id": mode, "outcome": "cryptographicDisagreement", "actual": actual,
                           "expected": good, "diagnostic": diagnostic})
    mode = "false-final-digest"
    false = _run_json(root, output, f"v4-provider-{mode}", [str(worker), str(wrapper)], request,
                      commands, artifacts, env={**os.environ, "ZPOON_BLAKE2B_FAULT": mode})
    wrong = deepcopy(good)
    wrong["result"]["digest"] = wrong["trace"][-1]["replies"][0]["digest"] = "00" * 32
    validate_lean_digest(false, wrong, "well-associated false ZIP 243 final response")
    diagnostic = _expect_comparison_rejection(validate_lean_digest, false, good, mode)
    artifacts.append(identity(wrapper))
    return protocols, parameters, {"id": mode, "observation": false, "expected": good, "diagnostic": diagnostic}


def _typed_controls(root: Path, output: Path, worker: Path, backend: Path, case: Json,
                    commands: list[Json], artifacts: list[Json]) -> list[Json]:
    request = _request(case, 91_000)
    unchanged = case["context"]
    raw = case["tx"]
    small = bytes.fromhex("0400008085202f890000" + "00" * 19)
    tiny_context = {"branchId": unchanged["branchId"], "rawHashType": 1, "target": {"kind": "none"}}
    small_case = {**case, "context": tiny_context, "tx": small, "expected": fixed.reference(small, tiny_context)}
    tiny = _request(small_case, 91_001)
    bad_cases = fixed.typed_refusals()
    tests = [(row["id"], {**request, "bytes": row["raw"].hex(), "context": row["context"]},
              row["kind"], row["code"], []) for row in bad_cases]
    tests.extend((
        ("truncated-binding", {**request, "bytes": raw[:-1].hex()}, "wire", "malformed", []),
        ("component-provider-budget", {**request, "maxInputBytes": 32}, "resource", "inputLimit", []),
        ("final-provider-budget", {**tiny, "maxInputBytes": 219}, "resource", "inputLimit",
         _staged_expected(small_case, tiny["job"])["trace"][:-1]),
        ("out-of-bound-block-occurrence", {**request, "kind": "block", "bytes": case["block"].hex(),
                                          "occurrence": 65535}, "context", "occurrence", []),
    ))
    rows = _run_json(root, output, "v4-typed-refusals", [str(worker), str(backend)],
                     [value for _, value, _, _, _ in tests], commands, artifacts)
    require(isinstance(rows, list) and len(rows) == len(tests), "V4 refusal count differs")
    checked = []
    for (identifier, _, kind, code, trace), actual in zip(tests, rows, strict=True):
        expected = {"status": "refused", "kind": kind, "code": code, "trace": trace}
        validate_lean_digest(actual, expected, identifier)
        checked.append({"id": identifier, "observation": actual, "expected": expected})
    return checked


def _primitives(root: Path, output: Path, worker: Path, backend: Path, commands: list[Json],
                artifacts: list[Json]) -> list[Json]:
    known = fixed.primitive_cases()
    request = {"kind": "primitive", "job": 92_000, "occurrence": 0, "messages": [
        {key: item[key] for key in ("personalization", "input")} for item in known]}
    entries = [{**item, "stage": "primitive", "index": index} for index, item in enumerate(known)]
    expected = {"status": "ok", "result": {"digests": [item["digest"] for item in known]},
                "trace": [_stage_receipt(entries, request["job"], 0)]}
    actual = _run_json(root, output, "zip243-primitive-known-answers", [str(worker), str(backend)],
                       request, commands, artifacts)
    validate_lean_digest(actual, expected, "ZIP 243 primitive known answers")
    commands[-1]["executions"] = len(known)
    return known


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[Json]:
    return fixed.input_identities(root, assets, archives)


def run(root: Path, output: Path, arguments) -> tuple[dict, list, list]:
    inputs, archives = arguments.inputs, arguments.source_archives
    worker, backend, zebra = map(Path, (arguments.worker, arguments.blake_backend, arguments.zebra_zip243))
    zcashd = inputs / "bin/historical-era-legacy"
    frozen = input_identities(root, inputs, archives)
    executable_ids = [identity(binary, executable=True) for binary in (worker, backend, zcashd, zebra)]
    fixed.static_check(root)
    cases = fixed.qualification_cases(root)
    require(len({case["id"] for case in cases}) == len(cases), "nonunique ZIP 243 fixtures")
    families = dict.fromkeys(FAMILIES, 0)
    commands, artifacts = [], []
    run_process(root / "lean", output, "compiled-v4-context-and-layout-witnesses",
                [os.environ.get("ZPOON_LAKE", "lake"), "build", *ORDINARY], commands, timeout=120)
    commands[-1].update(executions=len(ORDINARY), modules=list(ORDINARY), observationLevel="ordinary")
    families["v4-compiled-witnesses"] = len(ORDINARY)
    primitives = _primitives(root, output, worker, backend, commands, artifacts)
    families["v4-blake2b-primitive-cases"] = len(primitives)
    compared = {}
    for begin in range(0, len(cases), 32):
        pending = cases[begin:begin + 32]
        requests = [_request(case, begin + i) for i, case in enumerate(pending)]
        rows = _run_json(root, output, f"lean-zip243-{begin:03d}", [str(worker), str(backend)], requests,
                         commands, artifacts, timeout=120)
        require(isinstance(rows, list) and len(rows) == len(pending), "Lean did not return every ordered case")
        for case, request, actual in zip(pending, requests, rows, strict=True):
            expected = _staged_expected(case, request["job"])
            if case["literalDigest"] is not None:
                require(expected["result"]["digest"] == case["literalDigest"],
                        f"{case['id']}: independent reference differs from pinned literal")
            validate_lean_digest(actual, expected, case["id"])
            compared[case["id"]] = {"case": case["id"], "observation": actual, "expected": expected}
            families[case["family"]] += 1
    families["v4-staged-transcripts"] = len(compared)
    zcashd_rows = _run_zcashd(root, output, inputs, zcashd, cases, commands, artifacts)
    zebra_rows = _run_zebra(root, output, zebra, cases, commands, artifacts)
    zcashd_by_case = {row["case"]: row for row in zcashd_rows}
    zebra_by_case = {row["case"]: row for row in zebra_rows}
    families["v4-zcashd-signaturehash"] = sum(row["observation"]["status"] == "ok" for row in zcashd_rows)
    families["v4-zebra-typed-reader"] = sum(row["observation"]["status"] == "ok" for row in zebra_rows)
    families["v4-native-domain-refusals"] = (len(zcashd_rows) + len(zebra_rows)
        - families["v4-zcashd-signaturehash"] - families["v4-zebra-typed-reader"])
    canonical = [case for case in cases if case["family"] == "v4-canonical-modes"]
    all_case = next(case for case in canonical if case["context"]["rawHashType"] == 1)
    anchor = all_case["id"]
    isolated = _isolated_controls(compared[anchor], zcashd_by_case[anchor], zebra_by_case[anchor])
    raw_none = next(case for case in cases if case["id"] == "v4-raw-no-input-with-transparent-inputs-02")
    isolated.append(_no_input_normalization_control(raw_none,
        zebra_by_case["v4-transaction-wide-with-transparent-inputs"]))
    protocols, parameters, false = _provider_controls(root, output, worker, backend, all_case, commands, artifacts)
    wrong = _wrong_constructions(cases, compared)
    require(len([row for row in zebra_rows if row["case"].startswith("zip243-portable-")
                 and row["observation"]["status"] == "ok"]) == 9, "portable ZIP 243 typed coverage differs")
    typed = _typed_controls(root, output, worker, backend, all_case, commands, artifacts)
    families.update({"v4-isolated-comparison-controls": len(isolated), "v4-provider-protocol-refusals": len(protocols),
                     "v4-false-provider-comparisons": 1,
                     "v4-wrong-constructions": len(wrong), "v4-blake2b-parameterization-controls": len(parameters),
                     "v4-wire-context-resource-refusals": len(typed)})
    missing = [family for family, count in sorted(families.items()) if count == 0]
    require(not missing, f"missing executed ZIP 243 observation families: {missing}")
    for item in frozen + executable_ids:
        require(identity(Path(item["path"])) == item, "ZIP 243 input or executable changed during the campaign")
    report = output / "historical-v4-signature-digest-comparison.json"
    _dump(report, {"schemaVersion": 1, "gate": GATE, "scope": SCOPE, "boundInputs": frozen,
                   "executables": executable_ids, "cases": [{"id": case["id"], "family": case["family"],
                       "provenance": case["provenance"], "literalDigest": case["literalDigest"]} for case in cases],
                   "lean": list(compared.values()), "zcashd": zcashd_rows, "zebra": zebra_rows,
                   "isolatedComparisons": isolated, "wrongConstructions": wrong, "providerRefusals": protocols,
                   "providerParameterizations": parameters, "falseProvider": false,
                   "primitiveKnownAnswers": primitives,
                   "typedRefusals": typed, "commands": commands,
                   "authorities": {"zcashd": {"purpose": "pre-Canopy SignatureHash; later words are raw comparisons only",
                       "locator": SOURCE_LOCATOR}, "zebra": {"sourcePin": fixed.inventory.ZEBRA_PIN,
                       "locator": "zebra-chain/src/transaction/sighash.rs:Transaction::sighash, SigHasher::sighash_v4_raw",
                       "purpose": "typed reader and later-branch digest; shares librustzcash"}}})
    artifacts.append(identity(report))
    return families, commands, artifacts
