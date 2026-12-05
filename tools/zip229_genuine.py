"""Source-bound genuine V6 authorization qualification for the ZIP 229 gate.

This module deliberately has no synthetic transaction fallback.  ``prepare``
only returns executable requests after it has bound immutable NU6.3 corpus
bytes and the existing H429 known-anchor control.  Its requests use the common
ZIP-244 JSONL schema and are intended for ``zip229-genuine-observe``.
"""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from typing import Any

from observations import identity
import v6_reference
import zip229_reference
import zip244_reference

Json = dict[str, Any]

PROVIDER = "offline-native-zip229-genuine"
OBSERVER = "zip229-genuine-observe"
SAPLING_ANCHOR_CONTROL = "nu63-v6-sapling-known-anchor-proof-binding"
SOURCE_LOCATOR = "lean-source-use"
RETAINED_HEIGHTS = (420, 424, 425, 429)
H422_SHA256 = "b2cf9026685253ccb178a5bfbe2663817dedda10b196d729b57b761516e9b246"


def _require(condition: bool, detail: str) -> None:
    if not condition:
        raise ValueError(detail)


def _strict_equal(actual: object, expected: object, label: str) -> None:
    if type(actual) is not type(expected):
        raise ValueError(f"{label}: JSON type differs")
    if isinstance(expected, dict):
        _require(set(actual) == set(expected), f"{label}: JSON keys differ")
        for key in expected:
            _strict_equal(actual[key], expected[key], f"{label}.{key}")
    elif isinstance(expected, list):
        _require(len(actual) == len(expected), f"{label}: JSON list length differs")
        for index, (got, want) in enumerate(zip(actual, expected, strict=True)):
            _strict_equal(got, want, f"{label}[{index}]")
    else:
        _require(actual == expected, f"{label}: JSON value differs")


def _blocked(code: str, detail: str) -> Json:
    return {
        "status": "blocked",
        "provider": PROVIDER,
        "reason": {"code": code, "detail": detail},
        "requests": [],
        "expectations": [],
        "ordinaryGate": {
            "scope": "genuine V6 authorization is not qualified without immutable retained inputs",
            "next": "supply the retained inputs directory recorded by the Linux qualification run",
        },
    }


def _load_lines(path: Path, label: str) -> list[Json]:
    rows: list[Json] = []
    with path.open("rb") as stream:
        for number, line in enumerate(stream, 1):
            _require(line.endswith(b"\n") and not line.endswith(b"\r\n"),
                     f"{label}: non-canonical line {number}")
            row = json.loads(line)
            _require(type(row) is dict, f"{label}: row {number} is not an object")
            rows.append(row)
    _require(rows, f"{label}: no rows")
    return rows


def _corpus_raw(corpus: Path, entry: Json, label: str) -> bytes:
    _require(set(entry) == {"height", "blockHash", "rawSha256", "path"}, f"{label}: index shape differs")
    _require(type(entry["height"]) is int and type(entry["rawSha256"]) is str and type(entry["path"]) is str,
             f"{label}: index fields differ")
    path = (corpus / entry["path"]).resolve(strict=True)
    _require(path.is_relative_to(corpus.resolve(strict=True)) and path.is_file() and not path.is_symlink(),
             f"{label}: corpus path escapes")
    raw = path.read_bytes()
    _require(sha256(raw).hexdigest() == entry["rawSha256"], f"{label}: indexed raw SHA-256 differs")
    return raw


def _v6_view(row: Json) -> Json:
    observed = row["expected"]
    _require(observed["status"] == "ok" and observed["stop"] == row["request"]["limit"],
             f"{row['id']}: retained V6 interval is not exact")
    return observed["view"]


def _source_use(pool: str, view: Json) -> Json:
    if pool == "sapling":
        component = view["sapling"]
        spends, outputs = component["spends"], component["outputs"]
        _require(spends or outputs, "Sapling use has no authenticated components")
        return {
            "pool": pool,
            "anchor": None if component["sharedAnchor"] is None else component["sharedAnchor"]["location"],
            "proofSpans": [row["proof"]["location"] for row in [*spends, *outputs]],
            "spendSignatureSpans": [row["spendAuthSig"]["location"] for row in spends],
            "bindingSignatureSpan": component["bindingSig"]["location"],
            "proofs": len(spends) + len(outputs),
            "spendSignatures": len(spends),
            "bindingSignatures": 1,
        }
    component = view[pool]
    actions = component["actions"]
    _require(actions and component["anchor"] is not None and component["proof"] is not None,
             f"{pool}: authorization use has no present component")
    return {
        "pool": pool,
        "anchor": component["anchor"]["location"],
        "proofSpans": [component["proof"]["location"]],
        "spendSignatureSpans": [row["spendAuthSig"]["location"] for row in actions],
        "bindingSignatureSpan": component["bindingSig"]["location"],
        "proofs": 1,
        "spendSignatures": len(actions),
        "bindingSignatures": 1,
    }


def _assert_source_spans(view: Json, uses: list[Json], label: str) -> None:
    start, stop = view["start"], view["stop"]
    seen: set[tuple[int, int]] = set()
    for use in uses:
        spans = [*use["proofSpans"], *use["spendSignatureSpans"], use["bindingSignatureSpan"]]
        if use["anchor"] is not None:
            spans.append(use["anchor"])
        for span in spans:
            _require(type(span) is list and len(span) == 2 and all(type(item) is int for item in span)
                     and start <= span[0] < span[1] <= stop, f"{label}: source span lies outside V6 occurrence")
            pair = tuple(span)
            _require(pair not in seen, f"{label}: authorization field spans alias")
            seen.add(pair)


def _source_locator_inventory(request: Json, provenance: Json, uses: list[Json]) -> tuple[list[Json], list[Json]]:
    """Bind every selected authorization field to independent original bytes."""
    source = bytes.fromhex(request["sourceHex"])
    requests: list[Json] = []
    expectations: list[Json] = []
    for use in uses:
        pool = use["pool"]
        action_role = "spend" if pool == "sapling" else "action"
        fields = [(action_role, ordinal, span) for ordinal, span in enumerate(use["spendSignatureSpans"])]
        fields.append(("binding", None, use["bindingSignatureSpan"]))
        for role, ordinal, span in fields:
            start, stop = span
            _require(0 <= start < stop <= len(source), f"{request['id']}: locator source span is invalid")
            suffix = f"{pool}-{role}" if ordinal is None else f"{pool}-{role}-{ordinal}"
            selector = {"pool": pool, "role": role, "ordinal": ordinal}
            locator_request = {**request, "id": f"{request['id']}-locator-{suffix}", **selector}
            requests.append(locator_request)
            expectations.append({
                "id": locator_request["id"],
                "scope": {
                    "height": provenance["height"],
                    "transactionIndex": request["occurrence"],
                    "job": request["job"],
                    "request": request["request"],
                },
                "original": {
                    "height": provenance["height"],
                    "blockSha256": provenance["blockSha256"],
                    "transactionIndex": provenance["transactionIndex"],
                    "transactionSha256": provenance["transactionSha256"],
                    "transactionSpan": provenance["transactionLocation"],
                },
                "selector": selector,
                "source": {"start": start, "stop": stop, "wireHex": source[start:stop].hex()},
            })
    return requests, expectations


def compare_source_locator(plan: Json, responses: list[Json]) -> Json:
    """Compare direct Lean selector observations to the independent source inventory."""
    locator = plan["sourceLocator"]
    requests, expectations = locator["requests"], locator["expectations"]
    _require(type(responses) is list and len(responses) == len(requests),
             "genuine source locator response count differs")
    evidence: list[Json] = []
    for request, expectation, observed in zip(requests, expectations, responses, strict=True):
        _strict_equal(observed, {
            "request": request,
            "status": "ok",
            "provider": SOURCE_LOCATOR,
            "source": expectation["source"],
        }, f"{expectation['id']}.source-locator")
        evidence.append({
            "id": expectation["id"],
            "outcome": "located",
            "scope": expectation["scope"],
            "original": expectation["original"],
            "selector": expectation["selector"],
            "source": observed["source"],
            "fresh": True,
        })
    return {
        "status": "passed",
        "provider": SOURCE_LOCATOR,
        "evidence": evidence,
        "scope": locator["scope"],
        "notClaimed": locator["notClaimed"],
    }

def _native_use(use: Json) -> Json:
    return {key: use[key] for key in ("pool", "proofs", "spendSignatures", "bindingSignatures")}


def _signing(previous_outputs: list[Json]) -> Json:
    return {"target": "shielded", "inputIndex": None, "hashType": None,
            "previousOutputs": previous_outputs}


def _previous_h425(corpus: Path, index: dict[int, Json], h425: Json) -> tuple[list[Json], Json]:
    """Recover H425's actual H422 V5 output, never a constructed substitute."""
    source_entry = index.get(422)
    _require(isinstance(source_entry, dict), "H425 context: H422 source is absent")
    _require(source_entry.get("rawSha256") == H422_SHA256,
             "H425 context: H422 source identity differs")
    source = _corpus_raw(corpus, source_entry, "H425 context H422")
    block = v6_reference.observe({"id": "zip229-genuine-h422-context", "mode": "block",
                                  "bytes": source.hex(), "start": 0, "limit": len(source)})
    _require(block["status"] == "ok", "H425 context: H422 block source does not parse")
    transactions = block["view"]["transactions"]
    _require(len(transactions) > 1 and transactions[1]["classification"] == "v5",
             "H425 context: H422 retained V5 source transaction differs")
    location = transactions[1]["location"]
    prior = v6_reference.parse_v5(source, *location)
    _require(prior["stop"] == location[1] and len(prior["transparent"]["outputs"]) == 1,
             "H425 context: H422 actual prior output differs")
    output = prior["transparent"]["outputs"][0]
    previous = [{"value": output["value"]["value"], "scriptPubKey": output["scriptPubKey"]["wireHex"]}]

    view = _v6_view(h425)
    inputs = view["transparent"]["inputs"]
    _require(len(inputs) == 1, "H425 context: V6 output-only authorization has unexpected transparent inputs")
    txid_request = {"id": "zip229-genuine-h422-context", "job": 422, "occurrence": 1, "request": None,
                    "sourceHex": source.hex(), "start": location[0], "limit": location[1],
                    "operation": "txid", "signing": None}
    txid = zip244_reference.evaluate(txid_request)["digest"]
    _require(inputs[0]["previousHash"]["wireHex"] == txid
             and inputs[0]["previousIndex"]["value"] == 0,
             "H425 context: source input does not bind H422 output zero")
    return previous, {
        "sourceHeight": 422,
        "sourceBlockSha256": source_entry["rawSha256"],
        "sourceTransactionIndex": 1,
        "sourceOutputIndex": 0,
        "sourceOutputSpan": output["location"],
        "sourceTransactionSpan": location,
    }


def _control(corpus: Path, original: Json) -> Json:
    controls = _load_lines(corpus / "controls.index.jsonl", "NU6.3 controls")
    matches = [row for row in controls if row.get("name") == SAPLING_ANCHOR_CONTROL]
    _require(len(matches) == 1, "missing exact H429 Sapling known-anchor/proof control")
    control = matches[0]
    _require(control.get("parentHeight") == 428 and control.get("target") == "sapling_anchor_proof_binding"
             and control.get("targetedNativeKind") == 6, "H429 Sapling control identity differs")
    raw = _corpus_raw(corpus, {key: control[key] for key in ("height", "blockHash", "rawSha256", "path")}
                      if "height" in control else {"height": 429, "blockHash": control.get("blockHash", ""),
                                                      "rawSha256": control["rawSha256"], "path": control["path"]},
                      "H429 Sapling control")
    parsed = v6_reference.observe({"id": "zip229-genuine-h429-anchor-control", "mode": "block",
                                   "bytes": raw.hex(), "start": 0, "limit": len(raw)})
    _require(parsed["status"] == "ok", "H429 Sapling control does not retain parseable original bytes")
    transactions = parsed["view"]["transactions"]
    _require(len(transactions) > 1 and transactions[1]["classification"] == "v6",
             "H429 Sapling control transaction identity differs")
    location = transactions[1]["location"]
    altered = v6_reference.parse_v6(raw, *location)
    accepted = _v6_view(original)
    base_material = deepcopy(accepted["materialized"])
    altered_material = altered["materialized"]
    old_anchor, new_anchor = base_material["sapling"]["anchor"], altered_material["sapling"]["anchor"]
    _require(old_anchor != new_anchor, "H429 Sapling control did not select a distinct anchor")
    base_material["sapling"]["anchor"] = new_anchor
    _require(base_material == altered_material,
             "H429 Sapling control changes data other than the source anchor")
    baseline_request = {"id": "zip229-genuine-h429", "job": 429, "occurrence": 1, "request": 429,
                        "sourceHex": original["request"]["bytes"], "start": original["request"]["start"],
                        "limit": original["request"]["limit"], "operation": "txid", "signing": None}
    control_request = {"id": "zip229-genuine-h429-known-anchor-control", "job": 429, "occurrence": 1,
                       "request": 429, "sourceHex": raw.hex(), "start": location[0], "limit": location[1],
                       "operation": "txid", "signing": None}
    baseline = zip229_reference.evaluate({**baseline_request, "operation": "txid", "signing": None})
    changed = zip229_reference.evaluate(control_request)
    changed_auth = zip229_reference.evaluate({**control_request, "operation": "authorization", "signing": None})
    base_auth = zip229_reference.evaluate({**baseline_request, "operation": "authorization", "signing": None})
    signature = _signing([])
    base_signature = zip229_reference.evaluate({**baseline_request, "request": 429, "operation": "signature",
                                                "signing": signature})
    changed_signature = zip229_reference.evaluate({**control_request, "operation": "signature", "signing": signature})
    _require(baseline["digest"] == changed["digest"] and base_auth["digest"] != changed_auth["digest"]
             and base_signature["digest"] == changed_signature["digest"],
             "H429 Sapling control does not preserve effects/signature while changing authorization")
    source_use = _source_use("sapling", altered)
    _assert_source_spans(altered, [source_use], "zip229-genuine-h429-known-anchor-control")
    return {
        "id": "zip229-genuine-h429-known-anchor-control",
        "status": "fresh-required",
        "control": SAPLING_ANCHOR_CONTROL,
        "inputPath": control["path"],
        "request": {**control_request, "operation": "signature", "signing": signature},
        "source": {"height": 429, "transactionIndex": 1, "rawSha256": control["rawSha256"],
                   "transactionSpan": location, "oldAnchor": old_anchor, "alternateAnchor": new_anchor},
        "original": {"id": original["id"], "rawSha256": original["provenance"]["blockSha256"],
                     "transactionSha256": original["provenance"]["transactionSha256"]},
        "reference": {"classification": changed_signature["classification"], "source": changed_signature["source"],
                      "digest": changed_signature["digest"], "uses": [_native_use(source_use)]},
        "uses": [source_use],
        "expected": {"failurePool": "sapling", "nativeKind": 6, "code": "sapling",
                     "txidPreserved": True, "authorizationChanged": True, "signaturePreserved": True},
        "controlIdentity": {"parentHeight": control["parentHeight"], "target": control["target"],
                            "targetedNativeKind": control["targetedNativeKind"],
                            "sourceCode": control.get("sourceCode"), "sourceStage": control.get("sourceStage")},
        "parentState": {"origin": "retained NU6.3 manifest ancestry binding",
                        "status": "structural source fact, not a reused native receipt"},
    }




def prepare(assets: Path | str | None) -> Json:
    """Bind the small genuine-authentication plan, or truthfully return blocked."""
    if assets is None:
        return _blocked("inputs-unavailable", "retained NU6.3 inputs were not supplied")
    corpus = Path(assets) / "corpora" / "nu63"
    if not corpus.is_dir():
        return _blocked("inputs-unavailable", f"missing retained corpus: {corpus}")
    try:
        retained = v6_reference.retained_cases(corpus)
        by_height = {row["provenance"]["height"]: row for row in retained}
        _require(tuple(by_height) == RETAINED_HEIGHTS, "retained genuine source inventory differs")
        index_rows = _load_lines(corpus / "prefix.index.jsonl", "NU6.3 prefix")
        index = {row.get("height"): row for row in index_rows}
        _require(len(index) == len(index_rows), "NU6.3 prefix has duplicate heights")
        h425_previous, h425_origin = _previous_h425(corpus, index, by_height[425])
        contexts = {420: [], 424: [], 425: h425_previous, 429: []}
        pool_plan = {420: ("ironwood",), 424: ("orchard", "ironwood"), 425: ("sapling",), 429: ("sapling",)}
        requests: list[Json] = []
        expectations: list[Json] = []
        locator_requests: list[Json] = []
        locator_expectations: list[Json] = []
        for height in RETAINED_HEIGHTS:
            source = by_height[height]
            request = {"id": f"zip229-genuine-h{height}", "job": height,
                       "occurrence": source["provenance"]["transactionIndex"], "request": height,
                       "sourceHex": source["request"]["bytes"], "start": source["request"]["start"],
                       "limit": source["request"]["limit"], "operation": "signature",
                       "signing": _signing(contexts[height])}
            expected = zip229_reference.evaluate(request)
            view = _v6_view(source)
            uses = [_source_use(pool, view) for pool in pool_plan[height]]
            _assert_source_spans(view, uses, request["id"])
            source_requests, source_expectations = _source_locator_inventory(
                request, source["provenance"], uses)
            locator_requests.extend(source_requests)
            locator_expectations.extend(source_expectations)
            _require(expected["classification"] in {"coinbase", "no-inputs", "ordinary"},
                     f"{request['id']}: unsupported source classification")
            _require(expected["source"] == {"start": request["start"], "stop": request["limit"],
                                            "wireHex": source["request"]["bytes"][2 * request["start"]:2 * request["limit"]]},
                     f"{request['id']}: reference source interval differs")
            requests.append(request)
            expectation: Json = {
                "id": request["id"], "status": "fresh",
                "source": {"height": height, "transactionIndex": request["occurrence"],
                           "blockSha256": source["provenance"]["blockSha256"],
                           "transactionSha256": source["provenance"]["transactionSha256"],
                           "transactionSpan": source["provenance"]["transactionLocation"]},
                "reference": {key: expected[key] for key in ("classification", "source", "digest")},
                "uses": uses,
                "native": {"provider": PROVIDER, "uses": [_native_use(use) for use in uses]},
            }
            if height == 425:
                expectation["previousOutputs"] = h425_origin
            expectations.append(expectation)
        h424 = next(row for row in expectations if row["id"] == "zip229-genuine-h424")
        distinctive = [use["anchor"] for use in h424["uses"]] + [
            span for use in h424["uses"] for span in [*use["spendSignatureSpans"], use["bindingSignatureSpan"]]
        ]
        _require(len({tuple(span) for span in distinctive}) == len(distinctive),
                 "H424 Orchard and Ironwood anchor/signature spans are not distinct")
        anchor_control = _control(corpus, by_height[429])
        requests.append(anchor_control["request"])
        expectations.append({
            "id": anchor_control["id"], "status": "fresh-negative", "source": anchor_control["source"],
            "reference": {key: anchor_control["reference"][key] for key in ("classification", "source", "digest")},
            "uses": anchor_control["uses"],
            "native": {"provider": PROVIDER, "uses": anchor_control["reference"]["uses"],
                       "kind": "verification", "code": anchor_control["expected"]["code"]},
        })
        input_paths = [corpus / "manifest.json", corpus / "prefix.index.jsonl", corpus / "controls.index.jsonl",
                       *(corpus / row["provenance"]["path"] if "path" in row["provenance"] else corpus / f"blocks/{height:010d}.raw"
                         for height, row in by_height.items()), corpus / index[422]["path"],
                       corpus / anchor_control["inputPath"]]
        # ``retained_cases`` fixes the selected four source hashes. Keep all file
        # identities in the plan, including H422 because it supplies H425's real
        # previous-output context.
        input_identities = [identity(path) for path in dict.fromkeys(input_paths)]
    except (OSError, ValueError, KeyError, TypeError, json.JSONDecodeError) as error:
        return _blocked("retained-input-invalid", str(error))
    return {
        "status": "ready",
        "provider": PROVIDER,
        "observer": OBSERVER,
        "inputs": input_identities,
        "requests": requests,
        "expectations": expectations,
        "sourceLocator": {
            "provider": SOURCE_LOCATOR,
            "requests": locator_requests,
            "expectations": locator_expectations,
            "scope": ("direct V6 original-block occurrence selection and authorization-use span lookup; "
                      "no digest or preparation state"),
            "notClaimed": [
                "complete historical preparation",
                "DigestSpec proof validity",
                "signature or proof verification",
                "block admission",
            ],
        },
        "anchorControl": anchor_control,
        "ordinaryGate": {
            "scope": "fresh V6 signature digests consumed by actual Sapling/Orchard/Ironwood bundle verification",
            "execute": "one JSONL invocation of zip229-genuine-observe over requests in order",
            "compare": "compare(plan, responses)",
            "fresh": ["H420 Ironwood", "H424 Orchard", "H424 Ironwood", "H425 Sapling output",
                      "H429 Sapling spend", "H429 known-anchor control"],
            "parentState": ["known-anchor ancestry is retained-source provenance, never a reused receipt"],
            "notClaimed": ["block admission", "proof generation", "new public-chain replay"],
        },
    }

def source_evidence(plan: Json) -> Json:
    """Return source-only evidence a parent can bind before launching native code."""
    _require(plan.get("status") == "ready", "genuine plan is blocked")
    return {
        "provider": plan["provider"],
        "inputs": plan["inputs"],
        "expectations": [{key: row[key] for key in ("id", "status", "source", "uses")}
                         for row in plan["expectations"]],
        "sourceLocator": {key: plan["sourceLocator"][key]
                          for key in ("provider", "requests", "expectations", "scope", "notClaimed")},
        "anchorControl": plan["anchorControl"],
    }


def compare(plan: Json, responses: list[Json]) -> Json:
    """Compare one exact genuine-observer batch and retain evidence for the caller."""
    _require(plan.get("status") == "ready", "genuine plan is blocked")
    _require(type(responses) is list and len(responses) == len(plan["requests"]),
             "genuine observer response count differs")
    evidence: list[Json] = []
    for request, expectation, observed in zip(plan["requests"], plan["expectations"], responses, strict=True):
        if expectation["status"] == "fresh":
            required = {
                "request": request,
                "status": "ok",
                "provider": PROVIDER,
                "classification": expectation["reference"]["classification"],
                "source": expectation["reference"]["source"],
                "digest": expectation["reference"]["digest"],
                "uses": expectation["native"]["uses"],
            }
            outcome = "verified"
        else:
            required = {
                "request": request,
                "status": "refused",
                "provider": PROVIDER,
                "kind": expectation["native"]["kind"],
                "code": expectation["native"]["code"],
                "source": expectation["reference"]["source"],
                "digest": expectation["reference"]["digest"],
                "uses": expectation["native"]["uses"],
            }
            outcome = "rejected"
        _strict_equal(observed, required, expectation["id"])
        evidence.append({"id": expectation["id"], "outcome": outcome, "source": expectation["source"],
                         "digest": expectation["reference"]["digest"], "uses": expectation["uses"],
                         "fresh": True})
    return {"status": "passed", "provider": PROVIDER, "evidence": evidence,
            "anchorControl": plan["anchorControl"]}


def _dump_unique(path: Path, value: Json) -> Json:
    with path.open("x", encoding="utf-8") as out:
        json.dump(value, out, sort_keys=True, separators=(",", ":"), allow_nan=False)
        out.write("\n")
    return identity(path)


def input_identities(root: Path, assets: Path | str | None) -> list[Json]:
    """Return every fixed source and implementation identity before execution."""
    plan = prepare(assets)
    _require(plan["status"] == "ready", f"genuine authorization blocked: {plan.get('reason')}")
    root = Path(root)
    implementation = [
        root / "tools" / "zip229_genuine.py",
        root / "crates" / "offline-native" / "Cargo.toml",
        root / "crates" / "offline-native" / "src" / "bin" / "zip229-genuine-observe.rs",
        root / "crates" / "offline-native" / "src" / "historical" / "nu63_fixture.rs",
    ]
    return [*(identity(path) for path in implementation), *plan["inputs"]]


def _record_command_artifacts(commands: list[Json], start: int, artifacts: list[Json]) -> None:
    for command in commands[start:]:
        for stream in ("stdout", "stderr"):
            artifact = command.get(stream)
            if isinstance(artifact, dict) and isinstance(artifact.get("path"), str):
                artifacts.append(identity(Path(artifact["path"])))


def run(root: Path, output: Path, assets: Path | str | None, worker: Path | str, backend: Path | str,
        observer: Path | str, commands: list[Json], artifacts: list[Json]) -> list[Json]:
    """Run the fixed genuine digest/verification batch and direct source-use locator."""
    plan = prepare(assets)
    _require(plan["status"] == "ready", f"genuine authorization blocked: {plan.get('reason')}")
    from historical_v5_digests import _jsonl, compare_lean

    plan_path = output / "zip229-genuine-plan.json"
    source_path = output / "zip229-genuine-source.json"
    artifacts.extend([_dump_unique(plan_path, plan), _dump_unique(source_path, source_evidence(plan))])

    command_start = len(commands)
    staged = _jsonl(root, output, "zip229-genuine-staged", [str(worker), str(backend), "--block-source"],
                    plan["requests"], commands, artifacts, scope="zip229-genuine-authorization")
    _record_command_artifacts(commands, command_start, artifacts)
    for request, observed in zip(plan["requests"], staged, strict=True):
        compare_lean(request, observed, zip229_reference.evaluate(request), version=6)

    command_start = len(commands)
    located = _jsonl(root, output, "zip229-genuine-source-locator",
                     [str(worker), str(backend), "--block-authorization-use"],
                     plan["sourceLocator"]["requests"], commands, artifacts,
                     scope="zip229-genuine-source-locator")
    _record_command_artifacts(commands, command_start, artifacts)
    locator_result = compare_source_locator(plan, located)
    artifacts.append(_dump_unique(output / "zip229-genuine-source-locator-result.json", locator_result))
    _require(locator_result["status"] == "passed", "genuine source locator comparison failed")

    command_start = len(commands)
    native = _jsonl(root, output, "zip229-genuine-native", [str(observer)], plan["requests"],
                    commands, artifacts, scope="zip229-genuine-authorization")
    _record_command_artifacts(commands, command_start, artifacts)
    result = compare(plan, native)
    artifacts.append(_dump_unique(output / "zip229-genuine-result.json", result))
    _require(result["status"] == "passed", "genuine authorization comparison failed")
    return result["evidence"]
