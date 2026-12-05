"""Qualify ZIP 229 transaction digests, exact occurrences, and prepared signing."""
from __future__ import annotations

from dataclasses import asdict, replace
import os
from pathlib import Path
from typing import Any

from historical_v5_bytes import _dump, _strict_equal, _strict_load
from historical_v5_digests import _jsonl, compare_lean
from integrity import read_contract
from observations import identity, source_closure
from qualification import PartialQualification, require, run_process
from zip244_observations import Binding, Lane, ObservationProgress, binding, reconcile_plan
import zip229_cases
import zip229_inventory as inventory
import zip229_occurrence_controls as occurrence
import zip229_prepared_observations as prepared_observations
import zip229_reference as reference

Json = dict[str, Any]
GATE = "v6-zip229-digests"
TARGET = "historical_v6_digest_probe"
GENUINE = "zip229-genuine-observe"
NATIVE = "zebra-zip229-v6"
SCOPE = ("V6 original effects, authorization and signing context; actual Lean/primitive layers, "
         "native final digests and selected bundle verification; no computed block commitments")
FAMILIES = {
    "zip229-frozen-literals", "zip229-effects", "zip229-authorization", "zip229-signatures",
    "zip229-invalid-context", "zip229-occurrence", "zip229-native-positive", "zip229-native-refusals",
    "zip229-native-reader-refusals",
    "zip229-version-boundary", "zip229-transport", "zip229-prepared", "zip229-use-sites",
    "zip229-genuine-source-uses", "zip229-genuine-authorization", "zip229-semantic-mutations", "zip229-omission-controls",
}
REQUIRED_NATIVE_MODES = {f"zip229-mode-{name}" for name in ("all", "none", "single", "acp-all", "acp-none", "acp-single")}
_TYPED_READER_REFUSAL = ("typed-reader", "rejected")
COUNTERPATH = "zip229-v5-anchor-counterpath"
EMPTY = "zip229-upstream-nu7-empty-txid"
UPSTREAM_HEADER = "199b8446da5a9247711a94527997d7e87c31dfe5e8efb4b34d020a2aee8ee1c5"
MAX_MONEY = 2_100_000_000_000_000

_LEAN_REFUSALS = {
    ("context", "undefined-hash-type"): ("context", "hash-type"),
    ("context", "hash-type-width"): ("context", "hash-type"),
    ("context", "input-index"): ("context", "input-index"),
    ("context", "single-missing-output"): ("context", "single-output"),
    ("context", "previous-output-count"): ("context", "context-length"),
    ("context", "previous-output-value"): ("context", "previous-output-value"),
    ("context", "target"): ("context", "signing-context"),
    ("context", "shielded-shape"): ("context", "signing-context"),
    ("context", "transparent-target"): ("context", "coinbase-target"),
    ("source", "not-v6"): ("wire", "not-v6"),
    ("source", "truncated"): ("wire", "malformed"),
    ("source", "noncanonical-compact"): ("wire", "malformed"),
    ("wire", "trailing-bytes"): ("wire", "trailing-bytes"),
}

_PREPARED = {
    "same-block-transparent", "script-mutation", "amount-mutation", "v5-predecessor", "v6-predecessor",
    "later-policy", "wrong-branch",
    "input-scriptsig-preservation", "transparent-suffix-refused", "staged-plan-scopes", "staged-ideal",
    "staged-late-no-exchange",
    "forged-predecessor-identity", "forged-predecessor-amount", "forged-predecessor-script",
    "multi-output-ordinal-parent", "context-vector-adversarial", "past-policy-era", "preactivation-format",
}
_USES = {
    "sapling-spend", "sapling-binding-output-only", "orchard-action", "orchard-binding",
    "ironwood-action", "ironwood-binding", "coinbase-sapling-binding", "coinbase-orchard-refused",
    "coinbase-ironwood-binding", "missing-authorization",
}
_PREPARED_REFUSALS = {
    "wrong-branch": "prepared-transaction-version-and-explicit-branch",
    "coinbase-orchard-refused": "disallowed-coinbase-use",
    "missing-authorization": "missing-authorization",
    "transparent-suffix-refused": "request-suffix",
    "staged-late-no-exchange": "context-refusal-no-exchange",
    "forged-predecessor-identity": "prepared-predecessor-mismatch-1",
    "forged-predecessor-amount": "prepared-predecessor-mismatch-1",
    "forged-predecessor-script": "prepared-predecessor-mismatch-1",
    "past-policy-era": "era",
    "preactivation-format": "prepared-preparation-transaction-version",
}


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[Json]:
    del archives
    import zip229_genuine
    paths = ("requirements/current-contract.json", "requirements/vendor-zebra.json", "toolchains.lock.toml",
             "atlas/source/source.lock.json", "atlas/source/zcash-zips-source/zips/zip-0229.md",
             "atlas/source/zcash-zips-source/zips/zip-0244.rst", "atlas/source/zcash-zips-source/protocol/protocol.tex",
             "Cargo.lock", "crates/offline-native/Cargo.lock", "vendor/zebra/Cargo.lock",
             "crates/offline-native/tests/nu63_digest_vectors.rs", "tools/zip229_reference.py",
             "tools/zip229_inventory.py")
    return [identity(root / path) for path in paths] + zip229_genuine.input_identities(root, assets)


def _reference(case: Json) -> Json | tuple[str, str]:
    request = case["request"]
    try:
        result = reference.evaluate(request)
    except reference.ReferenceError as refusal:
        key = (refusal.kind, refusal.code)
        _strict_equal(case.get("expectedRefusal"), dict(zip(("kind", "code"), key)), f"{case['id']}.raw-refusal")
        require(key in _LEAN_REFUSALS, f"{case['id']}: no reviewed Lean equivalent for {key}")
        return _LEAN_REFUSALS[key]
    require("expectedRefusal" not in case, f"{case['id']}: expected raw refusal unexpectedly succeeded")
    _strict_equal({"classification": result["classification"], "digest": result["digest"],
                   "domain": {"rootStage": result["tree"]["stage"], "personalization": result["tree"]["personalization"]}},
                  case["expected"], f"{case['id']}.independent")
    return result


def _signed_native_request(signing: Json | None) -> bool:
    if signing is None:
        return True
    if signing["target"] not in ("transparent", "shielded"):
        return False
    words = [signing[key] for key in ("inputIndex", "hashType") if signing[key] is not None]
    words.extend(output["value"] for output in signing["previousOutputs"])
    return all(type(word) is int and -(2**63) <= word < 2**63 for word in words)


def native_plan(case: Json, expected: Json | tuple[str, str]) -> Json:
    request = case["request"]
    decision = inventory.native_eligibility(request)
    reader = inventory.REQUIRED_READER_REFUSALS.get(case["id"])
    if reader is not None:
        require(not decision["applicable"] and (decision["basis"], decision["nativeExclusion"]) == reader
                and isinstance(expected, dict) and request["operation"] == "txid" and request["signing"] is None,
                f"{case['id']}: required typed reader refusal must have exact raw digest success and source exclusion")
        return {"dispatch": True, "basis": decision["basis"], "nativeExclusion": decision["nativeExclusion"],
                "refusal": _TYPED_READER_REFUSAL}
    if expected == ("wire", "trailing-bytes"):
        without_suffix = dict(request, limit=reference.parse(bytes.fromhex(request["sourceHex"]),
                                                             request["start"], request["limit"]).stop)
        if inventory.native_eligibility(without_suffix)["applicable"]:
            return {"dispatch": True, "basis": "typed reader consumes the shorter exact interval",
                    "refusal": ("source-fidelity", "trailing-bytes")}
    if not decision["applicable"]:
        return {"dispatch": False, "basis": decision["basis"], "refusal": None}
    signing = request["signing"]
    if not _signed_native_request(signing):
        return {"dispatch": False, "basis": "not representable by native observer JSON", "refusal": None}
    if isinstance(expected, tuple):
        kind, reason = expected
        require(kind == "context", f"{case['id']}: typed-domain selector ignored raw source refusal {expected}")
        if reason == "coinbase-target":
            parsed = reference.parse(bytes.fromhex(request["sourceHex"]), request["start"], request["limit"])
            if reference.classification(parsed) == "no-inputs":
                reason = "signing-context"
        return {"dispatch": True, "basis": "typed source; observer guard only",
                "refusal": ("observer-precondition", reason)}
    if signing and any(not 0 <= output["value"] <= MAX_MONEY for output in signing["previousOutputs"]):
        return {"dispatch": True, "basis": "raw i64 previous output outside the typed Amount domain",
                "refusal": ("observer-precondition", "previous-output-value")}
    return {"dispatch": True, "basis": decision["basis"], "refusal": None}


def check_native_coverage(domain: dict[str, Json]) -> set[str]:
    positive = {identifier for identifier, entry in domain.items() if entry["dispatch"] and entry["refusal"] is None}
    missing = (REQUIRED_NATIVE_MODES | {EMPTY, "zip229-upstream-nu7-empty-shielded"}
               | set(inventory.REQUIRED_READER_POSITIVES)) - positive
    require(not missing, f"ZIP229 native selection omitted required typed successes: {', '.join(sorted(missing))}")
    rejected = {identifier for identifier, entry in domain.items() if entry["dispatch"]
                and entry["refusal"] == _TYPED_READER_REFUSAL}
    require(rejected == inventory.REQUIRED_READER_REFUSALS.keys(), "ZIP229 typed reader refusal inventory differs")
    return positive


def compare_native(request: Json, observed: Json, expected: Json | tuple[str, str],
                   refusal: tuple[str, str] | None) -> Binding:
    if refusal is None:
        require(isinstance(expected, dict), f"{request['id']}: no independent digest for a selected native success")
        wanted = {key: expected[key] for key in ("request", "status", "classification", "source", "digest")}
    else:
        wanted = {"request": request, "status": "refused", "kind": refusal[0], "code": refusal[1]}
    _strict_equal(observed, dict(wanted, provider=NATIVE), f"{request['id']}.zebra")
    return binding(request, NATIVE)


def _rebound(root: Path, context: Json) -> None:
    require(context["source"] == source_closure(root), "ZIP229 selected source changed")
    require(context["contract"] == read_contract(root / "requirements/current-contract.json")["digest"],
            "ZIP229 selected contract changed")
    for key in ("inputs", "executables"):
        for recorded in context[key]:
            require(identity(Path(recorded["path"]), executable=key == "executables") == recorded,
                    f"ZIP229 bound {key} changed: {recorded['path']}")


def _prepared(root: Path, output: Path, commands: list[Json], artifacts: list[Json]
              ) -> tuple[list[Json], list[Json], list[Json], list[Json]]:
    lake = os.environ.get("ZPOON_LAKE", "lake")
    log, _, _ = run_process(root / "lean", output, "zip229-prepared-source",
                            [lake, "env", "lean", "Tests/Zip229Prepared.lean"], commands, timeout=60)
    issued = [line.removeprefix("ZIP229_PREPARED ") for line in log.splitlines() if line.startswith("ZIP229_PREPARED ")]
    require(len(issued) == 1, "ZIP229 actual prepareBlock tests did not issue one result set")
    rows = _strict_load(issued[0], "ZIP229_PREPARED")["cases"]
    prepared = {f"zip229-prepared-v6-{name}" for name in _PREPARED}
    uses = {f"zip229-prepared-v6-{name}" for name in _USES}
    ids = {row["id"] for row in rows}
    require(ids == prepared | uses and len(rows) == len(ids), "ZIP229 mandatory prepared/use-site IDs differ")
    for row in rows:
        expected = _PREPARED_REFUSALS.get(row["id"].removeprefix("zip229-prepared-v6-"), "accepted")
        _strict_equal(row, {"id": row["id"], "expected": expected, "outcome": expected, "passed": True},
                      f"{row['id']}.prepared-outcome")
    transcripts = [line.removeprefix("ZIP229_PREPARED_USES ") for line in log.splitlines()
                   if line.startswith("ZIP229_PREPARED_USES ")]
    require(len(transcripts) == 1, "ZIP229 actual indexed prepared uses did not issue one result set")
    issued = _strict_load(transcripts[0], "ZIP229_PREPARED_USES")
    indexed = prepared_observations.compare(issued)
    controls = prepared_observations.challenge(issued, output, artifacts)
    commands[-1].update(executions=len(rows) + len(indexed), scope=SCOPE)
    artifacts.extend(commands[-1][stream] for stream in ("stdout", "stderr"))
    return [row for row in rows if row["id"] in prepared], [row for row in rows if row["id"] in uses], indexed, controls


def _counterpath(root: Path, output: Path, backend: Path, row: Json,
                 commands: list[Json], artifacts: list[Json]) -> list[Json]:
    import zip244_reference as v5
    worker = root / "lean/.lake/build/bin/historical_v5_digest_probe"
    request = row["request"]
    pair = [dict(request, id=f"{COUNTERPATH}-{label}", job=229_900 + i,
                 sourceHex=row["expected"][field], limit=len(row["expected"][field]) // 2)
            for i, (label, field) in enumerate((("before", "baselineSourceHex"), ("after", "mutationSourceHex")))]
    original, changed = (v5.parse(bytes.fromhex(r["sourceHex"]), r["start"], r["limit"]) for r in pair)
    require(original.sapling_anchor is not None and changed.sapling_anchor is not None and
            original.sapling_anchor != changed.sapling_anchor and
            replace(original, sapling_anchor=changed.sapling_anchor) == changed,
            "V5 counterpath does not change just its original Sapling anchor")
    expected = [v5.evaluate(request) for request in pair]
    require(expected[0]["digest"] != expected[1]["digest"], "V5 counterpath does not change the effect digest")
    observed = _jsonl(root, output, "zip229-v5-anchor-counterpath", [str(worker), str(backend)], pair,
                      commands, artifacts, scope=SCOPE)
    for request, found, result in zip(pair, observed, expected, strict=True):
        compare_lean(request, found, result)
    return [{"id": row["id"], "pair": [asdict(binding(r, "lean-staged")) for r in pair], "outcome": "matched"}]


def run(root: Path, output: Path, arguments) -> tuple[dict, list, list]:
    import zip229_genuine
    import zip229_mutations
    import zip229_observation_controls as omissions
    import zip229_transport_controls as transport

    progress = ObservationProgress()
    partial = getattr(arguments, "partial_qualification", None) or PartialQualification()
    partial.report = progress.snapshot
    commands, artifacts = partial.cases, partial.artifacts
    worker = (root / "lean/.lake/build/bin" / TARGET).resolve(strict=True)
    backend = arguments.blake_backend.resolve(strict=True)
    native = arguments.zebra_zip229.resolve(strict=True)
    genuine = arguments.zip229_genuine.resolve(strict=True)
    context = {"source": source_closure(root), "contract": read_contract(root / "requirements/current-contract.json")["digest"],
               "inputs": input_identities(root, arguments.inputs, None),
               "executables": [identity(path, executable=True) for path in (
                   worker, backend, native, genuine, root / "lean/.lake/build/bin/historical_v5_digest_probe",
                   root / "tools/zip244_fault_backend.py")]}
    require(os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256", context["contract"]) == context["contract"],
            "ZIP229 selected contract differs from the external expectation")
    rows = zip229_cases.cases(arguments.inputs / "corpora/nu63")
    progress.phase = "independent-source-inventory"
    reviewed = inventory.validate(rows)
    ids = set(inventory.required_case_ids())
    require(set(reviewed["requiredCases"]) == ids and {case["id"] for case in rows} == ids,
            "ZIP229 selected required raw identities differ")
    by_id = {row["id"]: row for row in rows}
    raw = [case for case in rows if case["id"] != COUNTERPATH]
    blocks = occurrence.cases()
    planned = raw + blocks
    progress.generated = tuple(binding(case["request"], "lean-staged") for case in planned)
    progress.last_established = "original-request-inventory"
    expected = {case["id"]: _reference(case) for case in raw}
    for case in blocks:
        expected[case["id"]] = case["refusal"] or reference.evaluate(case["request"])
    domain = {case["id"]: native_plan(case, expected[case["id"]]) for case in raw}
    domain.update({case["id"]: {"dispatch": False, "basis": "native observer does not check block ordinal", "refusal": None}
                   for case in blocks})
    applicable = {identifier: entry["dispatch"] for identifier, entry in domain.items()}
    native_ids = {identifier for identifier, dispatch in applicable.items() if dispatch}
    positive = check_native_coverage(domain)
    require({by_id[identifier]["request"]["operation"] for identifier in positive} == {"txid", "authorization", "signature"},
            "ZIP229 missing a native positive operation category")
    require(any(domain[identifier]["refusal"] == ("observer-precondition", "single-output") for identifier in native_ids),
            "ZIP229 missing the explicitly labelled native SINGLE guard")
    require(domain["zip229-trailing-bytes"]["refusal"] == ("source-fidelity", "trailing-bytes") and
            domain["zip229-trailing-bytes"]["dispatch"], "ZIP229 missing the native exact-source refusal")
    native_cases = [case for case in raw if case["id"] in native_ids]
    batches = (
        (Lane("lean-zip229-exact", "lean-staged", ids - {COUNTERPATH}, (case["request"] for case in raw)),
         raw, [str(worker), str(backend)]),
        (Lane("lean-zip229-block", "lean-staged", occurrence.REQUIRED_IDS, (case["request"] for case in blocks)),
         blocks, [str(worker), str(backend), "--block-source"]),
        (Lane("zebra-zip229", NATIVE, native_ids, (case["request"] for case in native_cases)),
         native_cases, [str(native)]),
    )
    reconcile_plan(progress.generated, (batches[0][0], batches[1][0]), batches[2][0], applicable, label="ZIP229")
    progress.lanes = {lane.label: lane for lane, _, _ in batches}
    progress.phase = "actual-observations"
    counts = dict.fromkeys(FAMILIES, 0)
    observations = {}
    for lane, cases, argv in batches:
        progress.active_lane = lane
        returned = _jsonl(root, output, lane.label, argv, [case["request"] for case in cases],
                          commands, artifacts, lane=lane, scope=SCOPE)
        observations[lane.label] = returned
        for case, found in zip(cases, returned, strict=True):
            identifier, request = case["id"], case["request"]
            result = expected[identifier]
            if lane.provider == NATIVE:
                refusal = domain[identifier]["refusal"]
                lane.record_comparison(compare_native(request, found, result, refusal))
                if refusal is None:
                    family = "zip229-native-positive"
                elif refusal[0] == "typed-reader":
                    family = "zip229-native-reader-refusals"
                else:
                    family = "zip229-native-refusals"
            else:
                lane.record_comparison(compare_lean(request, found, result, version=6))
                if identifier in occurrence.REQUIRED_IDS:
                    family = "zip229-occurrence"
                elif identifier in reviewed["requiredGroups"]["upstream-fixed"]:
                    family = "zip229-frozen-literals"
                    header = found["layers"][0]["replies"][0]
                    require(header["stage"] == "v5Header" and header["digest"] == UPSTREAM_HEADER,
                            f"{identifier}: missing frozen upstream header result")
                elif isinstance(result, tuple) and result[0] == "wire":
                    family = "zip229-occurrence"
                elif isinstance(result, tuple):
                    family = "zip229-invalid-context"
                else:
                    family = {"txid": "zip229-effects", "authorization": "zip229-authorization",
                              "signature": "zip229-signatures"}[request["operation"]]
            counts[family] += 1
    finished = {lane.label: lane.finish() for lane, _, _ in batches}
    occurrence.check_pairs({row["request"]["id"]: row for row in observations["lean-zip229-block"]})
    raw_returns = {row["request"]["id"]: row for row in observations["lean-zip229-exact"]}
    relations = inventory.relation_groups()
    for relation in relations:
        left, right = (raw_returns[relation[key]] for key in ("left", "right"))
        require(left["status"] == right["status"] == "ok" and
                left["request"]["operation"] == right["request"]["operation"] == relation["operation"] and
                (left["digest"] == right["digest"]) == (relation["expectDigest"] == "same"),
                f"{relation['id']}: actual V6 pair was not independently distinguished")
    progress.active_lane = None
    progress.last_established = "independent-comparisons"
    progress.phase = "transport-and-omission-controls"
    poisons = omissions.run(root, output, rows, expected, batches, observations, domain, context,
                            commands, artifacts, native_comparator=compare_native,
                            native_coverage=check_native_coverage, rebind=_rebound, scope=SCOPE)
    controls = transport.run(root, output, worker, backend, expected["zip229-mode-all"], expected[EMPTY],
                             commands, artifacts, SCOPE)
    counts["zip229-transport"] = len(controls)
    counterpath = _counterpath(root, output, backend, by_id[COUNTERPATH], commands, artifacts)
    progress.phase = "compiled-semantic-and-prepared-controls"
    mutations = zip229_mutations.run(root, output, commands, artifacts)
    prepared, uses, indexed, indexed_poisons = _prepared(root, output, commands, artifacts)
    poisons.extend(indexed_poisons)
    counts["zip229-omission-controls"] = len(poisons)
    counts["zip229-version-boundary"] = len(counterpath)
    counts["zip229-semantic-mutations"] = len(mutations)
    counts["zip229-prepared"], counts["zip229-use-sites"] = len(prepared), len(uses) + len(indexed)
    progress.phase = "genuine-authorization"
    witnesses = zip229_genuine.run(root, output, arguments.inputs, worker, backend, genuine, commands, artifacts)
    genuine_ids = {f"zip229-genuine-h{height}" for height in (420, 424, 425, 429)}
    genuine_ids.add("zip229-genuine-h429-known-anchor-control")
    require(len(witnesses) == len(genuine_ids) and {row["id"] for row in witnesses} == genuine_ids,
            "ZIP229 missing a required original authorization observation")
    counts["zip229-genuine-authorization"] = len(witnesses)
    locator_path = output / "zip229-genuine-source-locator-result.json"
    locator_receipt = identity(locator_path)
    require(locator_receipt in artifacts, "ZIP229 missing the bound Lean genuine source locator result")
    located = _strict_load(locator_path.read_text(), "ZIP229 genuine source locator result")
    required_sites = {
        420: ("ironwood-action-0", "ironwood-binding"),
        424: ("orchard-action-0", "orchard-action-1", "orchard-binding", "ironwood-action-0", "ironwood-binding"),
        425: ("sapling-binding",),
        429: ("sapling-spend-0", "sapling-binding"),
    }
    locator_ids = {f"zip229-genuine-h{height}-locator-{role}" for height, roles in required_sites.items() for role in roles}
    sites = located["evidence"]
    require(located["status"] == "passed" and len(sites) == len(locator_ids)
            and {site["id"] for site in sites} == locator_ids, "ZIP229 missing a required actual Lean source locator use")
    counts["zip229-genuine-source-uses"] = len(sites)
    _rebound(root, context)
    require(set(counts) == FAMILIES and all(value > 0 for value in counts.values()), "mandatory ZIP229 families missing")
    report = output / "zip229-qualification.json"
    _dump(report, {"context": context, "sourceInventory": reviewed, "nativeDomain": domain, "lanes": finished,
                   "comparedRelations": relations, "transportControls": controls, "omissionControls": poisons,
                   "counterpath": counterpath,
                   "semanticMutations": mutations, "prepared": prepared, "uses": uses,
                   "preparedIndexedUses": indexed, "genuine": witnesses, "genuineSourceLocator": locator_receipt})
    artifacts.append(identity(report))
    return counts, commands, artifacts
