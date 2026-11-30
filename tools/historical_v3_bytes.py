"""Bounded V3/Overwinter native and Lean byte comparison.

The native side only deserializes and projects.  It does not make an admission,
proof-verification, Equihash, Merkle, or ancestry claim.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path

import envelope_dispatch
import v3_cases as fixed
from observations import identity
from qualification import require, run_process


GATE = "v3-overwinter-sprout-component"
TARGET = "historical_v3_probe"
PROFILE = "profiles/zcash-historical-mainnet-v2.json"
FAMILIES = {
    "original-zebra-overwinter-v3",
    "minimal-v3-empty",
    "asymmetric-v3-lock-expiry",
    "v3-raw-expiry-boundaries",
    "mixed-v1-effective-v2-v3",
    "native-v3-raw-observation",
    "v3-full-record-disagreement",
    "v3-raw-observation-disagreement",
    "v3-post-check-disagreement",
    "v3-digest-domain-disagreement",
    "v3-wire-boundaries",
    "v3-pure-dispatch-matrix",
    "v3-expiry-admission-separation",
    "v3-prefix-exact-locality",
    "v3-resource-refusal",
}
SCOPE = ("complete tagged-V3/Sprout framing and raw native project observations over fixed original and "
         "synthetic bytes; no admission, proof verification, Equihash, Merkle, or ancestry claim")
SOURCE_LOCATORS = [
    "src/primitives/transaction.h:179-287",
    "src/primitives/transaction.h:578-648",
    "src/zcash/Proof.hpp:178-230",
    "src/zcash/Proof.hpp:91-114",
    "src/zcash/Proof.hpp:141-166",
    "src/amount.h:11-24",
    "src/main.cpp:1194-1221",
    "src/serialize.h:263-317",
]
ORDINARY_MODULES = ("Tests.WireV3", "Tests.WireEnvelope")
ORDINARY_FAMILY_EVIDENCE = {
    "v3-wire-boundaries": ("Tests.WireV3",),
    "v3-expiry-admission-separation": ("Tests.WireV3",),
    "v3-prefix-exact-locality": ("Tests.WireV3",),
    "v3-resource-refusal": ("Tests.WireV3",),
}


def _dump(path: Path, value: object) -> None:
    with path.open("x", encoding="utf-8") as stream:
        stream.write(json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n")


def _receipt(case: dict) -> dict:
    return {
        "caseId": case["id"],
        "blockAgreed": True,
        "rawSproutAgreed": True,
        "postChecksAgreed": True,
        "negativeRecordsRefused": [item["id"] for item in case["negativeRecords"]],
    }


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[dict]:
    """Bind the pinned native authority, profile, parameters, and Zebra originals."""
    return fixed.input_identities(root, assets, archives)


def _require_dispatch_matrix() -> list[dict]:
    matrix = fixed.dispatch_matrix()
    require(len({item["id"] for item in matrix}) == len(matrix), "V3 dispatch matrix has duplicate case IDs")
    require({"unflagged-v3", "flagged-v3", "flagged-v3-wrong-group", "flagged-v3-zero-group",
             "flagged-v1", "flagged-v4", "flagged-v3-missing-group", "flagged-v3-partial-group"}
            <= {item["id"] for item in matrix},
            "V3 dispatch matrix omits a required envelope distinction")
    return matrix


def run(root: Path, output: Path, arguments) -> tuple[dict, list, list]:
    assets, archives, worker = arguments.inputs, arguments.source_archives, arguments.worker
    frozen = input_identities(root, assets, archives)
    fixtures = fixed.cases(root)
    dispatch = _require_dispatch_matrix()
    profile_path = root / PROFILE
    profile = json.loads(profile_path.read_bytes())
    pin, = [source for source in profile["sources"] if source["role"] == "phgr"]
    cases, artifacts, compared, ordinary = [], [], [], []
    families = {family: 0 for family in FAMILIES}
    lake = os.environ.get("ZPOON_LAKE", "lake")
    run_process(root / "lean", output, "ordinary-v3-wire-envelope",
                [lake, "build", *ORDINARY_MODULES, envelope_dispatch.TARGET], cases,
                timeout=120)
    cases[-1].update(executions=1, scope=SCOPE, observationLevel="ordinary", modules=list(ORDINARY_MODULES))
    ordinary_command = cases[-1]["command"]
    for family, modules in ORDINARY_FAMILY_EVIDENCE.items():
        families[family] += 1
        ordinary.append({"family": family, "modules": list(modules), "command": ordinary_command})
    dispatch_evidence, dispatch_artifacts = envelope_dispatch.run(root, output, dispatch, cases)
    dispatch_count = len(dispatch_evidence["rows"]) + len(dispatch_evidence["controls"])
    families["v3-pure-dispatch-matrix"] = dispatch_count
    cases[-1].update(executions=dispatch_count, scope="literal envelope prefix; no body required",
                     observationLevel="component")
    artifacts.extend(dispatch_artifacts)

    native_requests = output / "native-requests.jsonl"
    with native_requests.open("x", encoding="utf-8") as stream:
        for frame in [{"command": "hello"},
                      *({"command": "project", "rawBlock": item["raw"].hex(), "projectSproutRaw": True}
                        for item in fixtures),
                      {"command": "close"}]:
            stream.write(json.dumps({"schemaVersion": 2, **frame}, separators=(",", ":")) + "\n")

    legacy = assets / "bin/historical-era-legacy"
    native_commands: list[dict] = []
    _, native_stdout, _ = run_process(root, output, "pinned-zcashd-v3-overwinter",
                                      [str(legacy), "primitives", "--profile", str(profile_path),
                                       "--params", str(assets / "parameters")], native_commands,
                                      timeout=120, stdin=native_requests)
    responses = [json.loads(line) for line in Path(native_stdout).read_text(encoding="utf-8").splitlines()]
    require(len(responses) == len(fixtures) + 2, "V3 native response count differs")
    hello, *observations, close = responses
    require([frame["outcome"] for frame in responses] == ["ok", *("ok" for _ in fixtures), "closed"]
            and all(frame["schemaVersion"] == 2 for frame in responses)
            and (hello["sourcePin"], hello["profileId"], hello["profileSha256"])
            == (pin["revision"], profile["profileId"], identity(profile_path)["sha256"]),
            "V3 native handshake differs from pinned authority/profile")

    worker_id = identity(worker, executable=True)
    native_id = identity(legacy, executable=True)
    observed_v3, observed_nonempty = False, False
    for fixture, observation in zip(fixtures, observations, strict=True):
        native = {"block": observation["block"], "rawSproutTransactions": observation["rawSproutTransactions"]}
        require(native == fixture["expected"],
                f"{fixture['id']}: native project record differs from independently parsed expectation")
        observed_v3 = observed_v3 or any(entry["version"]["overwintered"]
                                         for entry in native["rawSproutTransactions"])
        observed_nonempty = observed_nonempty or any(entry["version"]["overwintered"] and entry["joinSplits"]
                                                      for entry in native["rawSproutTransactions"])
        frame = output / f"{fixture['id']}.blk"
        frame.write_bytes(fixture["raw"])
        request = output / f"{fixture['id']}.json"
        request_value = {
            "schemaVersion": 1,
            "case": {"id": fixture["id"], "family": fixture["family"], "provenance": fixture["provenance"]},
            "frame": {"sha256": hashlib.sha256(fixture["raw"]).hexdigest(), "bytes": len(fixture["raw"])},
            "expected": fixture["expected"],
            "native": native,
            "postChecks": fixture["postChecks"],
            "negativeRecords": fixture["negativeRecords"],
        }
        _dump(request, request_value)
        _, worker_stdout, _ = run_process(root, output, fixture["id"], [worker_id["path"], str(frame), str(request)],
                                          cases, timeout=30)
        observed = json.loads(Path(worker_stdout).read_text(encoding="utf-8"))
        require(observed == _receipt(fixture), f"{fixture['id']}: incomplete V3 Lean comparison")
        families[fixture["family"]] += 1
        families["native-v3-raw-observation"] += 1
        for record in fixture["negativeRecords"]:
            family = {
                "full-projection-disagreement": "v3-full-record-disagreement",
                "raw-observation-disagreement": "v3-raw-observation-disagreement",
                "post-check-transaction-extent": "v3-post-check-disagreement",
                "digest-domain-block": "v3-digest-domain-disagreement",
                "digest-domain-header": "v3-digest-domain-disagreement",
                "digest-domain-transaction": "v3-digest-domain-disagreement",
            }.get(record["kind"])
            require(family is not None, f"{fixture['id']}: unknown V3 negative kind {record['kind']}")
            families[family] += 1
        cases[-1].update(executions=1 + len(fixture["negativeRecords"]), scope=SCOPE,
                         observationLevel="component")
        frame_id, request_id = identity(frame), identity(request)
        artifacts.extend((frame_id, request_id))
        compared.append({"family": fixture["family"], "case": fixture["id"], "frame": frame_id,
                         "request": request_id, "nativeStage": "project", "admission": "not-run",
                         "negativeRecords": [item["id"] for item in fixture["negativeRecords"]],
                         "lean": observed})

    require(observed_v3, "V3 component has no tagged native raw observation")
    require(observed_nonempty, "V3 component has no nonempty tagged native JoinSplit observation")
    for item in (*frozen, worker_id, native_id):
        require(identity(Path(item["path"])) == item,
                "a V3 fixture, authority, or executable changed while running")
    comparison = output / "v3-overwinter-sprout-comparison.json"
    _dump(comparison, {
        "schemaVersion": 1,
        "scope": SCOPE,
        "nativeStage": "project",
        "admission": "not-run",
        "authority": pin,
        "nativeLocators": SOURCE_LOCATORS,
        "nativeInvocation": native_commands[0],
        "rawObservation": "projectSproutRaw derives V2 and exact tagged-V3 fields from decoded CTransaction/JSDescription objects and native reserialization; it does not echo request offsets or expected records.",
        "digestBindings": "Lean receives complete supplied raw-block/header/every-transaction preimages and ordered digest callbacks; the component does not make callbacks parse host spans.",
        "pureDispatchMatrix": dispatch_evidence,
        "profile": identity(profile_path),
        "boundInputs": frozen,
        "executables": [worker_id, native_id, dispatch_evidence["executable"]],
        "ordinaryCompiles": ordinary,
        "observations": compared,
    })
    return families, cases, [*artifacts, *(native_commands[0][key] for key in ("stdin", "stdout", "stderr")),
                             identity(comparison)]
