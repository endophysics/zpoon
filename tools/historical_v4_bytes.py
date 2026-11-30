"""Bounded V4/Sapling native and Lean byte comparison.

The native side only deserializes and projects original bytes.  It does not make
an admission, proof-verification, Equihash, Merkle, or ancestry claim.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path

import envelope_dispatch
import v3_cases as dispatch_inventory
import v4_cases as fixed
from observations import identity
from qualification import require, run_process


GATE = "v4-sapling-component"
TARGET = "historical_v4_probe"
PROFILE = "profiles/zcash-historical-mainnet-v2.json"
FAMILIES = {
    "original-zebra-sapling-v4",
    "v4-size-structure",
    "v4-asymmetric-multi",
    "v4-empty-nonzero-balance",
    "mixed-v1-effective-v2-v3-v4",
    "native-v4-raw-observation",
    "v4-full-record-disagreement",
    "v4-raw-observation-disagreement",
    "v4-post-check-disagreement",
    "v4-digest-domain-disagreement",
    "v4-wire-boundaries",
    "v4-sapling-field-layout",
    "v4-groth16-joinsplit-layout",
    "v4-coupled-controls",
    "v4-pure-dispatch-rows",
    "v4-pure-dispatch-controls",
}
SCOPE = ("complete tagged-V4/Sapling framing and raw native project observations over fixed original and "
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
ORDINARY_MODULES = ("Tests.WireV4", "Tests.WireSaplingV4Fields", "Tests.WireGroth16Sprout", "Tests.WireV4Coupled")
ORDINARY_FAMILY_EVIDENCE = {
    "v4-wire-boundaries": ("Tests.WireV4",),
    "v4-sapling-field-layout": ("Tests.WireSaplingV4Fields",),
    "v4-groth16-joinsplit-layout": ("Tests.WireGroth16Sprout",),
    "v4-coupled-controls": ("Tests.WireV4Coupled",),
}


def _dump(path: Path, value: object) -> None:
    with path.open("x", encoding="utf-8") as stream:
        stream.write(json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n")


def _receipt(case: dict) -> dict:
    return {
        "caseId": case["id"],
        "blockAgreed": True,
        "rawSaplingAgreed": True,
        "postChecksAgreed": True,
        "negativeRecordsRefused": [item["id"] for item in case["negativeRecords"]],
    }


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[dict]:
    """Bind the pinned native authority, profile, parameters, and Zebra originals."""
    return fixed.input_identities(root, assets, archives)


def _require_dispatch_matrix() -> list[dict]:
    matrix = dispatch_inventory.dispatch_matrix()
    require(matrix and len({item["id"] for item in matrix}) == len(matrix),
            "V4 dispatch matrix is empty or has duplicate case IDs")
    by_id = {item["id"]: item for item in matrix}
    required = {"unflagged-v1", "unflagged-v2", "unflagged-v3", "unflagged-v4", "flagged-v3", "flagged-v4",
                "flagged-v3-wrong-group", "flagged-v4-wrong-group", "flagged-v4-v3-group", "flagged-v3-v4-group",
                "flagged-v4-missing-group", "flagged-v4-partial-group"}
    require(required <= by_id.keys(), "V4 dispatch matrix omits a required V1-V4 envelope distinction")
    require(by_id["unflagged-v4"]["expected"] == "effective-v2" and by_id["flagged-v4"]["expected"] == "v4",
            "V4 dispatch matrix does not distinguish unflagged raw 4 from exact flagged V4")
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
    run_process(root / "lean", output, "ordinary-v4-wire-components",
                [lake, "build", *ORDINARY_MODULES, envelope_dispatch.TARGET], cases, timeout=120)
    cases[-1].update(executions=1, scope=SCOPE, observationLevel="ordinary", modules=list(ORDINARY_MODULES))
    ordinary_command = cases[-1]["command"]
    for family, modules in ORDINARY_FAMILY_EVIDENCE.items():
        families[family] += 1
        ordinary.append({"family": family, "modules": list(modules), "command": ordinary_command})

    dispatch_evidence, dispatch_artifacts = envelope_dispatch.run(root, output, dispatch, cases)
    dispatch_rows = len(dispatch_evidence["rows"])
    dispatch_controls = len(dispatch_evidence["controls"])
    families["v4-pure-dispatch-rows"] = dispatch_rows
    families["v4-pure-dispatch-controls"] = dispatch_controls
    cases[-1].update(executions=dispatch_rows + dispatch_controls, scope="literal envelope prefix; no body required",
                     observationLevel="component")
    artifacts.extend(dispatch_artifacts)

    native_requests = output / "native-requests.jsonl"
    with native_requests.open("x", encoding="utf-8") as stream:
        for frame in [{"command": "hello"},
                      *({"command": "project", "rawBlock": item["raw"].hex(), "projectSaplingRaw": True}
                        for item in fixtures),
                      {"command": "close"}]:
            stream.write(json.dumps({"schemaVersion": 2, **frame}, separators=(",", ":")) + "\n")

    legacy = assets / "bin/historical-era-legacy"
    worker_id = identity(worker, executable=True)
    native_id = identity(legacy, executable=True)
    native_commands: list[dict] = []
    _, native_stdout, _ = run_process(root, output, "pinned-zcashd-v4-sapling",
                                      [native_id["path"], "primitives", "--profile", str(profile_path),
                                       "--params", str(assets / "parameters")], native_commands,
                                      timeout=120, stdin=native_requests)
    responses = [json.loads(line) for line in Path(native_stdout).read_text(encoding="utf-8").splitlines()]
    require(len(responses) == len(fixtures) + 2, "V4 native response count differs")
    hello, *observations, _ = responses
    require([frame["outcome"] for frame in responses] == ["ok", *("ok" for _ in fixtures), "closed"]
            and all(frame["schemaVersion"] == 2 for frame in responses)
            and (hello["sourcePin"], hello["profileId"], hello["profileSha256"])
            == (pin["revision"], profile["profileId"], identity(profile_path)["sha256"]),
            "V4 native handshake differs from pinned authority/profile")

    capabilities = hello["capabilities"]
    require(capabilities["phgr"] is True and capabilities["sproutGroth16"] is False
            and capabilities["sapling"] is False,
            "V4 project observer must advertise PHGR-only proof verification")
    observed_v4 = observed_spend = observed_output = observed_joinsplit = observed_empty_nonzero = False
    for fixture, observation in zip(fixtures, observations, strict=True):
        native = {"block": observation["block"], "rawSaplingTransactions": observation["rawSaplingTransactions"]}
        raws = native["rawSaplingTransactions"]
        observed_v4 = observed_v4 or bool(raws)
        observed_spend = observed_spend or any(entry["spends"] for entry in raws)
        observed_output = observed_output or any(entry["outputs"] for entry in raws)
        observed_joinsplit = observed_joinsplit or any(entry["joinSplits"] for entry in raws)
        observed_empty_nonzero = observed_empty_nonzero or any(
            entry["saplingBalance"] != 0 and not entry["spends"] and not entry["outputs"] for entry in raws)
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
        require(native == fixture["expected"],
                f"{fixture['id']}: native project record differs from independently parsed expectation; "
                f"both records and fixture provenance retained in {request.name}")
        _, worker_stdout, _ = run_process(root, output, fixture["id"], [worker_id["path"], str(frame), str(request)],
                                          cases, timeout=30)
        observed = json.loads(Path(worker_stdout).read_text(encoding="utf-8"))
        require(observed == _receipt(fixture), f"{fixture['id']}: incomplete V4 Lean comparison")
        families[fixture["family"]] += 1
        families["native-v4-raw-observation"] += 1
        for record in fixture["negativeRecords"]:
            family = {
                "full-projection-disagreement": "v4-full-record-disagreement",
                "raw-observation-disagreement": "v4-raw-observation-disagreement",
                "post-check-transaction-extent": "v4-post-check-disagreement",
                "digest-domain-block": "v4-digest-domain-disagreement",
                "digest-domain-header": "v4-digest-domain-disagreement",
                "digest-domain-transaction": "v4-digest-domain-disagreement",
            }.get(record["kind"])
            require(family is not None, f"{fixture['id']}: unknown V4 negative kind {record['kind']}")
            families[family] += 1
        cases[-1].update(executions=1 + len(fixture["negativeRecords"]), scope=SCOPE,
                         observationLevel="component")
        frame_id, request_id = identity(frame), identity(request)
        artifacts.extend((frame_id, request_id))
        compared.append({"family": fixture["family"], "case": fixture["id"], "frame": frame_id,
                         "request": request_id, "nativeStage": "project", "admission": "not-run",
                         "negativeRecords": [item["id"] for item in fixture["negativeRecords"]], "lean": observed})

    require(observed_v4 and observed_spend and observed_output and observed_joinsplit,
            "V4 component lacks a required native raw component observation")
    require(observed_empty_nonzero, "V4 component lacks the nonzero empty-Sapling balance regression observation")
    for item in (*frozen, worker_id, native_id):
        require(identity(Path(item["path"])) == item,
                "a V4 fixture, authority, or executable changed while running")
    comparison = output / "v4-sapling-component-comparison.json"
    _dump(comparison, {
        "schemaVersion": 1,
        "scope": SCOPE,
        "nativeStage": "project",
        "admission": "not-run",
        "authority": pin,
        "verificationCapabilities": capabilities,
        "nativeLocators": SOURCE_LOCATORS,
        "nativeInvocation": native_commands[0],
        "rawObservation": "projectSaplingRaw derives exact V4 raw fields from decoded CTransaction, SpendDescription, OutputDescription, and Groth16 JSDescription objects plus native reserialization; it does not echo expected records or Lean offsets.",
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
