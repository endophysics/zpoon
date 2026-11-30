"""Bounded native/Lean comparison for effective-V2 complete Sprout wire observations."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path

import effective_v2_cases as fixed
from observations import identity
from qualification import require, run_process


GATE = "effective-v2-sprout-component"
TARGET = "historical_effective_v2_probe"
PROFILE = "profiles/zcash-historical-mainnet-v2.json"
FAMILIES = {
    "original-configured-sprout",
    "original-mainnet-mixed-v2",
    "asymmetric-multi-joinsplit",
    "zero-joinsplit-tail",
    "high-bit-amount-adapter",
    "unflagged-version-alias",
    "native-effective-v2-raw-observation",
    "effective-v2-full-record-disagreement",
    "effective-v2-wire-boundaries",
    "sprout-amount-and-proof-prefix",
}
SCOPE = ("complete effective-V2/Sprout framing and raw native project observations over fixed original and "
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

ORDINARY_MODULES = {
    "effective-v2-wire-boundaries": ("Tests.WireEffectiveV2", "Tests.WireLegacy", "Tests.WireLegacyBlock",
                                     "Tests.WireLegacyProjection"),
    "sprout-amount-and-proof-prefix": ("Tests.WireSproutAmountAndProofPrefix",),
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
    """Bind the supplied native authority, assets, and every independently parsed byte source."""
    return fixed.input_identities(root, assets, archives)



def run(root: Path, output: Path, arguments) -> tuple[dict, list, list]:
    assets, archives, worker = arguments.inputs, arguments.source_archives, arguments.worker
    frozen = input_identities(root, assets, archives)
    fixtures = fixed.cases(root)
    profile_path = root / PROFILE
    profile = json.loads(profile_path.read_bytes())
    pin, = [source for source in profile["sources"] if source["role"] == "phgr"]
    cases, artifacts, compared, ordinary = [], [], [], []
    families = {family: 0 for family in FAMILIES}
    lake = os.environ.get("ZPOON_LAKE", "lake")
    for family, modules in ORDINARY_MODULES.items():
        run_process(root / "lean", output, "ordinary-" + family, [lake, "build", *modules], cases, timeout=120)
        cases[-1].update(executions=1, scope=SCOPE, observationLevel="ordinary", modules=list(modules))
        families[family] += 1
        ordinary.append({"family": family, "modules": list(modules), "command": cases[-1]["command"]})
    native_requests = output / "native-requests.jsonl"
    with native_requests.open("x", encoding="utf-8") as stream:
        for frame in [{"command": "hello"},
                      *({"command": "project", "rawBlock": item["raw"].hex(), "projectSproutRaw": True}
                        for item in fixtures),
                      {"command": "close"}]:
            stream.write(json.dumps({"schemaVersion": 2, **frame}, separators=(",", ":")) + "\n")

    legacy = assets / "bin/historical-era-legacy"
    native_commands: list[dict] = []
    _, native_stdout, _ = run_process(root, output, "pinned-zcashd-effective-v2",
                                      [str(legacy), "primitives", "--profile", str(profile_path),
                                       "--params", str(assets / "parameters")], native_commands,
                                      timeout=120, stdin=native_requests)
    responses = [json.loads(line) for line in Path(native_stdout).read_text(encoding="utf-8").splitlines()]
    require(len(responses) == len(fixtures) + 2, "effective-V2 native response count differs")
    hello, *observations, close = responses
    require([frame["outcome"] for frame in responses] == ["ok", *("ok" for _ in fixtures), "closed"]
            and all(frame["schemaVersion"] == 2 for frame in responses)
            and (hello["sourcePin"], hello["profileId"], hello["profileSha256"])
            == (pin["revision"], profile["profileId"], identity(profile_path)["sha256"]),
            "effective-V2 native handshake differs from pinned authority/profile")

    worker_id = identity(worker, executable=True)
    native_id = identity(legacy, executable=True)
    for fixture, observation in zip(fixtures, observations, strict=True):
        native = {"block": observation["block"], "rawSproutTransactions": observation["rawSproutTransactions"]}
        require(native == fixture["expected"],
                f"{fixture['id']}: native project record differs from independently parsed expectation")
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
        require(observed == _receipt(fixture), f"{fixture['id']}: incomplete effective-V2 Lean comparison")
        families[fixture["family"]] += 1
        families["native-effective-v2-raw-observation"] += 1
        families["effective-v2-full-record-disagreement"] += len(fixture["negativeRecords"])
        cases[-1].update(executions=1 + len(fixture["negativeRecords"]), scope=SCOPE,
                         observationLevel="component")
        frame_id, request_id = identity(frame), identity(request)
        artifacts.extend((frame_id, request_id))
        compared.append({"family": fixture["family"], "case": fixture["id"], "frame": frame_id,
                         "request": request_id, "nativeStage": "project", "admission": "not-run",
                         "negativeRecords": [item["id"] for item in fixture["negativeRecords"]],
                         "lean": observed})

    for item in (*frozen, worker_id, native_id):
        require(identity(Path(item["path"])) == item,
                "an effective-V2 fixture, authority, or executable changed while running")
    comparison = output / "effective-v2-sprout-comparison.json"
    _dump(comparison, {
        "schemaVersion": 1,
        "scope": SCOPE,
        "nativeStage": "project",
        "admission": "not-run",
        "authority": pin,
        "nativeLocators": SOURCE_LOCATORS,
        "nativeInvocation": native_commands[0],
        "rawObservation": "projectSproutRaw derives complete fields from decoded JSDescription objects and native reserialization; it does not echo request offsets or expected records.",
        "digestBindings": "Lean receives complete supplied raw-block/header/every-transaction preimages and ordered digest callbacks; the component does not make callbacks parse host spans.",
        "amountDisposition": "The high-bit source value is observed as unsigned wire bits and separately as the native signed CAmount representation.",
        "profile": identity(profile_path),
        "boundInputs": frozen,
        "executables": [worker_id, native_id],
        "ordinaryCompiles": ordinary,
        "observations": compared,
    })
    return families, cases, [*artifacts, identity(comparison)]
