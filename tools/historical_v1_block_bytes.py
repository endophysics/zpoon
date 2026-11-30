"""Component comparison of independently fixed all-V1 block envelopes."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import legacy_v1_block_cases as fixed
from observations import identity, sha256
from qualification import require, run_process


GATE = "legacy-v1-block-framing-component"
TARGET = "historical_v1_block_projection_probe"
PROFILE = "profiles/zcash-historical-mainnet-v2.json"
SMALL_SOLUTION_PROFILE = "profiles/zcash-historical-fixed-sprout-regtest-v1.json"
RAW_PATH = "blocks/000000.blk"
FAMILIES = {
    "original-v1-block-framing",
    "asymmetric-multi-v1-block-framing",
    "native-v1-block-header-observation",
    "native-v1-block-projection-mismatch",
}
SCOPE = ("raw header and all-V1 block framing; pinned zcashd project stage only, "
         "not Equihash, Merkle, transaction admission, or ancestry")
SOURCE_LOCATORS = [
    "src/primitives/block.h:43-51", "src/primitives/block.h:103-105",
    "src/primitives/block.h:145-164", "src/primitives/block.cpp:13-16",
    "src/serialize.h:263-317", "src/serialize.h:699-753",
]


def _corpus(assets: Path) -> Path:
    return assets / "corpora/mainnet"


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[dict]:
    if assets is None or archives is None:
        raise FileNotFoundError(f"{GATE} requires --inputs and original --source-archives (default INPUTS/sources)")
    profile_path = root / PROFILE
    profile = json.loads(profile_path.read_bytes())
    phgr, = [source for source in profile["sources"] if source["role"] == "phgr"]
    archive = identity(archives / f"zcash-{phgr['revision']}.tar.gz")
    require(archive["sha256"] == phgr["archiveSha256"], "V1 block native authority archive pin mismatch")
    parameters = []
    for parameter in profile["parameters"]:
        pinned = identity(assets / "parameters" / parameter["name"])
        require((pinned["sha256"], pinned["bytes"]) == (parameter["sha256"], parameter["bytes"]),
                f"V1 block native parameter pin mismatch: {parameter['name']}")
        parameters.append(pinned)
    corpus = _corpus(assets)
    return [identity(profile_path), identity(root / SMALL_SOLUTION_PROFILE), archive, *parameters,
            *(identity(corpus / name) for name in ("manifest.json", "prefix.index.jsonl", RAW_PATH))]


def _genesis(root: Path, assets: Path) -> tuple[bytes, dict, dict, dict]:
    profile_path = root / PROFILE
    profile = json.loads(profile_path.read_bytes())
    corpus = _corpus(assets)
    manifest = json.loads((corpus / "manifest.json").read_bytes())
    index = corpus / "prefix.index.jsonl"
    require((manifest["firstHeight"], manifest["indexSha256"], manifest["profileId"], manifest["profileSha256"])
            == (0, sha256(index), profile["profileId"], sha256(profile_path)), "V1 block corpus index/profile binding differs")
    reference, = [source for source in profile["sources"] if source["role"] == "historical"]
    require(manifest["schemaVersion"] == 2 and manifest["sourcePin"] == reference["revision"],
            "V1 block index was not issued for the selected historical source")
    with index.open(encoding="utf-8") as rows:
        row = json.loads(rows.readline())
    genesis = profile["consensus"]["genesis"]
    require(row == {"height": 0, "path": RAW_PATH, "blockHash": genesis["blockHash"],
                    "rawSha256": fixed.v1.GENESIS_BLOCK_SHA}, "V1 original indexed block binding differs")
    raw = (corpus / RAW_PATH).read_bytes()
    require(raw.hex() == genesis["rawHex"] and hashlib.sha256(raw).hexdigest() == genesis["rawSha256"],
            "V1 block original payload differs from the selected profile")
    return raw, row, manifest, profile


def _dump(path: Path, value: object) -> None:
    with path.open("x", encoding="utf-8") as stream:
        stream.write(json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n")


def _receipt(case: dict, mismatches: list[dict]) -> dict:
    raw = case["raw"]
    spans = case["spans"]
    return {
        "rawSize": len(raw), "headerSpan": spans["header"], "countSpan": spans["count"],
        "transactionSpans": spans["transactions"], "inputSpans": spans["inputs"], "outputSpans": spans["outputs"],
        "preimages": {
            "block": raw.hex(), "header": raw[slice(*spans["header"])].hex(),
            "transactions": [raw[slice(*span)].hex() for span in spans["transactions"]],
        },
        "nativeAgreed": True,
        "nativeMismatchesRefused": [item["field"] for item in mismatches],
    }


def run(root: Path, output: Path, arguments) -> tuple[dict, list, list]:
    assets, archives, worker = arguments.inputs, arguments.source_archives, arguments.worker
    frozen = input_identities(root, assets, archives)
    raw, row, manifest, profile = _genesis(root, assets)
    profile_id = frozen[0]
    pin, = [source for source in profile["sources"] if source["role"] == "phgr"]
    fixtures = [fixed.original(raw), fixed.synthetic()]
    for item, shape_profile in zip(fixtures, (PROFILE, SMALL_SOLUTION_PROFILE), strict=True):
        pow_params = json.loads((root / shape_profile).read_bytes())["consensus"]["pow"]
        n, k = pow_params["equihashN"], pow_params["equihashK"]
        shape = item["parameterization"]
        require((n, k) == (shape["n"], shape["k"]),
                f"{item['label']}: pinned Equihash parameterization changed")
        require((1 << k) * (n // (k + 1) + 1) == 8 * shape["solutionBytes"],
                f"{item['label']}: invalid Equihash solution representation size")
        item["shapeProfile"] = shape_profile
    native_requests = output / "native-requests.jsonl"
    with native_requests.open("x", encoding="utf-8") as stream:
        for frame in [{"command": "hello"},
                      *({"command": "project", "rawBlock": item["raw"].hex(), "projectHeader": True}
                        for item in fixtures),
                      {"command": "close"}]:
            stream.write(json.dumps({"schemaVersion": 2, **frame}, separators=(",", ":")) + "\n")
    legacy = assets / "bin/historical-era-legacy"
    native_commands = []
    _, stdout, _ = run_process(root, output, "pinned-zcashd-block-framing",
                               [str(legacy), "primitives", "--profile", profile_id["path"],
                                "--params", str(assets / "parameters")], native_commands, timeout=120,
                               stdin=native_requests)
    hello, *observations, close = [json.loads(line) for line in Path(stdout).read_text().splitlines()]
    require([frame["outcome"] for frame in (hello, *observations, close)] == ["ok", "ok", "ok", "closed"]
            and all(frame["schemaVersion"] == 2 for frame in (hello, *observations, close))
            and (hello["sourcePin"], hello["profileId"], hello["profileSha256"])
            == (pin["revision"], profile["profileId"], profile_id["sha256"])
            and hello["genesisRaw"] == raw.hex() and observations[0]["block"]["hash"] == row["blockHash"],
            "V1 block native handshake, original block binding, or clean close differs")

    cases, artifacts, compared = [], [identity(native_requests)], []
    worker_id = identity(worker, executable=True)
    native_id = identity(legacy, executable=True)
    families = {family: 0 for family in FAMILIES}
    for item, observed in zip(fixtures, observations, strict=True):
        native = {"header": observed.get("header"), "block": observed.get("block")}
        require(native == item["expected"], f"{item['label']}: native fields differ from independent fixture")
        mismatches = fixed.mismatches(native) if item["label"] == "asymmetric-multi-v1-block-framing" else []
        frame = output / f"{item['label']}.blk"
        frame.write_bytes(item["raw"])
        request = output / f"{item['label']}.json"
        _dump(request, {"expected": item["expected"], "native": native, "spans": item["spans"],
                        "mismatches": mismatches, "parameterization": item["parameterization"]})
        _, worker_stdout, _ = run_process(root, output, item["label"], [worker_id["path"], str(frame), str(request)],
                                          cases, timeout=30)
        receipt = json.loads(Path(worker_stdout).read_text())
        require(receipt == _receipt(item, mismatches), f"{item['label']}: incomplete Lean framing/projection comparison")
        families[item["label"]] += 1
        families["native-v1-block-header-observation"] += 1
        families["native-v1-block-projection-mismatch"] += len(mismatches)
        cases[-1].update(executions=2 + len(mismatches), scope=SCOPE, observationLevel="component")
        frame_id, request_id = identity(frame), identity(request)
        artifacts.extend((frame_id, request_id))
        compared.append({"family": item["label"], "frame": frame_id, "request": request_id,
                         "parameterization": item["parameterization"], "shapeProfile": item["shapeProfile"],
                         "nativeStage": "project", "admission": "not-run", "lean": receipt})

    for pinned in (*frozen, worker_id, native_id):
        require(identity(Path(pinned["path"])) == pinned, "a V1 block fixture, authority, or executable changed while running")
    comparison = output / "v1-block-framing-comparison.json"
    _dump(comparison, {
        "schemaVersion": 1, "scope": SCOPE, "nativeStage": "project", "admission": "not-run",
        "authority": pin, "nativeLocators": SOURCE_LOCATORS, "nativeInvocation": native_commands[0],
        "headerObservation": "projectHeader opt-in serializes parsed CBlockHeader and exposes raw version, nonce, and solution.",
        "framingBoundary": "Lean derives header, count, and transaction extents from raw payload; fixture spans are post-check expectations.",
        "digestBindings": "Callbacks distinguish complete block, complete header, and each exact transaction preimage.",
        "stageDifference": "The raw zcashd stage projects the synthetic negative int32 version and 36-byte solution. "
                           "Zebra rejects negative header versions at parse; Equihash, Merkle, transaction admission "
                           "and ancestry were not run. The parameter shape is not the comparison deployment.",
        "profile": profile_id, "corpusIndexSha256": manifest["indexSha256"], "originalBlock": row,
        "boundInputs": frozen, "executables": [worker_id, native_id], "observations": compared,
    })
    return families, cases, [*artifacts, identity(comparison)]
