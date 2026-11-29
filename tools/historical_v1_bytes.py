"""Bounded V1 field/byte comparisons; no block acceptance or ancestry claim."""
from __future__ import annotations

from copy import deepcopy
import hashlib
import json
from pathlib import Path

import legacy_v1_cases as fixed
from observations import identity, sha256
from qualification import require, run_process


GATE = "legacy-v1-byte-component"
TARGET = "historical_v1_projection_probe"
PROFILE = "profiles/zcash-historical-mainnet-v2.json"
RAW_PATH = "blocks/000000.blk"
FAMILIES = {"original-v1-fields", "synthetic-v1-representation", "native-v1-projection-mismatch"}
SCOPE = "exact V1 fields at supplied slice boundaries; pinned zcashd project stage, not admission or block framing"
SOURCE_LOCATORS = ["src/primitives/transaction.h:324-327", "src/primitives/transaction.h:389-393",
                   "src/primitives/transaction.h:434-437", "src/primitives/transaction.h:575-605",
                   "src/primitives/transaction.h:613-620", "src/serialize.h:263-317", "src/main.cpp:1157-1169"]


def _corpus(assets: Path) -> Path:
    return assets / "corpora/mainnet"


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[dict]:
    if assets is None or archives is None:
        raise FileNotFoundError(f"{GATE} requires --inputs and original --source-archives (default INPUTS/sources)")
    profile_path = root / PROFILE
    profile = json.loads(profile_path.read_bytes())
    phgr, = [source for source in profile["sources"] if source["role"] == "phgr"]
    archive = identity(archives / f"zcash-{phgr['revision']}.tar.gz")
    require(archive["sha256"] == phgr["archiveSha256"], "V1 native authority archive pin mismatch")
    params = []
    for parameter in profile["parameters"]:
        pinned = identity(assets / "parameters" / parameter["name"])
        require((pinned["sha256"], pinned["bytes"]) == (parameter["sha256"], parameter["bytes"]),
                f"V1 native parameter pin mismatch: {parameter['name']}")
        params.append(pinned)
    corpus = _corpus(assets)
    return [identity(profile_path), archive, *params,
            *(identity(corpus / name) for name in ("manifest.json", "prefix.index.jsonl", RAW_PATH))]


def _genesis(root: Path, assets: Path) -> tuple[bytes, dict, dict, dict]:
    profile_path = root / PROFILE
    profile = json.loads(profile_path.read_bytes())
    corpus = _corpus(assets)
    manifest = json.loads((corpus / "manifest.json").read_bytes())
    index = corpus / "prefix.index.jsonl"
    require((manifest["firstHeight"], manifest["indexSha256"], manifest["profileId"], manifest["profileSha256"])
            == (0, sha256(index), profile["profileId"], sha256(profile_path)), "V1 corpus index/profile binding differs")
    reference, = [source for source in profile["sources"] if source["role"] == "historical"]
    require(manifest["schemaVersion"] == 2 and manifest["sourcePin"] == reference["revision"],
            "V1 index was not issued for the selected historical source")
    with index.open(encoding="utf-8") as rows:
        row = json.loads(rows.readline())
    genesis = profile["consensus"]["genesis"]
    require(row == {"height": 0, "path": RAW_PATH, "blockHash": genesis["blockHash"],
                    "rawSha256": fixed.GENESIS_BLOCK_SHA}, "V1 original indexed block binding differs")
    raw = (corpus / RAW_PATH).read_bytes()
    start, stop = fixed.GENESIS_START, fixed.GENESIS_STOP
    original = raw[start:stop]
    require(len(raw) == stop and raw.hex() == genesis["rawHex"] and raw[start - 1] == 1
            and hashlib.sha256(raw).hexdigest() == genesis["rawSha256"] == fixed.GENESIS_BLOCK_SHA
            and hashlib.sha256(original).hexdigest() == fixed.GENESIS_SLICE_SHA
            and fixed.txid(original) == fixed.GENESIS_TXID and raw[36:68] == bytes.fromhex(fixed.GENESIS_TXID)[::-1],
            "V1 genesis bytes, supplied transaction extent, or independently checked digest differs")
    return raw, row, manifest, profile


def _dump(path: Path, value: object) -> None:
    with path.open("x", encoding="utf-8") as stream:
        stream.write(json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n")


def _mismatches(native: dict) -> list[dict]:
    result = []

    def change(label, path, value):
        record = deepcopy(native)
        target = record
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = value
        require(record != native, f"{label}: case did not alter the native field")
        result.append({"field": label, "projection": record})

    change("raw-size", ["rawSize"], native["rawSize"] + 1)
    change("hash", ["hash"], "00" * 32)
    change("lock-time", ["lockTime"], native["lockTime"] + 1)
    change("input-sequence", ["inputs", 0, "sequence"], native["inputs"][0]["sequence"] - 1)
    change("output-value", ["outputs", 0, "value"], native["outputs"][0]["value"] + 1)
    # A script copied from a different position cannot be justified by length alone.
    script_size = len(native["outputs"][0]["scriptPubKey"])
    change("same-length-script", ["outputs", 0, "scriptPubKey"], native["inputs"][0]["scriptSig"][:script_size])
    change("absent-branch", ["consensusBranchId"], 1)
    return result


def run(root: Path, output: Path, arguments) -> tuple[dict, list, list]:
    assets, archives, worker = arguments.inputs, arguments.source_archives, arguments.worker
    frozen = input_identities(root, assets, archives)
    raw, row, manifest, profile = _genesis(root, assets)
    profile_id = frozen[0]
    pin, = [source for source in profile["sources"] if source["role"] == "phgr"]
    original_start, original_stop = fixed.GENESIS_START, fixed.GENESIS_STOP
    synthetic = raw[:original_start] + fixed.ASYMMETRIC_BYTES
    require(fixed.txid(fixed.ASYMMETRIC_BYTES) == fixed.ASYMMETRIC_TXID and len(fixed.ASYMMETRIC_BYTES) == 124,
            "independently fixed synthetic V1 bytes or txid changed")
    expected = (
        fixed.projection(fixed.GENESIS_TXID, 204, 0, fixed.GENESIS_INPUTS, fixed.GENESIS_OUTPUTS),
        fixed.projection(fixed.ASYMMETRIC_TXID, 124, fixed.ASYMMETRIC_LOCK, fixed.ASYMMETRIC_INPUTS, fixed.ASYMMETRIC_OUTPUTS),
    )
    start = original_start
    requests = output / "native-requests.jsonl"
    with requests.open("x", encoding="utf-8") as stream:
        for frame in ({"command": "hello"}, {"command": "project", "rawBlock": raw.hex()},
                      {"command": "project", "rawBlock": synthetic.hex()}, {"command": "close"}):
            stream.write(json.dumps({"schemaVersion": 2, **frame}, separators=(",", ":")) + "\n")
    legacy = assets / "bin/historical-era-legacy"
    native_commands = []
    _, stdout, _ = run_process(root, output, "pinned-zcashd", [str(legacy), "primitives", "--profile", profile_id["path"],
                               "--params", str(assets / "parameters")], native_commands, timeout=120, stdin=requests)
    hello, original, varied, close = [json.loads(line) for line in Path(stdout).read_text().splitlines()]
    require([frame["outcome"] for frame in (hello, original, varied, close)] == ["ok", "ok", "ok", "closed"]
            and all(frame["schemaVersion"] == 2 for frame in (hello, original, varied, close))
            and (hello["sourcePin"], hello["profileId"], hello["profileSha256"]) ==
                (pin["revision"], profile["profileId"], profile_id["sha256"])
            and hello["genesisRaw"] == raw.hex() and original["block"]["hash"] == row["blockHash"],
            "V1 native handshake, original block binding, or clean close differs")

    cases, artifacts, observations = [], [identity(requests)], []
    worker_id = identity(worker, executable=True)
    native_id = identity(legacy, executable=True)
    families = {family: 0 for family in FAMILIES}
    for label, data, stop, response, want, input_spans, output_spans, invalid_amounts in (
        ("original-v1-fields", raw, original_stop, original, expected[0],
         fixed.GENESIS_INPUT_SPANS, fixed.GENESIS_OUTPUT_SPANS, [False]),
        ("synthetic-v1-representation", synthetic, start + 124, varied, expected[1],
         fixed.offset_spans(fixed.ASYMMETRIC_INPUT_SPANS, start), fixed.offset_spans(fixed.ASYMMETRIC_OUTPUT_SPANS, start),
         [True, False]),
    ):
        block = response["block"]
        require(block["rawSha256"] == hashlib.sha256(data).hexdigest() and block["rawSize"] == len(data)
                and block["transactions"] == [want], f"{label}: native source fields differ from independent expectations")
        native, = block["transactions"]
        mismatches = _mismatches(native) if label == "original-v1-fields" else []
        frame = output / f"{label}.blk"
        frame.write_bytes(data)
        request = output / f"{label}.json"
        _dump(request, {"start": start, "stop": stop, "txid": want["hash"], "expected": want, "native": native,
                        "inputSpans": input_spans, "outputSpans": output_spans, "mismatches": mismatches,
                        "monetaryRefusals": invalid_amounts})
        _, stdout, _ = run_process(root, output, label, [worker_id["path"], str(frame), str(request)], cases, timeout=30)
        observed = json.loads(Path(stdout).read_text())
        require(observed == {"txid": want["hash"], "rawSize": stop - start, "nativeAgreed": True,
                             "reencodedOriginal": True, "inputSpans": input_spans, "outputSpans": output_spans,
                             "nativeMismatchesRefused": [case["field"] for case in mismatches],
                             "monetaryRefusals": invalid_amounts}, f"{label}: incomplete Lean comparison")
        families[label] += 1
        families["native-v1-projection-mismatch"] += len(mismatches)
        cases[-1].update(executions=1 + len(mismatches), scope=SCOPE, observationLevel="component")
        frame_id, request_id = identity(frame), identity(request)
        artifacts.extend((frame_id, request_id))
        observations.append({"family": label, "frame": frame_id, "request": request_id, "txIndex": 0,
                             "slice": {"start": start, "stop": stop,
                                       "sha256": hashlib.sha256(data[start:stop]).hexdigest()}, "lean": observed})

    for item in (*frozen, worker_id, native_id):
        require(identity(Path(item["path"])) == item, "a V1 fixture, authority, or executable changed while running")
    comparison = output / "v1-field-comparison.json"
    _dump(comparison, {"schemaVersion": 1, "scope": SCOPE, "nativeStage": "project", "authority": pin,
                       "nativeLocators": SOURCE_LOCATORS, "nativeInvocation": native_commands[0],
                       "framingPremise": "The selected extent is transaction zero; the component does not prove enclosing block grammar.",
                       "digestPremise": "Fixture SHA256d in display order is independently calculated from exact original bytes.",
                       "stageDifference": "zcashd projects both signed values before CheckTransaction; Lean's separate amount helper refuses the negative value.",
                       "profile": profile_id, "corpusIndexSha256": manifest["indexSha256"], "originalBlock": row,
                       "boundInputs": frozen, "executables": [worker_id, native_id], "observations": observations})
    return families, cases, [*artifacts, identity(comparison)]
