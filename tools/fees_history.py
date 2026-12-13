"""Original accepted NU7 occurrences observed through the experimental legacy adapter.

The native continuation is reused, not rerun.  Previous outputs are located from
pinned original bytes; their live-parent status is a consequence of the separately
verified native acceptance, not of the arithmetic performed here.
"""
from __future__ import annotations

import json
from pathlib import Path

from cross_pool_mixed_evidence import _flow, _sum_money
from mixed_block_reference import evaluate
from observations import identity
from qualification import require, run_process
from utxo_provenance_reference import read_original
import nu8_native_controls as native
import zip219_preservation as preservation

HEIGHT = 481
MAX_MONEY = 2_100_000_000_000_000
POOLS = ("transparent", "sprout", "sapling", "orchard", "ironwood")


def _inputs(root: Path, directory: Path):
    report_path = directory / "zip219-evidence.json"
    report = json.loads(report_path.read_bytes())["preservation"]
    preservation.verify(root, directory, report)
    corpus = Path(report["corpus"])
    rows, _ = native.checked_inputs(corpus, directory / "profile-scheduled.json")
    native_result = json.loads((directory / "native/native-controls.json").read_bytes())["scheduled"]
    require(native_result["acceptedRange"] == [106, HEIGHT]
            and native_result["lastAccepted"]["blockHash"] == rows[HEIGHT]["blockHash"],
            "legacy history: native accepted continuation does not cover target")
    return report_path, corpus, rows


def _observations(corpus: Path, rows: list[dict]):
    raw = native.block(corpus, rows[HEIGHT])
    original = read_original(raw)
    reference = evaluate({"id": "fees-history-h481", "job": 98101, "sourceHex": raw.hex(),
                          "start": 0, "limit": len(raw), "parentHistoryRoot": None})
    transactions = reference["block"]["transactions"]
    occurrences = reference["occurrences"]
    require(original.block_hash == rows[HEIGHT]["blockHash"]
            and len(transactions) == len(occurrences) == len(original.transactions),
            "legacy history: original block identity or occurrence count differs")
    # The adapter's previous-output contract is explicitly parent-only.  Exclude
    # any same-block spends rather than misrepresent them as parent outputs.
    in_block = {tx.txid for tx in original.transactions}
    selected = [(i, tx) for i, tx in enumerate(original.transactions)
                if tx.version in (5, 6) and (i == 0 or all(p[0] not in in_block for p in tx.inputs))]
    needed = {point for i, tx in selected if i for point in tx.inputs}
    found = {}
    for height in range(HEIGHT - 1, -1, -1):
        if not needed:
            break
        block = read_original(native.block(corpus, rows[height]))
        for ordinal, tx in enumerate(block.transactions):
            for index, (value, script) in enumerate(tx.outputs):
                point = (tx.txid, index)
                if point in needed:
                    found[point] = (height, ordinal, value, script)
                    needed.remove(point)
    require(not needed, "legacy history: original parent output not found in pinned prefix")
    result = []
    for ordinal, tx in selected:
        previous = []
        previous_model = []
        origins = []
        if ordinal:
            for point in tx.inputs:
                created, origin_ordinal, value, script = found[point]
                require(created < HEIGHT, "legacy history: non-parent output")
                previous.append({"txid": bytes.fromhex(point[0])[::-1].hex(), "index": str(point[1]),
                                 "value": str(value), "script": script.hex(), "created": str(created)})
                previous_model.append({"value": value, "scriptPubKey": script.hex()})
                origins.append({"height": created, "transactionOrdinal": origin_ordinal,
                                "transactionId": point[0], "outputOrdinal": point[1],
                                "blockRawSha256": rows[created]["rawSha256"]})
        occurrence = occurrences[ordinal]
        require(occurrence["ordinal"] == ordinal and occurrence["span"] == list(tx.interval)
                and occurrence["format"] == tx.format and transactions[ordinal]["hash"] == tx.txid
                and tx.coinbase == (ordinal == 0), "legacy history: occurrence source mismatch")
        flow = _flow(transactions[ordinal], previous_model, MAX_MONEY, ordinal=ordinal, format_=tx.format)
        releases = flow["released"]
        deposits = flow["deposited"]
        gross_in = _sum_money((releases[k] for k in POOLS), MAX_MONEY, "legacy history gross input")
        gross_out = _sum_money((deposits[k] for k in POOLS), MAX_MONEY, "legacy history gross output")
        fee = 0 if tx.coinbase else gross_in - gross_out
        require(fee >= 0, "legacy history: accepted ordinary fee is negative")
        request = {"mode": "legacy", "height": str(HEIGHT),
                   "source": {"bytes": raw.hex(), "start": str(tx.interval[0]), "limit": str(tx.interval[1])},
                   "previous": previous}
        expected = {"scope": "legacy-observation", "request": request, "version": str(tx.version),
                    "coinbase": tx.coinbase, "fee": str(fee),
                    "flows": [[str(releases[k]), str(deposits[k])] for k in POOLS],
                    "grossIn": str(gross_in), "grossOut": str(gross_out)}
        result.append({"ordinal": ordinal, "transactionId": tx.txid, "origins": origins,
                       "request": request, "expected": expected})
    require(any(row["expected"]["coinbase"] for row in result)
            and {row["expected"]["version"] for row in result} == {"5", "6"}
            and any(int(row["expected"]["fee"]) > 0 for row in result if not row["expected"]["coinbase"]),
            "legacy history: target lacks V5/V6 and ordinary positive-fee witnesses")
    return result


def run(root, output, probe, cases, preservation_output):
    root, output, probe = Path(root).resolve(), Path(output).resolve(), Path(probe).resolve()
    directory = Path(preservation_output).resolve(strict=True)
    evidence, corpus, rows = _inputs(root, directory)
    observations = _observations(corpus, rows)
    requests = output / "legacy-history.requests.jsonl"
    with requests.open("x", encoding="utf-8") as stream:
        for row in observations:
            stream.write(json.dumps(row["request"], sort_keys=True, separators=(",", ":")) + "\n")
    _, stdout, _ = run_process(root / "lean", output, "legacy-history", [str(probe)], cases,
                               timeout=120, stdin=requests)
    cases[-1]["cwd"] = str(root / "lean")
    observed = [json.loads(line) for line in Path(stdout).read_text().splitlines()]
    require(observed == [row["expected"] for row in observations],
            "legacy history: compiled observations differ from original-byte accounting")
    return {"scope": "accepted historical legacy accounting observations; not NU8 block acceptance",
            "preservationDirectory": str(directory), "preservationEvidence": identity(evidence),
            "probe": identity(probe, executable=True), "dispatch": cases[-1],
            "height": HEIGHT, "blockHash": rows[HEIGHT]["blockHash"],
            "blockRawSha256": rows[HEIGHT]["rawSha256"], "observations": observations}


def verify(root, output, probe, report):
    root, output, probe = Path(root).resolve(), Path(output).resolve(), Path(probe).resolve()
    require(report.get("scope") == "accepted historical legacy accounting observations; not NU8 block acceptance"
            and report.get("probe") == identity(probe, executable=True), "legacy history: scope or probe changed")
    directory = Path(report["preservationDirectory"])
    evidence, corpus, rows = _inputs(root, directory)
    require(report["preservationEvidence"] == identity(evidence)
            and report["height"] == HEIGHT and report["blockHash"] == rows[HEIGHT]["blockHash"]
            and report["blockRawSha256"] == rows[HEIGHT]["rawSha256"], "legacy history: evidence identity changed")
    observations = _observations(corpus, rows)
    require(report["observations"] == observations, "legacy history: source observations changed")
    dispatch = report["dispatch"]
    request_path = output / "legacy-history.requests.jsonl"
    stdout = output / "legacy-history.stdout.log"
    stderr = output / "legacy-history.stderr.log"
    require(dispatch.get("label") == "legacy-history" and dispatch.get("command") == [str(probe)]
            and dispatch.get("cwd") == str(root / "lean") and dispatch.get("exitCode") == 0
            and dispatch.get("timedOut") is False and dispatch.get("timeoutSeconds") == 120
            and dispatch.get("stdin") == identity(request_path)
            and dispatch.get("stdout") == identity(stdout) and dispatch.get("stderr") == identity(stderr),
            "legacy history: dispatch identity changed")
    require([json.loads(line) for line in request_path.read_text().splitlines()]
            == [row["request"] for row in observations]
            and [json.loads(line) for line in stdout.read_text().splitlines()]
            == [row["expected"] for row in observations], "legacy history: retained transcript changed")
    return True
