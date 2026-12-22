"""Exercise actual multi-input endpoints without finalizing synthetic candidates."""
from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
import shutil

from historical_capture import records, require
from historical_mutation import Edit, build_lean, isolated_lean, run_bounded
from mixed_block_reference import _transaction_tree
from observations import identity
from utxo_provenance_evidence import Corpus, _check_projection, require_exact
from utxo_provenance_reference import Block, Coin, replay_original
import zip229_reference as v6
import zip244_reference as v5

FAMILY = "utxo-provenance-structural-signing"
MUTATION = "utxo-provenance-structural-wrong-index"
SCOPE = "actual mixed preparation and public signing only; synthetic candidates never finalized or installed"
ORDINAL = 2
USES = (("transparent-all", "transparent", 1, 0x01),
        ("transparent-acp", "transparent", 1, 0x81),
        ("sapling-binding", "saplingBinding", None, None))


@dataclass(frozen=True)
class _Variant:
    request: dict
    block: Block
    source: dict


def _wire(value: object) -> bytes:
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()


def _write(path: Path, value: object) -> dict:
    path.write_bytes(_wire(value))
    return identity(path)


def _input(point: tuple[str, int]) -> bytes:
    return bytes.fromhex(point[0])[::-1] + point[1].to_bytes(4, "little") + b"\x00\xff\xff\xff\xff"


def _output(value: int, script: bytes) -> bytes:
    return value.to_bytes(8, "little") + bytes((len(script),)) + script


def _sapling_source(corpus: Corpus) -> tuple[bytes, int, dict]:
    height, ordinal = 425, 1
    block = corpus.trace.blocks[height]
    tx = block.transactions[ordinal]
    decoded = v6.parse(block.raw, *tx.interval)
    start = tx.interval[0] + 20 + 1 + sum(40 + len(row.script_sig_field) for row in decoded.inputs)
    start += 1 + sum(len(row.wire) for row in decoded.outputs)
    stop = tx.interval[1] - 2
    require(len(decoded.inputs) == len(decoded.outputs) == 1 and not decoded.sapling_spends
            and bool(decoded.sapling_outputs) and bytes(block.raw[stop:tx.interval[1]]) == b"\x00\x00"
            and block.raw[stop - 64:stop] == decoded.sapling_binding_sig,
            "structural authorization template must be output-only Sapling with empty Orchard and Ironwood")
    deposit = -int.from_bytes(decoded.sapling_value_balance, "little", signed=True)
    require(deposit > 0, "structural Sapling template does not deposit value")
    source = block.record(height) | tx.record(ordinal) | {"saplingInterval": [start, stop],
                                                          "bindingInterval": [stop - 64, stop]}
    return block.raw[start:stop], deposit, source


def _candidate(next_block: Block, template_ordinal: int, producer: Coin, selected: Coin, sapling: bytes,
               sapling_deposit: int, fees: int, variant: int) -> bytes:
    original = next_block.raw
    template = next_block.transactions[template_ordinal]
    # Use the genuine branch and expiry, with zero lock time and synthetic empty Script authorization.
    start = template.interval[0]
    header = original[start:start + 12] + bytes(4) + original[start + 16:start + 20]
    empty_tail = bytes(4 if template.version == 6 else 3)
    empty_other_pools = empty_tail[2:]
    produce_value = producer.output[0] - 4_000
    produce = (header + b"\x01" + _input(producer.point) + b"\x01"
               + _output(produce_value - variant, b"\x51") + empty_tail)
    reader = v6 if template.version == 6 else v5

    def txid(raw: bytes) -> bytes:
        return bytes.fromhex(reader.txid_tree(reader.parse(raw))["digest"])

    produce_id = txid(produce)
    consume = (header + b"\x02" + _input((produce_id[::-1].hex(), 0)) + _input(selected.point) + b"\x01"
               + _output(producer.output[0] + selected.output[0] - sapling_deposit - fees, b"\x52")
               + sapling + empty_other_pools)
    coinbase = next_block.transactions[0]
    coinbase_id = bytes.fromhex(coinbase.txid)[::-1]
    merkle, mutated, _ = _transaction_tree([coinbase_id, produce_id, txid(consume)])
    require(not mutated, "structural candidate transaction Merkle tree unexpectedly mutated")
    # Keep genuine next-block time, parent, difficulty, and coinbase. The unvalidated header
    # authorization commitment and PoW are not claims of this prepare-only lane.
    return (original[:36] + merkle + original[68:next_block.header_stop] + b"\x03"
            + original[slice(*coinbase.interval)] + produce + consume)


def _merge_hashes(fixture: dict, alternate: dict) -> dict:
    combined = {}
    for key in ("sha", "blake"):
        table = {}
        for *message, digest in (*fixture[key], *alternate[key]):
            require(table.setdefault(tuple(message), digest) == digest, "inconsistent finite signing interpretation")
        combined[key] = [(*message, digest) for message, digest in sorted(table.items())]
    return fixture | combined


def _variant(corpus, subsidy, next_step, template_ordinal, producer, selected, sapling, sapling_deposit, fees,
             variant, label, signing_fixture) -> _Variant:
    height = next_step.height
    raw = _candidate(next_step.block, template_ordinal, producer, selected, sapling, sapling_deposit, fees, variant)
    blocks = [block.raw for block in corpus.trace.blocks[:height]]
    trace = replay_original([*blocks, raw], genesis=blocks[0], maturity=subsidy["coinbaseMaturity"],
                            max_money=subsidy["maxMoney"])
    block = trace.blocks[height]
    context = trace.context(height, ORDINAL)
    require(trace.contexts[height, ORDINAL][1] == selected and trace.contexts[height, 1] == (producer,)
            and trace.contexts[height, ORDINAL][0].origin == (height, 1, 1, 0),
            label + ": expected same-block origin at index 0 and genuine parent origin at index 1")
    fixtures, consumers = [], []
    for use, target, index, mode in USES:
        fixture, result = signing_fixture(trace, height, ORDINAL, target, input_index=index, hash_type=mode)
        changed = result
        if index is not None:
            alternate, wrong = signing_fixture(trace, height, ORDINAL, target, input_index=0, hash_type=mode)
            require(wrong["digest"] != result["digest"], label + "/" + use + ": insensitive wrong-index control")
            fixture = _merge_hashes(fixture, alternate)
            # The mutation changes the argument passed to the endpoint, not the echoed selector.
            changed = result | {"digest": wrong["digest"]}
        fixtures.append(fixture)
        consumers.append({"id": f"{label}-{use}", "expected": result, "wrongIndexExpected": changed})
    request = {"kind": "prepare", "raw": raw.hex(), "receivedAt": next_step.request["receivedAt"],
               "signing": fixtures, "snapshot": False}
    contexts = [[{"value": coin.output[0], "scriptPubKey": coin.output[1].hex()}
                 for coin in trace.contexts[height, ordinal]] for ordinal in range(len(block.transactions))]
    require(contexts[ORDINAL][0] != contexts[ORDINAL][1], label + ": indistinguishable previous outputs")
    frozen = {"id": label, "candidate": context, "producer": trace.context(height, 1), "contexts": contexts,
              "consumers": consumers, "transactions": [tx.record(i) for i, tx in enumerate(block.transactions)]}
    return _Variant(request, block, frozen)


def _state(corpus: Corpus, height: int) -> dict:
    return {"height": height, "tip": corpus.trace.blocks[height].block_hash, "profileSha256": corpus.profile_sha256}


def _observe(corpus: Corpus, prefix, variants: list[_Variant], responses: list[dict], *,
             wrong_index: bool) -> list[list[dict]]:
    require(len(responses) == len(prefix) + len(variants), "incomplete structural mixed actor observation")
    before = None
    for step, frame in zip(prefix, responses[:len(prefix)], strict=True):
        label = f"{corpus.profile_id}/structural genuine H{step.height}"
        after = _state(corpus, step.height)
        require_exact(frame["outcome"], "accepted" if step.height else "initialized", label)
        require_exact(frame["before"], before, label + "/parent")
        require_exact(frame["after"], after, label + "/installed")
        before = after
    seen = []
    for variant, frame in zip(variants, responses[len(prefix):], strict=True):
        block, frozen = variant.block, variant.source
        label = frozen["id"] + ("/wrong-index" if wrong_index else "")
        require(frame["outcome"] == "prepared", f"{label}: expected preparation, got {frame['outcome']}: {frame['reason']}")
        require_exact(frame["before"], before, label + "/accepted parent")
        require_exact(frame["after"], before, label + "/not installed")
        require_exact([frame[field] for field in ("snapshot", "historyTrace", "reason")], [None, [], None], label)
        _check_projection(block, frame["projection"]["block"], label + "/computed bytes")
        require_exact(frame["projection"]["occurrences"], [
            {"ordinal": i, "span": list(tx.interval), "format": tx.format, "txid": tx.txid}
            for i, tx in enumerate(block.transactions)], label + "/exact byte intervals")
        contexts = frozen["contexts"]
        require_exact(frame["contexts"], contexts, label + "/ordered mixed-origin contexts")
        jobs = [{k: row[k] for k in ("kind", "txIndex", "height", "blockHash", "parentHash", "rawSha256",
                                     "profileSha256", "previousOutputs")}
                for row in frame["jobs"] if row["kind"] in (1, 6)]
        job_ids = [(1, 0), (1, 1), (1, ORDINAL), (6, ORDINAL)]
        require_exact(jobs, [{"kind": kind, "txIndex": ordinal, "height": before["height"] + 1,
                             "blockHash": block.block_hash, "parentHash": before["tip"],
                             "rawSha256": block.raw_sha256, "profileSha256": before["profileSha256"],
                             "previousOutputs": contexts[ordinal]} for kind, ordinal in job_ids], label + "/job vectors")
        consumers = frozen["consumers"]
        expected_key = "wrongIndexExpected" if wrong_index else "expected"
        require_exact(frame["signing"], [row[expected_key] for row in consumers], label + "/actual public signing")
        if wrong_index:
            require(frame["signing"] != [row["expected"] for row in consumers],
                    label + ": did not distinguish unchanged expectations")
        seen.append([{"id": source["id"], **observed}
                     for source, observed in zip(consumers, frame["signing"], strict=True)])
    return seen


def _relations(rows: list, label: str) -> None:
    base, changed = rows
    require_exact(changed[0]["previousOutputs"][1], base[0]["previousOutputs"][1], label + "/selected input unchanged")
    require(changed[0]["previousOutputs"][0] != base[0]["previousOutputs"][0], label + ": unrelated entry unchanged")
    for position, (use, _, _, _) in enumerate(USES):
        require_exact(base[position]["digest"] == changed[position]["digest"], use == "transparent-acp", label + "/" + use)


def run(root: Path, output: Path, probe: Path, case_data: dict, launch, signing_fixture, *,
        finalizing_args: list[str]) -> tuple[dict, list, list]:
    """Replay installed original prefixes; compare positive and consumer-local mutant endpoints."""
    cases, artifacts, runs = [], [], []
    sapling, sapling_deposit, source = _sapling_source(case_data["v6-history-consumer"][0])
    # Original fees are needed exactly to keep the genuine next-height coinbase.
    for version, height, ordinal, producer_site, fees in ((5, 414, 2, (413, 1), 20_000),
                                                          (6, 425, 1, (414, 2), 10_000)):
        case_id = f"v{version}-structural-signing"
        corpus, plan = case_data[f"v{version}-history-consumer"]
        prefix = [step for step in plan if step.rejection is None and step.height < height]
        require_exact([step.height for step in prefix], list(range(height)), case_id + "/exact genuine prefix")
        next_step, = (step for step in plan if step.rejection is None and step.height == height)
        selected, = corpus.trace.contexts[height, ordinal]
        producer, = (coin for coin in corpus.trace.boundary(height - 1) if coin.origin[:2] == producer_site)
        require(producer != selected, case_id + ": synthetic producer consumes selected input")
        subsidy = json.loads((root / "profiles" / f"{corpus.profile_id}.json").read_bytes())["consensus"]["subsidy"]
        variants = [_variant(corpus, subsidy, next_step, ordinal, producer, selected, sapling, sapling_deposit, fees,
                             variant, f"{case_id}-{name}", signing_fixture)
                    for variant, name in enumerate(("base", "unrelated-change"))]
        _relations([[row["expected"] for row in variant.source["consumers"]] for variant in variants],
                   case_id + "/independent relations")
        requests = [step.request | {"snapshot": False, "signing": []} for step in prefix]
        del requests[0]["signing"]  # The genuine genesis frame has no signing request.
        requests.extend(variant.request for variant in variants)
        fname = output / f"{case_id}.source-expectation.json"
        expected = _write(fname, {"id": case_id, "scope": SCOPE, "profile": corpus.profile,
            "acceptedParent": corpus.trace.blocks[height - 1].record(height - 1),
            "originalHeaderAndCoinbase": next_step.block.record(height) | next_step.block.transactions[0].record(0),
            "originalFees": fees, "saplingAuthorizationTemplate": source, "variants": [variant.source for variant in variants]})
        artifacts.append(expected)
        runs.append((case_id, corpus, prefix, variants, requests, expected))
    for case_id, corpus, prefix, variants, requests, expected in runs:
        seen = _observe(corpus, prefix, variants, launch(case_id, requests), wrong_index=False)
        _relations(seen, case_id + "/observed relations")
        cases.append({"id": case_id, "scope": SCOPE, "executions": sum(map(len, seen)),
                      "checkedParent": _state(corpus, prefix[-1].height), "sourceExpectation": expected,
                      "probe": identity(probe, executable=True), "observedConsumers": seen})

    work = output / MUTATION
    work.mkdir()
    commands, receipt = [], {}
    path = "Tests/UtxoMixedExecution.lean"
    edits = (Edit(path, "private def signingV5 ", "⟨index, ByteArray.empty", "⟨index - 1, ByteArray.empty"),
             Edit(path, "private def signingV6 ", "⟨0, index, ByteArray.empty", "⟨0, index - 1, ByteArray.empty"))
    target = "historical_utxo_mixed_probe"
    with isolated_lean(root, work, edits, receipt) as mutant:
        # Same cold mixed-probe build as the reset control, not the smaller component probe.
        build_lean(mutant, work, target, commands, seconds=160, memory_mib=4096)
        binary = work / target
        shutil.copy2(mutant / ".lake/build/bin" / target, binary)
        executable = identity(binary, executable=True)
        artifacts.extend((executable, receipt["patch"]))
        for case_id, corpus, prefix, variants, requests, expected in runs:
            wire = work / f"{case_id}.requests.jsonl"
            wire.write_bytes(b"".join(map(_wire, requests)))
            _, stdout, _ = run_bounded(mutant, work, case_id,
                ["env", "LEAN_ABORT_ON_PANIC=1", "PYTHONDONTWRITEBYTECODE=1", str(binary.resolve()), *finalizing_args],
                commands, seconds=60, memory_mib=4096, stdin=wire)
            stderr = work / f"{case_id}.stderr.log"
            require(not stderr.read_bytes(), case_id + ": wrong-index mutant emitted diagnostics")
            observed = _observe(corpus, prefix, variants, records(stdout.read_bytes()), wrong_index=True)
            raws = [identity(wire), identity(stdout), identity(stderr)]
            artifacts.extend(raws)
            cases.append({"id": case_id + "-wrong-index", "scope": SCOPE, "outcome": "behavioral-kill",
                          "executions": 1, "sourceExpectation": expected, "observedConsumers": observed,
                          "mutantExecutable": executable, "artifacts": raws, "commands": [commands[0], commands[-1]],
                          **receipt})
    return {FAMILY: sum(case["executions"] for case in cases if case.get("outcome") != "behavioral-kill"),
            MUTATION: sum(case.get("outcome") == "behavioral-kill" for case in cases)}, cases, artifacts
