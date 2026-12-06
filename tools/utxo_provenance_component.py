"""Bounded transparent-effect and evidence-consumer qualification, not admission."""
from __future__ import annotations

from copy import deepcopy
from dataclasses import replace
from itertools import permutations
from pathlib import Path
import json
import os
import runpy
import shutil

from historical_capture import records
from utxo_provenance_evidence import require_exact
from utxo_provenance_reference import NULL, Refusal, Transaction, replay_component

GATE = "history-utxo-provenance-component"
TARGET = "historical_utxo_provenance_probe"
FAMILIES = {"utxo-ordered-effects", "utxo-original-context-model", "utxo-evidence-controls",
            "utxo-source-countermodels", "utxo-mutation-effects"}
FAILURES = {"input lacks live occurrence": "missing_utxo", "immature coinbase occurrence": "immature_coinbase",
            "parent transaction ID not vacant": "vacancy", "input sum exceeds money range": "amount"}


def _output(output: tuple[int, bytes]) -> dict:
    value, script = output
    return {"value": value, "scriptPubKey": script.hex()}


def _dto(tx: Transaction) -> dict:
    # The probe uses only the historical transparent fields. This is not a
    # computed block projection: the exact original/structural cases own IDs.
    return {"hash": tx.txid, "version": tx.version, "overwintered": bool(tx.version_word >> 31),
            "versionGroupId": 0, "expiryHeight": 0, "rawSize": tx.interval[1] - tx.interval[0], "lockTime": 0,
            "inputs": [{"prevHash": key, "index": index, "sequence": 0, "scriptSig": ""} for key, index in tx.inputs],
            "outputs": [_output(output) for output in tx.outputs], "joinSplits": [], "saplingBalance": 0,
            "saplingSpends": [], "saplingCommitments": []}


def vectors(root: Path):
    fixtures = runpy.run_path(str(root / "tests/utxo_provenance_controls.py"))
    tx, block, genesis, original_spend, max_money = (fixtures[name] for name in (
        "component_tx", "component_block", "BASE_MODEL", "original_spend", "MAX_MONEY"))
    coinbase = tx(1, (NULL,), ((30, b"\x6a"), (0, b""), (20, b"x" * 10_001), (17, b"x" * 10_000),
                             (13, b"\x52"), (13, b"\x52")))
    start = block(1, coinbase)
    minted = tx(2, (NULL,))
    live = tuple((coinbase.txid, index) for index in (1, 3, 5))
    spend = tx(3, (live[0],), ((0, b"\x53"),), version=5)
    second = block(2, minted, spend)
    from_candidate = (spend.txid, 0)
    for number, order in enumerate(permutations((live[1], from_candidate, live[2]))):
        yield f"three-input-permutation-{number}", (genesis, start, block(2, minted, spend,
            tx(4, order, ((29, b"\x54"),), version=6))), 1, max_money
    for label, txs, maturity in (
        ("duplicate-input", (minted, replace(spend, inputs=(live[0], live[0]))), 1),
        ("immature-before-boundary", (minted, spend), 2),
        ("own-future-output", (minted, replace(spend, inputs=(from_candidate,))), 1),
        ("forward-reference", (minted, tx(4, (from_candidate,)), spend), 1),
        ("parent-vacancy-before-spend", (minted, spend, replace(coinbase, inputs=(), outputs=((0, b""),))), 1),
        ("genesis-never-created", (minted, replace(spend, inputs=((genesis.transactions[0].txid, 0),))), 1),
    ):
        yield label, (genesis, start, block(2, *txs)), maturity, max_money
    yield "matures-at-boundary", (genesis, start, block(2, minted), block(3, tx(9, (NULL,)), spend)), 2, max_money
    yield "retired-key-not-live", (genesis, start, second, block(3, tx(9, (NULL,)), replace(spend, txid=f"{12:064x}"))), 1, max_money
    one = tx(10, (NULL,), ((20, b"\x51"),), version=2)
    spent = (one.txid, 0)
    h4 = block(4, tx(9, (NULL,)), tx(11, (spent,), ((18, b"\x52"),)))
    yield "reused-key-new-original-metadata", (genesis, block(1, one), block(2, minted, replace(spend, inputs=(spent,))),
                                               block(3, replace(one, version_word=7)), h4), 1, max_money
    for format_ in ("v5", "v6"):
        yield f"original-{format_}-mixed-origin", original_spend(format_).blocks, 1, max_money


def _expect(blocks, maturity: int, maximum: int) -> dict:
    failure = None
    try:
        trace = replay_component(blocks, genesis=blocks[0], maturity=maturity, max_money=maximum)
    except Refusal as error:
        height, tx_ordinal, _, _ = error.cut
        failure = {"height": height, "transactionOrdinal": None if error.reason == "parent transaction ID not vacant"
                   else tx_ordinal, "reason": FAILURES[error.reason]}
        trace = replay_component(blocks[:height], genesis=blocks[0], maturity=maturity, max_money=maximum)
    return {"cuts": [{"height": height,
                      "inventory": [coin.record() | {"pointHash": coin.point[0], "pointIndex": coin.point[1]}
                                    for coin in trace.boundary(height)],
                      "contexts": [[_output(coin.output) for coin in trace.contexts[height, index]]
                                   for index in range(len(block.transactions))], "delta": trace.deltas[height]}
                     for height, block in enumerate(trace.blocks)], "failure": failure}


def _compare(actual: dict, expected: dict, label: str) -> None:
    for cut in actual["cuts"]:
        cut["inventory"].sort(key=lambda coin: (coin["hash"], coin["index"]))
    require_exact(actual, expected, label)


def _request(blocks, maturity, maximum):
    return {"maturity": maturity, "maxMoney": maximum,
            "blocks": [[_dto(tx) for tx in block.transactions] for block in blocks]}


def _semantic_mutants(root: Path, output: Path, rows: list, frozen: dict):
    from historical_mutation import Edit, build_lean, isolated_lean, run_bounded
    from qualification import identity

    exec_ = "Zcash/Validation/Historical/Exec.lean"
    outputs = "Zcash/Pools/Transparent/Historical/Exec.lean"
    invariants = "Zcash/Validation/Historical/StateInvariantSpec.lean"
    selected = {label: (blocks, maturity, maximum) for label, blocks, maturity, maximum in rows}
    permuted = "three-input-permutation-0"
    reused = "reused-key-new-original-metadata"
    duplicate = "duplicate-input"

    # Compute the distinguishing alternate states from unchanged expectations,
    # before building or running any altered sources.
    reordered = deepcopy(frozen[permuted])
    reordered["cuts"][2]["contexts"][2].reverse()
    compacted = deepcopy(frozen[permuted])
    compacted["cuts"] = compacted["cuts"][:2]
    for ordinal, coin in enumerate(compacted["cuts"][1]["inventory"]):
        coin.update(index=ordinal, pointIndex=ordinal)
    genesis, parent, candidate = selected[duplicate][0]
    opener, spender = candidate.transactions
    no_erase = _expect((genesis, parent, replace(candidate, transactions=(opener, replace(spender, inputs=())))),
                      *selected[duplicate][1:])
    double_output = parent.transactions[0].outputs[spender.inputs[0][1]]
    no_erase["cuts"][2]["contexts"][1] = [_output(double_output), _output(double_output)]
    no_erase["cuts"][2]["delta"] -= 2 * double_output[0]
    relabeled = deepcopy(frozen[reused])
    for cut in relabeled["cuts"]:
        for coin in cut["inventory"]:
            coin["originVersion"] = 1

    experiments = (
        ("wrong-context-order", None, selected[permuted], frozen[permuted], reordered, (
            Edit(exec_, "def spendInputs (", "pure (later, utxo.output :: previous, total, spentCoinbase || utxo.coinbase)",
                 "pure (later, previous ++ [utxo.output], total, spentCoinbase || utxo.coinbase)"),)),
        ("retained-spent-entry", None, selected[duplicate], frozen[duplicate], no_erase, (
            Edit(exec_, "def spendInputs (", "(table.erase point) inputs", "table inputs"),)),
        ("compacted-original-indices", None, (selected[permuted][0][:2], *selected[permuted][1:]),
            {"cuts": frozen[permuted]["cuts"][:2], "failure": None}, compacted, (
            Edit(outputs, "def addOutputs (", "addOutputs transaction height coinbase (index + 1) next (added + output.value) outputs",
                 "addOutputs transaction height coinbase (if unspendableOutput output then index else index + 1)"
                 " next (added + output.value) outputs"),
            Edit(outputs, "def addOutputs (", "(by simp only [List.length_cons] at bound; omega)",
                 "(by simp only [List.length_cons] at bound; split <;> omega)"),)),
        ("coupled-creator-version", "Zcash.Validation.Historical.UtxoOperationsProofs",
            selected[reused], frozen[reused], relabeled, (
            Edit(outputs, "def addOutputs (", "originVersion := transaction.version", "originVersion := 1"),
            Edit(invariants, "inductive SourceOutputInsertion (", "originVersion := transaction.version })\n",
                 "originVersion := 1 })\n"),
            Edit(invariants, "inductive SourceFreshOutputInsertion (", "originVersion := transaction.version }) outputs",
                 "originVersion := 1 }) outputs"),
            Edit("Zcash/Validation/Historical/UtxoOperationsSpec.lean", "def creation (",
                 "output, height, coinbase, tx.version⟩", "output, height, coinbase, 1⟩"),)),
    )
    for label, proof, data, unchanged, altered, edits in experiments:
        work = output / label
        work.mkdir()
        request = work / "request.jsonl"
        request.write_text(json.dumps(_request(*data)) + "\n")
        for name, result in (("original", unchanged), ("altered", altered)):
            (work / f"{name}.json").write_text(json.dumps(result, sort_keys=True) + "\n")
        receipt, commands = {}, []
        with isolated_lean(root, work, edits, receipt) as mutant:
            if proof is not None:
                # The coupled mutant must preserve its local correspondence
                # proof. Broken proofs are not behavioral kills.
                build_lean(mutant, work, proof, commands, seconds=100, memory_mib=4096)
            build_lean(mutant, work, TARGET, commands, seconds=100, memory_mib=4096)
            binary = work / TARGET
            shutil.copy2(mutant / ".lake/build/bin" / TARGET, binary)
            _, capture, _ = run_bounded(mutant, work, "observed", [str(binary)], commands,
                                         seconds=15, memory_mib=4096, stdin=request)
            observed, = records(capture.read_bytes())
            _compare(observed, altered, label + "/mechanism")
            try:
                _compare(observed, unchanged, label)
            except ValueError as mismatch:
                yield dict(receipt, id=label, outcome="behavioral-kill", executions=1, commands=commands,
                           mutantExecutable=identity(binary, executable=True),
                           expected=identity(work / "original.json"), alternate=identity(work / "altered.json"),
                           mismatch=str(mismatch))
            else:
                raise ValueError(f"{label}: different semantics did not violate the original expectation")


def run(root: Path, output: Path, arguments) -> tuple[dict, list, list]:
    from qualification import identity, require, run_process, run_unittest_controls

    families, cases, artifacts = run_unittest_controls(root, output, gate=GATE,
        tests=("utxo_provenance_controls.py", "utxo_provenance_inventory_controls.py"), family="utxo-evidence-controls")
    lake = os.environ.get("ZPOON_LAKE", "lake")
    run_process(root / "lean", output, "source-countermodels",
                [lake, "build", "Tests.UtxoProvenanceSource"], cases, timeout=30)
    cases[-1].update(executions=1, outcome="elaborated-source-countermodels")
    families["utxo-source-countermodels"] = 1
    # Freeze all source expectations before opening the candidate process.
    rows = list(vectors(root))
    frozen = {label: _expect(blocks, maturity, maximum) for label, blocks, maturity, maximum in rows}
    expected_file = output / "source-expectations.json"
    expected_file.write_text(json.dumps(frozen, sort_keys=True) + "\n")
    requests = output / "transparent-effects.jsonl"
    requests.write_text("".join(json.dumps(_request(blocks, maturity, maximum)) + "\n"
                                for _, blocks, maturity, maximum in rows))
    artifacts.extend((identity(expected_file), identity(requests)))
    _, capture, _ = run_process(root, output, "transparent-effects", [str(arguments.utxo_component)], cases,
                                 stdin=requests, timeout=15)
    actual = list(records(Path(capture).read_bytes()))
    require(len(actual) == len(frozen), GATE + ": result count does not match exact input inventory")
    for observed, (label, expectation) in zip(actual, frozen.items(), strict=True):
        _compare(observed, expectation, label)
    cases[-1].update(executions=len(frozen), passedCases=list(frozen),
        scope="transparent effects from the empty index; no configured block admission")
    families["utxo-ordered-effects"] = len(frozen)
    model_cases = {"test_six_disjoint_transaction_domains_and_exact_intervals",
                   "test_modern_vector_order_selection_shielded_and_anyonecanpay"}
    require(model_cases <= set(cases[0]["passedCases"]), "missing independent byte or signing-context model case")
    families["utxo-original-context-model"] = len(model_cases)
    mutants = list(_semantic_mutants(root, output, rows, frozen))
    cases.extend(mutants)
    artifacts.extend(row[key] for row in mutants for key in ("patch", "mutantExecutable", "expected", "alternate"))
    families["utxo-mutation-effects"] = len(mutants)
    return families, cases, artifacts
