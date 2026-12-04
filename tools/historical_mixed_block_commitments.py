"""Bounded qualification of original mixed block construction and its checked consumer."""
from __future__ import annotations

from collections import Counter
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import shlex
import sys

from historical_v5_bytes import _dump, _expect_refusal, _strict_equal, _strict_load
from integrity import read_contract
import mixed_block_cases as fixtures
import mixed_block_reference as reference
from observations import canonical_hash, identity, source_closure
from qualification import PartialQualification, require, run_process, run_unittest_controls

GATE = "mixed-v1-v5-block-commitments"
TARGET = "mixed_block_commitments_probe"
ZEBRA_TARGET = "mixed-block-zebra-observe"
FAMILIES = {
    "mixed-block-source", "mixed-block-transaction-tree", "mixed-block-authorization-tree", "mixed-block-combined",
    "mixed-block-policy", "mixed-block-admission", "mixed-block-zebra", "mixed-block-transport",
    "mixed-block-noninterference", "mixed-block-mutations", "mixed-block-omission-controls",
}

# Required IDs belong to the consumer independently of the case generator.
SOURCE_CASES = {
    "mixed-count-0-empty", "mixed-count-1-v1", "mixed-count-2-pre-v5", "mixed-count-3-pre-v5",
    "mixed-count-5-all-formats", "mixed-count-8-repeated-v5", "mixed-duplicate-not-tail", "mixed-offset-exact",
    "mixed-trailing-refusal", "mixed-late-malformed-refusal", "mixed-v6-refusal", "mixed-v5-dto-refusal",
    "mixed-auth-only-change-before", "mixed-auth-only-change-after", "mixed-parent-context-old",
    "mixed-parent-context-new", "mixed-native-zebra-test-842421", "mixed-resource-limit",
}
COUNT_CASES = {f"mixed-count-{n}-{suffix}": n for n, suffix in (
    (1, "v1"), (2, "pre-v5"), (3, "pre-v5"), (5, "all-formats"), (8, "repeated-v5"))}
REFUSALS = {
    "mixed-count-0-empty": ("authorization", "empty-leaves"), "mixed-trailing-refusal": ("source", "trailing-bytes"),
    "mixed-late-malformed-refusal": ("source", "truncated"), "mixed-v6-refusal": ("source", "unsupported-v6"),
    "mixed-v5-dto-refusal": ("dto", "orchard-flags"), "mixed-resource-limit": ("resource", "raw-limit"),
}
CONTEXT_CASES = {
    "configured-regtest-nu5-h34-mixed-v4-v5", "mixed-block-heartwood-sentinel", "mixed-block-canopy-old-parent",
    "mixed-block-nu5-before", "mixed-block-nu5-at", "mixed-block-nu5-after-all-pre-v5", "mixed-block-nu5-wrong-branch",
    "mixed-block-nu6-reset-old-parent", "mixed-block-missing-parent", "mixed-block-foreign-parent",
    "mixed-block-header-transaction-root", "mixed-block-nonzero-terminator", "mixed-block-native-combined-receipt-poison",
    "mixed-block-native-combined-receipt-healthy", "mixed-block-echo-truthful",
}
MUTATION_CASES = {
    "mixed-mutation-literals-positive", "mixed-v5-identity-replaced-with-authorization",
    "mixed-occurrence-reassociated", "mixed-authorization-padding", "mixed-combined-parent-composition",
    "mixed-pre-v5-placeholder-coupled", "mixed-combined-receipt-bypass",
}
RESULT_FIELDS = (
    "block", "span", "headerSpan", "countSpan", "occurrences", "transactionRoot", "authorizationRoot",
    "legacyTailMutated", "duplicateTxids",
)
NATIVE_FIELDS = ("block", "transactionRoot", "authorizationRoot", "combined")


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[dict]:
    del archives
    paths = [root / item for item in (
        "Cargo.lock", "crates/offline-native/Cargo.lock", "requirements/vendor-zebra.json",
        "requirements/current-contract.json", "toolchains.lock.toml", "atlas/source/source.lock.json",
        "atlas/source/zcash-zips-source/zips/zip-0244.rst", "atlas/source/zcash-zips-source/protocol/protocol.tex",
        "vendor/zebra/zebra-test/src/vectors/block-test-1-842-421.txt",
        "profiles/configured-regtest-nu5.json", "profiles/configured-regtest-nu6.json",
    )]
    if assets is not None:
        paths.extend(assets / "corpora" / era / name for era in ("nu5", "nu6")
                     for name in ("manifest.json", "prefix.index.jsonl", "controls.index.jsonl"))
    return [identity(path) for path in paths]


def bind_inputs(root: Path, assets: Path | None, executables: list[Path], *, source: str) -> dict:
    selected = root / "requirements/current-contract.json"
    return {"contract": read_contract(selected)["digest"], "source": source,
            "inputs": input_identities(root, assets, None),
            "executables": [identity(path, executable=True) for path in executables]}


def require_current_bindings(binding: dict, *, contract: str, source: str) -> None:
    require(binding["contract"] == contract and binding["source"] == source, "selected contract or source closure differs")
    for key in ("inputs", "executables"):
        for file in binding[key]:
            require(identity(Path(file["path"]), executable=key == "executables") == file,
                    f"bound {key} identity changed: {file['path']}")


def mixed_result(request: dict) -> dict:
    """Independent expectation in the Lean transport schema; no provider data."""
    common = {"request": request, "provider": "lean-staged"}
    try:
        answer = reference.evaluate(request)
    except reference.ReferenceError as refusal:
        return {**common, "status": "refused", "trace": [], "kind": refusal.kind, "code": refusal.code}
    return {**common, "status": "ok", **{field: answer[field] for field in RESULT_FIELDS},
            "combined": answer["combinedCommitment"], "trace": reference.expected_trace(request, answer)}

def compare_result(expected: dict, observed: dict) -> None:
    _strict_equal(observed, expected, expected["request"]["id"])


def compare_native(expected: dict, observed: dict) -> None:
    require(expected["status"] == "ok", "native comparison requires supported original bytes")
    # The historical Zebra transport encodes every optional field, while the
    # Lean result omits absent values. Translate only the expectation, and
    # require all native keys (including nulls) on the wire.
    block = {**expected["block"], "transactions": [
        {"consensusBranchId": None, "authDigest": None, "orchard": None, "ironwood": None, **row}
        for row in expected["block"]["transactions"]
    ]}
    _strict_equal(observed, {"request": expected["request"], "provider": "zebra-production", "status": "ok",
                             **{field: expected[field] for field in NATIVE_FIELDS}, "block": block},
                  "Zebra complete block projection and roots")


def reconcile(expected: list[dict], observed: list[dict]) -> None:
    ids = [row["request"]["id"] for row in expected]
    actual = [row["request"]["id"] for row in observed]
    require(actual == ids and len(set(actual)) == len(actual), "observed mixed-block case inventory differs")
    for want, got in zip(expected, observed, strict=True):
        compare_result(want, got)


def invoke(root: Path, output: Path, label: str, command: list[str], requests: list[dict],
           launches: list[dict], artifacts: list[dict]) -> list[dict]:
    query = output / f"{label}.stdin.jsonl"
    with query.open("x", encoding="utf-8") as stream:
        for request in requests:
            stream.write(json.dumps(request, separators=(",", ":")) + "\n")
    artifacts.append(identity(query))
    _, stdout, _ = run_process(root, output, label, command, launches, timeout=100, stdin=query)
    frames = [_strict_load(line, f"{label} frame {ordinal}")
              for ordinal, line in enumerate(Path(stdout).read_text(encoding="utf-8").splitlines())]
    require(all(isinstance(frame, dict) for frame in frames), f"{label}: JSONL frame is not an object")
    return frames


def _resource_request(singleton: dict) -> dict:
    # The fixture has a 140-byte fixed header then exactly a one-byte solution
    # length and three solution bytes. Use a canonical u32 solution length to
    # cross the staged cap by one byte while retaining a valid count and body.
    raw = bytes.fromhex(singleton["sourceHex"])
    count_and_body = raw[144:]
    length = 2_000_001 - 140 - 5 - len(count_and_body)
    source = raw[:140] + b"\xfe" + length.to_bytes(4, "little") + bytes(length) + count_and_body
    return {"id": "mixed-resource-limit", "job": 1001, "sourceHex": source.hex(),
            "start": 0, "limit": len(source), "parentHistoryRoot": None}


def _expected(originals: list[dict], native: list[dict]) -> list[dict]:
    fixtures.validate_cases(originals)
    singleton, = [case["request"] for case in originals if case["id"] == "mixed-count-1-v1"]
    cases = [case for case in [*originals, *native] if "request" in case]
    ids = [case["id"] for case in cases]
    require(len(ids) == len(set(ids)) and set(ids) | {"mixed-resource-limit"} == SOURCE_CASES,
            "required mixed-block source case inventory differs")
    result = []
    for case in cases:
        request = case["request"]
        require(case["id"] == request["id"], "source case request id is not bound to its inventory member")
        raw = bytes.fromhex(request["sourceHex"])[request["start"]:request["limit"]]
        require(hashlib.sha256(raw).hexdigest() == case["rawSha256"], f"{request['id']}: original input identity differs")
        # The public pinned Zebra block is a parsing/root witness, not a
        # supplied parent state. Use a distinct explicit parent to compare
        # its production combined constructor on the same original block.
        if case["id"] == "mixed-native-zebra-test-842421":
            request = {**request, "parentHistoryRoot": "0123456789abcdef" * 4}
        want = mixed_result(request)
        if failure := REFUSALS.get(case["id"]):
            require(want["status"] == "refused" and (want["kind"], want["code"]) == failure,
                    f"{case['id']}: intended independent refusal is absent")
        else:
            require(want["status"] == "ok", f"{case['id']}: independent source did not frame")
            _strict_equal([row["format"] for row in want["occurrences"]], case["expected"]["formats"], f"{case['id']}.formats")
            if anchor := case["expected"].get("anchors"):
                _strict_equal({"rawSha256": want["block"]["rawSha256"], "headerHash": want["block"]["hash"],
                               "transactionRoot": want["transactionRoot"], "authorizationRoot": want["authorizationRoot"],
                               "combinedCommitment": want["combined"]}, anchor, f"{case['id']}.literal")
        result.append(want)
    resource = _resource_request(singleton)
    pure_resource = reference.evaluate(resource)
    require(pure_resource["block"]["rawSize"] == 2_000_001 and len(pure_resource["occurrences"]) == 1,
            "resource witness no longer has a complete original payload")
    result.append({"request": resource, "provider": "lean-staged", "status": "refused", "trace": [],
                   "kind": "resource", "code": "raw-limit"})
    jobs = [row["request"]["job"] for row in result]
    require(len(set(jobs)) == len(jobs), "block invocations have non-distinct primitive scopes")
    return result


def _structural_obligations(rows: dict[str, dict]) -> Counter:
    for identifier, count in COUNT_CASES.items():
        require(len(rows[identifier]["occurrences"]) == count, f"{identifier}: missing tree-shape distinction")
    all_formats = rows["mixed-count-5-all-formats"]
    formats = [row["format"] for row in all_formats["occurrences"]]
    require(formats == ["v1", "effective-v2", "v3", "v4", "v5"], "all-format case changed representation")
    old = all_formats["occurrences"][1]
    source = bytes.fromhex(all_formats["request"]["sourceHex"])
    require(source[old["span"][0]:][:4] == b"\x05\0\0\0", "effective V2 did not retain unflagged word five")
    require(all(row["authorizationLeaf"] == "ff" * 32 and "authDigest" not in tx
                for row, tx in zip(all_formats["occurrences"][:4], all_formats["block"]["transactions"][:4], strict=True)),
            "pre-V5 placeholders became transaction authorization commitments")
    single = rows["mixed-count-1-v1"]
    require(single["authorizationRoot"] == "ff" * 32 and len(single["trace"]) == 5,
            "singleton acquired an extra tree hash")
    offset = rows["mixed-offset-exact"]
    require(offset["span"][0] == 17 and offset["block"] == all_formats["block"], "bounded offset did not retain the exact block DTO")
    repeated = rows["mixed-count-8-repeated-v5"]["occurrences"]
    require(repeated[4]["txid"] == repeated[6]["txid"] and repeated[4]["span"] != repeated[6]["span"]
            and len({repeated[i]["txid"] for i in (4, 5, 7)}) == 3,
            "repeated or distinguishable V5 occurrence absent")
    distinct = rows["mixed-duplicate-not-tail"]
    require(distinct["duplicateTxids"] is True and distinct["legacyTailMutated"] is False,
            "duplicate IDs were equated with the historical tail observation")
    authorization = [batch for batch in all_formats["trace"] if batch["requests"][0]["stage"] == "blockAuthParent"]
    require([len(batch["requests"]) for batch in authorization] == [4, 2, 1], "missing padded authorization levels")
    last_pair, zero_pair = authorization[0]["requests"][2:]
    require(last_pair["input"][64:] == "00" * 32 and last_pair["input"][:64] != "00" * 32
            and zero_pair["input"] == "00" * 64 and authorization[0]["replies"][3]["digest"] != "00" * 32,
            "mixed and completely padded subtrees are not independently distinguished")
    before, after = (rows[f"mixed-auth-only-change-{member}"] for member in ("before", "after"))
    require([o["txid"] for o in before["occurrences"]] == [o["txid"] for o in after["occurrences"]]
            and before["transactionRoot"] == after["transactionRoot"]
            and before["authorizationRoot"] != after["authorizationRoot"]
            and before["block"]["rawSha256"] != after["block"]["rawSha256"], "missing authorization-only discriminator")
    parents = [rows[f"mixed-parent-context-{member}"] for member in ("old", "new")]
    require(parents[0]["block"] == parents[1]["block"] and parents[0]["combined"] != parents[1]["combined"],
            "same candidate with a second supplied parent did not distinguish combined values")
    for row in parents:
        parent = bytes.fromhex(row["request"]["parentHistoryRoot"])[::-1]
        auth = bytes.fromhex(row["authorizationRoot"])[::-1]
        request, = row["trace"][-1]["requests"]
        require(request["stage"] == "blockCommitment" and request["input"] == (parent + auth + bytes(32)).hex()
                and request["personalization"] == b"ZcashBlockCommit".hex(), "combined commitment missed its exact source roles")
    return Counter({"mixed-block-source": len(rows), "mixed-block-transaction-tree": len(COUNT_CASES) + 1,
                    "mixed-block-authorization-tree": len(COUNT_CASES), "mixed-block-combined": len(parents),
                    "mixed-block-noninterference": 1})


def _exercise_transport(root: Path, output: Path, command: list[str], rows: dict[str, dict],
                        launches: list[dict], artifacts: list[dict]) -> list[dict]:
    candidate = rows["mixed-count-5-all-formats"]
    continuation = rows["mixed-count-1-v1"]
    script = root / "tools/mixed_block_fault_backend.py"
    results = []
    for primitive, backend, stage, occurrence in (
        ("sha", 1, "transactions:second", "-"), ("blake", 2, "blockAuthParent", "0"),
    ):
        true_trace = candidate["trace"]
        target, = [i for i, batch in enumerate(true_trace) if batch["requests"][0]["stage"] == stage
                   and batch["requests"][0].get("occurrence") == (None if occurrence == "-" else int(occurrence))]
        for fault, code in (("missing", "cardinality"), ("duplicate", "echo"), ("reordered", "echo"),
                            ("foreign", "echo"), ("width", "width"), ("false-digest", None)):
            label = f"mixed-{primitive}-{fault}"
            wrapper = output / f"{label}.provider.sh"
            args = [sys.executable, str(script), command[backend], str(candidate["request"]["job"]), stage, occurrence, fault]
            wrapper.write_text("#!/bin/sh\nexec " + shlex.join(args) + "\n", encoding="utf-8")
            wrapper.chmod(0o755)
            artifacts.append(identity(wrapper))
            altered = command.copy()
            altered[backend] = str(wrapper)
            observed, next_case = invoke(root, output, label, altered,
                                         [candidate["request"], continuation["request"]], launches, artifacts)
            compare_result(continuation, next_case)
            trace = observed["trace"]
            _strict_equal(observed["request"], candidate["request"], f"{label}.source")
            _strict_equal(trace[:target], true_trace[:target], f"{label}.preceding")
            _strict_equal(trace[target]["requests"], true_trace[target]["requests"], f"{label}.target")
            original = true_trace[target]["replies"]
            replies = trace[target]["replies"]
            require(original != replies, f"{label}: targeted reply was not changed")
            if code is not None:
                _strict_equal({key: observed.get(key) for key in ("status", "kind", "code")},
                              {"status": "refused", "kind": "association", "code": f"{primitive}-{code}"}, f"{label}.refusal")
                require(len(trace) == target + 1 and "block" not in observed and "next" not in observed,
                        f"{label}: failed checked layer performed dependent work or returned data")
            else:
                require(observed["status"] == "ok" and len(trace) == len(true_trace), f"{label}: exact echo did not pass association")
                _strict_equal(replies[1:], original[1:], f"{label}.siblings")
                _strict_equal({k: v for k, v in replies[0].items() if k != "digest"},
                              {k: v for k, v in original[0].items() if k != "digest"}, f"{label}.exact-echo")
                key = "transactionRoot" if primitive == "sha" else "authorizationRoot"
                require(observed[key] != candidate[key], f"{label}: false digest did not affect its root")
                _expect_refusal(lambda: compare_result(candidate, observed), label)
            results.append({"id": label, "kind": "checked-association" if code else "independent-comparison",
                            "targetBatch": target, "inputSha256": canonical_hash(candidate["request"]),
                            "observedSha256": canonical_hash(observed), "executions": 1})
    return results


def challenge_observations(expected: list[dict], observed: list[dict]) -> list[dict]:
    """Perturb genuine compared frames at the consumer, not at the producer."""
    reconcile(expected, observed)
    eight = next(i for i, row in enumerate(observed) if row["request"]["id"] == "mixed-count-8-repeated-v5")
    combined = next(i for i, row in enumerate(observed) if row["request"]["id"] == "mixed-parent-context-old")
    donor = observed[eight]["occurrences"][7]
    controls = []

    def reject(name, changed):
        reason = _expect_refusal(lambda: reconcile(expected, changed), name)
        controls.append({"id": name, "diagnostic": reason, "executions": 1})

    reject("mixed-omitted-case", observed[:eight] + observed[eight + 1:])
    reject("mixed-duplicate-case", [*observed[:eight], observed[eight + 1], *observed[eight + 1:]])
    for phase in ("blockAuthParent", "blockCommitment"):
        changed = deepcopy(observed[combined])
        changed["trace"] = [batch for batch in changed["trace"] if batch["requests"][0]["stage"] != phase]
        reject("mixed-omit-" + phase, [*observed[:combined], changed, *observed[combined + 1:]])
    changed = deepcopy(observed[eight])
    target = changed["occurrences"][5]
    changed["occurrences"][5] = {**donor, "ordinal": target["ordinal"], "span": target["span"]}
    changed["block"]["transactions"][5] = changed["block"]["transactions"][7]
    reject("mixed-coordinate-corrected-donor", [*observed[:eight], changed, *observed[eight + 1:]])
    for field in ("time", "transactions"):
        changed = deepcopy(observed[eight])
        if field == "time":
            changed["block"][field] += 1
        else:
            changed["block"][field][-1] = changed["block"][field][-2]
        reject(f"mixed-foreign-{field}", [*observed[:eight], changed, *observed[eight + 1:]])
    for rule in ("missing-terminator", "nonzero-terminator", "swapped-roots", "transaction-root"):
        changed = deepcopy(observed[combined])
        request = changed["trace"][-1]["requests"][0]
        reply = changed["trace"][-1]["replies"][0]
        parent, auth, zero = (request["input"][i:i + 64] for i in (0, 64, 128))
        value = {"missing-terminator": parent + auth, "nonzero-terminator": parent + auth + "01" * 32,
                 "swapped-roots": auth + parent + zero,
                 "transaction-root": parent + bytes.fromhex(changed["transactionRoot"])[::-1].hex() + zero}[rule]
        request["input"] = reply["input"] = value
        digest = hashlib.blake2b(bytes.fromhex(value), digest_size=32, person=b"ZcashBlockCommit").digest()
        reply["digest"] = digest.hex()
        changed["combined"] = digest[::-1].hex()
        reject(f"mixed-{rule}", [*observed[:combined], changed, *observed[combined + 1:]])
    return controls


def run(root: Path, output: Path, arguments) -> tuple[dict, list[dict], list[dict]]:
    from mixed_block_context import contexts
    from mixed_block_mutations import run as mutations

    partial: PartialQualification = arguments.partial_qualification
    launches, artifacts = [], partial.artifacts
    completed = partial.cases
    partial.report = lambda: {"completed": [row["id"] for row in completed], "launched": launches}
    worker = [arguments.mixed_probe, arguments.sha_backend, arguments.blake_backend]
    files = [*worker, arguments.mixed_native]
    command = [str(path.resolve(strict=True)) for path in worker]
    binding = bind_inputs(root, arguments.inputs, files, source=source_closure(root))
    binding_path = output / "bindings.json"
    _dump(binding_path, binding)
    artifacts.append(identity(binding_path))
    expected = _expected(fixtures.cases(), fixtures.native_overlap_cases(root))
    model = output / "original-byte-expectations.json"
    _dump(model, expected)
    artifacts.append(identity(model))
    requests = [row["request"] for row in expected]
    observed = invoke(root, output, "mixed-staged", command, requests, launches, artifacts)
    reconcile(expected, observed)
    rows = {row["request"]["id"]: row for row in observed}
    counts = _structural_obligations(rows)
    for want, got in zip(expected, observed, strict=True):
        completed.append({"id": got["request"]["id"], "inputSha256": canonical_hash(got["request"]),
                          "expectedSha256": canonical_hash(want), "observedSha256": canonical_hash(got),
                          "status": got["status"], "executions": 1})
    standalone = rows["mixed-native-zebra-test-842421"]
    native, = invoke(root, output, "mixed-native-overlap", [str(arguments.mixed_native.resolve(strict=True))],
                     [standalone["request"]], launches, artifacts)
    compare_native(standalone, native)
    counts["mixed-block-zebra"] = 1
    completed.append({"id": "mixed-native-overlap", "inputSha256": canonical_hash(standalone["request"]),
                      "nativeSha256": canonical_hash(native), "scope": "production projection and roots only", "executions": 1})
    transport = _exercise_transport(root, output, command, rows, launches, artifacts)
    completed.extend(transport)
    counts["mixed-block-transport"] = len(transport)
    challenges = challenge_observations(expected, observed)
    completed.extend(challenges)
    counts["mixed-block-omission-controls"] = len(challenges)
    tests, test_rows, test_artifacts = run_unittest_controls(root, output, gate=GATE,
        tests=("mixed_block_reference.py", "mixed_block_integrity.py"), family="mixed-block-omission-controls")
    counts.update(tests)
    completed.extend({"id": row["label"], **row} for row in test_rows)
    artifacts.extend(test_artifacts)
    context = contexts(root, output, arguments)
    context_ids = [row["id"] for row in context.cases]
    require(len(context_ids) == len(CONTEXT_CASES) and set(context_ids) == CONTEXT_CASES,
            "mixed-block contextual observation inventory differs")
    counts.update(context.families)
    completed.extend(context.cases)
    artifacts.extend(context.artifacts)
    launches.extend(context.launches)
    mutation_rows, mutation_artifacts = mutations(root, output / "mixed-mutations")
    mutation_ids = {row["id"] for row in mutation_rows}
    require(len(mutation_rows) == len(MUTATION_CASES) and mutation_ids == MUTATION_CASES
            and all(row["outcome"] == ("accepted" if row["id"] == "mixed-mutation-literals-positive"
                                       else "semantic-mismatch") for row in mutation_rows),
            "mixed-block compiled mutation inventory or result differs")
    counts["mixed-block-mutations"] = len(mutation_rows)
    completed.extend(mutation_rows)
    artifacts.extend(mutation_artifacts)
    require_current_bindings(binding, contract=read_contract(root / "requirements/current-contract.json")["digest"],
                             source=source_closure(root))
    require(set(counts) == FAMILIES and all(value > 0 for value in counts.values()), "mandatory mixed-block families missing")
    execution_log = output / "launches.json"
    _dump(execution_log, launches)
    artifacts.append(identity(execution_log))
    return dict(counts), completed, artifacts
