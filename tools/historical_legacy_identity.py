"""Qualification lane for supported historical transaction identity and Merkle roots."""
from __future__ import annotations

from copy import deepcopy
import json
import os
from pathlib import Path
import sys
from typing import Any

import legacy_identity_cases as fixed
from observations import identity
from qualification import require, run_process


GATE = "historical-legacy-identity"
TARGET = "historical_legacy_identity_probe"
SCOPE = ("Original supported V1/effective-V2/V3/V4 bytes and well-framed local representations through "
         "two single-SHA applications, ordered transaction Merkle reduction, and a header-root comparison. "
         "No proof verification, transaction/block admission, Equihash, PoW, ancestry, or consensus-acceptance claim.")
SOURCE_LOCATORS = {
    "identity": ["src/primitives/transaction.cpp:CTransaction::UpdateHash", "src/hash.h:CHash256",
                 "src/hash.h:SerializeHash"],
    "historicalMerkle": ["src/primitives/block.cpp:CBlock::BuildMerkleTree"],
    "zebraMerkle": ["zebra-chain/src/block/merkle.rs:impl FromIterator<transaction::Hash> for Root"],
}
FAMILIES = {
    "original-supported-block", "synthetic-supported-representations", "synthetic-header-only",
    "synthetic-transaction-ordering", "synthetic-mutation-shape", "single-sha-primitives",
    "lean-complete-traces", "native-build-merkle-tree", "zebra-root-reduction", "tree-algorithm-vectors",
    "comparison-controls", "transport-controls",
}

Json = dict[str, Any]


def _dump(path: Path, value: object) -> None:
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, sort_keys=True, separators=(",", ":"))
        stream.write("\n")


def _exact(actual: object, expected: object) -> bool:
    # Python otherwise equates JSON true with 1 and integer 1 with 1.0.
    return json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True)


def _parsed(path: Path, label: str) -> Json:
    try:
        value = json.loads(path.read_bytes())
    except (OSError, json.JSONDecodeError) as error:
        raise ValueError(f"{label}: stdout is not one JSON object: {error}") from error
    require(isinstance(value, dict), f"{label}: stdout JSON is not an object")
    return value


def _command_artifacts(commands: list[Json]) -> list[Json]:
    return [command[key] for command in commands for key in ("stdin", "stdout", "stderr") if key in command]


def _run_json(root: Path, output: Path, label: str, argv: list[str], value: Json,
              commands: list[Json], artifacts: list[Json], *, timeout: int = 60,
              env: dict[str, str] | None = None) -> Json:
    request = output / f"{label}.request.json"
    _dump(request, value)
    _, stdout, _ = run_process(root, output, label, argv, commands, timeout=timeout, stdin=request, env=env)
    response = _parsed(Path(stdout), label)
    parsed = output / f"{label}.parsed.json"
    _dump(parsed, response)
    artifacts.append(identity(parsed))
    return response


def _hash_field(value: bytes) -> Json:
    require(len(value) == 32, "native Hash32 expectation requires 32 bytes")
    return {"wireHex": value.hex(), "bytes": 32, "displayHex": value[::-1].hex()}


def _expected_block(job: int, case: Json) -> Json:
    return {"status": "ok", "trace": fixed.trace(job, case["transactions"]), "result": case["expected"]}


def _expected_tree(case: Json) -> Json:
    expected = case["expected"]
    return {"rootWire": expected["root"]["wireHex"], "rootDisplay": expected["root"]["displayHex"],
            "mutated": expected["mutated"], "duplicateIds": expected["duplicateIds"]}


def _native_expected(case: Json) -> Json:
    expected = case["expected"]
    leaves = case["leaves"]
    return {
        "sourcePin": fixed.ZCASHD_PIN,
        "sourceLocator": "src/primitives/block.cpp:CBlock::BuildMerkleTree",
        "transactionHashLocator": "src/primitives/transaction.cpp:CTransaction::UpdateHash",
        "transactionHashSerializerLocator": "src/hash.h:SerializeHash",
        "transactions": [{"index": index, "serialized": {"wireHex": transaction.hex(), "bytes": len(transaction)},
                          "id": _hash_field(leaf)}
                         for index, (transaction, leaf) in enumerate(zip(case["transactions"], leaves, strict=True))],
        "claimedRoot": _hash_field(bytes.fromhex(expected["claimedRootWire"])),
        "computedRoot": _hash_field(bytes.fromhex(expected["rootWire"])),
        "matchesClaimedRoot": expected["matchesHeader"], "mutated": expected["mutated"],
        "duplicateIds": expected["duplicateIds"], "duplicateIdsDefinition": "any repeated transaction GetHash() value",
    }


def _zebra_expected(leaves: list[bytes]) -> Json:
    expected = fixed._tree(leaves)
    return {"schemaVersion": 1, "sourcePin": fixed.ZEBRA_PIN,
            "sourceLocator": "zebra-chain/src/block/merkle.rs:impl FromIterator<transaction::Hash> for Root",
            "leafCount": len(leaves),
            "root": {"wireHex": expected["root"]["wireHex"], "displayHex": expected["root"]["displayHex"]}}


def _lean_block_request(case: Json, job: int) -> Json:
    prefix = case["inputPrefix"]
    raw = case["raw"]
    if prefix:
        backing = prefix + raw + b"\xee"
        return {"job": job, "kind": "block", "bytes": backing.hex(), "start": len(prefix),
                "limit": len(prefix) + len(raw)}
    return {"job": job, "kind": "block", "bytes": raw.hex()}


def _native_observations(root: Path, output: Path, cases: list[Json], assets: Path, commands: list[Json],
                         artifacts: list[Json]) -> list[Json]:
    profile = root / fixed.PROFILE
    native = assets / "bin/historical-era-legacy"
    request = output / "native-transaction-merkle-requests.jsonl"
    with request.open("x", encoding="utf-8") as stream:
        for item in ({"command": "hello"},
                     *({"command": "project", "rawBlock": case["raw"].hex(), "observeTransactionMerkle": True}
                       for case in cases),
                     {"command": "close"}):
            stream.write(json.dumps({"schemaVersion": 2, **item}, separators=(",", ":")) + "\n")
    _, stdout, _ = run_process(root, output, "pinned-zcashd-transaction-merkle",
                               [str(native), "primitives", "--profile", str(profile),
                                "--params", str(assets / "parameters")], commands, timeout=120, stdin=request)
    responses = [json.loads(line) for line in Path(stdout).read_text(encoding="utf-8").splitlines()]
    require(len(responses) == len(cases) + 2, "native transaction-Merkle response count differs")
    hello, *observed, close = responses
    require([item.get("outcome") for item in responses] == ["ok", *("ok" for _ in cases), "closed"],
            "native transaction-Merkle request did not complete cleanly")
    require(hello["sourcePin"] == fixed.ZCASHD_PIN and close["schemaVersion"] == 2,
            "native transaction-Merkle authority differs")
    parsed = output / "native-transaction-merkle-parsed.json"
    _dump(parsed, {"hello": hello, "observations": observed, "close": close})
    artifacts.extend((identity(request), identity(parsed)))
    compared = []
    for case, response in zip(cases, observed, strict=True):
        actual = response.get("transactionMerkle")
        expected = _native_expected(case)
        require(_exact(actual, expected),
                f"{case['id']}: pinned BuildMerkleTree observation differs from independent bytes/hash/tree expectation")
        compared.append({"case": case["id"], "transactionMerkle": actual, "expected": expected})
    return compared


def _zebra_observations(root: Path, output: Path, executable: Path, vectors: list[tuple[str, list[bytes]]],
                        commands: list[Json], artifacts: list[Json]) -> list[Json]:
    compared = []
    for index, (name, leaves) in enumerate(vectors):
        require(leaves, f"{name}: Zebra helper is intentionally not called for an empty tree")
        request = {"schemaVersion": 1, "ids": [item.hex() for item in leaves]}
        actual = _run_json(root, output, f"zebra-merkle-{index:02d}", [str(executable)], request,
                           commands, artifacts)
        expected = _zebra_expected(leaves)
        require(_exact(actual, expected), f"{name}: actual pinned Zebra root differs from independent ordered reduction")
        compared.append({"case": name, "observation": actual, "expected": expected,
                         "duplicateIds": fixed._tree(leaves)["duplicateIds"],
                         "duplicateDisposition": "Independent duplicate-ID predicate; Zebra helper performs root reduction only."})
    return compared


def _replace_hex(value: str) -> str:
    require(value, "cannot alter an empty hexadecimal field")
    return ("0" if value[0] != "0" else "1") + value[1:]


def _comparison_controls(block_actual: Json, block_case: Json, native: Json) -> list[Json]:
    """Named oracle/trace substitutions that must fail exact comparison."""
    controls: list[Json] = []
    expected = _expected_block(block_actual["trace"][0]["requests"][0]["job"], block_case)

    def altered(name: str, mutate) -> None:
        candidate = deepcopy(block_actual)
        mutate(candidate)
        require(not _exact(candidate, block_actual), f"{name}: control did not alter the complete Lean JSON")
        require(not _exact(candidate, expected), f"{name}: altered comparison unexpectedly agreed")
        controls.append({"id": name, "outcome": "comparisonMismatch", "candidate": candidate})

    result = block_actual["result"]
    altered("altered-leaf-id", lambda item: item["result"]["transactions"][0].__setitem__(
        "idWire", _replace_hex(item["result"]["transactions"][0]["idWire"])))
    altered("altered-first-digest", lambda item: item["trace"][0]["replies"][0].__setitem__(
        "digest", _replace_hex(item["trace"][0]["replies"][0]["digest"])))
    if len(block_actual["trace"]) >= 4:
        altered("altered-parent-input", lambda item: item["trace"][2]["requests"][0].__setitem__(
            "input", _replace_hex(item["trace"][2]["requests"][0]["input"])))
        altered("altered-parent-digest", lambda item: item["trace"][3]["replies"][0].__setitem__(
            "digest", _replace_hex(item["trace"][3]["replies"][0]["digest"])))
    altered("altered-root", lambda item: item["result"].__setitem__("rootWire", _replace_hex(item["result"]["rootWire"])))
    altered("altered-mutation", lambda item: item["result"].__setitem__("mutated", not item["result"]["mutated"]))
    altered("altered-header-match", lambda item: item["result"].__setitem__(
        "matchesHeader", not item["result"]["matchesHeader"]))
    if len(result["transactions"]) > 1:
        def reorder(item: Json) -> None:
            item["result"]["transactions"][0], item["result"]["transactions"][1] = (
                item["result"]["transactions"][1], item["result"]["transactions"][0])
        altered("altered-occurrence-order", reorder)

    transaction = block_case["transactions"][0]
    single_hash = fixed.single(transaction).hex()
    reversed_first = fixed.single(fixed.single(transaction)[::-1]).hex()
    textual_first = fixed.single(fixed.single(transaction).hex().encode("ascii")).hex()
    wrong_slice = fixed.double(transaction[1:]).hex()
    # The mixed comparison fixture has both complete V4 authorization shapes.
    for name, index, width in (("omitted-binding-tail", 3, 64), ("omitted-joinsplit-tail", 4, 96)):
        omitted = fixed.double(block_case["transactions"][index][:-width]).hex()
        require(omitted != result["transactions"][index]["idWire"], f"{name}: concrete discriminator collided")
        altered(name, lambda item, position=index, digest=omitted:
                item["result"]["transactions"][position].__setitem__("idWire", digest))
    for name, value in (("single-sha-substitution", single_hash), ("reversed-first-digest", reversed_first),
                        ("textual-first-digest", textual_first), ("wrong-transaction-slice", wrong_slice),
                        ("supplied-native-id-substitution", native["transactions"][1]["id"]["wireHex"])):
        require(value != result["transactions"][0]["idWire"], f"{name}: concrete discriminator unexpectedly collided")
        altered(name, lambda item, replacement=value: item["result"]["transactions"][0].__setitem__(
            "idWire", replacement))
    reversed_leaves = [leaf[::-1] for leaf in block_case["leaves"]]
    if len(reversed_leaves) > 1:
        wrong_root = fixed._tree(reversed_leaves)["root"]["wireHex"]
        require(wrong_root != result["rootWire"], "parent-byte-order: concrete discriminator unexpectedly collided")
        altered("parent-byte-order", lambda item: item["result"].__setitem__("rootWire", wrong_root))
    return controls


def _wrapper(path: Path, backend: Path) -> None:
    """One temporary transport wrapper around the real narrow backend."""
    script = f'''#!{sys.executable}
import json
import os
import subprocess
import sys
BACKEND = {str(backend.resolve(strict=True))!r}
MODE = os.environ["ZPOON_SHA_FAULT"]
payload = sys.stdin.buffer.read()
completed = subprocess.run([BACKEND], input=payload, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
sys.stderr.buffer.write(completed.stderr)
if completed.returncode:
    sys.stdout.buffer.write(completed.stdout)
    raise SystemExit(completed.returncode)
if MODE == "malformed-json":
    sys.stdout.buffer.write(b"{{")
    raise SystemExit(0)
if MODE == "backend-failure":
    raise SystemExit(75)
rows = json.loads(completed.stdout)
if MODE == "omission":
    del rows[-1]
elif MODE == "duplicate":
    rows[-1] = dict(rows[0])
elif MODE == "unexpected":
    rows.append(dict(rows[0], index=len(rows)))
elif MODE == "association":
    rows[0]["input"] = rows[1]["input"]
elif MODE == "stage":
    rows[0]["stage"] = "transactions:second"
elif MODE == "stale-job":
    rows[0]["job"] += 1
elif MODE == "digest-width":
    rows[0]["digest"] = "00"
elif MODE == "false-digest":
    if rows[0]["stage"] == "transactions:first":
        rows[0]["digest"] = "00" * 32
else:
    raise RuntimeError("unknown fault mode")
sys.stdout.write(json.dumps(rows, separators=(",", ":")))
'''
    path.write_text(script, encoding="utf-8")
    path.chmod(0o700)


def _transport_controls(root: Path, output: Path, worker: Path, backend: Path, case: Json,
                        commands: list[Json], artifacts: list[Json]) -> list[Json]:
    expectations = {
        "omission": ("wrongCardinality", "protocol"), "duplicate": ("requestMismatch", "protocol"),
        "association": ("requestMismatch", "protocol"), "stage": ("requestMismatch", "protocol"),
        "stale-job": ("requestMismatch", "protocol"), "digest-width": ("digestWidth", "protocol"),
        "malformed-json": ("malformedReply", "protocol"),
        "unexpected": ("wrongCardinality", "protocol"), "backend-failure": ("processFailure", "backend"),
    }
    controls = []
    wrapper = output / "sha-backend-fault.py"
    _wrapper(wrapper, backend)
    artifacts.append(identity(wrapper, executable=True))
    for index, (mode, (code, kind)) in enumerate(expectations.items()):
        environment = {**os.environ, "ZPOON_SHA_FAULT": mode}
        actual = _run_json(root, output, f"transport-{mode}", [str(worker), str(wrapper)],
                           _lean_block_request(case, 900 + index), commands, artifacts, env=environment)
        commands[-1].update(faultWrapper=identity(wrapper, executable=True), trueBackend=identity(backend, executable=True),
                            faultMode=mode)
        require(actual.get("status") == "refused" and actual.get("kind") == kind and actual.get("code") == code,
                f"transport {mode}: expected {kind}/{code}, got {actual}")
        require(isinstance(actual.get("trace"), list), f"transport {mode}: refusal omitted parsed trace")
        controls.append({"id": mode, "kind": kind, "code": code, "result": actual})
    too_large = {**_lean_block_request(case, 0), "job": 2 ** 64}
    prefix = case["raw"][:case["headerSpan"][1]] + b"\x01"
    # A wrong group reaches wire dispatch; a genuine V6 reaches the identity
    # domain check. Neither may submit a hash request.
    unsupported = (prefix + bytes.fromhex("0600008099b684d800ff")).hex()
    v6 = (prefix + bytes.fromhex("0600008098b684d8e31746371900000004030201000000000000")).hex()
    for name, request, kind, code in (
        ("job-limit", too_large, "resource", "jobLimit"),
        ("unsupported-representation", {"kind": "block", "job": 999, "bytes": unsupported}, "wire", "unsupported"),
        ("v6-not-pre-v5-identity", {"kind": "block", "job": 1000, "bytes": v6}, "identity", "unsupportedIdentity"),
    ):
        actual = _run_json(root, output, f"transport-{name}", [str(worker), str(backend)],
                           request, commands, artifacts)
        expected = {"status": "refused", "kind": kind, "code": code, "trace": []}
        require(_exact(actual, expected), f"{name}: did not refuse before asking for a hash")
        controls.append({"id": name, "kind": kind, "code": code, "result": actual})
    return controls


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[Json]:
    return fixed.input_identities(root, assets, archives)


def run(root: Path, output: Path, arguments) -> tuple[dict, list, list]:
    assets, archives = arguments.inputs, arguments.source_archives
    worker, sha_backend, zebra_merkle = Path(arguments.worker), Path(arguments.sha_backend), Path(arguments.zebra_merkle)
    native = assets / "bin/historical-era-legacy"
    frozen = input_identities(root, assets, archives)
    worker_id = identity(worker, executable=True)
    backend_id = identity(sha_backend, executable=True)
    zebra_id = identity(zebra_merkle, executable=True)
    native_id = identity(native, executable=True)
    block_cases = fixed.originals_and_synthetics(root)
    original_cases = block_cases[:7]
    trees = fixed.tree_cases(original_cases)
    primitives = fixed.primitive_cases()
    commands: list[Json] = []
    artifacts: list[Json] = []
    families = {name: 0 for name in FAMILIES}
    lean_compared: list[Json] = []

    for job, case in enumerate(block_cases):
        actual = _run_json(root, output, f"lean-block-{job:02d}", [str(worker), str(sha_backend)],
                           _lean_block_request(case, job), commands, artifacts, timeout=120)
        expected = _expected_block(job, case)
        require(_exact(actual, expected), f"{case['id']}: complete Lean block JSON or hash transcript differs from independent oracle")
        families[case["family"]] += 1
        families["lean-complete-traces"] += 1
        lean_compared.append({"case": case["id"], "actual": actual, "expected": expected})

    for index, case in enumerate(primitives):
        job = 200 + index
        requests = [{"job": job, "stage": "primitive", "index": number, "input": message.hex()}
                    for number, message in enumerate(case["messages"])]
        replies = [{**request, "digest": digest} for request, digest in zip(requests, case["expected"], strict=True)]
        actual = _run_json(root, output, f"lean-primitive-{index:02d}", [str(worker), str(sha_backend)],
                           {"job": job, "kind": "single", "messages": [message.hex() for message in case["messages"]]},
                           commands, artifacts)
        expected = {"status": "ok", "trace": [{"requests": requests, "replies": replies}],
                    "result": {"digests": case["expected"]}}
        require(_exact(actual, expected), f"{case['id']}: single-SHA backend output or primitive trace differs from hashlib")
        families["single-sha-primitives"] += len(case["messages"])
        lean_compared.append({"case": case["id"], "actual": actual, "expected": expected})

    for index, case in enumerate(trees):
        job = 400 + index
        actual = _run_json(root, output, f"lean-tree-{index:02d}", [str(worker), str(sha_backend)],
                           {"job": job, "kind": "tree", "leaves": [leaf.hex() for leaf in case["leaves"]]},
                           commands, artifacts)
        expected = {"status": "ok", "trace": fixed.tree_trace(job, case["leaves"]), "result": _expected_tree(case)}
        require(_exact(actual, expected), f"{case['id']}: complete Lean tree JSON differs from independent ordered reduction")
        families["tree-algorithm-vectors"] += 1
        lean_compared.append({"case": case["id"], "actual": actual, "expected": expected})

    native_compared = _native_observations(root, output, block_cases, assets, commands, artifacts)
    families["native-build-merkle-tree"] += len(native_compared)
    zebra_vectors = [(case["id"], case["leaves"]) for case in block_cases if case["leaves"]]
    zebra_vectors.extend((case["id"], case["leaves"]) for case in trees if case["leaves"])
    zebra_compared = _zebra_observations(root, output, zebra_merkle, zebra_vectors, commands, artifacts)
    families["zebra-root-reduction"] += len(zebra_compared)

    multi = next(item for item in lean_compared if item["case"] == "synthetic-representations")
    multi_case = next(item for item in block_cases if item["id"] == "synthetic-representations")
    substituted = next(item for item in native_compared if item["case"] == multi_case["id"])
    controls = _comparison_controls(multi["actual"], multi_case, substituted["transactionMerkle"])
    required_controls = {"altered-leaf-id", "altered-first-digest", "altered-parent-input", "altered-parent-digest",
                         "altered-root", "altered-mutation", "altered-occurrence-order", "altered-header-match",
                         "single-sha-substitution", "reversed-first-digest", "textual-first-digest", "omitted-binding-tail",
                         "omitted-joinsplit-tail", "wrong-transaction-slice", "parent-byte-order", "supplied-native-id-substitution"}
    require(required_controls <= {item["id"] for item in controls}, "a required named comparison control is absent")
    transport_case = next(item for item in block_cases if item["id"] == "mainnet-347499")
    transport = _transport_controls(root, output, worker, sha_backend, transport_case, commands, artifacts)
    families["transport-controls"] += len(transport)
    wrapper = output / "sha-backend-fault.py"
    wrong_sha = _run_json(root, output, "false-digest-oracle", [str(worker), str(wrapper)],
                          _lean_block_request(multi_case, 998), commands, artifacts,
                          env={**os.environ, "ZPOON_SHA_FAULT": "false-digest"})
    require(wrong_sha.get("status") == "ok" and not _exact(wrong_sha, _expected_block(998, multi_case)),
            "well-formed wrong SHA reply must be distinguished by the independent oracle, not the transport")
    commands[-1].update(faultWrapper=identity(wrapper, executable=True), trueBackend=backend_id, faultMode="false-digest")
    controls.append({"id": "well-formed-wrong-sha", "outcome": "comparisonMismatch", "candidate": wrong_sha})
    families["comparison-controls"] += len(controls)

    for pinned in (*frozen, worker_id, backend_id, zebra_id, native_id):
        require(identity(Path(pinned["path"])) == pinned, "an input, executable, or dependency changed while executing")
    comparison = output / "historical-legacy-identity-comparison.json"
    _dump(comparison, {
        "schemaVersion": 1, "gate": GATE, "scope": SCOPE, "sourcePins": {"zcashd": fixed.ZCASHD_PIN,
        "zebra": fixed.ZEBRA_PIN}, "sourceLocators": SOURCE_LOCATORS, "boundInputs": frozen,
        "executables": [worker_id, backend_id, zebra_id, native_id], "originals": [case["provenance"] for case in original_cases],
        "synthetics": [{"id": case["id"], "provenance": case["provenance"]} for case in block_cases[7:]],
        "lean": lean_compared, "native": native_compared, "zebra": zebra_compared,
        "comparisonControls": controls, "transportControls": transport,
        "counts": {"originalBlocks": len(original_cases), "originalTransactions": sum(len(case["transactions"]) for case in original_cases),
                   "syntheticBlocks": len(block_cases) - len(original_cases), "abstractTreeVectors": len(trees),
                   "originalBytes": sum(len(case["raw"]) for case in original_cases),
                   "primitiveMessages": sum(len(case["messages"]) for case in primitives),
                   "logicalHashRequests": sum(len(group["requests"]) for row in lean_compared for group in row["actual"]["trace"]),
                   "backendCalls": sum(len(row["actual"]["trace"]) for row in lean_compared),
                   "transportLogicalRequests": sum(len(group["requests"]) for row in transport for group in row["result"]["trace"]
                                                if isinstance(group.get("requests"), list)),
                   "transportBackendCalls": sum(len(row["result"]["trace"]) for row in transport),
                   "nativeObservations": len(native_compared), "zebraObservations": len(zebra_compared)},
        "nativeDisposition": "Project-stage BuildMerkleTree observation only; no header job, PoW, Equihash, proof verification, or admission ran.",
        "zebraDisposition": "Actual nonempty Root::from_iter reduction only. Duplicate IDs are recorded independently and no Zebra policy verdict is claimed.",
    })
    artifacts.append(identity(comparison))
    for command in commands:
        command["executions"] = 1
    return families, commands, [*artifacts, *_command_artifacts(commands)]
