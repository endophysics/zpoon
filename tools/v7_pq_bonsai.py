"""Independent ZIP-274 verifier and pinned upstream vector qualification.

This implementation uses Python's hashlib, not the native crate. The upstream KAT
contains signer-derived intermediate expectations; both implementations use BLAKE2.
"""
import hashlib
import json
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path

REVISION = "a501c23f777b02e37f31af8c46231b5f0ce5f46f"


def _address(layer, tree, kind, a=0, b=0, c=0):
    return struct.pack(">BQBIII", layer, tree, kind, a, b, c)


def inspect(key: bytes, message: bytes, context: bytes, signature: bytes, _calls=None, _wrong_tree_output=False, _fault=None):
    def address(layer, tree, kind, a=0, b=0, c=0):
        result = _address(layer, tree, kind, a, b, c)
        if _fault == "little-endian-tree":
            result = result[:1] + tree.to_bytes(8, "little") + result[9:]
        return result

    def hashing(kind, data, person=b"", tree=False):
        size = 8 if kind == "s" else 16
        person = person.ljust(size, b"\0")
        size_out = 20 if tree and _wrong_tree_output else (32 if kind == "s" else 64)
        digest = (hashlib.blake2s if kind == "s" else hashlib.blake2b)(data, person=person, digest_size=size_out).digest()
        if _calls is not None:
            _calls.append((person, data, digest))
        return digest

    trace = {"accepted": False, "stage": "width"}
    if len(key) != 40 or len(signature) != 7812 or len(context) > 255:
        return trace
    seed, expected = key[:20], key[20:]
    prefix = bytes((0, len(context))) + context + message
    inner = hashing("b", signature[:20] + key + prefix, b"ZPQMSGv1")
    digest = hashing("b", signature[:20] + seed + inner, b"ZPQDGSv1" if _fault != "wrong-personalization" else b"ZPQMSGv1")
    digest_bits = digest if _fault != "little-endian-bits" else bytes(int(f"{byte:08b}"[::-1], 2) for byte in digest)
    bits = int.from_bytes(digest_bits, "big") >> 300
    index = bits & 0xffffffff
    leaves = [(bits >> (32 + (17 - i) * 10)) & 1023 for i in range(18)]
    trace.update(prefix=prefix.hex(), inner=inner.hex(), digest=digest.hex(),
                 fors_leaves=leaves, hypertree_index=index, fors_roots=[], layers=[])
    def short(address, data):
        return hashing("s", seed + bytes(44) + address + data, tree=True)[:20]
    def long(address, data):
        return hashing("b", seed + bytes(108) + address + data, tree=True)[:20]
    tree, leaf = divmod(index, 256)
    at = 20
    roots = []
    for number, selected in enumerate(leaves):
        position = selected if _fault == "fors-local-offset" else number * 1024 + selected
        node = short(address(0, tree, 3, leaf, 0, position), signature[at:at+20])
        at += 20
        for height in range(1, 11):
            sibling = signature[at:at+20]
            at += 20
            pair = sibling + node if (position & 1) != (_fault == "fors-reversed-branch") else node + sibling
            position >>= 1
            node = short(address(0, tree, 3, leaf, height, position), pair)
        roots.append(node)
    trace["fors_roots"] = [x.hex() for x in roots]
    node = long(address(0, tree, 4, leaf), b"".join(roots))
    trace["fors_public_key"] = node.hex()
    for layer, height in enumerate((16, 8, 8) if _fault == "wrong-layer-order" else (8, 8, 16)):
        tree, leaf = divmod(index, 1 << height)
        counter = signature[at:at+4]
        at += 4
        digit_hash = hashing("s", seed + address(layer, tree, 0, leaf) + node + (counter[::-1] if _fault == "little-endian-counter" else counter),
                             b"ZPQWOTv1")
        digit_bits = int.from_bytes(digit_hash[:20], "big")
        digits = [(digit_bits >> (3 * (52 - i))) & 7 for i in range(53)]
        layer_trace = {"layer": layer, "tree": tree, "leaf": leaf,
                       "counter": int.from_bytes(counter, "big"), "digit_hash": digit_hash.hex(),
                       "leading": digit_bits >> 159, "digits": digits, "sum": sum(digits)}
        trace["layers"].append(layer_trace)
        if layer_trace["leading"] or sum(digits) != 232:
            trace["stage"] = f"digits-{layer}"
            return trace
        ends = []
        for chain, digit in enumerate(digits):
            value = signature[at:at+20]
            at += 20
            for step in range(digit, 7):
                value = short(address(layer, tree, 0, leaf, chain, step), value)
            ends.append(value)
        layer_trace["chain_ends"] = [x.hex() for x in ends]
        node = long(address(layer, tree, 1, leaf), b"".join(ends))
        layer_trace["wots_public_key"] = node.hex()
        for level in range(1, height + 1):
            sibling = signature[at:at+20]
            at += 20
            pair = sibling + node if leaf & 1 else node + sibling
            leaf >>= 1
            node = short(address(layer, tree, 2, 0, level, leaf), pair)
        layer_trace["root"] = node.hex()
        index = tree
    if _fault == "wrong-final-root":
        expected = bytes([expected[0] ^ 1]) + expected[1:]
    trace.update(stage="root", root=node.hex(), accepted=node == expected and at == len(signature))
    return trace


def verify(key: bytes, message: bytes, context: bytes, signature: bytes) -> bool:
    return inspect(key, message, context, signature)["accepted"]


def hash_calls(key: bytes, message: bytes, context: bytes, signature: bytes):
    calls = []
    result = inspect(key, message, context, signature, calls)
    if not result["accepted"]:
        raise ValueError(f"signature did not verify at {result['stage']}")
    return list(dict.fromkeys(calls))


def _controls(cases):
    by_name = {c["name"]: c for c in cases}
    high = by_name["custody-high-position"]
    values = [bytes.fromhex(high[k]) for k in ("public_key", "message", "context", "signature")]
    valid = inspect(*values)
    if not valid["accepted"] or not (valid["hypertree_index"] & 0xFE008080):
        raise ValueError("custody vector does not distinguish regular signer mask")
    if inspect(*values, _wrong_tree_output=True)["accepted"]:
        raise ValueError("wrong full-hash output length mutation survived")
    nonminimal = by_name["second-counter-in-layer-0"]
    other = inspect(*(bytes.fromhex(nonminimal[k]) for k in ("public_key", "message", "context", "signature")))
    if not other["accepted"]:
        raise ValueError("nonminimal counter vector rejected")
    layer = other["layers"][0]
    seed = bytes.fromhex(nonminimal["public_key"])[:20]
    signed = bytes.fromhex(other["fors_public_key"])
    earlier = None
    for counter in range(layer["counter"]):
        data = seed + _address(0, layer["tree"], 0, layer["leaf"]) + signed + counter.to_bytes(4, "big")
        digest = hashlib.blake2s(data, person=b"ZPQWOTv1").digest()
        bits = int.from_bytes(digest[:20], "big")
        digits = [(bits >> (3 * (52 - i))) & 7 for i in range(53)]
        if bits >> 159 == 0 and sum(digits) == 232:
            earlier = {"counter": counter, "digit_hash": digest.hex(), "digits": digits}
            break
    if earlier is None:
        raise ValueError("nonminimal counter has no earlier qualifying counter")
    wrong_output = inspect(*values, _wrong_tree_output=True)
    controls = [
        {"id": "regular-mask-restriction", "family": "bonsai-model-mutation", "outcome": "killed",
         "vector": high["name"], "position": valid["hypertree_index"], "stage": "profile-mask"},
        {"id": "configured-20-byte-tree-hashes", "family": "bonsai-model-mutation", "outcome": "killed",
         "vector": high["name"], "stage": wrong_output["stage"], "trace": wrong_output},
        {"id": "nonminimal-counter-accepted", "family": "bonsai-profile", "outcome": "accepted",
         "vector": nonminimal["name"], "counter": other["layers"][0]["counter"], "stage": other["stage"],
         "earlier_qualifying": earlier},
    ]
    for fault in ("little-endian-tree", "little-endian-counter", "fors-local-offset", "fors-reversed-branch",
                  "little-endian-bits", "wrong-personalization", "wrong-layer-order", "wrong-final-root"):
        mutated = inspect(*values, _fault=fault)
        if mutated["accepted"]:
            raise ValueError(f"mutation survived: {fault}")
        controls.append({"id": fault, "family": "bonsai-model-mutation", "outcome": "killed",
                         "vector": high["name"], "stage": mutated["stage"], "trace": mutated})
    return controls


def _challenge_requests(cases):
    case = next(c for c in cases if c["name"] == "32-byte-message-with-context")
    key, message, context, signature = (bytes.fromhex(case[x]) for x in ("public_key", "message", "context", "signature"))
    swapped = bytearray(signature)
    swapped[3984:4004], swapped[5044:5064] = signature[5044:5064], signature[3984:4004]
    substituted = key[:20] + bytes([key[20] ^ 1]) + key[21:]
    variants = [
        ("double-prefix", key, bytes([0, len(context)]) + context + message, context, signature),
        ("context-256", key, message, bytes(256), signature),
        ("chain-path-swap", key, message, context, bytes(swapped)),
        ("final-root-substitution", substituted, message, context, signature),
    ]
    return [dict(operation="verify", binding={"challenge": name}, key=k.hex(), message=m.hex(),
                 context=c.hex(), signature=s.hex()) for name, k, m, c, s in variants]


def _sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def qualify(root: Path, output: Path, native: Path, upstream: Path):
    """Check every upstream KAT and legacy binary vector; persist deterministic evidence."""
    root, output, native, upstream = map(Path, (root, output, native, upstream))
    revision = subprocess.check_output(["git", "-C", str(upstream), "rev-parse", "HEAD"], text=True).strip()
    if revision != REVISION:
        raise ValueError(f"incorrect upstream revision: {revision}")
    vectors = upstream / "vectors"
    # Check every consumed upstream file against the pinned Git object, not just
    # mutable checksum files in the checkout.
    files = [upstream / "Cargo.toml", upstream / "LICENSE", upstream / "README.md", upstream / "vectors" / "SHA256SUMS",
             upstream / "vectors" / "kat.json", upstream / "vectors" / "pk.bin"]
    files += sorted((upstream / "src").rglob("*.rs"))
    files += sorted((upstream / "examples").rglob("*.rs"))
    files += [vectors / f"{i}.{ext}" for i in range(130, 140) for ext in ("msg", "sig")]
    for path in files:
        relative = path.relative_to(upstream).as_posix()
        expected_blob = subprocess.check_output(
            ["git", "-C", str(upstream), "rev-parse", f"{REVISION}:{relative}"], text=True).strip()
        actual_blob = subprocess.check_output(["git", "hash-object", str(path)], text=True).strip()
        if actual_blob != expected_blob:
            raise ValueError(f"upstream source differs from pinned revision: {relative}")
    vendor = root / "crates" / "bonsai-native" / "vendor" / "bonsai"
    for path in [p for p in files if p.is_relative_to(upstream / "src") or p.is_relative_to(upstream / "examples")] + [upstream / "Cargo.toml", upstream / "LICENSE", upstream / "README.md"]:
        if _sha(path) != _sha(vendor / path.relative_to(upstream)):
            raise ValueError(f"vendored source differs: {path.name}")
    sums = {}
    for row in (vectors / "SHA256SUMS").read_text().splitlines():
        digest, name = row.split(maxsplit=1)
        name = name.lstrip("*")
        if _sha(vectors / name) != digest:
            raise ValueError(f"upstream vector checksum mismatch: {name}")
        sums[name] = digest
    kat = json.loads((vectors / "kat.json").read_text())
    if kat["scheme"] != "ZPQ-B2SB-160" or (kat["public_key_bytes"], kat["signature_bytes"]) != (40, 7812):
        raise ValueError("unexpected parameter set")
    cases = list(kat["cases"])
    for i in range(130, 140):
        cases.append(dict(name=f"binary-{i}", valid=True, public_key=(vectors / "pk.bin").read_bytes().hex(),
                          message=(vectors / f"{i}.msg").read_bytes().hex(), context="",
                          signature=(vectors / f"{i}.sig").read_bytes().hex()))
    requests = [dict(operation="verify", binding={"vector": c["name"]}, key=c["public_key"],
                     message=c["message"], context=c["context"], signature=c["signature"]) for c in cases]
    payload = "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in requests)
    process = subprocess.run([str(native)], input=payload, text=True, capture_output=True, check=True)
    replies = [json.loads(line) for line in process.stdout.splitlines()]
    if len(replies) != len(requests):
        raise ValueError("native reply cardinality mismatch")
    import v7_pq_bonsai_instrument as instrument
    temporary = tempfile.TemporaryDirectory(prefix="bonsai-qualification-")
    instrumented, instrumentation = instrument.build(root, Path(temporary.name) / "overlay")
    rows, evidence = [], []
    for case, request, reply in zip(cases, requests, replies):
        expected_calls = []
        trace = inspect(*(bytes.fromhex(case[x]) for x in ("public_key", "message", "context", "signature")), expected_calls)
        instrument_reply, native_calls = instrument.capture(instrumented, request)
        if instrument_reply != reply:
            raise ValueError(f"instrumented verdict differs: {case['name']}")
        instrument.compare(expected_calls, native_calls)
        if reply != {"request": request, "accepted": case["valid"]} or trace["accepted"] != case["valid"]:
            raise ValueError(f"vector disagreement: {case['name']}")
        if "fors_leaves" in case:
            comparisons = {"fors_leaves": trace["fors_leaves"], "hypertree_index": trace["hypertree_index"],
                           "fors_public_key": trace["fors_public_key"],
                           "layer_roots": [x["root"] for x in trace["layers"]],
                           "one_time_counters": [x["counter"] for x in trace["layers"]]}
            if any(case[k] != v for k, v in comparisons.items()):
                raise ValueError(f"intermediate disagreement: {case['name']}")
        rows.append((case["name"], "bonsai-kat", "accepted" if case["valid"] else "rejected"))
        evidence.append({"id": case["name"], "expected": case["valid"], "request": request,
                         "reply": reply, "trace": trace,
                         "native_hash_calls": [[part.hex() for part in call] for call in native_calls]})
    challenges = []
    for request in _challenge_requests(cases):
        expected_calls = []
        trace = inspect(*(bytes.fromhex(request[x]) for x in ("key", "message", "context", "signature")), expected_calls)
        process = subprocess.run([str(native)], input=json.dumps(request) + "\n", text=True, capture_output=True, check=True)
        reply = json.loads(process.stdout)
        if trace["accepted"] or reply != {"request": request, "accepted": False}:
            raise ValueError(f"challenge survived: {request['binding']['challenge']}")
        instrument_reply, native_calls = instrument.capture(instrumented, request)
        if instrument_reply != reply:
            raise ValueError("instrumented challenge verdict differs")
        instrument.compare(expected_calls, native_calls)
        challenges.append({"id": request["binding"]["challenge"], "request": request, "reply": reply, "trace": trace,
                           "native_hash_calls": [[part.hex() for part in call] for call in native_calls]})
        rows.append((request["binding"]["challenge"], "bonsai-input-challenge", "rejected"))
    output.mkdir(parents=True, exist_ok=True)
    artifact = output / instrumentation["artifact"]
    shutil.copyfile(instrumented, artifact)
    observer_controls = instrument.identity_controls(instrumentation, _sha(artifact),
                                                     _sha(root / "crates" / "bonsai-native" / "Cargo.lock"))
    rows.extend((c["id"], c["family"], c["outcome"]) for c in observer_controls)
    temporary.cleanup()
    hash_checks = []
    for operation in ("sha256", "hash256"):
        for data in (b"", b"abc", bytes(range(256))):
            request = {"operation": operation, "binding": {"case": data.hex()}, "input": data.hex()}
            digest = hashlib.sha256(data).digest()
            if operation == "hash256":
                digest = hashlib.sha256(digest).digest()
            expected = {"request": request, "output": digest.hex()}
            proc = subprocess.run([str(native)], input=json.dumps(request) + "\n", text=True, capture_output=True, check=True)
            if json.loads(proc.stdout) != expected:
                raise ValueError("native SHA-256 mismatch")
            hash_checks.append(expected)
    bad = subprocess.run([str(native)], input='{"operation":"sha256","binding":{},"input":"xy"}\n',
                         text=True, capture_output=True)
    fixture = subprocess.run([str(native), "fixture"], input="", text=True, capture_output=True)
    if bad.returncode == 0 or bad.stdout or fixture.returncode == 0 or fixture.stdout:
        raise ValueError("worker failed operational-error or feature-isolation control")
    operational_checks = [{"id": name, "returncode": process.returncode, "stdout": process.stdout}
                          for name, process in (("malformed-request", bad), ("signer-isolation", fixture))]
    rows.extend([("sha256-outputs", "bonsai-worker", "matched"),
                 ("malformed-request", "bonsai-worker", "operational-error"),
                 ("signer-isolation", "bonsai-worker", "operational-error")])
    controls = _controls(cases)
    rows += [(c["id"], c["family"], c["outcome"]) for c in controls]
    output.mkdir(parents=True, exist_ok=True)
    result = {"revision": revision, "native_sha256": _sha(native),
              "lock_sha256": _sha(root / "crates" / "bonsai-native" / "Cargo.lock"),
              "vector_sha256": sums,
              "source_sha256": {str(p.relative_to(upstream)): _sha(p) for p in files},
              "cases": evidence, "controls": controls, "challenges": challenges,
              "hash_checks": hash_checks, "operational_checks": operational_checks,
              "instrumentation": instrumentation, "observer_controls": observer_controls}
    (output / "bonsai-vectors.json").write_text(json.dumps(result, sort_keys=True, separators=(",", ":")) + "\n")
    return rows


def verify_evidence(evidence: Path, upstream: Path):
    """Recompute recorded traces and KAT expectations without executing archived binaries."""
    record = json.loads(Path(evidence).read_text())
    upstream = Path(upstream)
    if record["revision"] != REVISION:
        raise ValueError("wrong revision")
    import v7_pq_bonsai_instrument as instrument
    instrumentation = record["instrumentation"]
    artifact = Path(evidence).parent / instrument.PLATFORM["artifact"]
    if artifact.is_symlink() or not artifact.is_file():
        raise ValueError("missing observer artifact")
    controls = instrument.identity_controls(instrumentation, _sha(artifact), record["lock_sha256"])
    if record["observer_controls"] != controls:
        raise ValueError("observer substitution controls mismatch")
    required = {"Cargo.toml", "LICENSE", "README.md", "vectors/SHA256SUMS", "vectors/kat.json", "vectors/pk.bin"}
    required.update(f"vectors/{i}.{ext}" for i in range(130, 140) for ext in ("msg", "sig"))
    required.update(p.relative_to(upstream).as_posix() for p in (upstream / "src").rglob("*.rs"))
    required.update(p.relative_to(upstream).as_posix() for p in (upstream / "examples").rglob("*.rs"))
    if set(record["source_sha256"]) != required:
        raise ValueError("source closure mismatch")
    for relative, digest in record["source_sha256"].items():
        if _sha(upstream / relative) != digest:
            raise ValueError(f"source mismatch: {relative}")
    cases = json.loads((upstream / "vectors" / "kat.json").read_text())["cases"]
    for i in range(130, 140):
        cases.append(dict(name=f"binary-{i}", valid=True,
                          public_key=(upstream / "vectors" / "pk.bin").read_bytes().hex(),
                          message=(upstream / "vectors" / f"{i}.msg").read_bytes().hex(), context="",
                          signature=(upstream / "vectors" / f"{i}.sig").read_bytes().hex()))
    requests = _challenge_requests(cases)
    if len(record["challenges"]) != len(requests):
        raise ValueError("challenge count mismatch")
    for request, row in zip(requests, record["challenges"]):
        calls = []
        trace = inspect(*(bytes.fromhex(request[x]) for x in ("key", "message", "context", "signature")), calls)
        import v7_pq_bonsai_instrument as instrument
        instrument.compare(calls, [tuple(bytes.fromhex(part) for part in call) for call in row["native_hash_calls"]])
        if (row["id"] != request["binding"]["challenge"] or row["request"] != request
                or row["reply"] != {"request": request, "accepted": False}
                or row["trace"] != trace or trace["accepted"]):
            raise ValueError(f"challenge mismatch: {request['binding']['challenge']}")
    expected_hash_checks = []
    for operation in ("sha256", "hash256"):
        for data in (b"", b"abc", bytes(range(256))):
            request = {"operation": operation, "binding": {"case": data.hex()}, "input": data.hex()}
            digest = hashlib.sha256(data).digest()
            if operation == "hash256":
                digest = hashlib.sha256(digest).digest()
            expected_hash_checks.append({"request": request, "output": digest.hex()})
    if record["hash_checks"] != expected_hash_checks:
        raise ValueError("hash worker evidence mismatch")
    if ([x["id"] for x in record["operational_checks"]] != ["malformed-request", "signer-isolation"]
            or any(not isinstance(x["returncode"], int) or x["returncode"] <= 0 or x["stdout"]
                   for x in record["operational_checks"])):
        raise ValueError("operational control evidence mismatch")
    if record["controls"] != _controls(cases):
        raise ValueError("control evidence mismatch")
    if len(cases) != len(record["cases"]):
        raise ValueError("case count mismatch")
    for source, row in zip(cases, record["cases"]):
        request = dict(operation="verify", binding={"vector": source["name"]}, key=source["public_key"],
                       message=source["message"], context=source["context"], signature=source["signature"])
        calls = []
        trace = inspect(*(bytes.fromhex(source[k]) for k in ("public_key", "message", "context", "signature")), calls)
        reply = {"request": request, "accepted": source["valid"]}
        native_calls = [tuple(bytes.fromhex(part) for part in call) for call in row["native_hash_calls"]]
        import v7_pq_bonsai_instrument as instrument
        instrument.compare(calls, native_calls)
        if (row["id"] != source["name"] or row["expected"] != source["valid"]
                or row["request"] != request or row["reply"] != reply or row["trace"] != trace
                or trace["accepted"] != source["valid"]):
            raise ValueError(f"evidence mismatch: {source['name']}")
    return True


def evidence_rows(record):
    """Recover qualification tuple order from a parsed validated evidence record."""
    if isinstance(record, (str, Path)):
        record = json.loads(Path(record).read_text())
    rows = [(c["id"], "bonsai-kat", "accepted" if c["expected"] else "rejected") for c in record["cases"]]
    rows.extend((c["id"], "bonsai-input-challenge", "rejected") for c in record["challenges"])
    rows.extend((c["id"], c["family"], c["outcome"]) for c in record["observer_controls"])
    rows.extend([("sha256-outputs", "bonsai-worker", "matched"),
                 ("malformed-request", "bonsai-worker", "operational-error"),
                 ("signer-isolation", "bonsai-worker", "operational-error")])
    rows.extend((c["id"], c["family"], c["outcome"]) for c in record["controls"])
    return rows
