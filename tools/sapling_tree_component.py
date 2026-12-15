"""Sapling component qualification. Supplied states are not authenticated history.

The SDK provider supplies Pedersen for both trees; the interval oracle and
Lean/SDK frontier algorithms remain distinct. Pure Lean replay consumes the
staged primitive observations, so it is not an independent Pedersen test.
"""
from __future__ import annotations

from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import selectors
import subprocess

from historical_v5_bytes import _strict_equal, _strict_load
from observations import identity
from qualification import require
import sapling_tree_reference as ref
from sapling_tree_vectors import check_vector

GATE = "sapling-tree-component"
TARGET = "historical_sapling_tree_component"
NATIVE = "historical-canopy-reference"
FAMILIES = {"sapling-tree-symbolic", "sapling-tree-production", "sapling-tree-source", "sapling-tree-codec",
            "sapling-tree-refusals", "sapling-tree-transport", "sapling-tree-request-bounds",
            "sapling-tree-compression"}
INITIAL_ROOT = "3e49b5f954aa9d3545bc6c37744661eea48d7c34e3000d82b7f0010c30f4c2fb"
THREE_LEAF_FRONTIER = ("010200000000000000000000000000000000000000000000000000000000000000000101"
                       "aecb4f1846bc0827ef863d480047fb21e75930f42bd191f0a768094b2f708f22")
# H281 has two distinct output-bearing transactions. The structural variant
# changes the V5 balance to zero and copies its entire wire at a new ordinal.
# Neither that altered signature nor that duplicate is presented as admission.
MULTI = (281, "2d942f92c958bc729d67053baa745d278fea9b38d0a708c58847483f5827c48d", [
    (1, 5, 0, 1713, "b3dfbd5bcf936a24c9ea3ebe6cc63b71a160fac0736094134ef2fcff1ff61473"),
    (1, 5, 1, 2469, "f4dbe2268c467bf942e664aba1e4f7c84dd771be0b3094dd5db6999e1a41d638"),
    (2, 4, 0, 9875, "7e4a8c1868a6f319484eecef74d8bb776a3254e6e8ee2df59f1474b1f888663d"),
    (2, 4, 1, 10823, "4154d22a723333392ed18e4a42547307a8a83aa35f394e6faeffdf8aaf62cb62")])
BLOCKS = {
    "multi": MULTI,
    "zero-balance-repeated": MULTI,
    "v4": (301, "381d8cec848fd5eae2fdc2584e14f81eb9751a5b4d3173147d888a6cf255ba96", [
        (1, 4, 0, 2101, "c8a7fa934237583288a87b715bf2ae09f4cba5b78aedc3dd689502b8e0e7a536"),
        (1, 4, 1, 3049, "19aecef780601d2cc8dcfa5e6976251d575268294cecf877b4652d24472db471")]),
    "v5-coinbase": (412, "f651ffa1a8990c54fe89eeb68f565dfb73606c7061355c0f948b77afdf023979", [
        (0, 5, 0, 1622, "5408f2514bd93812b94267eabf885d01192ae6b232a71359033cd4368bd27c16")]),
    "v6": (425, "20a2cb4e93f44288ae20867427c820854c4b0bf59aa68556dc01bd3f7b3eee3e", [
        (1, 6, 0, 1829, "4a1d76c2aee9d7cff5d55b217ca3814c4b7d5a0b453d43314db98646524b221b"),
        (1, 6, 1, 2585, "952998aca26304dd2512ceabecca3d613dd7de22313a811fd19c2e6122e9f30a")]),
}


def compact(row):
    return json.dumps(row, sort_keys=True, separators=(",", ":"))


def model_cases():
    for depth in (1, 2, 3):
        for count in range((1 << depth) + 1):
            for leaves in product((0, 1), repeat=count):
                cuts = (0, count // 2, count, count)
                batches = [list(leaves[a:b]) for a, b in zip(cuts, cuts[1:])]
                yield f"model/{depth}/" + "".join(map(str, leaves)), {"depth": depth, "batches": batches}


def model_expected(request):
    leaves = []
    rows = []
    for batch in request["batches"]:
        leaves.extend(batch)
        tree = ref.PerfectTree(leaves, ref.toy_compression, depth=request["depth"])
        observed = tree.observe()
        count, intervals = ref.decode_frontier(bytes.fromhex(observed.frontier), request["depth"])
        leaf = intervals.pop((count - 1, 1)) if count else None
        rows.append({"count": count, "position": observed.position, "root": observed.root, "leaf": leaf,
                     "siblings": [[start, width, intervals[start, width]]
                                  for start, width in sorted(intervals, key=lambda span: span[1])]})
    return {"result": rows, "trace": []}


def production_cases():
    for count in (0, 1, 2, 3, 4, 5, 6, 7, 8, 9):
        yield f"sequence/{count}", {"leaves": [ref.raw_node(i % 3).hex() for i in range(count)]}
    for name, leaves in (("forward", [0, 1, 2]), ("reverse", [2, 1, 0]),
                         ("repeat", [1, 1, 1, 1]), ("special", [1, 0, 1])):
        yield f"order/{name}", {"leaves": [ref.raw_node(i).hex() for i in leaves]}
    yield "batch/3-then-3", {"parentFrontier": THREE_LEAF_FRONTIER,
                              "leaves": [ref.raw_node(i).hex() for i in (0, 1, 2)]}
    yield "batch/nonempty-empty", {"parentFrontier": THREE_LEAF_FRONTIER, "leaves": []}
    for name, count, leaves in (("last", ref.CAPACITY - 1, [7]), ("full-empty", ref.CAPACITY, [])):
        parent = ref.encode_frontier(count, lambda start, width: (start + width) % ref.Q)
        yield f"supplied/{name}", {"parentFrontier": parent.hex(), "leaves": [ref.raw_node(i).hex() for i in leaves]}


def boundary_cases():
    return {
        "maximum": ({"job": (1 << 64) - 1, "round": (1 << 32) - 1, "position": (1 << 32) - 1}, True),
        "job-overflow": ({"job": 1 << 64, "round": 0, "position": 0}, False),
        "round-overflow": ({"job": 1, "round": 1 << 32, "position": 0}, False),
        "position-overflow": ({"job": 1, "round": 0, "position": 1 << 32}, False),
    }


def compression_cases():
    left, right = ref.Q - 1, 5
    base = request(7, left, right, 1)
    aligned = bytes([7]) + ref.raw_node(left) + ref.raw_node(right)
    return {
        "valid": (base, True),
        "bottom-level": (request(0, left, right, 1), True),
        "root-level": (request(31, left, right, 1), True),
        "reversed": (request(7, right, left, 1), True),
        "domain": (base | {"domain": "Zcash_XX"}, False),
        "other-pool": (base | {"pool": "orchard"}, False),
        "per-field-alignment": (base | {"message": aligned.hex()}, False),
        "high-padding": (base | {"message": (ref.compression_message(7, left, right)[:-1] +
                                               bytes([ref.compression_message(7, left, right)[-1] | 0x80])).hex()}, False),
        "level-32": (base | {"level": 32}, False),
        "child-q": (base | {"left": ref.Q.to_bytes(32, "little").hex()}, False),
    }


COMPRESSION_REFUSALS = {
    "domain": "unexpected Sapling pool or domain",
    "other-pool": "unexpected Sapling pool or domain",
    "per-field-alignment": "message does not encode",
    "high-padding": "message does not encode",
    "level-32": "invalid Sapling phase, position or level",
    "child-q": "left: noncanonical Sapling node",
}


def codec_cases():
    one = ref.encode_frontier(1, lambda _s, _w: 7)
    two = ref.encode_frontier(2, lambda start, _w: start + 7)
    full = ref.encode_frontier(ref.CAPACITY, lambda start, width: (start + width) % ref.Q)
    return {
        "empty": b"\x00\x00\x00",
        "one": one,
        "two": two,
        "full": full,
        "redundant-absent": one[:-1] + b"\x02\x00\x00",
        "empty-parents": b"\x00\x00\x01\x00",
        "missing": b"",
        "invalid-option": b"\x02\x00\x00",
        "truncated-node": b"\x01" + b"\x00" * 31,
        "noncanonical-node": b"\x01" + ref.Q.to_bytes(32, "little") + b"\x00\x00",
        "parent-count": one[:-1] + b"\x20",
        "trailing": one + b"\x00",
        "overlong-compactsize": one[:-1] + b"\xfd\x00\x00",
        "right-without-left": b"\x00\x01" + ref.raw_node(7) + b"\x00",
    }


CODEC_REFUSALS = {
    "empty-parents": "empty note frontier contains right leaf or parents",
    "missing": "malformed parentFrontier",
    "invalid-option": "noncanonical note frontier option",
    "truncated-node": "truncated note frontier node",
    "noncanonical-node": "Sapling frontier contains a noncanonical node",
    "parent-count": "note frontier parent count exceeds tree depth",
    "trailing": "note frontier has trailing bytes",
    "overlong-compactsize": "noncanonical CompactSize",
    "right-without-left": "empty note frontier contains right leaf or parents",
}


def codec_expected(raw):
    results = {}
    for canonical, key in ((False, "read"), (True, "decode")):
        try:
            count, intervals = ref.decode_frontier(raw, canonical=canonical)
            normalized = ref.encode_frontier(count, lambda start, width: intervals[start, width])
            results[key] = {"count": count, "frontier": normalized.hex()}
        except ValueError:
            results[key] = None
    return {"result": results, "trace": []}


def source_request(name, raw):
    _, digest, entries = BLOCKS[name]
    require(sha256(raw).hexdigest() == digest, f"{name}: original fixture identity")
    if name == "zero-balance-repeated":
        require(raw[1487] == 4 and raw[3193:3201] == b"\xff" * 8, "H281 source layout")
        entries = entries + [(4, fmt, output, len(raw) + start - 1623, wire)
                             for _, fmt, output, start, wire in entries[:2]]
        raw = raw[:1487] + b"\x05" + raw[1488:3193] + bytes(8) + raw[3201:]
        raw += raw[1623:9634]
    rows = []
    for tx, fmt, output, start, wire in entries:
        require(raw[start:start + 32].hex() == wire, f"{name}: original commitment bytes")
        rows.append({"tx": tx, "format": fmt, "output": output, "position": 7 + len(rows),
                     "span": [start, start + 32], "wire": wire, "value": bytes.fromhex(wire)[::-1].hex()})
    return {"sourceHex": raw.hex(), "start": 0, "limit": len(raw), "parentCount": 7}, {"result": rows, "trace": []}


def request(level, left, right, job):
    return {"job": job, "round": 0, "candidate": "00" * 32, "parent": "00" * 32,
            "rawSha256": "00" * 32, "pool": "sapling", "phase": "next", "position": 0,
            "level": level, "left": ref.raw_node(left).hex(), "right": ref.raw_node(right).hex(),
            "domain": ref.DOMAIN, "message": ref.compression_message(level, left, right).hex()}


class Provider:
    def __init__(self, path):
        self.path = path
        self.trace = []

    def __enter__(self):
        self.process = subprocess.Popen([str(self.path), "--sapling-tree-lines"], stdin=subprocess.PIPE,
                                        stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        return self

    def __exit__(self, kind, value, tb):
        self.process.stdin.close()
        if kind is not None:
            self.process.kill()
        status = self.process.wait(timeout=10)
        if kind is None and status:
            raise RuntimeError(self.process.stderr.read().decode(errors="replace"))
        self.process.stdout.close()
        self.process.stderr.close()

    def __call__(self, level, left, right):
        query = request(level, left, right, len(self.trace) + 1)
        self.process.stdin.write((compact([query]) + "\n").encode())
        self.process.stdin.flush()
        with selectors.DefaultSelector() as selector:
            selector.register(self.process.stdout, selectors.EVENT_READ)
            if not selector.select(10):
                raise TimeoutError("Sapling primitive reply")
            line = self.process.stdout.readline()
        reply = json.loads(line)
        require(isinstance(reply, list) and len(reply) == 1 and set(reply[0]) == {"request", "result"}
                and reply[0]["request"] == query, "primitive association")
        result = reply[0]["result"]
        require(isinstance(result, str) and len(result) == 64 and result == result.lower(), "primitive encoding")
        value = ref.read_node(bytes.fromhex(result))
        self.trace.append({"request": query, "result": result})
        return value


def replay_tree(query, trace):
    index = 0
    def compress(level, left, right):
        nonlocal index
        require(index < len(trace), "missing primitive observation")
        row = trace[index]
        # The recorded job is monotonically global, so bind its type and all other fields here.
        job = row["request"].get("job")
        require(type(job) is int and job > 0 and row["request"] == request(level, left, right, job),
                "foreign primitive observation")
        index += 1
        return ref.read_node(bytes.fromhex(row["result"]))
    parent = bytes.fromhex(query.get("parentFrontier", "000000"))
    leaves = [ref.read_node(bytes.fromhex(x)) for x in query["leaves"]]
    result = ref.PerfectTree(leaves, compress, parent_frontier=parent).observe().as_dict()
    require(index == len(trace), "extra primitive observation")
    return result


def audit_trace(query, trace, job, *, context=None, primitives=None, refusal=None):
    """Replay through the result, or exactly up to the specified cache refusal.

    Job comes from the worker's allocation policy, never from a trace. When
    available the independent interval evaluation also fixes every node value.
    """
    require(isinstance(trace, list), "schedule must be a sequence")
    cursor = 0

    def call(phase, position, level, left, right):
        nonlocal cursor
        require(cursor < len(trace), "schedule omitted a required round")
        row = trace[cursor]
        label = f"schedule round {cursor}"
        require(isinstance(row, dict) and row.keys() == {"request", "replies"},
                f"{label}: missing request or replies")
        wanted = request(level, left, right, job) | {
            "round": cursor, "candidate": f"{1:064x}", "parent": f"{2:064x}",
            "rawSha256": f"{3:064x}", "phase": phase, "position": position}
        if context is not None:
            wanted.update(context)
        _strict_equal(row["request"], wanted, label + " request")
        replies = row["replies"]
        require(isinstance(replies, list) and len(replies) == 1 and isinstance(replies[0], dict)
                and replies[0].keys() == {"request", "result"}, f"{label}: reply shape")
        _strict_equal(replies[0]["request"], wanted, label + " echo")
        result = replies[0]["result"]
        require(isinstance(result, str) and len(result) == 64 and result == result.lower(),
                f"{label}: result encoding")
        if primitives is not None:
            require(primitives.get((level, wanted["left"], wanted["right"])) == result,
                    f"{label}: foreign staged primitive")
        cursor += 1
        return ref.read_node(bytes.fromhex(result))

    empty = [ref.UNCOMMITTED]
    for level in range(ref.DEPTH):
        empty.append(call("empty", 0, level, empty[-1], empty[-1]))
    initial = ref.raw_node(empty[-1])[::-1].hex()
    if refusal == "initial-root":
        require(initial != query["initialRoot"] and cursor == len(trace), "schedule initial-root refusal prefix")
        return
    require(initial == query["initialRoot"], "schedule initial root")
    count, intervals = ref.decode_frontier(bytes.fromhex(query["parentFrontier"]))
    require(count == query["parentCount"], "schedule parent count")

    def root(phase):
        if not count:
            return empty[-1]
        position = count - 1
        node = intervals[(position, 1)]
        for level in range(ref.DEPTH):
            width = 1 << level
            start = position // width * width
            if start & width:
                left, right = intervals[(start - width, width)], node
            else:
                left, right = node, empty[level]
            node = call(phase, position, level, left, right)
        return node

    parent_root = root("parent")
    parent_display = ref.raw_node(parent_root)[::-1].hex()
    if refusal == "parent-root":
        require(parent_display != query["parentRoot"] and cursor == len(trace), "schedule parent-root refusal prefix")
        return
    require(refusal is None and parent_display == query["parentRoot"], "schedule parent root")
    for raw in query["leaves"]:
        position = count
        if position:
            old = position - 1
            node = intervals.pop((old, 1))
            level = 0
            while old & (1 << level):
                width = 1 << level
                left = intervals.pop((position - 2 * width, width))
                node = call("append", position, level, left, node)
                level += 1
            intervals[(position - (1 << level), 1 << level)] = node
        intervals[(position, 1)] = ref.read_node(bytes.fromhex(raw))
        count += 1
    if query["leaves"]:
        final_root = root("next")
        frontier = ref.encode_frontier(count, lambda start, width: intervals[start, width]).hex()
    else:
        final_root, frontier = parent_root, query["parentFrontier"]
    require(cursor == len(trace), "schedule contains extra rounds")
    return {"count": count, "position": count - 1 if count else None,
            "root": ref.raw_node(final_root)[::-1].hex(), "frontier": frontier}


def _rows(path):
    with path.open(encoding="utf-8") as f:
        for number, line in enumerate(f, 1):
            yield _strict_load(line, f"{path.name}:{number}")


def _write(path, rows):
    with path.open("x", encoding="utf-8") as f:
        for row in rows:
            f.write(compact(row) + "\n")


def _run_worker(worker, inputs, output, provider=None):
    cmd = [str(worker)] + ([str(provider)] if provider else [])
    with inputs.open("rb") as src, output.open("xb") as dst:
        subprocess.run(cmd, stdin=src, stdout=dst, stderr=subprocess.PIPE, check=True, timeout=120)


def inventory():
    """Frozen required identities, derivable without retained files or executables."""
    import sapling_tree_component_faults as transport
    return {
        "sapling-tree-symbolic": tuple(name for name, _ in model_cases()),
        "sapling-tree-production": tuple(name for name, _ in production_cases()),
        "sapling-tree-source": tuple(f"source/{name}" for name in BLOCKS),
        "sapling-tree-codec": tuple(f"codec/{name}" for name in codec_cases()),
        "sapling-tree-refusals": tuple(f"refusal/{name}" for name, _, _, _ in refusal_cases(INITIAL_ROOT)),
        "sapling-tree-transport": tuple(f"transport/{name}" for name in transport.FAULTS),
        "sapling-tree-request-bounds": tuple(f"boundary/{name}" for name in boundary_cases()),
        "sapling-tree-compression": tuple(f"compression/{name}" for name in compression_cases()),
    }


def check_evidence(output: Path):
    """Replay exact recipes and raw observations without access to the worktree."""
    output = Path(output)
    models = list(model_cases())
    inputs, results = list(_rows(output / "model.inputs.jsonl")), list(_rows(output / "model.outputs.jsonl"))
    require(len(inputs) == len(results) == len(models), "model inventory")
    for (name, query), actual_query, actual in zip(models, inputs, results, strict=True):
        require(actual_query == query and actual == model_expected(query), name)
    source_inputs, source_results = list(_rows(output / "source.inputs.jsonl")), list(_rows(output / "source.outputs.jsonl"))
    require(len(source_inputs) == len(source_results) == len(BLOCKS), "source inventory")
    for (name, _), query, actual in zip(BLOCKS.items(), source_inputs, source_results, strict=True):
        raw = bytes.fromhex((source_inputs[0] if name == "zero-balance-repeated" else query)["sourceHex"])
        expected_query, expected = source_request(name, raw)
        require(query == expected_query and actual == expected, f"source/{name}")
    compression = list(_rows(output / "compression.jsonl"))
    primitive_cases = compression_cases()
    require(len(compression) == len(primitive_cases), "compression inventory")
    outputs = {}
    for (name, (query, accepted)), record in zip(primitive_cases.items(), compression, strict=True):
        label = f"compression/{name}"
        require(record["id"] == name and type(record["status"]) is int, label + ": identity")
        _strict_equal(record["request"], query, label + " request")
        if accepted:
            require(record["status"] == 0, label + ": refusal")
            rows = _strict_load(record["stdout"], label)
            require(isinstance(rows, list) and len(rows) == 1 and rows[0].keys() == {"request", "result"},
                    label + ": association")
            _strict_equal(rows[0]["request"], query, label + " echo")
            raw = bytes.fromhex(rows[0]["result"])
            ref.read_node(raw)
            require(raw.hex() == rows[0]["result"] and check_vector(name, query, raw), label + ": fixed vector mismatch")
            outputs[name] = raw
        else:
            require(record["status"] == 2 and not record["stdout"] and
                    COMPRESSION_REFUSALS[name] in record["stderr"],
                    f"compression/{name}: wrong refusal stage")
    require(len(set(outputs.values())) == len(outputs), "compression parameter controls did not distinguish")
    boundary_inputs = list(_rows(output / "boundary.inputs.jsonl"))
    boundary_results = list(_rows(output / "boundary.outputs.jsonl"))
    bounds = boundary_cases()
    require(len(boundary_inputs) == len(boundary_results) == len(bounds), "boundary inventory")
    for (name, (query, expected)), actual_query, actual in zip(bounds.items(), boundary_inputs, boundary_results, strict=True):
        require(actual_query == {"boundary": query} and actual == {"result": expected, "trace": []},
                f"boundary/{name}")
    codec_inputs = list(_rows(output / "codec.inputs.jsonl"))
    codec_results = list(_rows(output / "codec.outputs.jsonl"))
    codecs = codec_cases()
    require(len(codec_inputs) == len(codec_results) == len(codecs), "codec inventory")
    for (name, raw), query, actual in zip(codecs.items(), codec_inputs, codec_results, strict=True):
        require(query == {"codecHex": raw.hex()} and actual == codec_expected(raw), f"codec/{name}")
    recipes = list(production_cases())
    records, lean = list(_rows(output / "production.jsonl")), list(_rows(output / "lean.outputs.jsonl"))
    lean_inputs = list(_rows(output / "lean.inputs.jsonl"))
    initial = json.loads((output / "initial.json").read_text(encoding="utf-8"))
    initial_root = replay_tree({"leaves": []}, initial["primitiveTrace"])["root"]
    require(initial_root == INITIAL_ROOT, "independent empty root/profile agreement")
    codec_native = list(_rows(output / "codec.native.jsonl"))
    require(len(codec_native) == len(codecs), "native codec inventory")
    for (name, raw), record in zip(codecs.items(), codec_native, strict=True):
        require(record["id"] == name and record["request"] == {"parentFrontier": raw.hex(), "leaves": []},
                f"native codec/{name}: identity")
        if name in CODEC_REFUSALS:
            require(record["status"] == 2 and not record["stdout"] and
                    CODEC_REFUSALS[name].lower() in record["stderr"].lower() and not record["primitiveTrace"],
                    f"native codec/{name}: wrong refusal")
        else:
            count, intervals = ref.decode_frontier(raw, canonical=False)
            normalized = ref.encode_frontier(count, lambda start, width: intervals[start, width])
            expected = replay_tree({"parentFrontier": normalized.hex(), "leaves": []}, record["primitiveTrace"])
            require(record["status"] == 0 and json.loads(record["stdout"]) == expected,
                    f"native codec/{name}: reader/writer mismatch")
    require(len(records) == len(lean) == len(lean_inputs) == len(recipes), "production inventory")
    for job, ((name, query), record, lean_input, row) in enumerate(zip(recipes, records, lean_inputs, lean, strict=True), 1):
        require(record["id"] == name and record["request"] == query, f"{name}: identity")
        expected = replay_tree(query, record["primitiveTrace"])
        parent = query.get("parentFrontier", "000000")
        parent_result = replay_tree({"parentFrontier": parent, "leaves": []}, record["parentTrace"])
        require(lean_input == {"parentFrontier": parent, "parentCount": parent_result["count"],
                               "parentRoot": parent_result["root"], "initialRoot": initial_root,
                               "leaves": query["leaves"]}, f"{name}: Lean input identity")
        require(record["production"] == expected, f"{name}: production mismatch")
        primitive_values = {}
        for primitive in initial["primitiveTrace"] + record["parentTrace"] + record["primitiveTrace"]:
            req = primitive["request"]
            key = (req["level"], req["left"], req["right"])
            value = primitive["result"]
            require(key not in primitive_values or primitive_values[key] == value,
                    f"{name}: conflicting primitive response")
            primitive_values[key] = value
        require(row.get("result") == expected and isinstance(row.get("trace"), list) and row["trace"],
                f"{name}: Lean pure/staged mismatch")
        _strict_equal(audit_trace(lean_input, row["trace"], job, primitives=primitive_values),
                      expected, f"{name}: schedule")
        if name == "sequence/2":
            retry_primitives = primitive_values
    by_id = {row["id"]: row["production"] for row in records}
    require(by_id["sequence/3"]["frontier"] == THREE_LEAF_FRONTIER and
            by_id["sequence/6"] == by_id["batch/3-then-3"], "depth-32 sequential/batch composition")
    faults = list(_rows(output / "refusals.jsonl"))
    refusal_inputs = list(_rows(output / "refusal.inputs.jsonl"))
    refusal_outputs = list(_rows(output / "refusal.outputs.jsonl"))
    specs = refusal_cases(initial_root)
    require(len(faults) == len(specs) and len(refusal_inputs) == len(refusal_outputs) == 2 * len(specs),
            "refusal inventory")
    healthy = {"parentFrontier": "000000", "parentCount": 0, "parentRoot": initial_root,
               "initialRoot": initial_root, "leaves": []}
    # One worker serves all pairs. Only successful local decoding, count,
    # leaf and capacity preflight reaches Backend.allocateJob.
    job = 1
    for index, ((name, query, diagnostic, early), record) in enumerate(zip(specs, faults, strict=True)):
        label = f"refusal/{name}"
        _strict_equal(refusal_inputs[2 * index:2 * index + 2], [query, healthy], label + " inputs")
        row, retry = refusal_outputs[2 * index:2 * index + 2]
        _strict_equal(record, dict(id=name, request=query, result=row, continuation=retry), label + " summary")
        require(set(row) == {"error", "trace"} and diagnostic in row["error"], label + ": wrong stage")
        if early:
            require(row["trace"] == [], label + ": preflight issued primitive work")
        else:
            audit_trace(query, row["trace"], job, primitives=retry_primitives, refusal=name)
            job += 1
        require(set(retry) == {"result", "trace"}, label + ": failed continuation")
        observed = audit_trace(healthy, retry["trace"], job, primitives=retry_primitives)
        _strict_equal(observed, initial_observation(initial_root), label + " retry root")
        _strict_equal(retry["result"], observed, label + " retry result")
        job += 1
    import sapling_tree_component_faults as transport
    transport.check_evidence(output, initial_root, by_id["sequence/2"], retry_primitives)
    return {"sapling-tree-symbolic": len(models), "sapling-tree-production": len(recipes),
            "sapling-tree-source": len(BLOCKS), "sapling-tree-codec": len(codecs),
            "sapling-tree-refusals": len(specs), "sapling-tree-transport": len(transport.FAULTS),
            "sapling-tree-request-bounds": len(bounds), "sapling-tree-compression": len(primitive_cases)}


def initial_observation(root):
    return {"count": 0, "position": None, "root": root, "frontier": "000000"}


def refusal_cases(initial):
    empty = {"parentFrontier": "000000", "parentCount": 0, "parentRoot": initial,
             "initialRoot": initial, "leaves": []}
    near = ref.encode_frontier(ref.CAPACITY - 1, lambda start, width: (start + width) % ref.Q).hex()
    full = ref.encode_frontier(ref.CAPACITY, lambda start, width: (start + width) % ref.Q).hex()
    return [
        ("parent-count", empty | {"parentCount": 1}, "parent count", True),
        ("parent-codec", empty | {"parentFrontier": "020000"}, "parent bytes", True),
        ("parent-root", empty | {"parentRoot": "00" * 32}, "parentRoot", False),
        ("initial-root", empty | {"initialRoot": "00" * 32}, "emptyRoot", False),
        ("noncanonical-leaf", empty | {"leaves": [ref.Q.to_bytes(32, "little").hex()]}, "leaf field", True),
        ("full-plus-one", empty | {"parentFrontier": full, "parentCount": ref.CAPACITY,
                                   "leaves": [ref.raw_node(7).hex()]}, "capacity", True),
        ("overflowing-batch", empty | {"parentFrontier": near, "parentCount": ref.CAPACITY - 1,
                                       "leaves": [ref.raw_node(7).hex(), ref.raw_node(8).hex()]}, "capacity", True),
    ]


def run(root, output, arguments):
    root, output = Path(root), Path(output)
    worker = Path(arguments.sapling_tree_component).resolve(strict=True)
    backend = Path(arguments.sapling_tree_backend).resolve(strict=True)
    models = list(model_cases())
    _write(output / "model.inputs.jsonl", (query for _, query in models))
    _run_worker(worker, output / "model.inputs.jsonl", output / "model.outputs.jsonl")
    _write(output / "codec.inputs.jsonl", ({"codecHex": raw.hex()} for raw in codec_cases().values()))
    _run_worker(worker, output / "codec.inputs.jsonl", output / "codec.outputs.jsonl")
    _write(output / "boundary.inputs.jsonl", ({"boundary": query} for query, _ in boundary_cases().values()))
    _run_worker(worker, output / "boundary.inputs.jsonl", output / "boundary.outputs.jsonl")
    compression = []
    for name, (query, _) in compression_cases().items():
        observed = subprocess.run([str(backend), "--sapling-tree-lines"], input=compact([query]) + "\n",
                                  text=True, capture_output=True, timeout=30)
        compression.append({"id": name, "request": query, "status": observed.returncode,
                            "stdout": observed.stdout, "stderr": observed.stderr})
    _write(output / "compression.jsonl", compression)
    corpus = Path(arguments.sapling_tree_corpus).resolve(strict=True)
    sources = [source_request(name, (corpus / f"{number:010}.raw").read_bytes())[0]
               for name, (number, _, _) in BLOCKS.items()]
    _write(output / "source.inputs.jsonl", sources)
    _run_worker(worker, output / "source.inputs.jsonl", output / "source.outputs.jsonl")
    records, lean_inputs = [], []
    with Provider(backend) as provider:
        initial = ref.PerfectTree([], provider).observe().root
        (output / "initial.json").write_text(compact({"primitiveTrace": provider.trace[:]}) + "\n", encoding="utf-8")
        for name, query in production_cases():
            parent = query.get("parentFrontier", "000000")
            parent_start = len(provider.trace)
            parent_root = ref.PerfectTree([], provider, parent_frontier=bytes.fromhex(parent)).observe().root
            parent_trace = provider.trace[parent_start:]
            parent_count = ref.decode_frontier(bytes.fromhex(parent))[0]
            start = len(provider.trace)
            expected = ref.PerfectTree([ref.read_node(bytes.fromhex(x)) for x in query["leaves"]], provider,
                                       parent_frontier=bytes.fromhex(parent)).observe().as_dict()
            observed = subprocess.run([str(backend), "--observe-sapling-tree"], input=compact(query), text=True,
                                      capture_output=True, check=True, timeout=30)
            production = json.loads(observed.stdout)
            require(production == expected, f"{name}: SDK/independent tree disagreement")
            records.append({"id": name, "request": query, "parentTrace": parent_trace,
                            "primitiveTrace": provider.trace[start:], "production": production})
            lean_inputs.append({"parentFrontier": parent, "parentCount": parent_count, "parentRoot": parent_root,
                                "initialRoot": initial, "leaves": query["leaves"]})
        codec_native = []
        for name, raw in codec_cases().items():
            query = {"parentFrontier": raw.hex(), "leaves": []}
            observed = subprocess.run([str(backend), "--observe-sapling-tree"], input=compact(query), text=True,
                                      capture_output=True, timeout=30)
            start = len(provider.trace)
            if name not in CODEC_REFUSALS:
                count, intervals = ref.decode_frontier(raw, canonical=False)
                normalized = ref.encode_frontier(count, lambda s, w: intervals[s, w])
                ref.PerfectTree([], provider, parent_frontier=normalized).observe()
            codec_native.append({"id": name, "request": query, "status": observed.returncode,
                                 "stdout": observed.stdout, "stderr": observed.stderr,
                                 "primitiveTrace": provider.trace[start:]})
    _write(output / "codec.native.jsonl", codec_native)
    _write(output / "production.jsonl", records)
    _write(output / "lean.inputs.jsonl", lean_inputs)
    _run_worker(worker, output / "lean.inputs.jsonl", output / "lean.outputs.jsonl", backend)
    controls = refusal_cases(initial)
    healthy = {"parentFrontier": "000000", "parentCount": 0, "parentRoot": initial,
               "initialRoot": initial, "leaves": []}
    _write(output / "refusal.inputs.jsonl", (item for _, query, _, _ in controls for item in (query, healthy)))
    _run_worker(worker, output / "refusal.inputs.jsonl", output / "refusal.outputs.jsonl", backend)
    results = list(_rows(output / "refusal.outputs.jsonl"))
    require(len(results) == 2 * len(controls), "refusal execution inventory")
    _write(output / "refusals.jsonl", ({"id": name, "request": query, "result": results[2 * index],
        "continuation": results[2 * index + 1]} for index, (name, query, _, _) in enumerate(controls)))
    import sapling_tree_component_faults as transport
    transport_files = transport.run(output, worker, backend, initial)
    families = check_evidence(output)
    cases = ([{"id": name, "scope": "bounded numeric toy interval tree", "executions": 1} for name, _ in models] +
             [{"id": name, "scope": ("synthetic supplied-state Lean pure/staged and SDK tree"
                                      if name.startswith("supplied/") else
                                      "Lean pure/staged and SDK tree"), "executions": 1}
              for name, _ in production_cases()] +
             [{"id": f"source/{name}", "scope": "original structural projection; not admission", "executions": 1}
              for name in BLOCKS] +
             [{"id": f"codec/{name}", "scope": "reader and writer distinction", "executions": 1}
              for name in codec_cases()] +
             [{"id": f"refusal/{name}", "scope": "component refusal and healthy continuation", "executions": 1}
              for name, _, _, _ in refusal_cases(initial)] +
             [{"id": f"transport/{name}", "scope": "real staged transport and continuation", "executions": 1}
              for name in transport.FAULTS] +
             [{"id": f"boundary/{name}", "scope": "staged request bounds", "executions": 1}
              for name in boundary_cases()] +
             [{"id": f"compression/{name}", "scope": "native compression message boundary", "executions": 1}
              for name in compression_cases()])
    required = inventory()
    require(set(families) == set(required) and all(families[key] == len(ids) for key, ids in required.items()),
            "family inventory disagreement")
    required_ids = [case for ids in required.values() for case in ids]
    require(len(required_ids) == len(set(required_ids)) and
            {case["id"] for case in cases} == set(required_ids) and len(cases) == len(required_ids),
            "case inventory disagreement")
    artifacts = [identity(output / name) for name in ("model.inputs.jsonl", "model.outputs.jsonl",
        "source.inputs.jsonl", "source.outputs.jsonl", "codec.inputs.jsonl", "codec.outputs.jsonl", "codec.native.jsonl",
        "boundary.inputs.jsonl", "boundary.outputs.jsonl", "compression.jsonl",
        "initial.json", "production.jsonl", "lean.inputs.jsonl", "lean.outputs.jsonl",
        "refusal.inputs.jsonl", "refusal.outputs.jsonl", "refusals.jsonl")]
    artifacts.extend(identity(path) for path in transport_files)
    return families, cases, artifacts
