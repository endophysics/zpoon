"""Finite Orchard-protocol construction checks; no accepted-block claims."""
from __future__ import annotations

from collections import Counter
from dataclasses import asdict, replace
import json
from pathlib import Path

from historical_note_tree_reference import (
    DEPTH, EMPTY_ROOT, EMPTY_VECTOR_LE, Q, VECTOR_SOURCE, PerfectTree,
    SMALL_DEPTHS, SMALL_LEAF_DOMAIN, compression_request,
    decode_frontier, encode_frontier, message_controls, native_cases,
    observation_request, observe_native, raw_node, read_node, small_cases,
)
from integrity import read_contract
import note_tree_occurrence_controls
from note_tree_schedule import audit_component
import note_tree_semantic_mutations
import note_tree_wire_controls
from observations import identity, source_closure
from qualification import require, run_process

GATE = "note-tree-component"
TARGET = "historical_note_tree_component"
NATIVE = "historical-canopy-reference"
NATIVE_IDS = frozenset({
    *(f"primitive/{case}" for case in ("empty-level-0", "empty-level-16", "empty-level-31", "child-order",
                                       "layer-direction", "domain", "per-field-padding", "uncommitted-0", "uncommitted-1")),
    *(f"sequence/{case}" for case in (0, 1, 2, 3, 4, 5, 7, 8, 9, "swapped", "no-append", "3-then-6")),
    *(f"supplied/{case}" for case in ("changed-same-count-node", "last-append", "full-empty-append", "excess")),
    *(f"codec/{case}" for case in ("zero-bytes", "outer-tag", "trailing", "truncated", "position", "right-tag",
                                  "surplus", "compactsize-overlong", "noncanonical-node")),
    *(f"field/{case}" for case in ("q", "q-plus-one", "high-bit", "display-instead-of-raw")),
})
FAMILIES = {
    "note-tree-bounded-partitions", "note-tree-protocol-primitive", "note-tree-production-frontiers",
    "note-tree-local-state", "note-tree-full-capacity", "note-tree-exact-codec", "note-tree-evidence-controls",
    "note-tree-original-occurrences",
}


def compact(value) -> str:
    return json.dumps(value, separators=(",", ":"), sort_keys=True)


def write_row(stream, value) -> None:
    stream.write(compact(value) + "\n")


def strict_keys(pairs):
    result = dict(pairs)
    require(len(pairs) == len(result), "duplicate note-tree observation key")
    return result


def load_row(line: str):
    return json.loads(line, object_pairs_hook=strict_keys)


def check_native_inventory(rows) -> None:
    """Reconsume native records against the frozen case recipes, not their claims.

    The interval-tree replay consumes each native primitive reply exactly once in
    causal order. It is not a second Sinsemilla implementation: native replies
    remain a shared dependency, with selected empty-root literals as anchors.
    """
    rows = list(rows)
    ids = [row.id for row in rows]
    require(len(ids) == len(NATIVE_IDS) and set(ids) == NATIVE_IDS, "wrong native note-tree case inventory")
    cases = {row.id: row for row in rows}
    job = 0
    replies = {}

    def check(condition, case, obligation):
        require(condition, f"{case}: {obligation}")

    def same(left, right):
        return compact(left) == compact(right)

    def header(row, scope, request, source=None):
        check(row.scope == scope, row.id, "wrong scope")
        check(same(row.request, request), row.id, "wrong frozen request or production mode")
        check(row.source == source, row.id, "wrong expectation origin")

    def trace_item(row, index, request):
        nonlocal job
        check(index < len(row.trace), row.id, "missing causal primitive reply")
        item = row.trace[index]
        actual_request = item["request"] if isinstance(item, dict) else item.request
        result = item["result"] if isinstance(item, dict) else item.result
        if isinstance(item, dict):
            check(set(item) == {"request", "result"}, row.id, "wrong primitive trace schema")
        check(same(actual_request, request), row.id, "wrong ordered primitive request")
        if result is not None:
            check(isinstance(result, str), row.id, "non-string primitive result")
            encoded = bytes.fromhex(result)
            check(encoded.hex() == result, row.id, "noncanonical primitive result")
            value = read_node(encoded)
        else:
            value = None
        key = (request["level"], request["left"], request["right"])
        check(key not in replies or replies[key] == result, row.id, "inconsistent primitive replies")
        replies[key] = result
        job += 1
        return value

    def replay(row):
        index = 0

        def compress(layer, left, right):
            nonlocal index
            result = trace_item(row, index, compression_request(layer, left, right, job=job))
            index += 1
            return result

        def finish():
            check(index == len(row.trace), row.id, "extra primitive trace")
        return compress, finish

    def refusal(row, scope, request, prefix, diagnostic):
        header(row, scope, request)
        check(not row.trace, row.id, "refusal contains primitive trace")
        check(same(row.expected, {"refusalPrefix": prefix}), row.id, "wrong refusal prerequisite")
        check(same(row.actual, {"refusal": diagnostic}), row.id, "wrong refusal stage or diagnostic")

    try:
        for level in (0, 16, 31):
            row = cases[f"primitive/empty-level-{level}"]
            child = read_node(bytes.fromhex(EMPTY_VECTOR_LE[level]))
            request = compression_request(31 - level, child, child, job=job, pool="shared", phase="empty")
            header(row, "primitive-vector", request, f"{VECTOR_SOURCE}[{level}:{level + 2}]")
            check(len(row.trace) == 1, row.id, "wrong vector trace length")
            result = trace_item(row, 0, request)
            literal = {"result": EMPTY_VECTOR_LE[level + 1]}
            check(result is not None and raw_node(result).hex() == literal["result"], row.id, "wrong source literal")
            check(same(row.expected, literal) and same(row.actual, literal), row.id, "wrong vector observation")

        control = None
        for name, args in (("child-order", (7, 5, Q - 1)),
                           ("layer-direction", (24, Q - 1, 5))):
            row = cases[f"primitive/{name}"]
            check(len(row.trace) == 2, row.id, "wrong distinguishing pair")
            if control is None:
                request = compression_request(7, Q - 1, 5, job=job)
                value = trace_item(row, 0, request)
                control = (request, value)
            else:
                item = row.trace[0]
                request = item["request"] if isinstance(item, dict) else item.request
                result = item["result"] if isinstance(item, dict) else item.result
                check(same(request, control[0]) and result == (None if control[1] is None else raw_node(control[1]).hex()),
                      row.id, "wrong shared control request or result")
                if isinstance(item, dict):
                    check(set(item) == {"request", "result"}, row.id, "wrong primitive trace schema")
            request = compression_request(*args, job=job)
            header(row, "primitive-comparison", request)
            value = trace_item(row, 1, request)
            check(control[1] is not None and value is not None and control[1] != value,
                  row.id, "primitive pair does not distinguish")
            check(same(row.expected, {"distinct": True}) and same(row.actual, {"distinct": True}),
                  row.id, "wrong distinguishing observation")

        for name, diagnostic in (("domain", "unexpected Sinsemilla domain"),
                                 ("per-field-padding", "message must be 65 bytes of lowercase hex")):
            domain, message = message_controls()[name]
            request = compression_request(7, Q - 1, 5) | {"domain": domain, "message": message.hex()}
            prefix = "historical-canopy-reference: note-tree request refusal: request 0: " + diagnostic
            refusal(cases[f"primitive/{name}"], "primitive-request-refusal", request, prefix, prefix)

        sequence = (Q - 1, 5, 0, 2, 2, 9, 8, 7, 0)

        def compare(id, leaves, parent=None, scope="raw-component", uniform=False):
            row = cases[id]
            compress, finish = replay(row)
            if uniform:
                tree = PerfectTree((), compress)
                parent = encode_frontier((1 << DEPTH) - 1, lambda _, width: tree.empty(width), DEPTH)
            header(row, scope, observation_request(leaves, parent))
            observed = PerfectTree(leaves, compress, parent_frontier=b"\x00" if parent is None else parent).observe().as_dict()
            finish()
            check(same(row.expected, observed) and same(row.actual, observed), id, "wrong independent or production observation")
            return observed

        empty = compare("sequence/0", ())
        check(empty["root"] == EMPTY_ROOT, "sequence/0", "wrong selected empty root")
        for pad in (0, 1):
            row = cases[f"primitive/uncommitted-{pad}"]
            header(row, "primitive-comparison", {"paddingNode": pad})
            compress, finish = replay(row)
            value = pad
            for layer in reversed(range(DEPTH)):
                value = compress(layer, value, value)
                value = 0 if value is None else value
            finish()
            check(raw_node(value)[::-1].hex() != EMPTY_ROOT, row.id, "padding does not distinguish")
            check(same(row.expected, {"distinct": True}) and same(row.actual, {"distinct": True}),
                  row.id, "wrong padding observation")
        prefixes = {}
        for count in (1, 2, 3, 4, 5, 7, 8, 9):
            prefixes[count] = compare(f"sequence/{count}", sequence[:count])
        compare("sequence/swapped", (5, Q - 1))
        parent = bytes.fromhex(prefixes[3]["frontier"])
        compare("sequence/no-append", (), parent)
        compare("sequence/3-then-6", sequence[3:], parent)
        changed = parent[:9] + raw_node(6) + parent[41:]
        compare("supplied/changed-same-count-node", (), changed, "supplied-component")
        last = compare("supplied/last-append", (1,), scope="supplied-component", uniform=True)
        full = bytes.fromhex(last["frontier"])
        compare("supplied/full-empty-append", (), full, "supplied-component")
        prefix = "historical-canopy-reference: note-tree capacity refusal at leaf 0"
        refusal(cases["supplied/excess"], "supplied-component", observation_request((1,), full), prefix, prefix)

        malformed = {
            "zero-bytes": (b"", "expected bounded nonempty lowercase hex"),
            "outer-tag": (b"\x02", "non-canonical Option<T>"),
            "trailing": (parent + b"\x00", "noncanonical write_frontier_v1 encoding"),
            "truncated": (parent[:-1], "failed to fill whole buffer"),
            "position": (parent[:1] + (1 << DEPTH).to_bytes(8, "little") + parent[9:], "Parsing resulted in an invalid Merkle frontier"),
            "right-tag": (parent[:41] + b"\x01" + parent[42:], "Non-canonical encoding of Pallas base field value."),
            "surplus": (parent[:42] + b"\x02" + parent[43:] + raw_node(0), "Parsing resulted in an invalid Merkle frontier"),
            "compactsize-overlong": (parent[:42] + b"\xfd\x01\x00" + parent[43:], "non-canonical CompactSize"),
            "noncanonical-node": (parent[:9] + Q.to_bytes(32, "little") + parent[41:], "Non-canonical encoding of Pallas base field value."),
        }
        prefix = "historical-canopy-reference: malformed parentFrontier:"
        for name, (data, diagnostic) in malformed.items():
            refusal(cases[f"codec/{name}"], "malformed-component", observation_request((), data),
                    prefix, prefix + " " + diagnostic)
        prefix = "historical-canopy-reference: malformed leaf 0:"
        for name, value in (("q", Q), ("q-plus-one", Q + 1), ("high-bit", 1 << 255),
                            ("display-instead-of-raw", int.from_bytes(raw_node(128), "big"))):
            refusal(cases[f"field/{name}"], "malformed-component",
                    {"leaves": [value.to_bytes(32, "little").hex()]},
                    prefix, prefix + " noncanonical Pallas encoding")
    except (AttributeError, IndexError, KeyError, TypeError) as exc:
        raise ValueError(f"malformed native case evidence: {exc}") from exc


def native_inventory_controls(rows):
    """Same-ID adversaries and the semantic obligation each must violate."""
    by_id = {row.id: row for row in rows}

    def item_with_job(item, job):
        if isinstance(item, dict):
            return item | {"request": item["request"] | {"job": job}}
        return replace(item, request=item.request | {"job": job})

    def request_of(item):
        return item["request"] if isinstance(item, dict) else item.request

    def poison(name, target, changes, obligation):
        row = by_id[target]
        return name, [replace(candidate, **changes) if candidate.id == row.id else candidate
                      for candidate in rows], f"{target}: {obligation}"

    empty, one, two = (by_id[f"sequence/{n}"] for n in (0, 1, 2))
    pair = by_id["primitive/child-order"]
    vector = by_id["primitive/empty-level-0"]
    excess = by_id["supplied/excess"]
    malformed = by_id["codec/outer-tag"]
    trace = list(one.trace)
    trace[0] = item_with_job(two.trace[0], request_of(trace[0])["job"])
    pair_trace = list(pair.trace)
    pair_trace[0] = item_with_job(pair_trace[1], request_of(pair_trace[0])["job"])
    return [
        poison("singleton-under-empty", empty.id, {"request": one.request}, "wrong frozen request"),
        poison("empty-under-nonempty", one.id, {"request": empty.request}, "wrong frozen request"),
        poison("same-count-request-donor", two.id, {"request": by_id["sequence/swapped"].request}, "wrong frozen request"),
        poison("self-agreeing-result-donor", one.id, {"expected": empty.actual, "actual": empty.actual},
               "wrong independent or production observation"),
        poison("unrelated-causal-trace", one.id, {"trace": tuple(trace)}, "wrong ordered primitive request"),
        poison("changed-primitive-pair", pair.id, {"trace": tuple(pair_trace)}, "wrong ordered primitive request"),
        poison("wrong-vector-origin", vector.id, {"source": None}, "wrong expectation origin"),
        poison("wrong-scope", one.id, {"scope": "supplied-component"}, "wrong scope"),
        poison("missing-production-comparison", one.id,
               {"request": one.request | {"compareTree": False}}, "wrong frozen request"),
        poison("malformed-under-capacity", excess.id,
               {"request": malformed.request, "expected": malformed.expected, "actual": malformed.actual},
               "wrong frozen request"),
        poison("refusal-diagnostic-donor", excess.id, {"actual": malformed.actual},
               "wrong refusal stage or diagnostic"),
    ]


def check_trace(request: dict, trace: list[dict], *, job: int, result: dict | None, label: str) -> None:
    """Bind the component transcript to its result, or to a parent-root refusal."""
    observed = audit_component(request, trace, label=label, job=job, refuse_parent=result is None)
    if result is not None:
        require(type(result) is dict and result.keys() == {"root", "frontier", "count", "position"} and
                type(result["root"]) is str and type(result["frontier"]) is str and
                type(result["count"]) is int and type(result["position"]) is type(observed.position),
                f"{label}: constructed tree result schema")
        require(result["root"] == observed.root, f"{label}: schedule installed root differs")
        require(result["frontier"] == observed.frontier, f"{label}: schedule installed frontier differs")
        require(result["count"] == observed.count and result["position"] == observed.position,
                f"{label}: schedule installed count or position differs")


def model_expectation(case):
    observations = []
    for item in case.expected:
        count, intervals = decode_frontier(bytes.fromhex(item.frontier), case.depth)
        last = intervals.pop((count - 1, 1)) if count else None
        observations.append({"count": count, "position": item.position, "root": item.root, "leaf": last,
                             "siblings": [[start, width, intervals[start, width]]
                                          for start, width in sorted(intervals, key=lambda span: span[1])]})
    return {"result": observations, "trace": []}


def _compare_stream(rows, observed: Path, label: str) -> int:
    with observed.open(encoding="utf-8") as stream:
        for index, want in enumerate(rows, start=1):
            line = stream.readline()
            require(line, f"{label}: omitted required row {index}")
            require(compact(load_row(line)) == compact(want), f"{label}: row {index} differs")
        require(not stream.readline(), f"{label}: unrequested rows")
    return index


def _model(root, output, worker: Path, launches) -> tuple[int, list[dict]]:
    requests = output / "model.stdin.jsonl"
    with requests.open("x", encoding="utf-8") as stream:
        for case in small_cases():
            write_row(stream, {"depth": case.depth, "batches": case.batches})
    run_process(root, output, "model", [str(worker)], launches, timeout=30, stdin=requests)
    stdout = output / "model.stdout.log"
    count = _compare_stream((model_expectation(case) for case in small_cases()), stdout, "bounded partitions")
    return count, [identity(requests), identity(stdout)]


def _original(root, output, worker, launches):
    rows = list(note_tree_occurrence_controls.cases())
    requests = output / "original-occurrences.stdin.jsonl"
    expected = output / "original-occurrences.expected.jsonl"
    with requests.open("x", encoding="utf-8") as query, expected.open("x", encoding="utf-8") as result:
        for _, request, want in rows:
            write_row(query, request)
            write_row(result, want)
    _, stdout, _ = run_process(root, output, "original-occurrences", [str(worker)], launches, timeout=5, stdin=requests)
    path = Path(stdout)
    _compare_stream((want for _, _, want in rows), path, "serialized Action occurrences")
    return ([{"id": case, "scope": "exact structural projection (not admission)", "executions": 1}
             for case, _, _ in rows], [identity(requests), identity(expected), identity(path)])


def native_lean_cases(rows, observe_parent):
    """Derive the exact Lean conjunction of native outcomes and local-state faults."""
    for row in rows:
        if row.id.startswith("primitive/"):
            continue
        request = row.request
        parent_frontier = request.get("parentFrontier", "00")
        parent = observe_parent(parent_frontier)
        if "refusal" not in row.actual:
            stage, want = "result", row.expected
        elif row.id == "supplied/excess":
            stage, want = "early", "capacity"
        elif row.actual["refusal"].startswith("historical-canopy-reference: malformed parentFrontier"):
            stage, want = "early", "parent bytes:"
        else:
            stage, want = "early", "leaf field"
        for pool in ("orchard", "ironwood"):
            base = {"pool": pool, "leaves": request["leaves"], "parentFrontier": parent_frontier,
                    "parentCount": parent.get("count", 0), "parentRoot": parent.get("root", EMPTY_ROOT)}
            yield base, f"{row.id}/{pool}", stage, want
            if row.id == "sequence/3-then-6":
                for name, changes, fault_stage, diagnostic in (
                    ("count", {"parentCount": parent["count"] + 1}, "early", "parent count"),
                    ("root", {"parentRoot": "00" * 32}, "hashed", "parentRoot"),
                    ("root-and-count", {"parentRoot": "00" * 32, "parentCount": parent["count"] + 1}, "early", "parent count"),
                ):
                    yield base | changes, f"state/{name}/{pool}", fault_stage, diagnostic


def _native(root, output, worker, executable, rows, launches):
    planned = list(native_lean_cases(rows, lambda frontier:
                   observe_native(executable, {"parentFrontier": frontier, "leaves": []})))
    input_path = output / "native-lean.stdin.jsonl"
    with input_path.open("x", encoding="utf-8") as stream:
        for request, _, _, _ in planned:
            write_row(stream, request)
    run_process(root, output, "native-lean", [str(worker), str(executable)], launches, timeout=45, stdin=input_path)
    output_path = output / "native-lean.stdout.log"
    return check_native_lean(planned, output_path), [identity(input_path), identity(output_path)]


def check_native_lean(planned, output_path: Path):
    """Check the same Lean/native comparison when consuming a relocated stream."""
    cases = []
    job = 1
    with output_path.open(encoding="utf-8") as stream:
        for request, case_id, stage, want in planned:
            line = stream.readline()
            require(line, f"{case_id}: missing Lean observation")
            observed = load_row(line)
            require(type(observed) is dict, f"{case_id}: malformed Lean observation")
            if stage == "result":
                require(set(observed) == {"result", "trace"} and compact(observed["result"]) == compact(want),
                        f"{case_id}: wrong constructed root, count, position or frontier")
            else:
                require(set(observed) == {"error", "trace"} and type(observed["error"]) is str and
                        want in observed["error"], f"{case_id}: wrong refusal")
            if stage == "early":
                require(observed["trace"] == [], f"{case_id}: hashed before local preflight")
            else:
                check_trace(request, observed["trace"], job=job,
                            result=observed["result"] if stage == "result" else None, label=case_id)
                job += 1
            cases.append({"id": case_id, "scope": "Lean supplied-state component", "executions": 1})
        require(not stream.readline(), "unsolicited Lean observations")
    return cases


def run(root, output, arguments):
    worker = arguments.note_tree_component.resolve(strict=True)
    executable = arguments.note_tree_backend.resolve(strict=True)
    identities = [identity(path, executable=True) for path in (worker, executable)]
    source = source_closure(root)
    contract = read_contract(root / "requirements/current-contract.json")["digest"]
    launches = []
    models, artifacts = _model(root, output, worker, launches)
    rows = list(native_cases(executable))
    check_native_inventory(rows)
    native_path = output / "production-observations.jsonl"
    with native_path.open("x", encoding="utf-8") as stream:
        for row in rows:
            write_row(stream, asdict(row))
    artifacts.append(identity(native_path))
    cases, files = _native(root, output, worker, executable, rows, launches)
    artifacts.extend(files)
    originals, original_files = _original(root, output, worker, launches)
    cases.extend(originals)
    artifacts.extend(original_files)
    mutations, mutation_files = note_tree_semantic_mutations.run(root, output, worker, executable, model_expectation)
    cases.extend(mutations)
    artifacts.extend(mutation_files)
    wire_cases, wire_files = note_tree_wire_controls.run(root, output, worker, executable, check_trace)
    cases.extend(wire_cases)
    artifacts.extend(wire_files)
    # A passing case-count marker is not a native observation.
    rejected = 0
    for i, row in enumerate(rows):
        for poisoned in (rows[:i] + rows[i + 1:], rows[:i] + [rows[(i + 1) % len(rows)]] + rows[i + 1:]):
            try:
                check_native_inventory(poisoned)
            except ValueError:
                rejected += 1
            else:
                raise ValueError(f"omission/substitution not detected: {row.id}")
    identity_rejected = 0
    for name, poisoned, obligation in native_inventory_controls(rows):
        try:
            check_native_inventory(poisoned)
        except ValueError as exc:
            require(obligation in str(exc), f"{name}: wrong rejection: {exc}")
            cases.append({"id": f"native-identity/{name}", "scope": "semantic evidence control",
                          "obligation": obligation, "result": str(exc), "executions": 1})
            identity_rejected += 1
        else:
            raise ValueError(f"same-ID semantic substitution not detected: {name}")
    bindings = output / "bindings.json"
    require(identities == [identity(path, executable=True) for path in (worker, executable)] and
            source == source_closure(root) and contract == read_contract(root / "requirements/current-contract.json")["digest"],
            "stale note tree run identity")
    bindings.write_text(compact({"executables": identities, "sourceSha256": source, "contractSha256": contract,
                                "launches": launches}) + "\n", encoding="utf-8")
    artifacts.append(identity(bindings))
    groups = Counter(row.id.split("/")[0] for row in rows)
    families = {"note-tree-bounded-partitions": models, "note-tree-protocol-primitive": groups["primitive"],
                "note-tree-production-frontiers": groups["sequence"], "note-tree-local-state": 6,
                "note-tree-full-capacity": 3, "note-tree-exact-codec": groups["codec"] + groups["field"],
                "note-tree-original-occurrences": len(originals),
                "note-tree-evidence-controls": rejected + identity_rejected + len(mutations) + len(wire_cases)}
    cases.extend({"id": row.id, "scope": row.scope, "executions": 1} for row in rows)
    cases.append({"id": "bounded-partitions", "scope": "order-sensitive model (not protocol cryptography)",
                  "depths": SMALL_DEPTHS, "leafValues": SMALL_LEAF_DOMAIN, "executions": models})
    cases.append({"id": "omission-and-substitution", "executions": rejected})
    return families, cases, artifacts
