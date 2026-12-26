"""Independent interval-tree oracle and input-bound primitive trace checks.

The native provider supplies only Pedersen/Sinsemilla compression. Its recorded
answers are not a proof of cryptographic correctness; detached native rechecking
is available separately. No candidate tree result is used as a primitive oracle.
All public nodes and roots are wire-order hexadecimal.
"""
from contextlib import ExitStack

import historical_note_tree_reference as modern
import sapling_tree_reference as sapling
from sapling_tree_component import Provider

CAPACITY = 1 << 32
POOLS = ("sapling", "orchard", "ironwood")


def _module(pool):
    if pool not in POOLS:
        raise ValueError("unknown pool")
    return sapling if pool == "sapling" else modern


def _hex(text):
    if type(text) is not str:
        raise ValueError("expected hex")
    data = bytes.fromhex(text)
    if data.hex() != text:
        raise ValueError("noncanonical hex")
    return data


def _records(rows):
    if type(rows) is not list:
        raise ValueError("primitive transcript")
    result = {}
    for row in rows:
        if type(row) is not dict or set(row) != {"primitive", "level", "left", "right", "result"}:
            raise ValueError("primitive record")
        kind, level = row["primitive"], row["level"]
        if kind not in ("sapling", "sinsemilla") or type(level) is not int or not 0 <= level < 32:
            raise ValueError("primitive identity")
        mod = sapling if kind == "sapling" else modern
        left, right = mod.read_node(_hex(row["left"])), mod.read_node(_hex(row["right"]))
        value = row["result"]
        if value is None:
            if kind == "sapling":
                raise ValueError("Pedersen result")
        else:
            mod.read_node(_hex(value))
        key = (kind, level, left, right)
        if key in result:
            raise ValueError("duplicate primitive input")
        result[key] = value
    return result


def preflight(pool, tree, leaves):
    """Check a pool's prepare-stage encoding, count, capacity, and leaves."""
    mod = _module(pool)
    try:
        frontier = _hex(tree["frontier"])
        count, _ = mod.decode_frontier(frontier)
    except (ValueError, KeyError, TypeError) as exc:
        raise ValueError("parentEncoding:" + pool) from exc
    if type(tree.get("count")) is not int or tree["count"] != count:
        raise ValueError("parentCount:" + pool)
    if type(leaves) is not list:
        raise ValueError("commitment:" + pool)
    if count + len(leaves) > CAPACITY:
        raise ValueError("capacity:" + pool)
    try:
        nodes = [mod.read_node(_hex(leaf)) for leaf in leaves]
    except (ValueError, TypeError) as exc:
        raise ValueError("commitment:" + pool) from exc
    return frontier, count, nodes


class Trees:
    def __init__(self, executable=None, *, transcript=None):
        if (executable is None) == (transcript is None):
            raise ValueError("supply exactly one native executable or transcript")
        self.executable = executable
        self._values = {} if transcript is None else _records(transcript)
        self._stack = ExitStack()
        self._providers = {}

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return self._stack.__exit__(*exc)

    def _compress(self, pool, level, left, right):
        kind = "sapling" if pool == "sapling" else "sinsemilla"
        key = (kind, level, left, right)
        if key not in self._values:
            if self.executable is None:
                raise ValueError("missing primitive input")
            if kind not in self._providers:
                provider = Provider(self.executable) if kind == "sapling" else modern.NativeCompression(self.executable)
                self._providers[kind] = self._stack.enter_context(provider)
            provider = self._providers[kind]
            value = provider(level, left, right) if kind == "sapling" else provider(31 - level, left, right)
            mod = sapling if kind == "sapling" else modern
            self._values[key] = None if value is None else mod.raw_node(value).hex()
        value = self._values[key]
        return None if value is None else int.from_bytes(bytes.fromhex(value), "little")

    def record_runtime_inputs(self, trace):
        """Query primitive inputs in a runtime trace without trusting its replies.

        Schedule, role, context and echo validation remain verify_runtime_trace's
        separate obligation. The trace contributes inputs, never expected nodes.
        """
        if self.executable is None or type(trace) is not list:
            raise ValueError("native trace collection")
        for row in trace:
            request = row["request"]
            pool = request["pool"]
            mod = _module("orchard" if pool == "shared" else pool)
            level = request["level"]
            if type(level) is not int or not 0 <= level < 32:
                raise ValueError("trace level")
            left = mod.read_node(_hex(request["left"]))
            right = mod.read_node(_hex(request["right"]))
            message = mod.compression_message(level if mod is sapling else 31 - level, left, right).hex()
            if request["domain"] != mod.DOMAIN or request["message"] != message:
                raise ValueError("trace primitive message")
            self._compress("sapling" if mod is sapling else "orchard", level, left, right)
        return self.export()

    def export(self):
        rows = []
        for (kind, level, left, right), result in self._values.items():
            mod = sapling if kind == "sapling" else modern
            rows.append({"primitive": kind, "level": level, "left": mod.raw_node(left).hex(),
                         "right": mod.raw_node(right).hex(), "result": result})
        return rows

    def _tree(self, pool, frontier, leaves):
        mod = _module(pool)
        compress = (lambda level, left, right: self._compress(pool, level, left, right))
        if pool != "sapling":
            compress = lambda layer, left, right: self._compress(pool, 31 - layer, left, right)
        return mod.PerfectTree(leaves, compress, parent_frontier=frontier)

    @staticmethod
    def _result(tree):
        observed = tree.observe()
        return {"count": observed.count, "frontier": observed.frontier,
                "root": bytes.fromhex(observed.root)[::-1].hex()}

    def empty(self, pool):
        _module(pool)
        return self._result(self._tree(pool, b"\x00\x00\x00" if pool == "sapling" else b"\x00", ()))

    def boundary(self, pool, count):
        mod = _module(pool)
        if type(count) is not int or not 0 <= count <= CAPACITY:
            raise ValueError("capacity:" + pool)
        empty = self._tree(pool, b"\x00\x00\x00" if pool == "sapling" else b"\x00", ())
        frontier = mod.encode_frontier(count, lambda _start, width: empty.empty(width), 32)
        return self._result(self._tree(pool, frontier, ()))

    def preflight(self, pool, tree, leaves):
        return preflight(pool, tree, leaves)

    def append(self, pool, tree, leaves):
        mod = _module(pool)
        frontier, count, nodes = preflight(pool, tree, leaves)
        try:
            root = _hex(tree["root"])
            mod.read_node(root)
        except (ValueError, KeyError, TypeError) as exc:
            raise ValueError("parentRoot:" + pool) from exc
        parent = self._result(self._tree(pool, frontier, ()))
        if parent["root"] != tree["root"]:
            raise ValueError("parentRoot:" + pool)
        if not nodes:
            return {"count": count, "frontier": tree["frontier"], "root": tree["root"]}
        return self._result(self._tree(pool, frontier, nodes))


def verify_detached(transcript, executable):
    """Re-evaluate every recorded input using the supplied native executable.

    This checks association and provider reproducibility, not a proof that the
    executable implements the cryptographic primitive correctly.
    """
    records = _records(transcript)
    with Trees(executable) as native:
        for (kind, level, left, right), expected in records.items():
            pool = "sapling" if kind == "sapling" else "orchard"
            value = native._compress(pool, level, left, right)
            mod = _module(pool)
            actual = None if value is None else mod.raw_node(value).hex()
            if actual != expected:
                raise ValueError("primitive result mismatch")
    return True


def verify_runtime_trace(trace, operations, *, job, candidate, parent, raw_sha256, transcript, failure=None):
    """Verify a complete one-family runtime schedule against primitive records or Trees.

    operations is an ordered list of (pool, parent_tree, leaves, expected_tree).
    It must contain Sapling only or Orchard/Ironwood only. The caller supplies
    expected trees from independent interval evaluation, never from this trace.
    For a root refusal, pass failure='parentRoot:<pool>' and include that pool
    as the last operation, with expected_tree=None. Its entire causal prefix
    must be present, with no later rounds. Provider faults require a separate
    transport-fault check, not a purported successful primitive reply.
    """
    if type(trace) is not list or type(operations) is not list or not operations:
        raise ValueError("trace or operations")
    if type(job) is not int or not 0 < job < 1 << 64:
        raise ValueError("job")
    for value in (candidate, parent, raw_sha256):
        if len(_hex(value)) != 32:
            raise ValueError("context")
    pools = [op[0] for op in operations]
    if any(pool not in POOLS for pool in pools) or ("sapling" in pools and pools != ["sapling"]):
        raise ValueError("trace family")
    if pools != sorted(set(pools), key=POOLS.index):
        raise ValueError("pool order")
    mod = _module(pools[0])
    kind = "sapling" if pools[0] == "sapling" else "sinsemilla"
    oracle = transcript if isinstance(transcript, Trees) else None
    primitives = None if oracle is not None else _records(transcript)
    cursor = 0

    def call(pool, phase, position, level, left, right):
        nonlocal cursor
        if cursor >= len(trace):
            raise ValueError("missing trace round")
        row = trace[cursor]
        req = {"job": job, "round": cursor, "candidate": candidate, "parent": parent,
               "rawSha256": raw_sha256, "pool": pool, "phase": phase, "position": position,
               "level": level, "left": mod.raw_node(left).hex(), "right": mod.raw_node(right).hex(),
               "domain": mod.DOMAIN,
               "message": mod.compression_message(level if kind == "sapling" else 31 - level, left, right).hex()}
        if type(row) is not dict or set(row) != {"request", "replies"}:
            raise ValueError("trace row")
        actual = row["request"]
        if type(actual) is not dict or set(actual) != set(req) or any(type(actual[k]) is not type(v) or actual[k] != v for k, v in req.items()):
            raise ValueError("trace request")
        replies = row["replies"]
        if type(replies) is not list or len(replies) != 1 or type(replies[0]) is not dict or set(replies[0]) != {"request", "result"}:
            raise ValueError("trace replies")
        echo = replies[0]["request"]
        if type(echo) is not dict or set(echo) != set(req) or any(type(echo[k]) is not type(v) or echo[k] != v for k, v in req.items()):
            raise ValueError("trace echo")
        if oracle is not None:
            node = oracle._compress(pools[0], level, left, right)
            value = None if node is None else mod.raw_node(node).hex()
        else:
            key = (kind, level, left, right)
            if key not in primitives:
                raise ValueError("missing primitive input")
            value = primitives[key]
        if replies[0]["result"] != value or type(replies[0]["result"]) is not type(value):
            raise ValueError("trace primitive")
        cursor += 1
        return 0 if value is None else mod.read_node(_hex(value))

    empties = [mod.UNCOMMITTED]
    for level in range(32):
        empties.append(call("sapling" if kind == "sapling" else "shared", "empty", 0, level, empties[-1], empties[-1]))
    for pool, tree, leaves, expected in operations:
        count, intervals = mod.decode_frontier(_hex(tree["frontier"]))
        if type(tree["count"]) is not int or count != tree["count"]:
            raise ValueError("trace parent count")
        def root(phase):
            if not count:
                return empties[32]
            position = count - 1
            node = intervals[(position, 1)]
            for level in range(32):
                width = 1 << level
                start = position // width * width
                left, right = ((intervals[(start - width, width)], node) if start & width
                               else (node, empties[level]))
                node = call(pool, phase, position, level, left, right)
            return node
        parent_root = root("parent")
        if failure == "parentRoot:" + pool:
            if mod.raw_node(parent_root).hex() == tree["root"] or expected is not None:
                raise ValueError("trace parent refusal")
            if pool != pools[-1] or cursor != len(trace):
                raise ValueError("trace refusal suffix")
            return True
        if mod.raw_node(parent_root).hex() != tree["root"]:
            raise ValueError("trace parent root")
        for raw in leaves:
            position = count
            if position >= CAPACITY:
                raise ValueError("trace capacity")
            if position:
                old = position - 1
                node = intervals.pop((old, 1))
                level = 0
                while old & (1 << level):
                    width = 1 << level
                    node = call(pool, "append", position, level, intervals.pop((position - 2 * width, width)), node)
                    level += 1
                intervals[(position - (1 << level), 1 << level)] = node
            intervals[(position, 1)] = mod.read_node(_hex(raw))
            count += 1
        if leaves:
            final_root = root("next")
            frontier = mod.encode_frontier(count, lambda start, width: intervals[start, width], 32).hex()
        else:
            final_root, frontier = parent_root, tree["frontier"]
        if expected != {"count": count, "frontier": frontier, "root": mod.raw_node(final_root).hex()}:
            raise ValueError("trace result")
    if failure is not None:
        raise ValueError("unreached trace refusal")
    if cursor != len(trace):
        raise ValueError("extra trace rounds")
    return True
