"""Occurrence-sensitive construction audit over decoded interval geometry.

This checks association and dependencies, not the truth of the compression primitive.
The independent PerfectTree comparison remains a separate obligation.
"""
from historical_note_tree_reference import (
    DEPTH, DOMAIN, EMPTY_VECTOR_LE, Observation, UNCOMMITTED, compression_message, decode_frontier,
    encode_frontier, raw_node, read_node,
)
from qualification import QualificationError, require


_REQUEST_FIELDS = dict.fromkeys(("job", "round", "position", "level"), int) | dict.fromkeys(
    ("candidate", "parent", "rawSha256", "pool", "phase", "left", "right", "domain", "message"), str)
_COMPONENT_CONTEXT = {"candidate": f"{1:064x}", "parent": f"{2:064x}", "rawSha256": f"{3:064x}"}


def _typed_request(message):
    return (type(message) is dict and message.keys() == _REQUEST_FIELDS.keys() and
            all(type(message[key]) is kind for key, kind in _REQUEST_FIELDS.items()))


class _Schedule:
    """Consume rounds as demanded by geometry, not by the trace's role labels."""

    def __init__(self, trace, label, *, job=None):
        require(type(trace) is list, f"{label}: malformed compression trace")
        self.trace, self.label, self.job = trace, label, job
        self.cursor = 0
        self.empty = [UNCOMMITTED]
        for level in range(DEPTH):
            child = self.empty[-1]
            self.empty.append(self._call("shared", "empty", 0, level, child, child))
        require(raw_node(self.empty[-1]).hex() == EMPTY_VECTOR_LE[DEPTH], f"{label}: schedule empty root differs")

    def _frame(self, row):
        """Check component framing before Python equality can coerce a JSON type."""
        where = f"{self.label}: round {self.cursor}"
        require(type(row) is dict and row.keys() == {"request", "replies"}, f"{where}: compression trace row schema")
        message, replies = row["request"], row["replies"]
        require(_typed_request(message), f"{where}: compression request schema")
        require(type(replies) is list and len(replies) == 1, f"{where}: compression reply cardinality")
        reply = replies[0]
        require(type(reply) is dict and reply.keys() == {"request", "result"} and
                (reply["result"] is None or type(reply["result"]) is str), f"{where}: compression reply schema")
        require(_typed_request(reply["request"]), f"{where}: compression echo request schema")
        require(reply["request"] == message, f"{where}: note compression echo mismatch")
        require(message["job"] == self.job and message["round"] == self.cursor and
                all(message[key] == value for key, value in _COMPONENT_CONTEXT.items()),
                f"{where}: note compression changed job, round, or context")

    def _call(self, pool, phase, position, level, left, right):
        index, label = self.cursor, self.label
        require(index < len(self.trace), f"{label}: schedule missing {pool}/{phase} occurrence {index}")
        row = self.trace[index]
        if self.job is not None:
            self._frame(row)
        request = row["request"]
        wanted = (pool, phase, position, level, raw_node(left).hex(), raw_node(right).hex())
        actual = tuple(request[key] for key in ("pool", "phase", "position", "level", "left", "right"))
        require(actual == wanted, f"{label}: schedule occurrence {index} differs: expected {wanted}, got {actual}")
        if self.job is not None:
            require(request["domain"] == DOMAIN and
                    request["message"] == compression_message(DEPTH - 1 - level, left, right).hex(),
                    f"{label}: wrong compression domain or bits at round {index}")
        value = row["replies"][0]["result"]
        self.cursor += 1
        if value is None:
            return 0
        try:
            encoded = bytes.fromhex(value)
            node = read_node(encoded)
        except ValueError as exc:
            raise QualificationError(f"{label}: noncanonical compression reply at round {index}") from exc
        require(encoded.hex() == value, f"{label}: noncanonical compression reply at round {index}")
        return node

    def build(self, pool, frontier, parent_count, parent_root, leaves, *, refuse_parent=False):
        count, intervals = decode_frontier(bytes.fromhex(frontier))
        require(type(parent_count) is int and count == parent_count, f"{self.label}: {pool} parent count differs")

        def display_root(phase):
            if not count:
                node = self.empty[DEPTH]
            else:
                position = count - 1
                node = intervals[(position, 1)]
                for level in range(DEPTH):
                    width = 1 << level
                    start = position // width * width
                    if start & width:
                        left, right = intervals[(start - width, width)], node
                    else:
                        left, right = node, self.empty[level]
                    node = self._call(pool, phase, position, level, left, right)
            return raw_node(node)[::-1].hex()

        root = display_root("parent")
        if refuse_parent:
            require(root != parent_root, f"{self.label}: {pool} schedule does not justify parentRoot refusal")
            return None
        require(root == parent_root, f"{self.label}: {pool} parent schedule root differs")
        for leaf in leaves:
            position = count
            require(position < 1 << DEPTH, f"{self.label}: {pool} exceeds capacity")
            if position:
                old = position - 1
                node = intervals.pop((old, 1))
                level = 0
                while old & (1 << level):
                    width = 1 << level
                    left = intervals.pop((position - 2 * width, width))
                    node = self._call(pool, "append", position, level, left, node)
                    level += 1
                intervals[(position - (1 << level), 1 << level)] = node
            intervals[(position, 1)] = read_node(bytes.fromhex(leaf))
            count += 1
        if count != parent_count:
            root = display_root("next")
            frontier = encode_frontier(count, lambda start, width: intervals[start, width], DEPTH).hex()
        return Observation(count, count - 1 if count else None, root, frontier)

    def finish(self):
        require(self.cursor == len(self.trace), f"{self.label}: schedule contains surplus occurrences")


def audit_component(request, trace, *, label, job, refuse_parent):
    """Read back a supported construction or exactly the refused parent prefix."""
    require(type(job) is int and 0 < job < 2 ** 64, f"{label}: invalid component job")
    schedule = _Schedule(trace, label, job=job)
    observed = schedule.build(request["pool"], request["parentFrontier"], request["parentCount"],
                              request["parentRoot"], request["leaves"], refuse_parent=refuse_parent)
    schedule.finish()
    return observed


def check_schedule(trace, before, after, streams, label):
    pools = ("orchard", "ironwood")
    if not any(pool + "Root" in after for pool in pools):
        require(not trace, f"{label}: inactive construction has note rounds")
        return
    schedule = _Schedule(trace, label)
    for pool in pools:
        if pool + "Root" not in after:
            require(not streams[pool], f"{label}: inactive {pool} has commitments")
            continue
        observed = schedule.build(pool, before.get(pool + "Frontier", "00"), before.get(pool + "LeafCount", 0),
                                  before.get(pool + "Root", bytes.fromhex(EMPTY_VECTOR_LE[DEPTH])[::-1].hex()),
                                  (occurrence["cmxLE"] for occurrence in streams[pool]))
        require(observed.root == after[pool + "Root"], f"{label}: {pool} schedule installed root differs")
        require(observed.frontier == after[pool + "Frontier"] and observed.count == after[pool + "LeafCount"],
                f"{label}: {pool} schedule installed frontier differs")
    schedule.finish()
