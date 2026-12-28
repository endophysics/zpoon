"""Sprout §8 case schedule: genuine funded originals and non-authorizing controls."""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from struct import pack

from sprout_tree_reference import (DEPTH, Frontier, Refusal, ZERO, checked, compress, construct,
                                  display, empty_root, ordered_root, original, read, undisplay)

NAMES = ("nu5-malformed-sprout-groth16", "nu5-sprout-unknown-anchor")
EMPTY_ROOT = "59d2cde5e65c1414c32ba54f0fe4bdb3d67618125286e6a191317917c812c6d7"
RAW_LITERALS = (
    (ZERO, ZERO, "da5698be17b9b46962335799779fbeca8ce5d491c0d26243bafef9ea1837a9d8"),
    (bytes(range(32)), bytes(range(32, 64)), "fc99a2df88f42a7a7bb9d18033cdc6a20256755f9d5b9a5044a9cc315abe84a7"),
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def digest(raw: bytes) -> str:
    return sha256(raw).hexdigest()


def frame(**members) -> dict:
    return {"schemaVersion": 2, **members}


def lines(raw: bytes) -> list[dict]:
    return [json.loads(line) for line in raw.splitlines()]


def sample(n: int) -> bytes:
    return sha256(b"sprout tree qualification leaf " + pack("<I", n)).digest()


def supplied_count(n: int) -> Frontier:
    """Representable cache, deliberately not asserted to have accepted ancestry."""
    return Frontier(sample(100), tuple(sample(101 + i) if (n - 1) >> i & 1 else None
                                       for i in range((n - 1).bit_length())))


def tree_trials() -> list[dict]:
    a, b = bytes(range(32)), bytes(range(32, 64))
    for left, right, literal in RAW_LITERALS:
        require(compress(left, right).hex() == literal, "fixed compression literal changed")
    correct = compress(a, b)
    mutants = [compress(b, a), compress(a, b, (0,) * 8), sha256(a + b).digest(),
               sha256(sha256(a + b).digest()).digest(), correct[::-1], compress(a[::-1], b[::-1])]
    require(len(set([correct, *mutants])) == 7, "compression substitution not separated")
    require(display(empty_root(DEPTH)) == EMPTY_ROOT, "fixed profile empty root changed")
    for n in range(9):
        for leaves in product((ZERO, a), repeat=n):
            ordered = ordered_root(leaves, 3)
            frontier = Frontier(depth=3).append(leaves)
            require(frontier.root == ordered and read(frontier.encode(), 3) == frontier, "small fixed-depth tree differs")
    out = []

    def record(label, form, leaves=(), observed=None, *, root=None, count=None, refusal=None):
        out.append({"id": label, "frontier": form.hex(), "leaves": [display(n) for n in leaves],
                    "claimRoot": root, "claimCount": count,
                    "expected": {"refusal": refusal} if refusal else observed.observe()})

    for n in (0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 63, 64):
        leaves = tuple(sample(i) for i in range(n))
        frontier = Frontier().append(leaves)
        appended = frontier.append((a,))
        require(appended.root == ordered_root((*leaves, a)), f"carry at {n} disagrees with recursive tree")
        record(f"append-one-at-{n}", frontier.encode(), (a,), appended)
    for label, leaves in (("ordered", (a, b)), ("swapped", (b, a)), ("same-leaf", (a, a)), ("zero-alias", (ZERO, ZERO))):
        appended = Frontier().append(leaves)
        require(appended.root == ordered_root(leaves), f"{label}: recursive root disagrees")
        record(label, bytes(3), leaves, appended)
    one = Frontier().append((a,))
    form = one.encode()
    record("readable-long-one", form[:-1] + b"\x02\0\0", observed=one, root=display(one.root), count=1)
    record("read-bad-count", form, root=display(one.root), count=2, refusal="count")
    record("read-bad-root", form, root=display(b), count=1, refusal="root")
    record("read-extra", form + b"\0", refusal="codec")
    record("read-truncated", form[:-1], refusal="codec")
    record("read-orphan", b"\x00\x01" + b + b"\x00", refusal="codec")
    record("read-oversized", b"\x01" + b + b"\x00\x1d" + bytes(29), refusal="codec")
    before = supplied_count((1 << DEPTH) - 1)
    full = before.append((a,))
    record("supplied-fill", before.encode(), (a,), full)
    record("supplied-full-no-work", full.encode(), observed=full)
    record("supplied-overflow", full.encode(), (a,), refusal="capacity")
    return out


def _index(corpus: Path, name: str, expected: str) -> list[dict]:
    raw = (corpus / name).read_bytes()
    require(digest(raw) == expected, f"{name} no longer matches original corpus manifest")
    return lines(raw)


def _original_bytes(corpus: Path, row: dict) -> bytes:
    member = corpus.joinpath(row["path"]).resolve(strict=True)
    require(member.is_relative_to(corpus.resolve()), "raw corpus role escapes archive")
    raw = member.read_bytes()
    require(digest(raw) == row["rawSha256"], "original corpus raw digest differs")
    return raw


@dataclass(frozen=True)
class Case:
    id: str
    level: str
    height: int
    raw: bytes
    current: dict
    anchors: list[dict]
    jobs: tuple[int, ...] = (4, 8)
    append_error: str | None = None
    proof: bool = True


def _js(anchor: bytes, commitments: tuple[bytes, bytes], ordinal: int, width: int) -> bytes:
    # Distinct dummy nullifiers keep rows distinguishable. This is intentionally
    # not an authorized description, even if a native byte parser accepts it.
    return bytes(16) + anchor + sample(1000 + ordinal * 2) + sample(1001 + ordinal * 2) + b"".join(commitments) + bytes(width - 176)


def _structural_tx(rows: list[tuple[bytes, tuple[bytes, bytes]]], start: int, *, alias: bool) -> bytes:
    if alias:
        width, envelope = 1802, pack("<I", 7) + bytes(6)
    else:
        width, envelope = 1698, pack("<II", 0x80000004, 0x892f2085) + bytes(20)
    return (envelope + bytes([len(rows)]) + b"".join(_js(root, cms, start + i, width)
                                                     for i, (root, cms) in enumerate(rows))
            + (bytes(96) if rows else b""))


def cases(corpus: Path, profile_sha256: str) -> list[Case]:
    manifest = json.loads((corpus / "manifest.json").read_bytes())
    require(manifest["profileSha256"] == profile_sha256 and manifest["profileId"] == "configured-regtest-nu5-sprout",
            "wrong funded Sprout corpus/profile binding")
    prefix = _index(corpus, "prefix.index.jsonl", manifest["indexSha256"])
    control_index = _index(corpus, "controls.index.jsonl", manifest["controlsSha256"])
    controls = {row["name"]: row for row in control_index}
    require([row["height"] for row in prefix] == list(range(112)), "funded corpus is not its complete 0–111 prefix")
    originals = [_original_bytes(corpus, row) for row in prefix]
    snapshots, anchor_map, anchor_sets = [], {}, []
    frontier = Frontier()
    for row, raw in zip(prefix, originals, strict=True):
        source = original(raw)
        require(source["blockHash"] == row["blockHash"], "funded corpus block identity differs")
        if snapshots:
            require(source["parentHash"] == prefix[row["height"] - 1]["blockHash"], "original history has a parent gap")
        frontier = frontier.append(tuple(undisplay(leaf["value"]) for leaf in source["leaves"]))
        snapshot = frontier.observe()
        snapshots.append(snapshot)
        anchor_map[snapshot["root"]] = snapshot
        anchor_sets.append(list(anchor_map.values()))
    funding, withdrawal = original(originals[101]), original(originals[109])
    require(funding["leaves"] and withdrawal["leaves"] and {tx["format"] for tx in withdrawal["transactions"]} == {"v4", "v5"},
            "real funded source does not contain its selected funding and mixed withdrawal")
    positives = [Case("funded-mixed-h109", "original-funded", 109, originals[109], snapshots[108], anchor_sets[108], (2, 5, 4, 8)),
                 Case("healthy-h110", "original-successor", 110, originals[110], snapshots[109], anchor_sets[109]),
                 Case("healthy-h111", "original-successor", 111, originals[111], snapshots[110], anchor_sets[110])]
    selected = []
    for name in NAMES:
        row = controls[name]
        require(row["parentHeight"] == 108 and row["parentHash"] == prefix[108]["blockHash"], "foreign funded control parent")
        malformed = name == NAMES[0]
        selected.append(Case(name, "original-control", 109, _original_bytes(corpus, row), snapshots[108],
                             anchor_sets[108], (2, 5) if malformed else (8,), proof=not malformed))

    genuine = originals[109]
    occ = withdrawal["occurrences"]
    header_end = occ[0]["span"][0] - 1  # one-byte transaction count for the selected three-occurrence original
    require(genuine[header_end] == len(occ) == 3, "unexpected selected source block count")
    header, coinbase = genuine[:header_end], genuine[slice(*occ[0]["span"])]
    v5_neighbor = genuine[slice(*occ[1]["span"])]

    def block(*rows: list[tuple[bytes, tuple[bytes, bytes]]], alias=False) -> bytes:
        return (header + bytes([len(rows) + 2]) + coinbase
                + b"".join(_structural_tx(tx, 20 * i, alias=alias) + (v5_neighbor if i == 0 else b"")
                           for i, tx in enumerate(rows))) if rows else header + b"\x01" + coinbase

    old = Frontier().append((sample(200),))
    current = old.append((sample(201), sample(202)))
    retained = [old.observe(), current.observe()]
    pair = lambda i: (sample(i), sample(i + 1))
    first = old.append(pair(1))
    second = first.append(pair(3))
    second_tx = old.append(pair(9))
    left = [(old.root, pair(1)), (first.root, pair(3)), (old.root, pair(5)), (first.root, pair(7))]
    right = [(old.root, pair(9)), (second_tx.root, pair(11)), (current.root, pair(13))]

    def structural(name, raw, before=current.observe(), anchors=retained, **extra):
        return Case(name, "supplied-structural-no-authorization", 109, raw, before, anchors, **extra)

    branch_raw = block(left, right)
    branch = structural("branch-global-separated", branch_raw)
    rows = construct(original(branch_raw), branch.current, branch.anchors)
    require(rows["trace"][-1]["outputRoot"] != rows["global"]["root"], "branch does not distinguish global/interstitial")
    require([row["inputLeafCount"] for row in rows["trace"]] == [1, 3, 1, 3, 1, 3, 3], "wrong branch topology")
    empty = Frontier().observe()
    empty_node = undisplay(empty["root"])
    zeros = (ZERO, ZERO)
    alias_raw = block([(empty_node, zeros), (empty_node, zeros), (empty_node, pair(15))])
    alias = structural("equal-root-different-frontier", alias_raw, empty, [empty])
    alias_source = original(alias_raw)
    last_inputs = [construct(alias_source, empty, [empty], selection=p)["trace"][-1]["inputLeafCount"]
                   for p in ("modern", "zebra", "replace")]
    require(last_inputs == [0, 2, 4], "alias fails to distinguish actual input representations")
    equal = [(old.root, pair(1)), (old.root, pair(1)), (first.root, pair(15))]
    full, almost, one_below = (supplied_count((1 << DEPTH) - n) for n in (0, 2, 1))
    one = Frontier().append((sample(204),))
    form = one.encode()
    noncanonical = {**one.observe(), "frontier": (form[:-1] + b"\x02\0\0").hex()}
    two_leaves = block([(old.root, pair(1))])
    no_leaves = block()
    structural_cases = [
        branch,
        structural("cross-transaction-intermediate", block(left, [(first.root, pair(9)), *right[1:]]), jobs=(8,)),
        structural("forward-intermediate", block([(second.root, pair(1)), *left[1:]], right), jobs=(8,)),
        structural("unknown-original-anchor", block([(sample(199), pair(1))]), jobs=(8,)),
        structural("equal-root-equal-frontier", block(equal)), alias,
        structural("zero-leaves", no_leaves, empty, [], jobs=(4,)),
        structural("supplied-one-leaf-read", no_leaves, one.observe(), [], jobs=(4,)),
        structural("supplied-readable-not-canonical", no_leaves, noncanonical, [], jobs=(4,)),
        structural("supplied-trailing-byte", no_leaves, {**one.observe(), "frontier": form.hex() + "00"}, [], jobs=(4,),
                   append_error="note frontier has trailing bytes"),
        structural("supplied-truncated", no_leaves, {**one.observe(), "frontier": form[:-1].hex()}, [], jobs=(4,),
                   append_error="truncated CompactSize"),
        structural("supplied-fill-to-capacity", two_leaves, almost.observe(), [], jobs=(4,)),
        structural("supplied-full", no_leaves, full.observe(), [], jobs=(4,)),
        structural("supplied-one-over", two_leaves, one_below.observe(), [], jobs=(4,),
                   append_error="Sprout note commitment tree is full"),
        *[structural(f"supplied-carry-{n}", two_leaves, Frontier().append(tuple(sample(i) for i in range(n))).observe(), [],
                     jobs=(4,)) for n in (0, 1, 3, 7, 15, 31)],
    ]
    # This unflagged word is an effective-V2 alias for the original-byte union,
    # but not admitted by the selected NU5 native provider or NU5 consensus.
    study = structural("effective-v2-alias-source-only", block(left[:2], alias=True), jobs=())
    require(original(study.raw)["transactions"][1]["format"] == "effective-v2", "alias selected modern encoding")
    return [*selected, *positives, *structural_cases, study]


def job(case: Case, source: dict, profile: str, kind: int) -> dict:
    tx_index, split_index = (next((tx["txIndex"], 0) for tx in source["transactions"] if tx["splits"])
                             if kind in (2, 5) else (0, 0))
    return dict(blockHash=source["blockHash"], height=case.height, history=None, joinSplitIndex=split_index,
                kind=kind, parentHash=source["parentHash"], previousOutputs=[], profileSha256=profile,
                rawSha256=source["rawSha256"], saplingFrontier="", sproutFrontier=case.current["frontier"] if kind == 4 else "",
                sproutAnchorTrees=[{k: row[k] for k in ("root", "frontier")} for row in case.anchors] if kind == 8 else [],
                txIndex=tx_index)


def requests(selected: list[Case], profile: str) -> list[dict]:
    request = [frame(command="hello")]
    for case in selected:
        if not case.jobs:
            continue
        source = original(case.raw)
        request.append(frame(command="project", rawBlock=case.raw.hex()))
        request.extend(frame(command="execute", jobs=[job(case, source, profile, kind)]) for kind in case.jobs)
    return [*request, frame(command="close")]


def case_expectation(case: Case, source: dict, kind: int, selection: str) -> dict:
    if kind == 2:
        return {"ok": True, "code": "ok"}
    if kind == 5:
        return {"ok": case.proof, "code": "ok" if case.proof else "sprout_groth16", "proofs": 1}
    if kind == 4:
        current = checked(case.current).append(tuple(undisplay(row["value"]) for row in source["leaves"])).observe()
        return {"ok": True, "code": "ok", "sproutRoot": current["root"], "sproutFrontier": current["frontier"]}
    try:
        trace = construct(source, case.current, case.anchors, selection=selection)["trace"]
    except Refusal as error:
        if str(error).startswith("missing anchor at "):
            return {"ok": False, "code": "sprout_anchor", "anchorTrace": []}
        raise
    return {"ok": True, "code": "ok", "anchorTrace": [{k: v for k, v in row.items() if not k.endswith("LeafCount")} for row in trace]}
