#!/usr/bin/env python3
"""Check retained local points using the pinned protocol's independent group arithmetic.

The reference adds individual signed *points* at every window. It does not
use Lean's Horner scalars, projective ladder, generator table, or output log
as an oracle. Source identities and actual SDK observations are separate.
"""

import argparse
import json
from functools import lru_cache
from hashlib import blake2s
from pathlib import Path

from sapling_tree_vectors import D, Q, URS, EXPECTED, _add, _mul, _sqrt, expected_query
from review_transport import archive_files, digest, load

R = 6554484396890773809930967563523245729705921265872317281365359162392183254199
PH = b"Zcash_PH"
IDENTITY = (0, 1)
SMALL = [(1, 0), (1, 1), (2, 1), (3, 1), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7)]
WIDTHS = (188, 189, 190, 377, 378, 379, 516, 582)
GD = 0xD005
PKD = (1 << 256) - 1
VALUE = 0x1020304050607080
EMPTY_ROOT = bytes.fromhex("3e49b5f954aa9d3545bc6c37744661eea48d7c34e3000d82b7f0010c30f4c2fb")[::-1].hex()


def require(condition, label):
    if not condition:
        raise ValueError(label)


def le(n, width=32):
    return n.to_bytes(width, "little").hex()


def from_le(text):
    return int.from_bytes(bytes.fromhex(text), "little")


@lru_cache(maxsize=None)
def group_generator(domain, message):
    for nonce in range(256):
        digest = blake2s(URS + message + bytes([nonce]), person=domain).digest()
        encoded = int.from_bytes(digest, "little")
        sign = encoded >> 255
        v = (encoded & ((1 << 255) - 1))
        if v >= Q:
            continue
        u = _sqrt((v * v - 1) * pow((1 + D * v * v) % Q, -1, Q))
        if u is None or (u == 0 and sign):
            continue
        if u % 2 != sign:
            u = Q - u
        point = _mul(8, (u, v))
        if point != IDENTITY:
            return point
    raise ValueError("exhausted FindGroupHash")


@lru_cache(maxsize=None)
def weighted_family(segment, window, change):
    if window == 0:
        domain = b"Zcash_cv" if change == "family" else PH
        i = segment + (change == "index")
        order = "big" if change == "endian" else "little"
        return group_generator(domain, i.to_bytes(4, order))
    return _mul(8 if change == "weight" else 16, weighted_family(segment, window - 1, change))


@lru_cache(maxsize=None)
def contribution(segment, window, digit, change):
    return _mul(digit, weighted_family(segment, window, change))


def bits(n, width):
    return [(n >> i) & 1 for i in range(width)]


def hash_point(bitstream, change=None):
    padded = [*bitstream, *([0] * ((-len(bitstream)) % 3))]
    result = IDENTITY
    for start in range(0, len(padded), 3):
        i = start // 3
        a, b, sign = padded[start:start + 3]
        if change == "sign":
            sign = 1 - sign
        magnitude = 1 + a + 2 * b
        digit = -magnitude if sign else magnitude
        local = i if change == "reset" else i % 63
        result = _add(result, contribution(i // 63, local, digit, change))
    return result


def point_fields(p):
    u, v = p
    return {"u": le(u), "v": le(v), "encoded": le(v | (u & 1) << 255)}


def tree_point(level, left, right, change=None):
    message = bits(level, 6) + bits(left, 255) + bits(right, 255)
    if change == "520":
        message += [0] * 4
    return hash_point(message, change)


def note_point(r, change=None):
    prefix = bits(63 if change != "prefix" else 0, 6)
    point = hash_point(prefix + bits(VALUE, 64) + bits(GD, 256) + bits(PKD, 256))
    domain = b"Zcash_cv" if change == "randomness" else PH
    return _add(point, _mul(r, group_generator(domain, b"r")))


def cases():
    """Independent inventory and full expected output; no candidate inputs."""
    sink = {}

    def row(kind, name, **entries):
        sink[kind, name] = {"kind": kind, "name": name, **entries}

    def generic(name, width, n, budget=6, domain=PH, refusal=None):
        row("hash", name, width=width, message=le(n, (width + 7) // 8), budget=budget,
            domain=domain.hex(), result=point_fields(hash_point(bits(n, width))) if refusal is None else refusal)

    generic("empty", 0, 0, refusal="empty")
    for n, value in SMALL:
        generic(f"bits-{n}-{value}", n, value)
    for n in WIDTHS:
        generic(f"width-{n}", n, (1 << n) - 1 - (1 << (n // 2)))
    generic("budget", 190, (1 << 189) + 5, budget=1, refusal="budget")
    generic("domain", 12, 0x321, domain=b"Zcash_gd", refusal={"missingBase": 0})
    generic("missing-base", 1135, (1 << 1134) + 5, budget=7, refusal={"missingBase": 6})
    require(sink["hash", "bits-1-1"]["result"] == sink["hash", "bits-3-1"]["result"], "zero padding")

    def tree(name, level, left, right):
        point = tree_point(level, left, right)
        u = le(point[0])
        row("tree", name, level=level, left=le(left), right=le(right),
            message=le(level | left << 6 | right << 261, 65), transport=u, canonical=u, circuit=u,
            **point_fields(point))

    for level in range(32):
        tree(f"layer-{31 - level}", level, Q - 1, 5 + level)
    tree("valid", 7, Q - 1, 5)
    tree("reversed", 7, 5, Q - 1)
    require(bytes.fromhex(sink["tree", "valid"]["u"]) == EXPECTED["valid"], "frozen protocol vector")
    row("transport", "rejected", wrongDomain=True, short=True, highBits=True, long=True)
    nc = (1 << 255) - 1
    row("circuit", "noncanonical", layer=31, left=nc, right=9, u=le(tree_point(0, nc, 9)[0]))
    for name, r in [("zero", 0), ("last-canonical", R-1), ("modulus", R), ("wide", (1 << 252)-1), ("repeated", 0)]:
        p = note_point(r)
        row("note", name, gd=le(GD), pkd=le(PKD), value=VALUE, rcm=r,
            canonical=le(p[0]) if r < R else None, **point_fields(p))
    require(sink["note", "modulus"]["u"] == sink["note", "zero"]["u"], "subgroup reduction")
    row("value", "negative-balance", **point_fields(_mul(-7, group_generator(b"Zcash_cv", b"r"))))
    u = 1
    for i in range(33):
        row("empty", str(i), u=le(u))
        if i < 32:
            u = tree_point(i, u, u)[0]
    require(sink["empty", "32"]["u"] == EMPTY_ROOT, "published empty root")
    return sink


def verify_local(rows, expected):
    seen = {}
    for row in rows:
        key = row["kind"], row["name"]
        require(key not in seen, f"duplicate {key}")
        seen[key] = row
    require(seen.keys() == expected.keys(), "missing or foreign semantic cases")
    for key in expected:
        require(seen[key] == expected[key], f"protocol disagreement at {key}")


def challenges(rows, expected):
    # These are coupled observation/expectation controls, not mutated-source runs.
    # Change full coordinates and all coupled extract fields, leaving the frozen
    # input bytes and case inventory in place. The independent computation rejects.
    row = expected["tree", "valid"]
    left, right = from_le(row["left"]), from_le(row["right"])
    variants = [(change, row, point_fields(tree_point(7, left, right, change)))
                for change in ("sign", "weight", "reset", "index", "endian", "family", "520")]
    variants += [("extract-v", row, {"u": row["v"]}),
                 ("reduce-circuit", expected["circuit", "noncanonical"],
                  {"u": le(tree_point(0, ((1 << 255)-1) % Q, 9)[0])})]
    variants += [(change, expected["note", "last-canonical"], point_fields(note_point(R-1, change)))
                 for change in ("prefix", "randomness")]
    for name, original, changes in variants:
        mutated = {**original, **changes}
        if original["kind"] == "tree":
            mutated.update((field, mutated["u"]) for field in ("transport", "canonical", "circuit"))
        if original["kind"] == "note":
            mutated["canonical"] = mutated["u"]
        require(mutated != original, f"ineffective challenge {name}")
        altered = [mutated if observed == original else observed for observed in rows]
        try:
            verify_local(altered, expected)
        except ValueError as exc:
            require(str(exc) == f"protocol disagreement at {(original['kind'], original['name'])}",
                    f"wrong stage for {name}: {exc}")
        else:
            raise ValueError(f"challenge survived: {name}")
    return len(variants)


def read_jsonl(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def verify_index(folder, expected):
    index = folder / "index.json"
    require(digest(index) == expected, "index identity")
    files = load(index)["files"]
    require(archive_files(folder) == {"index.json", *files}, "index inventory")
    for name, identity in files.items():
        path = folder / name
        require(path.stat().st_size == identity["bytes"] and digest(path) == identity["sha256"],
                f"index dependency: {name}")


def sdk_requests():
    return [[expected_query(name)] for name in EXPECTED]


def sdk_bad_pool_request():
    return [{**expected_query("valid"), "pool": "orchard"}]


def verify_sdk(requests, replies):
    require(requests == sdk_requests(), "wrong native requests")
    require(len(replies) == len(requests), "wrong native reply count")
    for name, call, reply in zip(EXPECTED, requests, replies):
        require(reply == [{"request": call[0], "result": EXPECTED[name].hex()}], f"SDK mismatch {name}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("bundle", type=Path, nargs="?", default=Path(__file__).parent)
    cli.add_argument("--requests", action="store_true", help="print the independent SDK request stream")
    cli.add_argument("--wrong-pool", action="store_true", help="print the independent wrong-pool control")
    cli.add_argument("--index", help="sha256 of the separately sealed actual-subset index")
    args = cli.parse_args()
    if args.wrong_pool:
        print(json.dumps(sdk_bad_pool_request(), separators=(",", ":")))
        return
    if args.requests:
        for request in sdk_requests():
            print(json.dumps(request, separators=(",", ":")))
        return
    folder = args.bundle
    if args.index:
        verify_index(folder, args.index)
    expected = cases()
    rows = read_jsonl(folder / "lean.jsonl")
    verify_local(rows, expected)
    verify_sdk(read_jsonl(folder / "sdk.stdin.jsonl"), read_jsonl(folder / "sdk.stdout.jsonl"))
    require(read_jsonl(folder / "wrong-pool.stdin.jsonl") == [sdk_bad_pool_request()], "wrong-pool input")
    bad = load(folder / "wrong-pool.result.json")
    require(bad["status"] != 0 and bad["stdout"] == "" and
            "unexpected Sapling pool or domain" in bad["stderr"], "wrong-pool refusal")
    print(f"ok: {len(rows)} exact local observations, {len(EXPECTED)} SDK operations, "
          f"{challenges(rows, expected)} coupled observation controls")


if __name__ == "__main__":
    main()
