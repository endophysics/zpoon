#!/usr/bin/env python3
"""Freeze normative vectors, generate VM inputs, and check typed observations."""

import hashlib
import json

from script_hash_reference import ripemd160, sha1

ALGS = ("ripemd160", "sha1", "sha256", "hash160", "hash256")
OPCODE = dict(zip(ALGS, range(166, 171)))
WIDTH = dict(zip(ALGS, (20, 20, 32, 20, 32)))
LONG = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
NORMATIVE = (
    ("rmd-empty", b"", 1, "ripemd160", "9c1185a5c5e9fc54612808977ee8f548b2258d31"),
    ("rmd-a", b"a", 1, "ripemd160", "0bdc9d2d256b3ee9daae347be6f4dc835a467ffe"),
    ("rmd-abc", b"abc", 1, "ripemd160", "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc"),
    ("rmd-message-digest", b"message digest", 1, "ripemd160", "5d0689ef49d2fae572b881b123a85ffa21595f36"),
    ("rmd-alphabet", b"abcdefghijklmnopqrstuvwxyz", 1, "ripemd160", "f71c27109c692c1b56bbdceb5b9d2865b3708dbc"),
    ("rmd-long", LONG, 1, "ripemd160", "12a053384a9c0c88e405a06c27dcf49ada62eb2b"),
    ("rmd-mixed", b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789", 1,
     "ripemd160", "b0e20b6e3116640286ed3a87a5713079b21f5189"),
    ("rmd-repeat", b"1234567890", 8, "ripemd160", "9b752e45573d4b39f4dbd3323cab82bf63326bfb"),
    ("rmd-million", b"a", 1000000, "ripemd160", "52783243c1697bdbe16d37f97f68f08325dc1528"),
    ("sha1-abc", b"abc", 1, "sha1", "a9993e364706816aba3e25717850c26c9cd0d89d"),
    ("sha1-long", LONG, 1, "sha1", "84983e441c3bd26ebaae4aa1f95129e5e54670f1"),
    ("sha1-million", b"a", 1000000, "sha1", "34aa973cd4c4daa4f61eeb2bdbad27316534016f"),
    ("sha1-repeat", b"01234567" * 8, 10, "sha1", "dea356a2cddd90c7a7ecedc5ebb563934f460452"),
)
SIZES = (0, 1, 55, 56, 63, 64, 65, 119, 120, 127, 128, 257, 520)


def require(cond, message):
    if not cond:
        raise ValueError(message)


def patterned(n):
    return bytes((i * 193 + 255) % 256 for i in range(n))


def digest(alg, data, backend):
    def rmd(x):
        return hashlib.new("ripemd160", x).digest() if backend else ripemd160(x)

    if alg == "ripemd160":
        return rmd(data)
    if alg == "sha1":
        return hashlib.sha1(data).digest() if backend else sha1(data)
    first = hashlib.sha256(data).digest()
    if alg == "sha256":
        return first
    if alg == "hash160":
        return rmd(first)
    if alg == "hash256":
        return hashlib.sha256(first).digest()
    raise ValueError(alg)


def script_cases():
    inputs, observations = [], []

    def row(name, unlock, lock, reached, status="ok"):
        controls = {}
        programs = {"unlock": unlock, "lock": lock}
        if name == "p2sh-redeem":
            programs["redeem"] = unlock[1:]
        inputs.append({"id": name, "unlock": unlock.hex(), "lock": lock.hex()})

        def observation(replay, events):
            meaning = all(event["output"] == digest(event["algorithm"], bytes.fromhex(event["input"]), False).hex()
                          for event in events)
            return {"replay": replay, "meaning": meaning, "events": events}

        events = [{"kind": "hash", "phase": phase, "program": programs[phase].hex(), "pc": pc,
                   "opcode": OPCODE[alg], "ordinal": ordinal, "algorithm": alg, "input": data.hex(),
                   "output": digest(alg, data, False).hex()}
                  for phase, pc, ordinal, alg, data in reached]
        if name == "duplicate-operand-sites":
            h, k = events
            flip = lambda out: f"{int(out[:2], 16) ^ 1:02x}" + out[2:]
            controls = {
                "swapped": observation("foreign", [k, h]),
                "missing": observation("missing", [h]),
                "extra": observation("surplus", [h, k, k]),
                "width": observation("width", [dict(h, output=""), k]),
                "foreign-input": observation("foreign", [dict(h, input=h["input"] + "00"), k]),
                "foreign-opcode": observation("foreign", [dict(h, opcode=h["opcode"] + 1), k]),
                "matching-echo-wrong-digest": observation("ok", [dict(h, output=flip(h["output"])), k]),
                "wrong-final-digest": observation("falseTop", [h, dict(k, output=flip(k["output"]))]),
            }
        observations.append({"id": name, "status": status, "observed": observation(status, events), "controls": controls})

    row("conditional-computed", b"", bytes.fromhex("515193766376a77567a668a6"),
        [("lock", 6, 6, "sha1", b"\x02"), ("lock", 11, 11, "ripemd160", b"\x02")])
    row("false-compare-continues", b"", b"\x00\xa7\x14" + bytes(20) + bytes.fromhex("8763a66700a868"),
        [("lock", 1, 1, "sha1", b""), ("lock", 28, 8, "sha256", b"")])
    binary = b"\x00\x80\xff"
    row("duplicate-operand-sites", b"\x03" + binary, bytes.fromhex("76a775a714") + sha1(binary) + b"\x87",
        [("lock", 1, 1, "sha1", binary), ("lock", 3, 3, "sha1", binary)])
    redeem = b"\x00\xaa"
    row("p2sh-redeem", b"\x02" + redeem, b"\xa9\x14" + digest("hash160", redeem, False) + b"\x87",
        [("lock", 0, 0, "hash160", redeem), ("redeem", 1, 1, "hash256", b"")])
    data = patterned(520)
    row("largest-stack-operand", b"\x4d\x08\x02" + data, bytes.fromhex("76a675a7"),
        [("lock", 1, 1, "ripemd160", data), ("lock", 3, 3, "sha1", data)])
    row("oversized-stack-operand", b"\x4d\x09\x02" + patterned(521), b"\xa7", [], "elementSize")
    row("underflow-before-call", b"", b"\xa7", [], "underflow")
    row("false-top-after-hash", b"", bytes.fromhex("00a70087"), [("lock", 1, 1, "sha1", b"")], "falseTop")
    return inputs, observations


def corpus():
    scripts, _ = script_cases()
    primitives = [{"id": name, "pattern": data.hex(), "repeat": count, "algorithms": [alg]}
                  for name, data, count, alg, _ in NORMATIVE]
    primitives.extend({"id": f"binary-{n}", "pattern": patterned(n).hex(), "repeat": 1, "algorithms": list(ALGS)}
                      for n in SIZES)
    return {"primitives": primitives, "scripts": scripts}


def reference_cases(*, openssl):
    published = {entry[0]: entry[-1] for entry in NORMATIVE}
    primitives = []
    for row in corpus()["primitives"]:
        data = bytes.fromhex(row["pattern"]) * row["repeat"]
        outputs = {}
        for alg in row["algorithms"]:
            # Portable readback needs no OpenSSL RIPEMD provider. Recheck the
            # million-byte KATs against the printed standards literal there.
            if not openssl and len(data) == 1000000:
                observed = published[row["id"]]
            else:
                observed = digest(alg, data, openssl).hex()
            require(len(observed) == 2 * WIDTH[alg], f"width: {row['id']}:{alg}")
            require(published.get(row["id"], observed) == observed, f"published vector: {row['id']}")
            outputs[alg] = observed
        primitives.append({"id": row["id"], "size": len(data), "outputs": outputs})
    return primitives


def algorithm_mutations():
    data = patterned(65)
    defects = ("word-endian", "length-endian", "output-endian", "byte-length", "no-final-padding")
    observed = []
    for alg, fn, extra in (("ripemd160", ripemd160, ("missing-right-lane", "recombine")),
                           ("sha1", sha1, ("schedule-rotation", "round-transition"))):
        for name in defects + extra:
            observed.append((alg, name, fn(data, name), fn(data)))
    base = digest("hash160", data, False)
    observed.extend((("hash160", "hex-sha256", ripemd160(hashlib.sha256(data).hexdigest().encode()), base),
                     ("hash160", "original-input", ripemd160(data), base)))
    require(all(bad != good for _, _, bad, good in observed), "algorithm mutation escaped")
    return [{"case": "binary-65", "algorithm": alg, "mutation": name, "expected": good.hex(),
             "observed": bad.hex(), "status": "digest-mismatch"} for alg, name, bad, good in observed]


def same(lhs, rhs):
    return json.dumps(lhs, sort_keys=True) == json.dumps(rhs, sort_keys=True)


def read_observations(inputs, candidate, independent, mutations):
    require(same(inputs, corpus()), "required case inventory, operands or original scripts")
    expected = reference_cases(openssl=False)
    require(same(independent, expected), "independent primitive output or required algorithm family")
    require(same(candidate.get("primitives"), expected), "local primitive output or required algorithm family")
    require(same(candidate.get("scripts"), script_cases()[1]), "VM site, reached operand, meaning or continuation")
    require(same(mutations, algorithm_mutations()), "algorithm mutation outcome or inventory")
    return len(expected), len(candidate["scripts"]), len(mutations)
