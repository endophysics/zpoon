"""Ordinary-round Orchard Poseidon and affine nullifiers; imports no candidate code."""

import ast
import hashlib
import re

from grouphash import reference as curve

Q, R = curve.Q, curve.R
CAPACITY = 1 << 65
CUTS = (1, 4, 6, 32, 60, 61, 64)
SAGE_SHA256 = "900eb6b4e8d88c5526e48a26eeebf397452cbe5b941ae624adcf5276008abb1f"


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def table(path):
    raw = path.read_bytes()
    need(hashlib.sha256(raw).hexdigest() == SAGE_SHA256, "cited reference identity")
    source = raw.decode()
    read = lambda name: ast.literal_eval(re.search(rf"^{name} = (\[.*?^\])", source, re.M | re.S)[1])
    rc, mds = read("round_constants"), read("MDS_matrix")
    for shape, rows in [(64, rc), (3, mds)]:
        need(len(rows) == shape and all(len(row) == 3 and all(0 <= x < Q for x in row) for row in rows),
             "selected table shape/range")
    return rc, mds


def encode(n):
    return n.to_bytes(32, "little").hex()


def integer(s):
    return int.from_bytes(bytes.fromhex(s), "little")


def field(s):
    n = integer(s)
    if len(s) != 64 or n >= Q:
        raise ValueError("noncanonical field")
    return n


def point(s):
    n = integer(s)
    if len(s) != 64:
        raise ValueError("point width")
    if n == 0:
        return None
    x, sign = n & ((1 << 255) - 1), n >> 255
    if not 0 < x < Q:
        raise ValueError("noncanonical point x")
    y = curve.sqrt((x**3 + 5) % Q)
    if not y:
        raise ValueError("noncanonical point square root")
    return x, (y if y & 1 == sign else Q - y)


def negate(pt):
    return None if pt is None else (pt[0], -pt[1] % Q)


def add(p, q):
    return curve.add(p, q, 0)


def mul(n, p):
    result = None
    while n:
        if n & 1:
            result = add(result, p)
        n >>= 1
        p = add(p, p)
    return result


def base(msg=b"K"):
    request = dict(op="hash", domain=b"z.cash:Orchard".hex(), message=msg.hex())
    return point(curve.evaluate(request, {})["encoding"])


def permute(state, tables, *, mode=None):
    rc, mds = tables
    if mode == "transposed-mds":
        mds = list(zip(*mds, strict=True))
    trace = {}
    for i in range(64):
        if (mode == "omit-full" and i == 63 or mode == "omit-partial" and i == 59 or
                mode == "28-partial-rows" and 32 <= i < 60):
            continue
        ci = (i + 1) % 64 if mode == "constants-shifted" else i
        t = [(x + c) % Q for x, c in zip(state, rc[ci], strict=True)]
        for j in range(3):
            if i < 4 or i >= 60 or j == (1 if mode == "wrong-partial-coordinate" else 0):
                t[j] = pow(t[j], 5, Q)
        state = tuple(sum(x * a for x, a in zip(t, row, strict=True)) % Q for row in mds)
        if i + 1 in CUTS:
            trace[i + 1] = tuple(map(encode, state))
    return state, trace


def hash_words(a, b, tables):
    return permute((a, b, CAPACITY), tables)[0][0]


def derive(h, psi, cm, k, modulus=Q):
    result = add(mul((h + psi) % modulus, k), cm)
    return encode(0 if result is None else result[0])


def expected(request, tables, k):
    try:
        a, b = field(request["nk"]), field(request["rho"])
        h = hash_words(a, b, tables)
        if request["op"] == "hash":
            return encode(h)
        return derive(h, field(request["psi"]), point(request["cm"]), k)
    except ValueError:
        return None


def hash_case(label, nk, rho):
    return dict(case=label, op="hash", nk=encode(nk), rho=encode(rho))


def nf_case(label, nk, rho, psi, cm):
    return dict(hash_case(label, nk, rho), op="derive", psi=encode(psi), cm=curve.encoding(cm))


def cases(tables, k):
    hashes = [hash_case(name, a, b) for name, a, b in [
        ("zero", 0, 0), ("one-repeated", 1, 1), ("key-first", 1, 2), ("swapped", 2, 1),
        ("q-minus-one", Q - 1, 0), ("boundary-repeated", Q - 1, Q - 1), ("zero-one", 0, 1),
    ]]
    h = hash_words(1, 2, tables)
    need(1 < h < Q - 1, "chosen wrap vector must cover all three sums")
    t0 = Q - h
    h0 = hashes[2]
    result = [*hashes, dict(h0, case="at-q-field", nk=encode(Q)),
              dict(h0, case="short-field", nk=h0["nk"][:-2]),
              dict(h0, case="trailing-field", rho=h0["rho"] + "00"),
              dict(h0, case="reverse-canonical", nk=bytes.fromhex(h0["nk"])[::-1].hex()),
              dict(h0, case="reverse-out-of-range", nk=bytes.fromhex(encode(255))[::-1].hex())]
    nf = nf_case("below-q", 1, 2, t0 - 1, None)
    result.extend([nf, nf_case("at-q-zero", 1, 2, t0, None), nf_case("above-q", 1, 2, t0 + 1, None),
                   nf_case("cancelling-commitment", 1, 2, t0 + 1, negate(k)),
                   nf_case("positive-sign", 1, 2, t0 + 1, k),
                   nf_case("equal-x-negative-sign", 1, 2, t0, negate(k)),
                   nf_case("equal-x-positive-sign", 1, 2, t0, k),
                   dict(nf, case="point-sign-only", cm=encode(1 << 255)),
                   dict(nf, case="point-at-q", cm=encode(Q)),
                   dict(nf, case="point-trailing", cm="00" * 33)])
    return result


def controls(tables, k):
    data = (1, 2, CAPACITY)
    full, trace = permute(data, tables)
    h = full[0]
    answers = {}
    for mode in ("transposed-mds", "omit-full", "omit-partial", "28-partial-rows",
                 "constants-shifted", "wrong-partial-coordinate"):
        changed, steps = permute(data, tables, mode=mode)
        first = next(cut for cut in CUTS if steps.get(cut) != trace[cut])
        need(h != changed[0], mode)
        answers[mode] = dict(observed=encode(changed[0]), firstDifferentCut=first)
    wrong_capacity = permute((1, 2, 0), tables)[0]
    pad = permute(full, tables)[0][0]  # an incorrectly appended all-zero rate block
    combined = ((1 + (2 << 256)) % Q, 0, CAPACITY)
    other = {"second-output": full[1], "wrong-capacity": wrong_capacity[0],
             "extra-padding": pad, "concatenated-bytes": permute(combined, tables)[0][0]}
    for key, value in other.items():
        need(h != value, key)
        answers[key] = dict(observed=encode(value))
    t0 = Q - h
    for name, result, want in [
        ("scalar-modulus-first", derive(h, t0, None, k, R), encode(0)),
        ("wrong-fixed-base", derive(h, t0 + 1, None, base(b"G")), derive(h, t0 + 1, None, k)),
        ("ignore-commitment-sign", derive(h, t0 + 1, k, k), encode(0)),
    ]:
        need(result != want, name)
        answers[name] = dict(observed=result, expected=want)
    return answers


def audit_tables(lean, sdk, tables, sdk_observed, k):
    def raw_words(entries):
        need(all(0 <= limb < 2**64 for entry in entries for limb in entry), "non-u64 limb")
        ns = [sum(x << (64*i) for i, x in enumerate(entry)) for entry in entries]
        need(all(n < Q for n in ns), "noncanonical constant")
        return ns

    def tables_from_lean(source):
        word = r"fromRaw ((?:\d+ ){3}\d+)"
        rounds = source.split('def roundConstants')[1].split('def mds')[0]
        row_pattern = rf"^\s*\| (\d+) => \{{ x0 := {word}, x1 := {word}, x2 := {word} \}}"
        triples = re.findall(row_pattern, rounds, re.M)
        need([int(index) for index, *_ in triples] == list(range(64)), "Lean round index or coordinate order")
        values = [words for _, *row in triples for words in row]
        coefficients = r"^\s*\| (\d+), (\d+) => " + word
        for key in ('def mds :', 'def mdsInv :'):
            rows = re.findall(coefficients, source.split(key)[1].split('  | _, _')[0], re.M)
            need([(int(i), int(j)) for i, j, _ in rows] == [(i, j) for i in range(3) for j in range(3)],
                 "Lean MDS row/column index")
            values.extend(words for _, _, words in rows)
        return [list(map(int, words.split())) for words in values]

    rc, mds = tables
    rust = sdk.read_text()
    lean = lean.read_text()
    ck = ('roundConstants', 'mds', 'mdsInverse')
    lr = raw_words(tables_from_lean(lean))
    rr = raw_words([[int(x.replace("_", ""), 16) for x in re.findall(r"0x[\da-f_]+", words)]
                    for words in re.findall(r"from_raw\(\[([^]]+)\]\)", rust)])
    observed = [field(n) for key in ck for row in sdk_observed[key] for n in row]
    want = [n for section in (rc, mds) for row in section for n in row]
    need(len(lr) == len(rr) == len(observed) == 210 and lr == rr == observed and lr[:201] == want,
         "reference/SDK/Lean parameter disagreement")
    inv = [lr[i:i+3] for i in range(201, 210, 3)]
    need(all(sum(a * b for a, b in zip(row, col, strict=True)) % Q == (i == j)
             for i, row in enumerate(mds) for j, col in enumerate(zip(*inv, strict=True))), "MDS inverse")
    need(curve.encoding(k) == sdk_observed['K'], "GroupHash K source vs SDK")
    return {"roundConstants": 192, "mds": 9, "mdsInverse": 9, "K": sdk_observed['K']}
