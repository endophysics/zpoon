"""Frozen Sapling compression vectors and their independent derivation.

Provenance: Zcash protocol revision fe4349d6a619e05226c261a9b2517c86a5fe18bf,
protocol/protocol.tex SHA-256 a38687446ed5be85e54d82e8879fc8137e45546dfe96dea33b48290c76cac3a8;
sections jubjub, concretegrouphashjubjub, concretepedersenhash,
saplingmerklecrh, concreteextractorjubjub and beacon. Reproduce with
`python3 tools/sapling_tree_vectors.py`. The derivation uses only hashlib and
integer arithmetic, not the SDK, native provider, tree code, or frozen outputs.
Vector agreement is testing, not a proof of the Pedersen interpretation.

The 516 meaningful bits are six little-endian bottom-up level bits (31 minus
the root-based protocol layer), then ordered 255-bit little-endian children.
The 65-byte transport has four zero high padding bits; these are not hashed.
The final 516 bits need no three-bit chunk padding. Output is the canonical
32-byte little-endian u-coordinate of the resulting Jubjub point.
"""
from hashlib import blake2s
from types import MappingProxyType

Q = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
D = -10240 * pow(10241, -1, Q) % Q
URS = b"096b36a5804bfacef1691e173c366a47ff5ba84a44f26ddd7e8d9f79d5b42df0"
CASES = MappingProxyType({"valid": (7, Q - 1, 5), "bottom-level": (0, Q - 1, 5),
                          "root-level": (31, Q - 1, 5), "reversed": (7, 5, Q - 1)})
EXPECTED = MappingProxyType({
    "valid": bytes.fromhex("b6073244298ccb0a51bd2886750ebdc7eaef4ad47b52c18b6c43f9c80ea2686d"),
    "bottom-level": bytes.fromhex("487bde3dc2455fe7280d1d7da4dca46c86208860274ff3fdde76c2fe30590b37"),
    "root-level": bytes.fromhex("a3402bec4570194ecef561aac769f7bafd00aefa11aae73220929764b37bb711"),
    "reversed": bytes.fromhex("efd0be311d830229358bcfde5f315ff457a184bf91d3359a28733ca166670f4f"),
})


def expected_query(name):
    """The complete fixed provider request, including its association fields."""
    level, left, right = CASES[name]
    return {"job": 1, "round": 0, "candidate": "00" * 32, "parent": "00" * 32,
            "rawSha256": "00" * 32, "pool": "sapling", "phase": "next", "position": 0,
            "level": level, "left": left.to_bytes(32, "little").hex(),
            "right": right.to_bytes(32, "little").hex(), "domain": "Zcash_PH",
            "message": (level | left << 6 | right << 261).to_bytes(65, "little").hex()}


def check_vector(name, query, node):
    """Return whether the actual complete request and bytes match the frozen case."""
    return name in EXPECTED and query == expected_query(name) and node == EXPECTED[name]


def _sqrt(n):
    """Tonelli-Shanks in the Jubjub base field; None for a nonsquare."""
    n %= Q
    if n == 0:
        return 0
    if pow(n, (Q - 1) // 2, Q) != 1:
        return None
    t, s = Q - 1, 0
    while t % 2 == 0:
        t //= 2
        s += 1
    z = 2
    while pow(z, (Q - 1) // 2, Q) != Q - 1:
        z += 1
    c, x, b, m = pow(z, t, Q), pow(n, (t + 1) // 2, Q), pow(n, t, Q), s
    while b != 1:
        i, v = 1, b * b % Q
        while v != 1:
            v = v * v % Q
            i += 1
        g = pow(c, 1 << (m - i - 1), Q)
        x, c = x * g % Q, g * g % Q
        b, m = b * c % Q, i
    return x


def _add(p, r):
    u, v = p
    x, y = r
    t = D * u * x * v * y % Q
    return ((u * y + v * x) * pow((1 + t) % Q, -1, Q) % Q,
            (v * y + u * x) * pow((1 - t) % Q, -1, Q) % Q)


def _mul(n, point):
    if n < 0:
        return _mul(-n, (-point[0] % Q, point[1]))
    result = (0, 1)
    while n:
        if n & 1:
            result = _add(result, point)
        point = _add(point, point)
        n >>= 1
    return result


def _generator(index):
    for nonce in range(256):
        digest = blake2s(URS + index.to_bytes(4, "little") + bytes([nonce]),
                         digest_size=32, person=b"Zcash_PH").digest()
        encoded = int.from_bytes(digest, "little")
        sign, v = encoded >> 255, encoded & ((1 << 255) - 1)
        if v >= Q:
            continue
        # -u^2 + v^2 = 1 + d*u^2*v^2
        u = _sqrt((v * v - 1) * pow((1 + D * v * v) % Q, -1, Q))
        if u is None or (u == 0 and sign):
            continue
        if u % 2 != sign:
            u = Q - u
        point = _mul(8, (u, v))
        if point != (0, 1):
            return point
    raise ValueError("group hash exhausted")


def derive(level, left, right):
    """Offline reproducibility calculation; never called by check_vector."""
    message = level | left << 6 | right << 261
    points = [_generator(i) for i in range(3)]
    total = (0, 1)
    for segment in range(3):
        scalar = 0
        for j in range(min(63, 172 - 63 * segment)):
            chunk = (message >> (3 * (segment * 63 + j))) & 7
            scalar += (-1 if chunk & 4 else 1) * (1 + (chunk & 1) + 2 * ((chunk >> 1) & 1)) * (1 << (4 * j))
        total = _add(total, _mul(scalar, points[segment]))
    return total[0].to_bytes(32, "little")


if __name__ == "__main__":
    for name, args in CASES.items():
        print(name, derive(*args).hex())
