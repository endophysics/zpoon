"""Affine reference for the selected Zcash protocol's Pallas GroupHash.

Source: zcash/zips fe4349d6a619e05226c261a9b2517c86a5fe18bf, protocol.tex
§ Group Hash into Pallas and Vesta (concretegrouphashpallasandvesta).
The map tests *both* affine cubics directly rather than porting the SDK's
Jacobian arithmetic or its nonsquare-root shortcut.
"""

import hashlib

Q = 0x40000000000000000000000000000000224698FC094CF91B992D30ED00000001
R = 0x40000000000000000000000000000000224698FC0994A8DD8C46EB2100000001
A = 0x18354A2EB0EA8C9C49BE2D7258370742B74134581A27A59F92BB4B0B657A014B
B, Z = 1265, -13
SUFFIX = b"-pallas_XMD:BLAKE2b_SSWU_RO_"
MAX_DOMAIN = 255 - len(SUFFIX)
IDENTITY = "00" * 32
ISO = (
    0x0E38E38E38E38E38E38E38E38E38E38E4081775473D8375B775F6034AAAAAAAB,
    0x3509AFD51872D88E267C7FFA51CF412A0F93B82EE4B994958CF863B02814FB76,
    0x17329B9EC525375398C7D7AC3D98FD13380AF066CFEB6D690EB64FAEF37EA4F7,
    0x1C71C71C71C71C71C71C71C71C71C71C8102EEA8E7B06EB6EEBEC06955555580,
    0x1D572E7DDC099CFF5A607FCCE0494A799C434AC1C96B6980C47F2AB668BCD71F,
    0x325669BECAECD5D11D13BF2A7F22B105B4ABF9FB9A1FC81C2AA3AF1EAE5B6604,
    0x1A12F684BDA12F684BDA12F684BDA12F7642B01AD461BAD25AD985B5E38E38E4,
    0x1A84D7EA8C396C47133E3FFD28E7A09507C9DC17725CCA4AC67C31D8140A7DBB,
    0x3FB98FF0D2DDCADD303216CCE1DB9FF11765E924F745937802E2BE87D225B234,
    0x025ED097B425ED097B425ED097B425ED0AC03E8E134EB3E493E53AB371C71C4F,
    0x0C02C5BCCA0E6B7F0790BFB3506DEFB65941A3A4A97AA1B35A28279B1D1B42AE,
    0x17033D3C60C68173573B3D7F7D681310D976BBFABBC5661D4D90AB820B12320A,
    0x40000000000000000000000000000000224698FC094CF91B992D30ECFFFFFDE5,
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(message):
    return hashlib.blake2b(message, digest_size=64, person=bytes(16)).digest()


def xor(left, right):
    return bytes(x ^ y for x, y in zip(left, right, strict=True))


def xmd(dst, message):
    tag = dst + bytes([len(dst)])
    b0 = digest(bytes(128) + message + b"\x00\x80\x00" + tag)
    b1 = digest(b0 + b"\x01" + tag)
    b2 = digest(xor(b0, b1) + b"\x02" + tag)
    return b0, b1, b2


def sqrt(value):
    """Tonelli–Shanks over the canonical base field; None for a nonsquare."""
    value %= Q
    if value == 0:
        return 0
    if pow(value, (Q - 1) // 2, Q) != 1:
        return None
    # Q - 1 = odd * 2^32, with Z a nonsquare.
    odd, k = (Q - 1) >> 32, 32
    root, v, t = pow(value, (odd + 1) // 2, Q), pow(value, odd, Q), pow(Z, odd, Q)
    while v != 1:
        i, vv = 1, v * v % Q
        while vv != 1:
            i += 1
            vv = vv * vv % Q
        s = pow(t, 1 << (k - i - 1), Q)
        k, t = i, s * s % Q
        root, v = root * s % Q, v * t % Q
    return root


def cubic(x, a=A, b=B):
    return ((x * x + a) * x + b) % Q


def on_curve(point, a, b):
    return point is None or point[1] ** 2 % Q == cubic(point[0], a, b)


def map_components(u):
    """Return x, unnormalized root, ta, and whether the first root was square."""
    z_u2 = Z * u**2 % Q
    ta = z_u2 * (z_u2 + 1) % Q
    x = B * (ta + 1) * pow(A * (Z if ta == 0 else -ta), -1, Q) % Q
    y = sqrt(cubic(x))
    if y is not None:
        return x, y, ta, True
    x = z_u2 * x % Q
    y = sqrt(cubic(x))
    require(y is not None, "SWU produced neither square branch")
    return x, y, ta, False


def map_point(u):
    x, y, _, _ = map_components(u)
    return x, y if (y - u) % 2 == 0 else -y % Q


def add(left, right, a=A):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    x2, y2 = right
    if x == x2:
        if (y + y2) % Q == 0:
            return None
        slope = (3 * x**2 + a) * pow(2 * y, -1, Q) % Q
    else:
        slope = (y2 - y) * pow(x2 - x, -1, Q) % Q
    xx = (slope**2 - x - x2) % Q
    return xx, (slope * (x - xx) - y) % Q


def horner(x, coeffs):
    out = 0
    for c in coeffs:
        out = (out * x + c) % Q
    return out


def isogeny(point):
    if point is None:
        return None
    x, y = point
    dx = horner(x, (1, *ISO[4:6]))
    dy = horner(x, (1, *ISO[10:]))
    require(dx != 0 and dy != 0, "affine rational pole is outside IsoPallas(Fq)")
    return (horner(x, ISO[:4]) * pow(dx, -1, Q) % Q,
            y * horner(x, ISO[6:10]) * pow(dy, -1, Q) % Q)


def encoding(point):
    require(on_curve(point, 0, 5), "not on Pallas")
    if point is None:
        return IDENTITY
    x, y = point
    return (x + (y % 2 << 255)).to_bytes(32, "little").hex()


def coords(point):
    return None if point is None else list(map(str, point))


def parse_coords(point):
    return None if point is None else tuple(map(int, point))


def jacobian_to_affine(point):
    x, y, z = (int(value, 16) for value in point)
    if z == 0:
        return None
    return (x * pow(z, -2, Q) % Q, y * pow(z, -3, Q) % Q)


def from_expansion(dst, b0, b1, b2):
    u0, u1 = (int.from_bytes(b, "big") % Q for b in (b1, b2))
    q0, q1 = map_point(u0), map_point(u1)
    return dict(dst=dst.hex(), b0=b0.hex(), b1=b1.hex(), b2=b2.hex(),
                u0=str(u0), u1=str(u1), q0=coords(q0), q1=coords(q1),
                encoding=encoding(isogeny(add(q0, q1))))


def evaluate(request, fixed):
    op = request['op']
    if op == 'hash':
        dst = bytes.fromhex(request['domain']) + SUFFIX
        if len(dst) > 255:
            return {'error': 'domain'}
        return from_expansion(dst, *xmd(dst, bytes.fromhex(request['message'])))
    if op == 'map':
        return {'q': coords(map_point(int(request['u'])))}
    if op == 'combine':
        return {'encoding': encoding(isogeny(add(parse_coords(request['q0']), parse_coords(request['q1']))))}
    if op == 'fixed':
        return {'encoding': encoding(fixed[request['name']])}
    raise ValueError(f'unknown operation {op}')
