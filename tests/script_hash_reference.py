#!/usr/bin/env python3
"""Independent integer reference and deliberately wrong algorithm controls.

RIPEMD-160: authors' corrected rmd160.txt. SHA-1: RFC 3174 §§4–6.
No code, tables, or outputs are loaded from the Lean candidate.
"""

MASK = 0xffffffff
IV = (0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0)


def rol(word, count):
    word &= MASK
    return ((word << count) | (word >> (32 - count))) & MASK


def padded(message, endian, defect):
    if defect == "no-final-padding":
        return message[:len(message) // 64 * 64]
    length = len(message) if defect == "byte-length" else len(message) * 8
    if defect == "length-endian":
        endian = "little" if endian == "big" else "big"
    return message + b"\x80" + b"\x00" * ((55 - len(message)) % 64) + length.to_bytes(8, endian)


def groups(s):
    return tuple(tuple(bytes.fromhex(group)) for group in s.split())


# One byte per index/rotation. Each of the five groups has exactly 16 entries.
RI = groups("000102030405060708090a0b0c0d0e0f 07040d010a060f030c000905020e0b08 "
            "030a0e04090f0801020700060d0b050c 01090b0a00080c040d03070f0e050602 "
            "04000509070c020a0e0103080b060f0d")
RIR = groups("050e070009020b040d060f08010a030c 060b0307000d050a0e0f080c04090102 "
             "0f050103070e06090b080c020a00040d 08060401030b0f00050c020d09070a0e "
             "0c0f0a040105080706020d0e0003090b")
RS = groups("0b0e0f0c050807090b0d0e0f06070908 0706080d0b09070f070c0f090b070d0c "
            "0b0d06070e090d0f0e080d06050c0705 0b0c0e0f0e0f0908090e05060806050c "
            "090f050b06080d0c050c0d0e0b080506")
RSR = groups("0809090b0d0f0f050707080b0e0e0c06 090d0f070c08090b07070c07060f0d0b "
             "09070f0b0806060e0c0d050e0d0d0705 0f05080b0e0e060e06090c090c050f08 "
             "08050c090c050e06080d06050f0d0b0b")
RF = (lambda x, y, z: x ^ y ^ z, lambda x, y, z: (x & y) | (~x & z),
      lambda x, y, z: (x | ~y) ^ z, lambda x, y, z: (x & z) | (y & ~z),
      lambda x, y, z: x ^ (y | ~z))
RK = (0, 0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xa953fd4e)
RKR = (0x50a28be6, 0x5c4dd124, 0x6d703ef3, 0x7a6d76e9, 0)


def ripemd160(message, defect=None):
    endian = "big" if defect == "word-endian" else "little"
    data = padded(message, "little", defect)
    h = IV
    for offset in range(0, len(data), 64):
        block = data[offset:offset + 64]
        w = [int.from_bytes(block[i:i + 4], endian) for i in range(0, 64, 4)]

        def lane(indices, rotations, constants, functions):
            a, b, c, d, e = h
            for index, shift, key, logic in zip(indices, rotations, constants, functions):
                for i, count in zip(index, shift):
                    a, b, c, d, e = e, (rol(a + logic(b, c, d) + w[i] + key, count) + e) & MASK, b, rol(c, 10), d
            return a, b, c, d, e

        left = lane(RI, RS, RK, RF)
        right = h if defect == "missing-right-lane" else lane(RIR, RSR, RKR, reversed(RF))
        order = 0 if defect == "recombine" else 3
        h = tuple((h[(i + 1) % 5] + left[(i + 2) % 5] + right[(i + order) % 5]) & MASK for i in range(5))
    return b"".join(w.to_bytes(4, "big" if defect == "output-endian" else "little") for w in h)


def sha1(message, defect=None):
    endian = "little" if defect == "word-endian" else "big"
    data = padded(message, "big", defect)
    h = IV
    for offset in range(0, len(data), 64):
        block = data[offset:offset + 64]
        w = [int.from_bytes(block[i:i + 4], endian) for i in range(0, 64, 4)]
        a, b, c, d, e = h
        for i in range(80):
            if i >= 16:
                w.append(rol(w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16],
                             0 if defect == "schedule-rotation" else 1))
            j = (i if defect != "round-transition" else max(i - 1, 0)) // 20
            f = ((b & c) | (~b & d), b ^ c ^ d, (b & c) | (b & d) | (c & d), b ^ c ^ d)[j]
            k = (0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xca62c1d6)[j]
            a, b, c, d, e = (rol(a, 5) + f + e + w[i] + k) & MASK, a, rol(b, 30), c, d
        h = tuple((x + y) & MASK for x, y in zip(h, (a, b, c, d, e)))
    return b"".join(w.to_bytes(4, "little" if defect == "output-endian" else "big") for w in h)
