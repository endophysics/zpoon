#!/usr/bin/env python3
"""Emit slope hints for the kernel-checked Pallas order witness."""

P = 0x40000000000000000000000000000000224698FC094CF91B992D30ED00000001
R = 0x40000000000000000000000000000000224698FC0994A8DD8C46EB2100000001
INFINITY = (0, 0)
WITNESS = (P - 1, 2)


def add_with_slope(p, q):
    if p == INFINITY:
        return q, 0
    if q == INFINITY:
        return p, 0
    x, y = p
    u, v = q
    if x == u:
        if (y + v) % P == 0:
            return INFINITY, 0
        num, den = 3 * x * x, 2 * y
    else:
        num, den = v - y, u - x
    slope = (num * pow(den, -1, P)) % P
    out_x = (slope * slope - x - u) % P
    out_y = (slope * (x - out_x) - y) % P
    return (out_x, out_y), slope


def main():
    print("module\n\n@[expose] public section\n\nnamespace Zcash.Primitives.Pallas.Order\n")
    print("/-- Slope hints for the Pallas order witness; regenerate with")
    print("`python3 tools/pallas/order_certificate.py`. Each row is a doubling slope")
    print("and, when the scalar bit is set, a slope for adding the witness. -/")
    print("def slopes : List (Nat × Option Nat) := [")
    p = INFINITY
    for bit in f"{R:b}":
        p, double = add_with_slope(p, p)
        plus = "none"
        if bit == "1":
            p, add = add_with_slope(p, WITNESS)
            plus = f"some {add:#x}"
        print(f"  ({double:#x}, {plus}),")
    if p != INFINITY:
        raise ValueError("trace does not end at infinity")
    print("]\n\nend Zcash.Primitives.Pallas.Order")


if __name__ == "__main__":
    main()
