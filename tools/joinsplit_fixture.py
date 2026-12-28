#!/usr/bin/env python3
"""Build the Sprout component of V4Cases' single authorized mixed fixture.

Only this producer uses cryptography's Ed25519/X25519/ChaCha20Poly1305. The
seed labels below are public research fixtures; never use them for chain funds.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess

from joinsplit_reference import personal_hash, public_bytes, require, statement
from sprout_tree_reference import compress, display, read

PARAM = (725523612, "b685d700c60328498fbde589c8c7c484c722b788b265b72af448a5bf0ee55b50")
BRANCH = 0x37A5165B


def label(name: str) -> bytes:
    return hashlib.sha256(b"zpoon public regtest fixture 03 Sprout V4\0" + name.encode("ascii")).digest()


def secret252(name: str) -> bytes:
    raw = label(name)
    return bytes([raw[0] & 15]) + raw[1:]


def prf(domain: int, secret: bytes, other: bytes) -> bytes:
    require(len(secret) == 32 and secret[0] < 16 and len(other) == 32 and 0 <= domain < 16,
            "Sprout PRF domain/secret width")
    return compress(bytes([domain * 16 + secret[0]]) + secret[1:], other)


def commitment(key: bytes, value: int, rho: bytes, randomness: bytes) -> bytes:
    return hashlib.sha256(b"\xb0" + key + value.to_bytes(8, "little") + rho + randomness).digest()


def signing_key():
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

    return Ed25519PrivateKey.from_private_bytes(label("joinSplitPubKey"))


def decode_hex(text: str, width: int | None = None) -> bytes:
    raw = bytes.fromhex(text)
    require(raw.hex() == text and (width is None or len(raw) == width), "noncanonical fixture hex")
    return raw


def encrypt(index: int, hsig: bytes, notes: list[tuple[bytes, bytes, bytes]]) -> tuple[bytes, bytes]:
    from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
    from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

    esk = X25519PrivateKey.from_private_bytes(label(f"ephemeral/{index}"))
    epk = esk.public_key().public_bytes_raw()
    ciphertexts = []
    for ordinal, (ask, rho, r) in enumerate(notes):
        sk = X25519PrivateKey.from_private_bytes(prf(12, ask, b"\x01" + bytes(31)))
        pk = sk.public_key()
        personal = b"ZcashKDF" + bytes([ordinal]) + bytes(7)
        key = personal_hash(hsig + esk.exchange(pk) + epk + pk.public_bytes_raw(), personal)
        plaintext = bytes(9) + rho + r + b"\xf6" + bytes(511)
        ciphertexts.append(ChaCha20Poly1305(key).encrypt(bytes(12), plaintext, None))
    return epk, b"".join(ciphertexts)


def description(index: int, anchor: bytes, pk: bytes) -> tuple[bytes, bytes, bytes, tuple[bytes, bytes]]:
    phi = secret252(f"phi/{index}")
    seed = label(f"randomSeed/{index}")
    spend = [(secret252(f"spend/{index}/{i}"), label(f"old-rho/{index}/{i}"), label(f"old-r/{index}/{i}"))
             for i in range(2)]
    nfs = tuple(prf(14, ask, rho) for ask, rho, _ in spend)
    hs = personal_hash(seed + b"".join(nfs) + pk)
    macs = tuple(prf(4 * i, ask, hs) for i, (ask, _, _) in enumerate(spend))
    notes = [(secret252(f"new-address/{index}/{i}"), prf(2 + 4 * i, phi, hs), label(f"new-r/{index}/{i}"))
             for i in range(2)]
    spend_outputs = tuple((prf(12, ask, bytes(32)), rho, r) for ask, rho, r in notes)
    cms = tuple(commitment(apk, 0, rho, r) for apk, rho, r in spend_outputs)
    epk, ciphertexts = encrypt(index, hs, notes)
    wire = b"".join((bytes(16), anchor, *nfs, *cms, epk, seed, *macs))
    witness = b"".join((phi, anchor, hs, *(word for row in spend for word in row),
                        *(word for apk, _, r in spend_outputs for word in (apk, r)),
                        public_bytes(anchor, hs, nfs, macs, cms, bytes(16))))
    return wire, ciphertexts, witness, cms


def identity(path: Path) -> dict:
    with path.open("rb") as stream:
        return {"bytes": path.stat().st_size, "sha256": hashlib.file_digest(stream, "sha256").hexdigest()}


def produce(prover: Path, params: Path, frontier: bytes, expected_root: bytes, output: Path) -> None:
    params_info = identity(params)
    require((params_info["bytes"], params_info["sha256"]) == PARAM, "foreign Sprout Groth16 parameters")
    parent = read(frontier)
    require(parent.root == expected_root and parent.encode() == frontier, "foreign/malformed retained parent frontier")
    pk = signing_key().public_key().public_bytes_raw()
    first = description(0, parent.root, pk)
    second = description(1, parent.root, pk)
    third = description(2, parent.append(first[3]).root, pk)
    rows = (first, second, third)
    require(len({nf for prefix, _, _, _ in rows for nf in (prefix[48:80], prefix[80:112])}) == 6,
            "fixture must have six distinguishable nullifiers")
    output.mkdir(parents=True, exist_ok=False)
    argv = [str(prover.resolve()), str(params.resolve())]
    with (output / "prover.stderr").open("xb") as stderr:
        process = subprocess.run(argv, input=b"".join(row[2] for row in rows), stdout=subprocess.PIPE,
                                 stderr=stderr, env={**os.environ, "RAYON_NUM_THREADS": "2"}, timeout=120)
    require(process.returncode == 0 and len(process.stdout) == 3 * 192, "pinned Sprout proof generation/check failed")
    proofs = [process.stdout[i:i + 192] for i in range(0, len(process.stdout), 192)]
    descs = [prefix + proof + ciphertexts for (prefix, ciphertexts, _, _), proof in zip(rows, proofs, strict=True)]
    (output / "joinsplits.bin").write_bytes(b"\x03" + b"".join(descs))
    (output / "joinsplit-pubkey.bin").write_bytes(pk)
    (output / "prover.stdout").write_bytes(process.stdout)
    (output / "component.json").write_text(json.dumps({
        "scope": "public regtest witness; genuine proof and encoding; not a block/authorization until V4Cases signs",
        "architecture": platform.machine(), "argv": argv, "exit": process.returncode,
        "environment": {"RAYON_NUM_THREADS": "2"}, "prover": identity(prover), "params": params_info,
        "parent": parent.observe(), "anchorWire": expected_root.hex(), "subsequentAnchor": display(third[0][16:48]),
        "publicKey": pk.hex(), "statements": [statement(desc, pk, 4, BRANCH) for desc in descs],
    }, sort_keys=True, indent=2) + "\n")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    sign = sub.add_parser("sign")
    sign.add_argument("sighash")
    build = sub.add_parser("build")
    build.add_argument("prover", type=Path)
    build.add_argument("params", type=Path)
    build.add_argument("frontier")
    build.add_argument("anchor")
    build.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.command == "sign":
        print(signing_key().sign(decode_hex(args.sighash, 32)).hex())
    else:
        produce(args.prover, args.params, decode_hex(args.frontier), decode_hex(args.anchor, 32), args.output)


if __name__ == "__main__":
    main()
