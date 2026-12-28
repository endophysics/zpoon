"""Independent original-byte Sprout statement transcripts, never proof verdicts."""
from __future__ import annotations

from hashlib import blake2b, sha256
from struct import pack

import sprout_cases
import v3_signature_digest_cases as zip143
import v4_signature_digest_cases as zip243

PERSON = b"ZcashComputehSig"
PHGR_SHA256 = "4bd498dae0aacfd8e98dc306338d017d9c08dd0918ead18172bd0aec2fc5df82"
GROTH16_SHA256 = "4f8894d5456596e912d8a55c138c155f338131ea4ec747847b5dd6dba5efabdc"
MAX_MONEY = 21_000_000 * 100_000_000
BRANCHES = (("overwinter", 0x5BA81B19), ("sapling", 0x76B809BB),
            ("blossom", 0x2BB40E60), ("heartwood", 0xF5B9230B), ("canopy", 0xE9FF75A6),
            ("nu5", 0xC2D6D0B4), ("nu6", 0xC8E71055), ("nu6_1", 0x4DEC4DF0),
            ("nu6_2", 0x5437F330), ("nu6_3", 0x37A5165B), ("nu7", 0x77190AD9))


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def sha256d(raw: bytes) -> bytes:
    return sha256(sha256(raw).digest()).digest()


def branch_at(activations: dict, height: int) -> tuple[int, str]:
    selected, revision = 0, "pre-canopy"
    for era, branch in BRANCHES:
        start = activations.get(era)
        if start is not None and height >= start:
            selected = branch
            if era == "canopy":
                revision = "canopy"
    return selected, revision


def personal_hash(message: bytes, personal: bytes = PERSON) -> bytes:
    require(len(personal) == 16, "BLAKE2b parameter block personalization width")
    return blake2b(message, digest_size=32, person=personal).digest()


def public_bytes(anchor: bytes, hs: bytes, nfs: tuple[bytes, bytes], macs: tuple[bytes, bytes],
                 cms: tuple[bytes, bytes], amounts: bytes) -> bytes:
    return b"".join((anchor, hs, nfs[0], macs[0], nfs[1], macs[1], *cms, amounts))


def packed_rows(public: bytes, capacity: int) -> list[str]:
    require(len(public) == 272 and capacity in (253, 254), "Sprout public field/capacity width")
    # Reverse the individual bytes, then slice the resulting little-endian bit stream.
    wire = bytes(int(f"{byte:08b}"[::-1], 2) for byte in public)
    bits = int.from_bytes(wire, "little")
    return [((bits >> at) & ((1 << capacity) - 1)).to_bytes(32, "little").hex()
            for at in range(0, 8 * len(public), capacity)]


def statement(wire: bytes, pk: bytes, format_: int, branch: int) -> dict:
    require(format_ in (2, 3, 4) and len(pk) == 32, "unsupported JoinSplit statement format/key")
    groth = format_ == 4
    setup = GROTH16_SHA256 if groth else PHGR_SHA256
    require(len(wire) == (1698 if groth else 1802), "JoinSplit description width")
    old, new = (int.from_bytes(wire[at:at + 8], "little") for at in (0, 8))
    nfs, cms, macs = ((wire[at:at + 32], wire[at + 32:at + 64]) for at in (48, 112, 240))
    anchor, seed = wire[16:48], wire[208:240]
    message = seed + b"".join(nfs) + pk
    hs = personal_hash(message)
    public = public_bytes(anchor, hs, nfs, macs, cms, wire[:16])
    return dict(
        tuple=dict(anchor=anchor.hex(), nullifiers=[n.hex() for n in nfs], commitments=[c.hex() for c in cms],
                   vpubOld=old, vpubNew=new, macs=[m.hex() for m in macs], hSig=hs.hex(),
                   originalAmounts=wire[:16].hex(), randomSeed=seed.hex()),
        observation=dict(source="sprout-proof-v1", format=format_, branchId=branch,
                         revision="groth16" if groth else "phgr", keySha256=setup,
                         proof=wire[304:496 if groth else 600].hex(),
                         hSig=hs.hex(), hSigPersonalization=PERSON.hex(), hSigMessage=message.hex(),
                         publicBytes=public.hex(), inputs=packed_rows(public, 254 if groth else 253)),
        signedAmounts=[int.from_bytes(wire[at:at + 8], "little", signed=True) for at in (0, 8)],
    )


def _legacy_sighash(raw: bytes, tx: dict) -> tuple[bytes, bytes]:
    at, blanked = 4, bytearray(raw[:4])
    count, end = sprout_cases._read_compact(raw, at)
    blanked.extend(raw[at:end])
    at = end
    for _ in range(count):
        blanked.extend(raw[at:at + 36])
        count, start = sprout_cases._read_compact(raw, at + 36)
        at = start + count + 4
        blanked.extend(b"\0" + raw[at - 4:at])
    end = tx["spans"]["authorizationSpan"][1] - 64
    require(end + 64 == len(raw), "legacy exact signature position")
    blanked.extend(raw[at:end] + bytes(64) + pack("<I", 1))
    return sha256d(blanked), bytes(blanked)


def transaction(raw: bytes, format_: int, branch: int, revision: str) -> dict:
    """Use the separate provenanced ZIP 143/243 readers, not native transcripts."""
    context = {"branchId": branch, "rawHashType": 1, "target": {"kind": "none"}}
    sapling = None
    if format_ == 4 or format_ == 3:
        codec = zip243 if format_ == 4 else zip143
        tx = codec.parse_transaction(raw)
        key, signature, descs = tx.join_split_pubkey, tx.join_split_signature, tx.join_splits
        if format_ == 4:
            sapling = dict(spends=len(tx.spends), outputs=len(tx.sapling_outputs),
                           bindingSignature=tx.binding_signature.hex() if tx.binding_signature else None)
        if not descs:
            return {}
        transcript = codec.reference(raw, context)
        digest, preimage = bytes.fromhex(transcript["digest"]), bytes.fromhex(transcript["final"]["input"])
    else:
        require(format_ == 2, "unsupported JoinSplit transaction format")
        tx = sprout_cases._parse_transaction(raw, 0, overwinter=False)
        require(tx["stop"] == len(raw), "legacy exact transaction")
        sprout = tx["rawSprout"]
        if not sprout or not sprout["joinSplits"]:
            return {}
        auth = sprout["authorization"]
        key, signature = bytes.fromhex(auth["publicKey"]["wireHex"]), bytes.fromhex(auth["signatureWireHex"])
        descs = tuple(bytes.fromhex(item["wireHex"]) for item in sprout["joinSplits"])
        digest, preimage = _legacy_sighash(raw, tx)
    return dict(signature=dict(source="sprout-signature-v1", format=format_, branchId=branch, revision=revision,
                               publicKey=key.hex(), signature=signature.hex(), sighash=digest.hex()),
                sighashPreimage=preimage.hex(), sapling=sapling,
                statements=[statement(desc, key, format_, branch) for desc in descs])
