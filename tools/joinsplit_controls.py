"""Pure separating witnesses and semantic readback controls. Not proof forgeries."""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, replace
from pathlib import Path

from joinsplit_fixture import commitment, label, prf, secret252
from joinsplit_qualification import compare_call, equal, lines, load
from joinsplit_reference import MAX_MONEY, PHGR_SHA256, packed_rows, personal_hash, require, statement
from sprout_tree_reference import DEPTH, Refusal, compress, construct, empty_root

LIMIT = 1 << 64


@dataclass(frozen=True)
class Note:
    address: bytes
    value: int
    rho: bytes
    randomness: bytes

    def commitment(self) -> bytes:
        return commitment(self.address, self.value, self.rho, self.randomness)


@dataclass(frozen=True)
class Old:
    note: Note
    key: bytes
    enforce: bool
    position: int
    path: tuple[bytes, ...]

    def root(self) -> bytes:
        node = self.note.commitment()
        for depth, sibling in enumerate(self.path):
            node = compress(sibling, node) if self.position >> depth & 1 else compress(node, sibling)
        return node


def relation(public: dict, old: tuple[Old, Old], new: tuple[Note, Note], phi: bytes) -> list[str]:
    require(len(old) == len(new) == 2 and len(phi) == 32 and phi[0] < 16, "witness model domain")
    errors = []
    incoming, outgoing = (public[k] for k in ("old", "new"))
    values = (incoming, outgoing, *(o.note.value for o in old), *(n.value for n in new))
    require(all(type(v) is int and 0 <= v < LIMIT for v in values), "individual ValueType domains")
    total = incoming + sum(o.note.value for o in old)
    if total != outgoing + sum(n.value for n in new) or total >= LIMIT:
        errors.append("balance")
    for i, o in enumerate(old):
        require(len(o.key) == 32 and o.key[0] < 16 and len(o.path) == DEPTH
                and 0 <= o.position < 1 << DEPTH and type(o.enforce) is bool, "path/secret domain")
        if o.enforce and o.root() != public["anchor"]:
            errors.append(f"membership-{i}")
        if o.note.value != 0 and not o.enforce:
            errors.append(f"enforcement-{i}")
        if prf(14, o.key, o.note.rho) != public["nullifiers"][i]:
            errors.append(f"nullifier-{i}")
        if prf(12, o.key, bytes(32)) != o.note.address:
            errors.append(f"address-{i}")
        if prf(4 * i, o.key, public["hsig"]) != public["macs"][i]:
            errors.append(f"mac-{i}")
    for i, n in enumerate(new):
        if n.rho != prf(2 + 4 * i, phi, public["hsig"]):
            errors.append(f"rho-{i}")
        if n.commitment() != public["commitments"][i]:
            errors.append(f"commitment-{i}")
    return errors


def witnesses() -> dict:
    phi, hs = secret252("countermodel/phi"), label("countermodel/hSig")
    path = tuple(empty_root(d) for d in range(DEPTH))

    def old_note(i: int, value: int, enforce: bool) -> Old:
        key = secret252(f"countermodel/key/{i}")
        return Old(Note(prf(12, key, bytes(32)), value, label(f"old-rho/{i}"), label(f"old-r/{i}")),
                   key, enforce, 0, path)

    def new_note(i: int, value: int) -> Note:
        return Note(label(f"new-address/{i}"), value, prf(2 + i * 4, phi, hs), label(f"new-r/{i}"))

    def public_for(old, new, incoming, outgoing):
        return dict(anchor=old[0].root(), old=incoming, new=outgoing, hsig=hs,
                    nullifiers=tuple(prf(14, x.key, x.note.rho) for x in old),
                    macs=tuple(prf(i * 4, x.key, hs) for i, x in enumerate(old)),
                    commitments=tuple(n.commitment() for n in new))

    old, new = (old_note(0, 5, True), old_note(1, 0, False)), (new_note(0, 2), new_note(1, 1))
    public = public_for(old, new, 0, 2)
    equal(relation(public, old, new, phi), [], "model positive did not satisfy intended statement")
    cases = {}

    def trial(name, expected, p=public, o=old, n=new):
        actual = relation(p, o, n, phi)
        equal(actual, expected, "wrong independent separating clause: " + name)
        cases[name] = actual

    for members, clause in (("nullifiers", "nullifier"), ("macs", "mac"), ("commitments", "commitment")):
        trial("swap-" + members, [clause + "-0", clause + "-1"], {**public, members: public[members][::-1]})
    zero = old[1]
    trial("zero-note-address-still-required", ["address-1"], o=(old[0], replace(zero, note=replace(zero.note, address=bytes(32)))))
    trial("zero-note-nullifier-still-required", ["nullifier-1"], {**public, "nullifiers": (public["nullifiers"][0], bytes(32))})
    trial("zero-note-mac-still-required", ["mac-1"], {**public, "macs": (public["macs"][0], bytes(32))})
    trial("nonzero-value-requires-enforcement", ["enforcement-0"], o=(replace(old[0], enforce=False), zero))
    trial("enabled-zero-note-needs-path", ["membership-1"], o=(old[0], replace(zero, enforce=True)))
    both_zero = (old_note(0, 0, True), zero)
    empty = (new_note(0, 0), new_note(1, 0))
    trial("zero-note-may-enforce-valid-path", [], public_for(both_zero, empty, 0, 0), both_zero, empty)
    wrong_rho = (new[0], replace(new[1], rho=prf(2, phi, hs)))
    trial("i-minus-one-rho", ["rho-1"], public_for(old, wrong_rho, 0, 2), old, wrong_rho)
    trial("i-minus-one-mac", ["mac-1"], {**public, "macs": (public["macs"][0], prf(0, zero.key, hs))})
    trial("transposed-amounts", ["balance"], {**public, "old": 2, "new": 0})
    # The public amounts also meet the contextual per-description ranges. The
    # common sum alone exceeds UInt64; even the modulo-UInt64 equality holds.
    overflow_old = (old_note(0, LIMIT - 1, True), zero)
    overflow_new = (new_note(0, LIMIT - 1), new_note(1, 1))
    trial("equal-overflowing-totals", ["balance"], public_for(overflow_old, overflow_new, 1, 0), overflow_old, overflow_new)
    return cases


def observation_controls(packet: Path) -> list[str]:
    expected = load(packet / "expected.json")["mixed"]["calls"]
    cases = {int(k): v for k, v in expected.items()}
    [tx] = cases
    replies = lines((packet / "calls/stdout.jsonl").read_bytes())[2]["receipts"]
    sig, first, second, third = replies[:4]
    controls = []

    def fail(name, receipt, target, key, value):
        changed = deepcopy(receipt)
        changed[target][key] = value
        try:
            compare_call(changed, cases)
        except ValueError as exc:
            require("differs from original" in str(exc), f"{name}: unrelated comparison failure")
        else:
            raise ValueError(f"{name} passed unchanged source expectation")
        controls.append(name)

    proof = first["sproutProof"]
    msg = bytes.fromhex(proof["hSigMessage"])
    for label_, at in (("wrong-seed", 0), ("wrong-hsig-key", 96)):
        changed = bytearray(msg)
        changed[at] ^= 1
        fail(label_, first, "sproutProof", "hSigMessage", changed.hex())
    fail("swapped-hsig-nullifiers", first, "sproutProof", "hSigMessage", (msg[:32] + msg[64:96] + msg[32:64] + msg[96:]).hex())
    fail("wrong-personalization", first, "sproutProof", "hSigPersonalization", (bytes(16)).hex())
    fail("wrong-phgr-key", first, "sproutProof", "keySha256", PHGR_SHA256)
    fail("wrong-proof-revision", first, "sproutProof", "revision", "phgr")
    fail("wrong-ed25519-era", sig, "sproutSignature", "revision", "pre-canopy")
    fail("foreign-rows-correct-ordinal", third, "sproutProof", "inputs", second["sproutProof"]["inputs"])
    fail("implicit-one-included", first, "sproutProof", "inputs", [(b"\x01" + bytes(31)).hex()] + proof["inputs"])
    for name, a, b in (("swap-nf-pair", 64, 128), ("swap-mac-pair", 96, 160), ("swap-output-pair", 192, 224)):
        data = bytearray.fromhex(proof["publicBytes"])
        data[a:a + 32], data[b:b + 32] = data[b:b + 32], data[a:a + 32]
        wrong = deepcopy(first)
        wrong["sproutProof"]["publicBytes"] = data.hex()
        fail(name, wrong, "sproutProof", "inputs", packed_rows(data, 254))
    require(len(cases[tx]["statements"]) == 3 and personal_hash(msg).hex() == proof["hSig"],
            "source observation anchor for post-Canopy controls")
    return controls


def amount_control(component: Path) -> dict:
    raw = bytearray((component / "joinsplits.bin").read_bytes()[1:1699])
    raw[:8] = (1 << 63).to_bytes(8, "little")
    row = statement(raw, (component / "joinsplit-pubkey.bin").read_bytes(), 4, 0x37A5165B)
    signed, unsigned = row["signedAmounts"][0], row["tuple"]["vpubOld"]
    require(signed == -(1 << 63) and unsigned == 1 << 63 and not 0 <= signed <= MAX_MONEY,
            "original 64-bit bits did not distinguish circuit integer and contextual amount")
    return {"signed": signed, "unsigned": unsigned, "contextual": "out-of-domain; source control only"}


def anchor_leakage(packet: Path) -> str:
    from sprout_tree_reference import original

    component = load(packet / "component.json")
    parent = component["parent"]
    source = original((packet / "original.raw").read_bytes())
    tx, = [tx for tx in source["transactions"] if tx["splits"]]
    changed = deepcopy(source)
    # Move the nonadjacent anchor's consumer into a later transaction in the
    # structural source model. No corresponding authorized block is claimed.
    changed["transactions"][tx["txIndex"]]["splits"].pop()
    changed["transactions"].append({"txIndex": tx["txIndex"] + 1, "splits": [tx["splits"][2]]})
    try:
        construct(changed, parent, [parent])
    except Refusal as exc:
        equal(str(exc), f"missing anchor at {tx['txIndex'] + 1}:0", "wrong structural trace refusal")
        return str(exc)
    raise ValueError("a transaction-local anchor escaped its owning transaction")


def controls(root: Path) -> dict:
    mixed = root / "mixed-primitives"
    return dict(witnesses=witnesses(), consumedObservationComparisons=observation_controls(mixed),
                amounts=amount_control(root / "mixed-component"), transactionLocal=anchor_leakage(mixed))
