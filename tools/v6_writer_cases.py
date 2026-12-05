"""Independent bytes for checked V6 writes of directly edited values."""
from __future__ import annotations

from v6_reference import _action, _input, _marker, _sapling_output, v6_bytes


def cases() -> list[dict]:
    """Use one complete seed and change exactly the intended writer condition."""
    def outputs(amount: int) -> list[bytes]:
        return [amount.to_bytes(8, "little", signed=True) + bytes.fromhex("035102ac")]

    fields = dict(
        inputs=[_input(0x21)], outputs=outputs(133),
        sapling_outputs=[_sapling_output(0x32)], sapling_balance=-23,
        output_proofs=[_marker(0x43, 192)], sapling_binding=_marker(0x54, 64),
        orchard_actions=[_action(0x65)], orchard_flags=3, orchard_balance=17, orchard_proof=b"\x3a\x4b",
        ironwood_actions=[_action(0x76)], ironwood_flags=5, ironwood_balance=-29, ironwood_proof=b"\x7b\x8c\x9d",
    )
    seed = v6_bytes(**fields)
    replacements = {
        "unchanged": seed,
        "output-max": v6_bytes(**(fields | {"outputs": outputs((1 << 63) - 1)})),
        "orchard-balance": v6_bytes(**(fields | {"orchard_balance": -73})),
        "ironwood-min": v6_bytes(**(fields | {"ironwood_balance": -(1 << 63)})),
        "ironwood-proof": v6_bytes(**(fields | {"ironwood_proof": bytes.fromhex("6a5bac09")})),
        "sapling-absent": v6_bytes(**(fields | {"sapling_outputs": [], "sapling_balance": 0,
                                               "output_proofs": [], "sapling_binding": None})),
    }
    refusals = {
        "output-overflow": ("transparent output amount exceeds signed i64 maximum", "output-max"),
        "ironwood-underflow": ("Ironwood balance below signed i64 minimum", "ironwood-min"),
        "orchard-short-ciphertext": ("Orchard encrypted note ciphertext one byte short", "unchanged"),
        "sapling-short-binding": ("present Sapling binding signature one byte short", "unchanged"),
        "orchard-missing-tail": ("nonempty Orchard Action list with absent tail", "unchanged"),
        "ironwood-unexpected-tail": ("empty Ironwood Action list with present tail", "unchanged"),
        "sapling-unexpected-anchor": ("output-only Sapling with a shared anchor", "unchanged"),
        "ironwood-missing-action-signature": ("one Ironwood Action with no authorization signature", "unchanged"),
        "sapling-missing-output-proof": ("one Sapling output with no output proof", "unchanged"),
        "wrong-group": ("the flagged V6 value has the V5 version group", "unchanged"),
    }
    rows = []
    seed_hex = seed.hex()
    for edit in (*replacements, *refusals):
        identifier = f"v6-writer-{edit}"
        coordinates = {"id": identifier, "start": 0, "limit": len(seed)}
        request = {**coordinates, "mode": "writer", "edit": edit, "bytes": seed_hex}
        replacement = replacements.get(edit)
        if replacement is not None:
            assert edit == "unchanged" or replacement != seed
            rows.append({"id": identifier, "family": "writer-valid", "request": request,
                         "expected": {**coordinates, "status": "ok", "serialized": replacement.hex()}})
        else:
            constraint, neighbor = refusals[edit]
            rows.append({"id": identifier, "family": "writer-domain", "request": request,
                         "constraint": constraint, "positiveNeighbor": f"v6-writer-{neighbor}",
                         "expected": {**coordinates, "status": "refused", "kind": "writer", "code": "not-representable"}})
    return rows
