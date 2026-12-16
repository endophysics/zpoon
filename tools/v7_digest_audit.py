"""Frozen expected stdout for the standalone V7 Lean dependency audit.

This file is usable from an independent trusted consumer.  It does not import,
inspect, or derive expectations from the candidate Lean audit or its output.
"""


def expected() -> bytes:
    digest = "Zcash.Transaction.Digest.V7."
    blake = "Zcash.Primitives.Blake2b256."
    probe = "Zcash.Runtime.WireV7.DigestProbe.run"
    stable = (
        "Zcash", "Zcash.Spec", "Zcash.Exec", "Zcash.Proofs",
        "Zcash.Transaction.Supported.Spec", "Zcash.Transaction.Supported.Exec",
        "Zcash.Validation.Historical.MixedBlockProjectionExec",
    )
    proofs = tuple(digest + name for name in (
        "construct_iff", "concrete_iff", "Ready.constructs", "Computation.epoch",
        "Computation.all_sites", "Computation.resolved", "Computation.authorization_change",
        "CoinsMatch.changed_message", "Meaning.request_injective", "decode_iff",
        "select_iff", "select_all_inventory", "transparent_inventory_source",
        "sapling_inventory_source", "protocol_inventory_source", "Source.reconstruct",
        "Source.effect_keys", "Source.auth_keys", "Staged.checked_association",
        "runPlan_truthful", "concretePlan_model",
    )) + (blake + "hash_eq_model",)
    executable = (
        probe, digest + "construct", digest + "concrete", digest + "runPlan",
        digest + "Staged.checked", digest + "concreteExchange",
        blake + "Batch.check", blake + "hash",
    )
    endpoint = digest + "construct_iff"
    concrete = digest + "concrete_iff"
    construct = digest + "construct"
    dependencies = (
        *((endpoint, digest + name) for name in (
            "decode_iff", "select_iff", "Build.plan_fields", "concretePlan_model")),
        (concrete, endpoint), (concrete, blake + "ideal_hash_truthful"),
        (concrete, blake + "hash_eq_model"),
        *((construct, digest + name) for name in (
            "decode", "select", "Build.plan", "runPlan", "Staged.checked")),
        (construct, blake + "Batch.check"), (construct, digest + "concreteExchange"),
        (construct, blake + "hash"), (probe, construct),
    )
    lines = (
        *(f"digest-audit: stable {name}" for name in stable),
        *(f"digest-audit: proof {name}" for name in proofs),
        *(f"digest-audit: executable {name}" for name in executable),
        *(f"digest-audit: dependency {root} -> {dep}" for root, dep in dependencies),
        "digest-audit: specification independence",
        f"digest-audit: authority {construct}",
        f"digest-audit: authority {concrete}",
    )
    return ("\n".join(lines) + "\n").encode("utf-8")
