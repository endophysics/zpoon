"""Ironwood-only nullifier mutations for the neutral historical component lane."""
from __future__ import annotations

from historical_mutation import Edit
from historical_mutants import Operator
from nullifier_cases import IRONWOOD_CROSS_POOL


EXEC = "Zcash/Validation/Historical/Exec.lean"
TRANSACTION = "Zcash/Transaction/Historical.lean"
SPEC = "Zcash/Validation/Historical/Spec.lean"
ORDINARY = "def applyOrdinary ("
UNIQUE = "def uniqueNullifiers ("
SOURCE_DOMAIN = "def SourceNullifierDomain ("
IRONWOOD_FOLD = "  let ironwoodNullifiers ← addOrchardNullifiers fold.ironwoodNullifiers transaction.ironwood\n"
IRONWOOD_UNIQUE = (
    "      transaction.ironwood.all (fun b =>\n"
    "        noDuplicates (b.actions.map Zcash.Pools.Orchard.Historical.Action.nullifier))\n"
)
IRONWOOD_SOURCE_UNIQUE = (
    "      (∀ bundle, transaction.ironwood = some bundle →\n"
    "        (bundle.actions.map Zcash.Pools.Orchard.Historical.Action.nullifier).Nodup)\n"
)
ORCHARD_IRONWOOD_ALIAS = (
    "      transaction.orchard.all (fun orchard =>\n"
    "        transaction.ironwood.all (fun ironwood =>\n"
    "          noDuplicates ((orchard.actions.map Zcash.Pools.Orchard.Historical.Action.nullifier) ++\n"
    "            (ironwood.actions.map Zcash.Pools.Orchard.Historical.Action.nullifier))))\n"
)
SOURCE_ORCHARD_IRONWOOD_ALIAS = (
    "      (∀ orchard ironwood, transaction.orchard = some orchard →\n"
    "        transaction.ironwood = some ironwood →\n"
    "          ((orchard.actions.map Zcash.Pools.Orchard.Historical.Action.nullifier) ++\n"
    "            (ironwood.actions.map Zcash.Pools.Orchard.Historical.Action.nullifier)).Nodup)\n"
)


def _accepted_with_ironwood(values: tuple[str, ...]) -> dict:
    return {
        "stage": "ordered-nullifier-sequence",
        "outcome": "accept",
        "ordered": {
            "stage": "ordered-fold",
            "outcome": "accept",
            "stateAfter": {"ironwood": list(values)},
        },
    }


IRONWOOD_NULLIFIERS = (
    Operator(
        "nullifier-ironwood-omit-membership",
        "transition",
        "implementation-only",
        "neutral",
        "nullifier-ironwood-disabled-ordinary-prior-state",
        (Edit(EXEC, ORDINARY, IRONWOOD_FOLD,
              "  let ironwoodNullifiers ← addOrchardNullifiers ∅ transaction.ironwood\n"),),
        wrong=_accepted_with_ironwood(("732",)),
    ),
    Operator(
        "nullifier-ironwood-omit-insertion",
        "transition",
        "implementation-only",
        "neutral",
        "nullifier-ironwood-disabled-ordinary-duplicate-continuation",
        (Edit(EXEC, ORDINARY, IRONWOOD_FOLD,
              "  let ironwoodNullifiers := fold.ironwoodNullifiers\n"),),
        wrong=_accepted_with_ironwood(()),
    ),
    Operator(
        "nullifier-ironwood-alias-orchard",
        "transition",
        "implementation-only",
        "neutral",
        IRONWOOD_CROSS_POOL,
        (Edit(TRANSACTION, UNIQUE, IRONWOOD_UNIQUE, ORCHARD_IRONWOOD_ALIAS),),
        wrong={
            "stage": "ordered-nullifier-sequence",
            "outcome": "reject",
            "ordered": {
                "stage": "transaction-checks",
                "outcome": "reject",
                "reason": "duplicate-nullifier",
            },
        },
    ),
    Operator(
        "nullifier-ironwood-alias-orchard-coupled",
        "transition",
        "coupled-source-execution",
        "neutral",
        IRONWOOD_CROSS_POOL,
        (
            Edit(TRANSACTION, UNIQUE, IRONWOOD_UNIQUE, ORCHARD_IRONWOOD_ALIAS),
            Edit(SPEC, SOURCE_DOMAIN, IRONWOOD_SOURCE_UNIQUE, SOURCE_ORCHARD_IRONWOOD_ALIAS),
        ),
        proof="Zcash.Validation.Historical.Proofs",
        wrong={
            "stage": "ordered-nullifier-sequence",
            "outcome": "reject",
            "ordered": {
                "stage": "transaction-checks",
                "outcome": "reject",
                "reason": "duplicate-nullifier",
            },
        },
    ),
)
