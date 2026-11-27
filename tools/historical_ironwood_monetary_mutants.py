"""Targeted Ironwood monetary mutations for the neutral component transport."""
from __future__ import annotations

from historical_mutants import ACCEPT, EXEC, ORDINARY, POOL_SCOPE, Operator
from historical_mutation import Edit


_IRONWOOD_DELTA = "  let ironwoodDelta := fold.ironwoodValueDelta - balance transaction.ironwood\n"
_ORCHARD_DELTA = "  let orchardDelta := fold.orchardValueDelta - balance transaction.orchard\n"
_INSTALLED_TOTAL = (
    "      nextTransparentBalance + nextSproutBalance + nextSaplingBalance + nextOrchardBalance +\n"
    "        nextIronwoodBalance + nextDeferredBalance ≤ before.profile.consensus.subsidy.maxMoney)) .amount\n"
)
_OMIT_INSTALLED_IRONWOOD = Edit(EXEC, ACCEPT, _INSTALLED_TOTAL,
                               _INSTALLED_TOTAL.replace("        nextIronwoodBalance + ", ""))
_OVERFLOW_ONLY_WITH_IRONWOOD = "monetary-installed-six-coordinate-total-ironwood"
_WRONG_INSTALLED_ACCEPTANCE = {"stage": "installed-pools", "outcome": "accepted"}


IRONWOOD_MONETARY = (
    Operator(
        "ironwood-prefix-omit",
        "monetary",
        "implementation-only",
        "neutral",
        "monetary-pool-ironwood-max-plus-one",
        (
            Edit(
                EXEC,
                "def blockPoolPrefixInRange (",
                POOL_SCOPE,
                POOL_SCOPE.replace(" orchard ironwood\n", " orchard 0\n"),
            ),
        ),
        wrong={"stage": "pool-prefix", "outcome": "accepted"},
    ),
    Operator(
        "ironwood-installed-total-omit",
        "monetary",
        "implementation-only",
        "neutral",
        _OVERFLOW_ONLY_WITH_IRONWOOD,
        (_OMIT_INSTALLED_IRONWOOD,),
        wrong=_WRONG_INSTALLED_ACCEPTANCE,
    ),
    Operator(
        "ironwood-installed-total-omit-coupled",
        "monetary",
        "coupled-source-execution",
        "neutral",
        _OVERFLOW_ONLY_WITH_IRONWOOD,
        (
            _OMIT_INSTALLED_IRONWOOD,
            Edit("Zcash/Validation/Historical/CompletionSpec.lean", "def SourceInstalledPoolAmounts (",
                 "transparent + sprout + sapling + orchard + ironwood + deferred ≤ consensus.subsidy.maxMoney",
                 "transparent + sprout + sapling + orchard + deferred ≤ consensus.subsidy.maxMoney"),
        ),
        proof="Zcash.Validation.Historical.CompletionProofs",
        wrong=_WRONG_INSTALLED_ACCEPTANCE,
    ),
    Operator(
        "ironwood-delta-omit",
        "monetary",
        "implementation-only",
        "neutral",
        "monetary-ordinary-fold-ironwood-fee-and-delta",
        (Edit(EXEC, ORDINARY, _IRONWOOD_DELTA, "  let ironwoodDelta := fold.ironwoodValueDelta\n"),),
        wrong={"stage": "ordinary-fee-fold", "outcome": "accepted", "ironwoodDelta": 0},
    ),
    Operator(
        "ironwood-delta-double",
        "monetary",
        "implementation-only",
        "neutral",
        "monetary-ordinary-fold-ironwood-fee-and-delta",
        (Edit(EXEC, ORDINARY, _IRONWOOD_DELTA,
              "  let ironwoodDelta := fold.ironwoodValueDelta - 2 * balance transaction.ironwood\n"),),
        wrong={"stage": "ordinary-fee-fold", "outcome": "accepted", "ironwoodDelta": -8},
    ),
    Operator(
        "ironwood-delta-wrong-sign",
        "monetary",
        "implementation-only",
        "neutral",
        "monetary-ordinary-fold-ironwood-fee-and-delta",
        (Edit(EXEC, ORDINARY, _IRONWOOD_DELTA,
              "  let ironwoodDelta := fold.ironwoodValueDelta + balance transaction.ironwood\n"),),
        wrong={"stage": "ordinary-fee-fold", "outcome": "accepted", "ironwoodDelta": 4},
    ),
    Operator(
        "ironwood-delta-to-orchard",
        "monetary",
        "implementation-only",
        "neutral",
        "monetary-ordinary-fold-ironwood-fee-and-delta",
        (
            Edit(EXEC, ORDINARY, _ORCHARD_DELTA,
                 "  let orchardDelta := fold.orchardValueDelta - balance transaction.orchard - balance transaction.ironwood\n"),
            Edit(EXEC, ORDINARY, _IRONWOOD_DELTA, "  let ironwoodDelta := fold.ironwoodValueDelta\n"),
        ),
        wrong={"stage": "ordinary-fee-fold", "outcome": "accepted", "orchardDelta": -6, "ironwoodDelta": 0},
    ),
)
