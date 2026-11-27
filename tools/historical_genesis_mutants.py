"""Independent source-genesis omission operators and their proof controls."""
from __future__ import annotations

from historical_mutation import Edit
from historical_mutants import Operator, ProofRejection


SOURCE = "Zcash/Validation/Historical/Spec.lean"
CONTROLS = "Tests.HistoricalGenesisMutationControls"


def _omit(name: str, witness: str, before: str, line: int, diagnostic: str = "unsolved goals") -> Operator:
    return Operator(
        name,
        "source-genesis",
        "source-only",
        "source",
        witness,
        (Edit(SOURCE, "def SourceGenesisState (", before, "True ∧"),),
        proof=CONTROLS,
        proof_rejection=ProofRejection(
            f"{witness} no longer follows from SourceGenesisState",
            f"Tests/HistoricalGenesisMutationControls.lean:{line}:",
            diagnostic,
        ),
        proof_only=True,
        source_obligation="rule:validation:historical-nu63-composition",
    )


GENESIS_OPERATORS = (
    _omit(
        "source-genesis-omit-transparent-balance",
        "transparent_balance_is_rejected",
        "state.transparentValueBalance = 0 ∧",
        94,
    ),
    _omit(
        "source-genesis-omit-sprout-balance",
        "sprout_balance_is_rejected",
        "state.sprout.valueBalance = 0 ∧",
        99,
    ),
    _omit(
        "source-genesis-omit-sapling-balance",
        "sapling_balance_is_rejected",
        "state.sapling.valueBalance = 0 ∧",
        104,
    ),
    _omit(
        "source-genesis-omit-sprout-anchor",
        "sprout_anchor_is_rejected",
        "state.sprout.anchors = (∅ : Std.TreeMap Hash32 TreeState).insert sprout.root sprout ∧",
        112,
        "Tactic `introN` failed",
    ),
    _omit(
        "source-genesis-omit-sapling-anchor",
        "sapling_anchor_is_rejected",
        "state.sapling.anchors = (∅ : HashSet).insert sapling.root sapling.root ∧",
        120,
        "Tactic `introN` failed",
    ),
)
