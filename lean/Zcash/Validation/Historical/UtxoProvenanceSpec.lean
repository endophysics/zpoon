module

public import Zcash.Validation.Historical.UtxoOperationsSpec

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Network.Historical (Consensus)
open Zcash.Primitives.Historical (Block)

/-- The selected serialized output, including skipped ordinals. This bears
on index eligibility, not the satisfiability of the locking script. -/
def CreatedBy (height ordinal : Nat) (coinbase : Bool) (tx : Transaction)
    (origin : Creation) : Prop :=
  ∃ index output, ∃ bounded : index < UInt32.size,
    tx.outputs[index]? = some output ∧ SourceSpendable output ∧
      origin = creation tx height ordinal index coinbase output bounded

/-- Source binding to an exact transaction ordinal, never to an arbitrary
transaction with the same ID. The position fixes the coinbase role. -/
def CreatedIn (height : Nat) (transactions : List Transaction) (origin : Creation) : Prop :=
  ∃ ordinal tx, transactions[ordinal]? = some tx ∧
    CreatedBy height ordinal (ordinal == 0) tx origin

/-- In a prepared block the actual null-input classifier agrees with the
coinbase role used by the transparent effects at every transaction ordinal. -/
def CreatorLayout (transactions : List Transaction) : Prop :=
  ∀ (ordinal : Nat) (tx : Transaction), transactions[ordinal]? = some tx → isCoinbase tx = (ordinal == 0)

/-- Every input is resolved after the previous input's consumption and
before the selected transaction creates any output. The resulting context
retains creators, not simply payloads of previous outputs. -/
inductive OrdinaryTrace (consensus : Consensus) (height : Nat) :
    Nat → Trace → List Transaction → Trace → List (List Creation) → Prop where
  | empty : OrdinaryTrace consensus height ordinal events [] events []
  | cons : Resolve consensus height ordinal 0 events tx.inputs consumed previous →
      Insert tx height ordinal false 0 consumed tx.outputs inserted →
      OrdinaryTrace consensus height (ordinal + 1) inserted txs final contexts →
      OrdinaryTrace consensus height ordinal events (tx :: txs) final (previous :: contexts)

/-- A positive-height block begins with output installation at occurrence
zero, with no spend of a fictional input. Genesis never uses this rule. -/
inductive BlockTrace (consensus : Consensus) (height : Nat) :
    Trace → List Transaction → Trace → List (List Creation) → Prop where
  | block : Insert coinbase height 0 true 0 initial coinbase.outputs inserted →
      OrdinaryTrace consensus height 1 inserted ordinary final contexts →
      BlockTrace consensus height initial (coinbase :: ordinary) final ([] :: contexts)

/-- The cut at the selected ordinal. For an ordinary transaction the prefix
is precisely `ordinary.take offset`, not some proof-chosen set of spends.
The resolution itself witnesses the successively changing per-input cuts. -/
def BlockContext (consensus : Consensus) (height : Nat) (initial : Trace)
    (transactions : List Transaction) (ordinal : Nat) (tx : Transaction)
    (previous : List Creation) : Prop :=
  (ordinal = 0 ∧ transactions[0]? = some tx ∧ previous = []) ∨
    ∃ coinbase ordinary offset inserted beforeInput consumed earlier,
      transactions = coinbase :: ordinary ∧ ordinal = offset + 1 ∧
        ordinary[offset]? = some tx ∧
        Insert coinbase height 0 true 0 initial coinbase.outputs inserted ∧
        OrdinaryTrace consensus height 1 inserted (ordinary.take offset) beforeInput earlier ∧
        Resolve consensus height ordinal 0 beforeInput tx.inputs consumed previous

/-- Prepared candidates expose the trace of the same installed outputs and
match the exact ordered vector used by Script. The candidate is not yet a
member of the accepted source sequence. -/
def PreparedTrace (initial : Trace) (state : State) (block : Block) (prepared : Prepared) : Prop :=
  ∃ final contexts, BlockTrace state.profile.consensus (state.height + 1) initial block.transactions final contexts ∧
    Inventory final prepared.candidateUtxos ∧
    prepared.scriptContexts = contexts.map (List.map fun origin => origin.coin.output)

end Zcash.Validation.Historical.UtxoProvenance
