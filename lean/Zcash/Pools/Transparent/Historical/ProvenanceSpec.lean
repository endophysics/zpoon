module

public import Zcash.Pools.Transparent.Historical

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types

structure Location where
  height : Nat
  transaction : Nat
  index : Nat
  deriving DecidableEq

structure Creation where
  location : Location
  coin : Utxo
  deriving DecidableEq

inductive Event where
  | create (origin : Creation)
  | spend (site : Location) (origin : Creation)

/-- The head is the most recent event. -/
abbrev Trace := List Event

/-- Only a spend of this exact creation occurrence removes it from the live set. -/
def Live : Trace → Creation → Prop
  | [], _ => False
  | .create created :: rest, origin => origin = created ∨ Live rest origin
  | .spend _ spent :: rest, origin => Live rest origin ∧ origin ≠ spent

/-- At most one live creation can occupy any outpoint at a given cut. -/
def LiveUnique (trace : Trace) : Prop :=
  ∀ ⦃a b : Creation⦄, Live trace a → Live trace b → a.coin.point = b.coin.point → a = b

structure Inventory (trace : Trace) (table : UtxoTable) : Prop where
  lookup (key : OutPoint) (coin : Utxo) : table[key]? = some coin ↔
    ∃ origin, Live trace origin ∧ origin.coin.point = key ∧ origin.coin = coin
  unique {a b : Creation} : Live trace a → Live trace b → a.coin.point = b.coin.point → a = b

end Zcash.Validation.Historical.UtxoProvenance
