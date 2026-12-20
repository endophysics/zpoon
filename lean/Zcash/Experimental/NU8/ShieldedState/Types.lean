module

public import Zcash.Experimental.NU8.Coins.Types
public import Zcash.Validation.Historical.Types

@[expose] public section

namespace Zcash.Experimental.NU8.ShieldedState
open Zcash.Types Zcash.Encoding.Fields Zcash.Validation.Historical

inductive Pool where
  | sapling | orchard | ironwood
  deriving DecidableEq, Repr

def Pool.parent (p : Pool) (s : State) : NotePoolState :=
  match p with
  | .sapling => s.sapling
  | .orchard => s.orchard
  | .ironwood => s.ironwood

/-- The field interval is absolute in the original block buffer. The two
Action streams share an ordinal, not a byte interval. -/
structure Field where
  index : Nat
  span : Span
  value : Hash32
  deriving DecidableEq

structure Bundle where
  balance : Int
  anchor : Option (Hash32 × Span)
  nullifiers : List Field
  commitments : List Field
  deriving DecidableEq

/-- `none` is an absent bundle. A present bundle may have zero balance. -/
structure Events where
  ordinal : Nat
  source : Cursor
  version : Nat
  coinbase : Bool
  sapling : Option Bundle
  orchard : Option Bundle
  ironwood : Option Bundle

def Events.bundle (r : Events) : Pool → Option Bundle
  | .sapling => r.sapling
  | .orchard => r.orchard
  | .ironwood => r.ironwood

def Events.balance (r : Events) (p : Pool) : Int := ((r.bundle p).map Bundle.balance).getD 0

structure Site where
  ordinal : Nat
  field : Field
  deriving DecidableEq

def sites (p : Pool) (pick : Bundle → List Field) (rows : List Events) : List Site :=
  rows.flatMap fun r => ((r.bundle p).toList.flatMap pick).map (Site.mk r.ordinal)

def commitments (p : Pool) (rows : List Events) : List Site := sites p Bundle.commitments rows

def nullifiers (p : Pool) (rows : List Events) : List Site := sites p Bundle.nullifiers rows

def anchors (p : Pool) (rows : List Events) : List Hash32 :=
  rows.filterMap fun r => ((r.bundle p).bind Bundle.anchor).map Prod.fst

structure Triple (α : Type) where
  sapling : α
  orchard : α
  ironwood : α

def Triple.get (t : Triple α) : Pool → α
  | .sapling => t.sapling
  | .orchard => t.orchard
  | .ironwood => t.ironwood

end Zcash.Experimental.NU8.ShieldedState
