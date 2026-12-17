module

public import Zcash.Experimental.NU8.Fees.BatchSpec
public import Zcash.Transaction.Digest.V7.Types
public import Zcash.Transaction.Digest.V7.Plan
public import Zcash.Pools.Transparent.Historical

@[expose] public section

namespace Zcash.Experimental.NU8.Coins
open Zcash.Types Zcash.Encoding.Fields Zcash.Transaction.V7

/-- The creating list determines the payload. A PQ commitment is not a script. -/
inductive Payload where
  | legacy (output : Transparent.LegacyOutput)
  | pq (output : Transparent.PQOutput)
  deriving DecidableEq

def Payload.kind : Payload → Transparent.Kind
  | .legacy _ => .legacy
  | .pq _ => .pq

def Payload.value : Payload → Int
  | .legacy o => o.value
  | .pq o => o.value

/-- `creator = none` denotes the retained cut, not an assertion of ancestry.
The version field is the original lower 31-bit field, including legacy origins. -/
structure Coin where
  point : OutPoint
  payload : Payload
  created : Nat
  coinbase : Bool
  version : Int
  creator : Option Nat
  deriving DecidableEq

abbrev Table := Std.TreeMap OutPoint Coin

structure Input where
  point : OutPoint
  kind : Transparent.Kind
  sequence : Nat
  deriving DecidableEq

structure Occurrence where
  ordinal : Nat
  source : Cursor
  selection : Zcash.Transaction.Digest.V7.Selection

inductive Body where
  | old (body : Fees.LegacyBody)
  | modern (view : Zcash.Transaction.Digest.V7.Joined) (roots : Zcash.Transaction.Digest.V7.Result)

/-- Retain the exact source at each occurrence, including lock times, sequences,
authorization spans and branch fields not consumed by the inventory fold. -/
structure Frame where
  request : Occurrence
  txid : Hash32
  body : Body

def Frame.version (f : Frame) : Nat := match f.body with
  | .old b => b.version
  | .modern .. => 7

def Frame.coinbase (f : Frame) : Bool := match f.body with
  | .old b => b.coinbase
  | .modern v _ => Fees.isCB7 v.envelope

def modernInputs (v : Zcash.Transaction.Digest.V7.Joined) : List Input :=
  match v.transparent with
  | none => []
  | some t =>
    (t.body.effects.inputs.map fun i => ⟨i.data.previousOutput,.legacy,i.data.sequence.toNat⟩) ++
    (t.body.effects.pqInputs.map fun i => ⟨i.data.previousOutput,.pq,i.data.sequence.toNat⟩)

def Frame.inputs (f : Frame) : List Input := match f.body with
  | .old b => if b.coinbase then [] else b.inputs.map fun i => ⟨i.point,.legacy,i.sequence⟩
  | .modern v _ => modernInputs v

def modernOutputs (v : Zcash.Transaction.Digest.V7.Joined) : List Payload :=
  match v.transparent with
  | none => []
  | some t =>
    (t.body.effects.outputs.map fun o => .legacy (o.materialize t.owner.effectCursor.bytes)) ++
    (t.body.effects.pqOutputs.map fun o => .pq o.data)

def Frame.outputs (f : Frame) : List Payload := match f.body with
  | .old b => b.outputs.map fun o => .legacy ⟨o.value, o.scriptPubKey⟩
  | .modern v _ => modernOutputs v

/-- One vector, in legacy-then-PQ wire order. Both consumers use this object. -/
structure Resolved where
  frame : Frame
  spent : List Coin

def Resolved.flow (r : Resolved) : Zcash.Accounting.PoolEffects.Flow :=
  ⟨(r.spent.map fun c => c.payload.value).sum, (r.frame.outputs.map Payload.value).sum⟩

structure Parameters where
  epoch : Nat
  job : Nat
  budget : Nat

structure Parent where
  economics : Fees.Parent
  entries : List (OutPoint × Coin)

structure Request where
  parent : Parent
  parameters : Parameters
  funding : Fees.Scope
  transactions : List Occurrence

end Zcash.Experimental.NU8.Coins
