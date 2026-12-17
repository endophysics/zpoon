module

public import Zcash.Transaction.V7.Transparent.ProjectionSpec

@[expose] public section

namespace Zcash.Transaction.V7.Transparent
open Zcash.Encoding.Fields Zcash.Types

structure Site where
  owner : Owner
  kind : Kind
  index : Nat
  input : InputView
  record : AuthView
  deriving DecidableEq

def Site.variant (s : Site) : Option UInt8 := s.record.variant s.owner.envelope.cursor.bytes
def Site.associatedData (s : Site) : Span := s.record.associatedData

def sites (x : Owned) (kind : Kind) : List Site :=
  let inputs := match kind with | .legacy => x.body.effects.inputs | .pq => x.body.effects.pqInputs
  let records := match x.body.auth with
    | none => []
    | some a => match kind with | .legacy => a.legacy | .pq => a.pq
  (inputs.zip records).zipIdx.map fun (pair, i) => ⟨x.owner, kind, i, pair.1, pair.2⟩

inductive Output where
  | legacy (out : LegacyView)
  | pq (out : PQView)
  deriving DecidableEq

structure OutputSite where
  owner : Owner
  index : Nat
  ordinal : Nat
  output : Output
  deriving DecidableEq

def outputs (x : Owned) : List OutputSite :=
  (x.body.effects.outputs.zipIdx.map fun (o, i) => ⟨x.owner, i, i, .legacy o⟩) ++
  (x.body.effects.pqOutputs.zipIdx.map fun (o, i) =>
    ⟨x.owner, i, x.body.effects.outputs.length + i, .pq o⟩)

def wordIndex (i : Nat) : Option UInt32 :=
  if i < 2^32 then some (UInt32.ofNat i) else none

def moneyRange (v : Int) : Bool := decide (0 ≤ v ∧ v ≤ 2100000000000000)
def nonNull (i : InputView) : Bool :=
  decide (¬ (i.data.previousOutput.hash = Hash32.zero ∧ i.data.previousOutput.index = 0xffffffff))

structure Checks where
  legacyValues : Bool
  pqCreation : Bool
  pqNonNull : Bool
  coinbaseInputs : Bool
  pqVariants : Bool
  legacyVariants : Bool
  deriving DecidableEq

def localChecks (x : Owned) : Checks :=
  { legacyValues := x.body.effects.outputs.all (fun o => moneyRange o.value)
    pqCreation := x.body.effects.pqOutputs.all (fun o => moneyRange o.data.value && o.data.format == 0 && o.data.scheme == 1)
    pqNonNull := x.body.effects.pqInputs.all nonNull
    coinbaseInputs := !x.owner.coinbase || (x.body.effects.inputs.isEmpty && x.body.effects.pqInputs.isEmpty)
    pqVariants := (sites x .pq).all (fun s => s.variant == some 0)
    legacyVariants := (sites x .legacy).all (fun s => s.variant == some 0) }

/-- A supplied resolution associates a kind and outpoint; it says nothing about history. -/
structure SuppliedCoin where
  kind : Kind
  outpoint : OutPoint
  deriving DecidableEq

def agrees (s : Site) (coin : SuppliedCoin) : Bool :=
  decide (s.kind = coin.kind ∧ s.input.data.previousOutput = coin.outpoint)

end Zcash.Transaction.V7.Transparent
