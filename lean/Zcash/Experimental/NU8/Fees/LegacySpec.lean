module

public import Zcash.Validation.Historical.V5ProjectionSpec
public import Zcash.Validation.Historical.V6ProjectionSpec
public import Zcash.Validation.Historical.PoolEffectsSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Fees

open Zcash.Encoding.Fields (Cursor)
open Zcash.Network.Historical (Consensus)
open Zcash.Accounting.PoolEffects
open Zcash.Validation.Historical

/-- An ordered parent UTXO supplied for one serialized outpoint. The identifier
is the 32-byte outpoint hash in wire order, not display order. -/
structure Previous where
  txid : ByteArray
  index : Nat
  value : Int
  script : ByteArray
  created : Nat

structure Legacy where
  version : Nat
  coinbase : Bool
  fee : Int
  flows : Contributions

/-- The underlying projection is the complete, identity-free wire view. -/
inductive LegacyBody where
  | v5 (body : V5Projection.Body)
  | v6 (body : V6Projection.Body)

namespace LegacyBody

def version : LegacyBody → Nat
  | .v5 _ => 5
  | .v6 _ => 6

def inputs : LegacyBody → List TxInput
  | .v5 b => b.transparentInputs
  | .v6 b => b.transparentInputs

def outputs : LegacyBody → List Output
  | .v5 b => b.transparentOutputs
  | .v6 b => b.transparentOutputs

def sapling : LegacyBody → Int
  | .v5 b => b.saplingBalance
  | .v6 b => b.saplingBalance

def orchard : LegacyBody → Option Int
  | .v5 b => b.orchardBundle.map (·.valueBalance)
  | .v6 b => b.orchardBundle.map (·.valueBalance)

def ironwood : LegacyBody → Option Int
  | .v5 _ => none
  | .v6 b => b.ironwoodBundle.map (·.valueBalance)

def coinbase : LegacyBody → Bool
  | b => match b.inputs with
    | [input] => input.point.isNull
    | _ => false

def noCoinbaseSpends : LegacyBody → Bool
  | .v5 b => b.sapling.spends.isEmpty && b.orchardBundle.all (fun x => !x.enableSpends)
  | .v6 b => b.sapling.spends.isEmpty && b.orchardBundle.all (fun x => !x.enableSpends) &&
      b.ironwoodBundle.all (fun x => !x.enableSpends)

def flows (b : LegacyBody) (previous : List Previous) : Contributions :=
  ⟨⟨(previous.map Previous.value).sum, (b.outputs.map Output.value).sum⟩,
   ⟨0, 0⟩, Flow.ofBalance b.sapling, Flow.ofBalance (b.orchard.getD 0),
   Flow.ofBalance (b.ironwood.getD 0)⟩

end LegacyBody

/-- Exact, ordered outpoint matching, with strictly parent-scoped origins. -/
def PreviousMatches (height : Nat) : List TxInput → List Previous → Prop
  | [], [] => True
  | input :: inputs, p :: previous =>
      Zcash.Types.Hash32.ofWireBytes p.txid = some input.point.hash ∧
      p.index = input.point.index.toNat ∧ p.created < height ∧
      PreviousMatches height inputs previous
  | _, _ => False

instance previousMatchesDecidable (height : Nat) :
    (inputs : List TxInput) → (previous : List Previous) →
      Decidable (PreviousMatches height inputs previous)
  | [], [] => isTrue trivial
  | [], _ :: _ => isFalse id
  | _ :: _, [] => isFalse id
  | input :: inputs, p :: previous =>
      letI := previousMatchesDecidable height inputs previous
      show Decidable (Zcash.Types.Hash32.ofWireBytes p.txid = some input.point.hash ∧
        p.index = input.point.index.toNat ∧ p.created < height ∧
        PreviousMatches height inputs previous) from inferInstance

def LegacyExact (c : Cursor) : LegacyBody → Prop
  | .v5 b => V5Projection.ExactSource c b
  | .v6 b => V6Projection.ExactSource c b ∧ ¬ ∃ earlier, V5Projection.ExactSource c earlier

/-- Historical Orchard then Ironwood checked additions, preserving absence. -/
def legacyStage (co : Consensus) (part : Int → Int) (before : Int)
    (orchard ironwood : Option Int) : Option Int := do
  let next ← match orchard with
    | none => some before
    | some value => sourceCheckedAdd co before (part value)
  match ironwood with
  | none => some next
  | some value => sourceCheckedAdd co next (part value)

/-- Field-level staged amounts. These are the historical source arithmetic
operators, applied to the original ID-free body rather than a synthetic DTO. -/
def legacyValueOut (co : Consensus) (b : LegacyBody) : Option Int := do
  let transparent ← sourceSumMoney co (b.outputs.map Output.value)
  let zero ← sourceSumMoney co []
  let s ← sourceCheckedAdd co transparent zero
  let s ← sourceCheckedAdd co s (if b.sapling < 0 then -b.sapling else 0)
  legacyStage co (fun value => max (-value) 0) s b.orchard b.ironwood

def legacyShieldedIn (co : Consensus) (b : LegacyBody) : Option Int := do
  let zero ← sourceSumMoney co []
  let s ← sourceCheckedAdd co zero (if b.sapling > 0 then b.sapling else 0)
  legacyStage co (fun value => max value 0) s b.orchard b.ironwood

def legacyCoinbaseValue (co : Consensus) (b : LegacyBody) : Option Int := do
  let t ← sourceSumMoney co (b.outputs.map Output.value)
  let s ← sourceCheckedSignedSub co t b.sapling
  let o ← sourceCheckedSignedSub co s (b.orchard.getD 0)
  sourceCheckedSignedSub co o (b.ironwood.getD 0)

/-- A source-stage relation, retaining each checked intermediate. -/
def LegacyAmounts (co : Consensus) (b : LegacyBody) (previous : List Previous) (fee : Int) : Prop :=
  if b.coinbase then
    previous = [] ∧ b.noCoinbaseSpends = true ∧ fee = 0 ∧
      ∃ q, legacyCoinbaseValue co b = some q ∧ (legacyValueOut co b).isSome ∧
        (legacyShieldedIn co b).isSome
  else
    ∃ ti si vi vo, sourceSumMoney co (previous.map Previous.value) = some ti ∧
      legacyShieldedIn co b = some si ∧ sourceCheckedAdd co ti si = some vi ∧
      legacyValueOut co b = some vo ∧ vo ≤ vi ∧ fee = vi - vo ∧ SourceMoney co fee

/-- A historical occurrence may carry a real identity; only its independently
projected accounting fields are used in this relation. -/
structure HistoricalReadback (b : LegacyBody) (tx : Transaction) : Prop where
  inputs : tx.inputs = b.inputs
  outputs : tx.outputs = b.outputs
  sprout : tx.joinSplits = []
  sapling : tx.saplingBalance = b.sapling
  orchard : tx.orchard.map (·.valueBalance) = b.orchard
  ironwood : tx.ironwood.map (·.valueBalance) = b.ironwood

def Previous.output (p : Previous) : Output :=
  ⟨p.value, p.script⟩

/-- Source identity, ordered parent context, checked stages and exact gross flow. -/
def LegacySource (co : Consensus) (height : Nat) (c : Cursor)
    (previous : List Previous) (l : Legacy) : Prop :=
  ∃ b, LegacyExact c b ∧
    (b.coinbase = true ∨ PreviousMatches height b.inputs previous) ∧
    (b.coinbase = true ∨ (b.inputs.map TxInput.point).Nodup) ∧
    LegacyAmounts co b previous l.fee ∧ l.version = b.version ∧
    l.coinbase = b.coinbase ∧ l.flows = b.flows previous

end Zcash.Experimental.NU8.Fees
