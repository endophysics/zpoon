module

public import Zcash.Experimental.NU8.Authorization.Shielded.Sapling
public import Zcash.Validation.Historical.SaplingAuthorizationExec

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Shielded

open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Validation.Historical.SaplingAuthorization
open Zcash.Transaction.V7.Shielded

def saplingSharedAnchor (p : SaplingPlan) : Option Hash32 :=
  p.source.body.auth.anchor.bind fun a => Hash32.ofWireBytes (a.extract p.source.owner.authCursor.bytes)

abbrev SaplingHints := Std.HashMap Nat (List Hash32)

def saplingInsertRow (rows : Array Receipt) (position key : Nat) (saplingHints : SaplingHints) : SaplingHints :=
  match rows[position]? with
  | some ⟨⟨_, .proof [row] _⟩, _⟩ => saplingHints.insert key row
  | _ => saplingHints

/-- The receipt array is traversed by local ordinal, never by comparing owners
or searching the receipt stream. Span offsets provide constant-time access for
the semantic representation; the final exact-call comparison catches aliases. -/
def saplingHints (p : SaplingPlan) (receipts : List Receipt) : SaplingHints × SaplingHints := Id.run do
  let rows := receipts.toArray
  let mut spends : SaplingHints := {}
  for (s, i) in p.spends.zipIdx do
    spends := saplingInsertRow rows (2*i) s.proof.start spends
  let mut outputs : SaplingHints := {}
  let outputOffset := 2*p.spends.length
  for (o, i) in p.outputs.zipIdx do
    outputs := saplingInsertRow rows (outputOffset+i) o.proof.start outputs
  return (spends, outputs)

/-- The witness row supplies affine coordinates only. The historical point
admission checks field range, curve equation, encoding and non-smallness
against the original effect words. -/
def saplingSpendHint (p : SaplingPlan) (rows : SaplingHints) (s : Spend) :
    Option {i : SpendInputs // SpendSource Coordinates.group (saplingSharedAnchor p) s.effect i} := do
  let row ← rows[s.proof.start]?
  match spend Coordinates.group (saplingSharedAnchor p) s.effect (row.map (·.value)) with
  | .ok value => some value
  | .error _ => none

def saplingOutputHint (rows : SaplingHints) (o : Output) :
    Option {i : OutputInputs // OutputSource Coordinates.group o.effect i} := do
  let row ← rows[o.proof.start]?
  match output Coordinates.group o.effect (row.map (·.value)) with
  | .ok value => some value
  | .error _ => none

/-- Fallback values are used only outside the checked plan inventory. -/
def saplingRepresentation (p : SaplingPlan) (rows : SaplingHints × SaplingHints) : SaplingRepresentation where
  spend s := ((saplingSpendHint p rows.1 s).map Subtype.val).getD
    ⟨baseOfNat 0, Coordinates.point 0 1, 0, Coordinates.point 0 1⟩
  output o := ((saplingOutputHint rows.2 o).map Subtype.val).getD
    ⟨Coordinates.point 0 1, baseOfNat 0, Coordinates.point 0 1⟩

/-- Checks actual ordered primitive arguments and the independently supplied
binding key, but not acceptance bits. All keys are recomputed from checked
original commitments and the owner balance. -/
def checkSapling (derived : Hash32) (p : SaplingPlan) (receipts : List Receipt) : Bool :=
  let rows := saplingHints p receipts
  let r := saplingRepresentation p rows
  let key := saplingBindingKey Coordinates.group p r
  p.spends.all (fun s => (saplingSpendHint p rows.1 s).isSome) &&
  p.outputs.all (fun o => (saplingOutputHint rows.2 o).isSome) &&
  decide (key.representation = derived) &&
  decide (receipts.map Receipt.call = saplingCallsWithKey p r key)

/-- Successful matching gives represented inputs for every plan item, the
computed binding key, and the exact ordered calls. Acceptance is separate. -/
theorem checkSapling_sound (derived : Hash32) (p : SaplingPlan) (receipts : List Receipt)
    (checked : checkSapling derived p receipts = true) :
    ∃ r : SaplingRepresentation,
      receipts.map Receipt.call = saplingCalls Coordinates.group p r ∧
      (saplingBindingKey Coordinates.group p r).representation = derived ∧
      (∀ s ∈ p.spends, SpendSource Coordinates.group (saplingSharedAnchor p) s.effect (r.spend s)) ∧
      (∀ o ∈ p.outputs, OutputSource Coordinates.group o.effect (r.output o)) := by
  simp only [checkSapling, Bool.and_eq_true, decide_eq_true_eq] at checked
  refine ⟨saplingRepresentation p (saplingHints p receipts), checked.2, checked.1.2, ?_, ?_⟩
  · intro s member
    have present := List.all_eq_true.mp checked.1.1.1 s member
    cases h : saplingSpendHint p (saplingHints p receipts).1 s with
    | none => simp [h] at present
    | some value => simpa [saplingRepresentation, h] using value.property
  · intro o member
    have present := List.all_eq_true.mp checked.1.1.2 o member
    cases h : saplingOutputHint (saplingHints p receipts).2 o with
    | none => simp [h] at present
    | some value => simpa [saplingRepresentation, h] using value.property

end Zcash.Experimental.NU8.Authorization.Shielded
