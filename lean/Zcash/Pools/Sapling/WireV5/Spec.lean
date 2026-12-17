module

public import Zcash.Encoding.Fields.CompositionSpec
public import Zcash.Encoding.Words.Spec

@[expose] public section

namespace Zcash.Pools.Sapling.WireV5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

/-- The Groth16 proof width carried by each V5 Sapling spend or output. -/
def proofBytes : Nat := 192
/-- Width of a V5 Sapling spend authorization signature. -/
def spendAuthSigBytes : Nat := 64
/-- Width of the V5 Sapling binding signature. -/
def bindingSigBytes : Nat := 64

namespace Spend

/-- A V5 Sapling spend effect excludes its separately serialized proof and signature. -/
def wireBytes : Nat := 96

structure Value where
  cv : Hash32
  nullifier : Hash32
  rk : Hash32
  deriving DecidableEq

def Value.WellFormed (_ : Value) : Prop := True

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed
  infer_instance

/-- A zero-copy V5 spend effect. Its proof, authorization signature, and shared
anchor are represented by the enclosing bundle because they occur elsewhere on wire. -/
structure View where
  span : Span
  cv : Hash32
  nullifier : Hash32
  rk : Hash32
  deriving DecidableEq

namespace View

def materialize (_ : ByteArray) (view : View) : Value :=
  { cv := view.cv, nullifier := view.nullifier, rk := view.rk }

end View

/-- Independent source grammar for one V5 Sapling spend effect. -/
def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.span.start = cursor.position ∧
  view.span.stop = next.position ∧
  ∃ afterCv afterNullifier,
    Hash32WireSpec cursor view.cv afterCv ∧
    Hash32WireSpec afterCv view.nullifier afterNullifier ∧
    Hash32WireSpec afterNullifier view.rk next

def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ View.materialize cursor.bytes view = value

end Spend

namespace Output

/-- Width of the V5 encrypted note ciphertext. -/
def encCiphertextBytes : Nat := 580
/-- Width of the V5 outgoing ciphertext. -/
def outCiphertextBytes : Nat := 80
/-- A V5 output effect excludes its separately serialized Groth16 proof. -/
def wireBytes : Nat := 756

structure Value where
  cv : Hash32
  cmu : Hash32
  ephemeralKey : Hash32
  encCiphertext : ByteArray
  outCiphertext : ByteArray
  deriving DecidableEq

def Value.WellFormed (value : Value) : Prop :=
  value.encCiphertext.size = encCiphertextBytes ∧
    value.outCiphertext.size = outCiphertextBytes

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed
  infer_instance

/-- A zero-copy V5 output effect. Ciphertext bytes remain source spans until
explicit materialization. -/
structure View where
  span : Span
  cv : Hash32
  cmu : Hash32
  ephemeralKey : Hash32
  deriving DecidableEq

namespace View

/-- The encrypted note ciphertext follows the three commitment/key fields. -/
def encCiphertextSpan (view : View) : Span :=
  { start := view.span.start + 96, stop := view.span.start + 676 }

/-- The outgoing ciphertext closes the V5 output effect. -/
def outCiphertextSpan (view : View) : Span :=
  { start := view.span.start + 676, stop := view.span.start + 756 }

def materialize (bytes : ByteArray) (view : View) : Value :=
  { cv := view.cv
    cmu := view.cmu
    ephemeralKey := view.ephemeralKey
    encCiphertext := view.encCiphertextSpan.extract bytes
    outCiphertext := view.outCiphertextSpan.extract bytes }

end View

/-- Independent source grammar for one V5 Sapling output effect. -/
def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.span.start = cursor.position ∧
  view.span.stop = next.position ∧
  ∃ afterCv afterCmu afterEphemeral afterEnc,
    Hash32WireSpec cursor view.cv afterCv ∧
    Hash32WireSpec afterCv view.cmu afterCmu ∧
    Hash32WireSpec afterCmu view.ephemeralKey afterEphemeral ∧
    BytesSpec encCiphertextBytes afterEphemeral view.encCiphertextSpan afterEnc ∧
    BytesSpec outCiphertextBytes afterEnc view.outCiphertextSpan next

def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ View.materialize cursor.bytes view = value

end Output

/-- A materialized V5 Sapling bundle retains all separately serialized authorization
material, unlike a native typed representation that may discard source layout. -/
structure Value where
  spends : List Spend.Value
  outputs : List Output.Value
  balance : Option Int
  anchor : Option Hash32
  spendProofs : List ByteArray
  spendAuthSigs : List ByteArray
  outputProofs : List ByteArray
  bindingSig : Option ByteArray
  deriving DecidableEq

/-- A finite-list universal predicate with its structural decidability instance. -/
def All {α : Type} (predicate : α → Prop) (values : List α) : Prop :=
  ∀ value ∈ values, predicate value

instance {α : Type} (predicate : α → Prop) [DecidablePred predicate] (values : List α) :
    Decidable (All predicate values) :=
  List.decidableBAll predicate values

def Sized (width : Nat) (values : List ByteArray) : Prop :=
  All (fun value => value.size = width) values

instance (width : Nat) (values : List ByteArray) : Decidable (Sized width values) := by
  unfold Sized
  infer_instance

def OptionalSized (width : Nat) (value : Option ByteArray) : Prop :=
  match value with
  | none => True
  | some bytes => bytes.size = width


instance (width : Nat) (value : Option ByteArray) : Decidable (OptionalSized width value) := by
  cases value with
  | none => exact isTrue True.intro
  | some bytes =>
      change Decidable (bytes.size = width)
      infer_instance
/-- Presence and cardinality constraints imposed by the V5 Sapling wire format.
This is representation validity only: it deliberately does not impose monetary,
curve, proof, signature, or contextual validation. -/
def Value.WellFormed (value : Value) : Prop :=
  All Spend.Value.WellFormed value.spends ∧
  All Output.Value.WellFormed value.outputs ∧
  value.spends.length ≤ maxCompactSize64 ∧
  value.outputs.length ≤ maxCompactSize64 ∧
  value.spendProofs.length = value.spends.length ∧
  value.spendAuthSigs.length = value.spends.length ∧
  value.outputProofs.length = value.outputs.length ∧
  Sized proofBytes value.spendProofs ∧
  Sized spendAuthSigBytes value.spendAuthSigs ∧
  Sized proofBytes value.outputProofs ∧
  OptionalSized bindingSigBytes value.bindingSig ∧
  (match value.balance with
  | none => True
  | some balance => I64InRange balance) ∧
  match value.spends, value.outputs with
  | [], [] =>
      value.balance = none ∧ value.anchor = none ∧ value.bindingSig = none
  | [], _ :: _ =>
      value.balance.isSome = true ∧ value.anchor = none ∧ value.bindingSig.isSome = true
  | _ :: _, _ =>
      value.balance.isSome = true ∧ value.anchor.isSome = true ∧ value.bindingSig.isSome = true

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed
  cases balance : value.balance <;> cases anchor : value.anchor <;>
    cases bindingSig : value.bindingSig <;> cases spends : value.spends <;>
      cases outputs : value.outputs <;>
        simp only [Option.isSome] <;>
        infer_instance

/-- The source view retains only decoded scalars and original byte coordinates;
it intentionally does not retain a backing byte array. -/
structure View where
  span : Span
  spends : List Spend.View
  outputs : List Output.View
  balance : Option (Int × Span)
  anchor : Option (Hash32 × Span)
  spendProofs : List Span
  spendAuthSigs : List Span
  outputProofs : List Span
  bindingSig : Option Span
  deriving DecidableEq

namespace View

/-- The physical shared anchor associated with a V5 spend at a valid list index. -/
def spendAnchor (view : View) (index : Nat) : Option (Hash32 × Span) :=
  if index < view.spends.length then view.anchor else none

/-- Materialize all opaque slices against caller-supplied original bytes. -/
def materialize (bytes : ByteArray) (view : View) : Value :=
  { spends := view.spends.map (Spend.View.materialize bytes)
    outputs := view.outputs.map (Output.View.materialize bytes)
    balance := view.balance.map Prod.fst
    anchor := view.anchor.map Prod.fst
    spendProofs := view.spendProofs.map (fun span => span.extract bytes)
    spendAuthSigs := view.spendAuthSigs.map (fun span => span.extract bytes)
    outputProofs := view.outputProofs.map (fun span => span.extract bytes)
    bindingSig := view.bindingSig.map (fun span => span.extract bytes) }

end View

/-- Ordered, externally-counted Sapling authorization arrays. There are no count
prefixes here: their cardinalities are fixed by the two effect counts. -/
def AuthorizationWireSpec (spendCount outputCount : Nat) (cursor : Cursor) (view : View)
    (next : Cursor) : Prop :=
  ∃ afterSpendProofs afterSpendAuthSigs afterOutputProofs,
    view.spendProofs.length = spendCount ∧
    Steps (BytesSpec proofBytes) spendCount cursor view.spendProofs afterSpendProofs ∧
    view.spendAuthSigs.length = spendCount ∧
    Steps (BytesSpec spendAuthSigBytes) spendCount afterSpendProofs view.spendAuthSigs afterSpendAuthSigs ∧
    view.outputProofs.length = outputCount ∧
    Steps (BytesSpec proofBytes) outputCount afterSpendAuthSigs view.outputProofs afterOutputProofs ∧
    ∃ signature,
      view.bindingSig = some signature ∧ BytesSpec bindingSigBytes afterOutputProofs signature next

/-- Tails for an active bundle, with the one physical anchor conditional on a
nonempty spend list. -/
def ActiveTailWireSpec (afterEffects : Cursor) (view : View) (next : Cursor) : Prop :=
  ∃ balance balanceSpan afterBalance,
    view.balance = some (balance, balanceSpan) ∧
    I64Spec afterEffects balance afterBalance ∧
    balanceSpan.start = afterEffects.position ∧ balanceSpan.stop = afterBalance.position ∧
    (if view.spends = [] then
      view.anchor = none ∧ AuthorizationWireSpec view.spends.length view.outputs.length afterBalance view next
    else
      ∃ anchor anchorSpan afterAnchor,
        view.anchor = some (anchor, anchorSpan) ∧
        Hash32WireSpec afterBalance anchor afterAnchor ∧
        anchorSpan.start = afterBalance.position ∧ anchorSpan.stop = afterAnchor.position ∧
        AuthorizationWireSpec view.spends.length view.outputs.length afterAnchor view next)

/-- Independent complete V5 Sapling source grammar. The conditional shape is
specified from the two effect sequences, not from parser success. -/
def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.span.start = cursor.position ∧
  view.span.stop = next.position ∧
  ∃ afterSpends afterOutputs,
    CountedSpec Spend.ViewWireSpec cursor view.spends afterSpends ∧
    CountedSpec Output.ViewWireSpec afterSpends view.outputs afterOutputs ∧
    match view.spends, view.outputs with
    | [], [] =>
        view.balance = none ∧ view.anchor = none ∧ view.spendProofs = [] ∧
          view.spendAuthSigs = [] ∧ view.outputProofs = [] ∧ view.bindingSig = none ∧
            next = afterOutputs
    | _, _ => ActiveTailWireSpec afterOutputs view next

/-- Value-level source relation through an exact zero-copy V5 Sapling view. -/
def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ View.materialize cursor.bytes view = value

/-- Independently derived byte count for a Sapling region with the given effect
counts. `compactSizeWidth` accounts for both physical count prefixes. -/
def encodedSize (spends outputs : Nat) : Nat :=
  compactSizeWidth spends + compactSizeWidth outputs + 352 * spends + 948 * outputs +
    (if spends + outputs = 0 then 0 else 72) + (if spends = 0 then 0 else 32)

end Zcash.Pools.Sapling.WireV5
