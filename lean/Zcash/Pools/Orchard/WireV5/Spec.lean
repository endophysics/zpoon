module

public import Zcash.Encoding.Fields.CompositionSpec
public import Zcash.Encoding.Words.Spec

@[expose] public section

namespace Zcash.Pools.Orchard.WireV5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

/-- Structural all-elements predicate with a local decidability instance. -/
def ListAll {α : Type} (predicate : α → Prop) : List α → Prop
  | [] => True
  | value :: values => predicate value ∧ ListAll predicate values

def listAllDecidable {α : Type} (predicate : α → Prop) [∀ value, Decidable (predicate value)] :
    (values : List α) → Decidable (ListAll predicate values)
  | [] => isTrue trivial
  | value :: values =>
      match inferInstanceAs (Decidable (predicate value)), listAllDecidable predicate values with
      | isTrue first, isTrue rest => isTrue ⟨first, rest⟩
      | isFalse first, _ => isFalse fun both => first both.1
      | _, isFalse rest => isFalse fun both => rest both.2

instance {α : Type} (predicate : α → Prop) [∀ value, Decidable (predicate value)]
    (values : List α) : Decidable (ListAll predicate values) :=
  listAllDecidable predicate values

/- One ZIP 225 Orchard action has five 32-byte fields followed by the complete
note and outgoing ciphertexts. This module models only the raw V5 wire domain. -/
namespace Action

/-- Width of the Orchard encrypted note ciphertext. -/
def encCiphertextBytes : Nat := 580
/-- Width of the Orchard outgoing ciphertext. -/
def outCiphertextBytes : Nat := 80
/-- Serialized width of one V5 Orchard action. -/
def wireBytes : Nat := 820

structure Value where
  cv : Hash32
  nullifier : Hash32
  rk : Hash32
  cmx : Hash32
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

/-- A zero-copy action view. Opaque ciphertext bytes remain in caller-owned storage. -/
structure View where
  span : Span
  cv : Hash32
  nullifier : Hash32
  rk : Hash32
  cmx : Hash32
  ephemeralKey : Hash32
  encCiphertext : Span
  outCiphertext : Span
  deriving DecidableEq

namespace View

def materialize (bytes : ByteArray) (view : View) : Value :=
  { cv := view.cv
    nullifier := view.nullifier
    rk := view.rk
    cmx := view.cmx
    ephemeralKey := view.ephemeralKey
    encCiphertext := view.encCiphertext.extract bytes
    outCiphertext := view.outCiphertext.extract bytes }

end View

/-- Independent source order of the V5 Orchard action. -/
def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.span.start = cursor.position ∧
  view.span.stop = next.position ∧
  ∃ afterCv afterNullifier afterRk afterCmx afterEphemeral afterEnc,
    Hash32WireSpec cursor view.cv afterCv ∧
    Hash32WireSpec afterCv view.nullifier afterNullifier ∧
    Hash32WireSpec afterNullifier view.rk afterRk ∧
    Hash32WireSpec afterRk view.cmx afterCmx ∧
    Hash32WireSpec afterCmx view.ephemeralKey afterEphemeral ∧
    BytesSpec encCiphertextBytes afterEphemeral view.encCiphertext afterEnc ∧
    BytesSpec outCiphertextBytes afterEnc view.outCiphertext next

def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ View.materialize cursor.bytes view = value

end Action

namespace Tail

/-- Width of each Orchard action authorization signature. -/
def actionSigBytes : Nat := 64
/-- Width of the Orchard binding signature. -/
def bindingSigBytes : Nat := 64

structure Value where
  flags : UInt8
  balance : Int
  anchor : Hash32
  proof : ByteArray
  actionSigs : List ByteArray
  bindingSig : ByteArray
  deriving DecidableEq

/-- The representation-level writer condition for a present Orchard tail.
It has no flag, point, money-range, proof-verification, or contextual policy check. -/
def Value.WellFormed (actionCount : Nat) (value : Value) : Prop :=
  I64InRange value.balance ∧
    value.proof.size ≤ maxCompactSize64 ∧
      value.actionSigs.length = actionCount ∧
        ListAll (fun signature => signature.size = actionSigBytes) value.actionSigs ∧
          value.bindingSig.size = bindingSigBytes

instance (actionCount : Nat) (value : Value) : Decidable (value.WellFormed actionCount) := by
  unfold Value.WellFormed
  infer_instance

/-- A zero-copy V5 Orchard tail. Every physical tail field has its original span. -/
structure View where
  span : Span
  flags : UInt8
  flagsSpan : Span
  balance : Int
  balanceSpan : Span
  anchor : Hash32
  anchorSpan : Span
  proofLengthSpan : Span
  proof : Span
  actionSigs : List Span
  bindingSig : Span
  deriving DecidableEq

namespace View

def materialize (bytes : ByteArray) (view : View) : Value :=
  { flags := view.flags
    balance := view.balance
    anchor := view.anchor
    proof := view.proof.extract bytes
    actionSigs := view.actionSigs.map (·.extract bytes)
    bindingSig := view.bindingSig.extract bytes }

end View

/-- The full raw one-byte V5 flag field. Keeping the `UInt8` value retains all
8 source bits; this grammar deliberately applies no bit interpretation. -/
def FlagsWireSpec (cursor : Cursor) (flags : UInt8) (next : Cursor) : Prop :=
  ∃ raw, LESpec 1 cursor raw next ∧ flags = UInt8.ofNat raw

/-- Independent source order of the present V5 Orchard tail. The proof length
is the actual canonical CompactSize value, not an action-count formula. -/
def ViewWireSpec (actionCount : Nat) (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.span.start = cursor.position ∧
  view.span.stop = next.position ∧
  ∃ afterFlags afterBalance afterAnchor afterProofLength afterProof afterActionSigs,
    FlagsWireSpec cursor view.flags afterFlags ∧
    view.flagsSpan.start = cursor.position ∧
    view.flagsSpan.stop = afterFlags.position ∧
    I64Spec afterFlags view.balance afterBalance ∧
    view.balanceSpan.start = afterFlags.position ∧
    view.balanceSpan.stop = afterBalance.position ∧
    Hash32WireSpec afterBalance view.anchor afterAnchor ∧
    view.anchorSpan.start = afterBalance.position ∧
    view.anchorSpan.stop = afterAnchor.position ∧
    CompactSize64Spec afterAnchor view.proof.length afterProofLength ∧
    view.proofLengthSpan.start = afterAnchor.position ∧
    view.proofLengthSpan.stop = afterProofLength.position ∧
    BytesSpec view.proof.length afterProofLength view.proof afterProof ∧
    Steps (fun cursor signature next => BytesSpec actionSigBytes cursor signature next)
      actionCount afterProof view.actionSigs afterActionSigs ∧
    BytesSpec bindingSigBytes afterActionSigs view.bindingSig next

def WireSpec (actionCount : Nat) (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec actionCount cursor view next ∧ View.materialize cursor.bytes view = value

end Tail

structure Value where
  actions : List Action.Value
  tail : Option Tail.Value
  deriving DecidableEq

/-- A raw V5 Orchard region is empty exactly when no tail is present. -/
def Value.WellFormed (value : Value) : Prop :=
  value.actions.length ≤ maxCompactSize64 ∧
    ListAll Action.Value.WellFormed value.actions ∧
      match value.actions, value.tail with
      | [], none => True
      | _ :: _, some tail => tail.WellFormed value.actions.length
      | _, _ => False

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed
  cases value.actions <;> cases value.tail <;> simp <;> infer_instance
/-- A zero-copy Orchard-region view. It owns no backing buffer. -/
structure View where
  span : Span
  actions : List Action.View
  tail : Option Tail.View
  deriving DecidableEq

namespace View

def materialize (bytes : ByteArray) (view : View) : Value :=
  { actions := view.actions.map (Action.View.materialize bytes)
    tail := view.tail.map (Tail.View.materialize bytes) }

/-- The exact opaque aggregate-proof payload size; absent for an empty bundle. -/
def proofLength (view : View) : Nat :=
  view.tail.map (fun tail => tail.proof.length) |>.getD 0

end View

/-- Independent V5 Orchard-region grammar. `CountedSpec` retains the actual
canonical action-count prefix; present tails are selected only by nonempty actions. -/
def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.span.start = cursor.position ∧
  view.span.stop = next.position ∧
  ∃ afterActions,
    CountedSpec Action.ViewWireSpec cursor view.actions afterActions ∧
    match view.actions, view.tail with
    | [], none => afterActions = next
    | _ :: _, some tail => Tail.ViewWireSpec view.actions.length afterActions tail next
    | _, _ => False

def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ View.materialize cursor.bytes view = value

end Zcash.Pools.Orchard.WireV5
