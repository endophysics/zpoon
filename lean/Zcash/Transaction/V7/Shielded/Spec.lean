module

public import Zcash.Pools.Sapling.WireV5.Spec
public import Zcash.Pools.Orchard.WireV5.Spec
public import Zcash.Transaction.V7.Envelope.Spec

@[expose] public section

/-! ZIP 248, fe4349d6: two *separate* source intervals per present pair.
Only the individual ZIP 225 effects are inherited. No V5 tail or common message. -/
namespace Zcash.Transaction.V7.Shielded
open Zcash.Encoding.Fields

/-- A view carries spans, a materialized value carries bytes. -/
structure Signature (α : Type) where
  info : α
  signature : α
  deriving DecidableEq

abbrev Record := Signature Span
abbrev SignatureValue := Signature ByteArray

def Signature.materialize (bytes : ByteArray) (r : Record) : SignatureValue :=
  ⟨r.info.extract bytes, r.signature.extract bytes⟩

def lengthSpan (s : Span) : Span := ⟨s.start - compactSizeWidth s.length, s.start⟩
def Signature.span (r : Record) : Span := ⟨(lengthSpan r.info).start, r.signature.stop⟩
def Signature.variant (r : Record) (bytes : ByteArray) := byteAt bytes r.info.start
def Signature.associatedData (r : Record) : Span := ⟨r.info.start + 1, r.info.stop⟩

/-- Raw framing does not determine algorithm availability or even nonemptiness. -/
def SignatureSpec (c : Cursor) (r : Record) (n : Cursor) :=
  ∃ a, VarBytesSpec c r.info a ∧ BytesSpec 64 a r.signature n

def Wrapper (length : Nat) (first : Option UInt8) : Prop :=
  0 < length ∧ (first = some 0 → length = 1)

instance (l v) : Decidable (Wrapper l v) := by unfold Wrapper; infer_instance

def RecordSpec (c : Cursor) (r : Record) (n : Cursor) :=
  SignatureSpec c r n ∧ Wrapper r.info.length (r.variant c.bytes)

def Signature.WellFormed (r : SignatureValue) :=
  r.info.size ≤ maxCompactSize64 ∧ Wrapper r.info.size (byteAt r.info 0) ∧ r.signature.size = 64

instance (r : SignatureValue) : Decidable r.WellFormed := by unfold Signature.WellFormed; infer_instance

/-- Exact, including the original buffer and restricted limit on return. -/
def Exact {α} (R : Cursor → α → Cursor → Prop) (c : Cursor) (x : α) : Prop :=
  R c x {c with position := c.limit}

namespace Sapling
open Zcash.Pools.Sapling.WireV5

structure Effects where
  spends : List Spend.View
  outputs : List Output.View
  deriving DecidableEq

structure Auth (α : Type) where
  anchor : Option α
  spendProofs : List α
  spendSigs : List (Signature α)
  outputProofs : List α
  binding : Signature α
  deriving DecidableEq

structure View where
  effects : Effects
  auth : Auth Span
  deriving DecidableEq

structure Value where
  spends : List Spend.Value
  outputs : List Output.Value
  auth : Auth ByteArray
  deriving DecidableEq

def Effects.cost (e : Effects) := e.spends.length + e.outputs.length

def EffectsSpec (c : Cursor) (e : Effects) (n : Cursor) :=
  ∃ a, CountedSpec Spend.ViewWireSpec c e.spends a ∧ CountedSpec Output.ViewWireSpec a e.outputs n

def AnchorSpec (spends : Nat) (c : Cursor) (anchor : Option Span) (n : Cursor) : Prop :=
  if spends = 0 then anchor = none ∧ n = c
  else ∃ s, anchor = some s ∧ BytesSpec 32 c s n

/-- Present-bundle authorization grammar. No counts on this wire. -/
def AuthSpec (spends outputs : Nat) (c : Cursor) (a : Auth Span) (n : Cursor) :=
  ∃ p q r s, AnchorSpec spends c a.anchor p ∧
    Steps (BytesSpec 192) spends p a.spendProofs q ∧
    Steps RecordSpec spends q a.spendSigs r ∧
    Steps (BytesSpec 192) outputs r a.outputProofs s ∧ RecordSpec s a.binding n

def Present (e : Effects) := 0 < e.cost
instance (e : Effects) : Decidable (Present e) := by unfold Present; infer_instance

def BodySpec (effect auth : Cursor) (v : View) :=
  Exact EffectsSpec effect v.effects ∧ Present v.effects ∧
    Exact (AuthSpec v.effects.spends.length v.effects.outputs.length) auth v.auth

def Auth.materialize (bytes : ByteArray) (a : Auth Span) : Auth ByteArray :=
  ⟨a.anchor.map (·.extract bytes), a.spendProofs.map (·.extract bytes),
    a.spendSigs.map (Signature.materialize bytes), a.outputProofs.map (·.extract bytes),
    a.binding.materialize bytes⟩

def View.materialize (effect auth : ByteArray) (v : View) : Value :=
  ⟨v.effects.spends.map (Spend.View.materialize effect),
    v.effects.outputs.map (Output.View.materialize effect), v.auth.materialize auth⟩

def Value.WellFormed (v : Value) :=
  v.spends.length ≤ maxCompactSize64 ∧ v.outputs.length ≤ maxCompactSize64 ∧
  0 < v.spends.length + v.outputs.length ∧ (∀ x ∈ v.outputs, x.WellFormed) ∧
  (if v.spends.length = 0 then v.auth.anchor = none else
    match v.auth.anchor with | none => False | some b => b.size = 32) ∧
  v.auth.spendProofs.length = v.spends.length ∧ (∀ p ∈ v.auth.spendProofs, p.size = 192) ∧
  v.auth.spendSigs.length = v.spends.length ∧ (∀ r ∈ v.auth.spendSigs, r.WellFormed) ∧
  v.auth.outputProofs.length = v.outputs.length ∧ (∀ p ∈ v.auth.outputProofs, p.size = 192) ∧
  v.auth.binding.WellFormed

instance (v : Value) : Decidable v.WellFormed := by
  unfold Value.WellFormed
  cases v.auth.anchor <;> infer_instance

end Sapling

inductive Pool where
  | orchard | ironwood
  deriving DecidableEq, Repr

def Pool.typeId : Pool → Nat | .orchard => 3 | .ironwood => 4

namespace Protocol
open Zcash.Pools.Orchard.WireV5

structure Effects where
  actions : List Action.View
  flags : Option UInt8
  deriving DecidableEq

structure Auth (α : Type) where
  anchor : α
  proof : α
  actionSigs : List (Signature α)
  binding : Signature α
  deriving DecidableEq

structure View where
  effects : Effects
  auth : Auth Span
  deriving DecidableEq

structure Value where
  actions : List Action.Value
  flags : UInt8
  auth : Auth ByteArray
  deriving DecidableEq

def enableSpends (f : UInt8) := f.toNat.testBit 0
def enableOutputs (f : UInt8) := f.toNat.testBit 1
def enableCrossAddress (f : UInt8) := f.toNat.testBit 2

def PoolFlags (pool : Pool) (f : UInt8) := pool = .orchard → enableCrossAddress f = false

def FlagsShape (pool : Pool) (f : UInt8) := f.toNat < 8 ∧ PoolFlags pool f

instance (pool f) : Decidable (FlagsShape pool f) := by unfold FlagsShape PoolFlags; infer_instance

def FlagsSpec (count : Nat) (c : Cursor) (flags : Option UInt8) (n : Cursor) : Prop :=
  if count = 0 then flags = none ∧ n = c
  else ∃ f, flags = some f ∧ LESpec 1 c f.toNat n

def EffectsSpec (c : Cursor) (e : Effects) (n : Cursor) :=
  ∃ a, CountedSpec Action.ViewWireSpec c e.actions a ∧ FlagsSpec e.actions.length a e.flags n

def Present (pool : Pool) (e : Effects) := 0 < e.actions.length ∧
  match e.flags with | none => False | some f => FlagsShape pool f

instance (pool e) : Decidable (Present pool e) := by
  unfold Present
  cases e.flags <;> infer_instance

/-- One opaque aggregate; there are no per-Action proof byte ranges. -/
def AuthSpec (actions : Nat) (c : Cursor) (a : Auth Span) (n : Cursor) :=
  ∃ p q r, BytesSpec 32 c a.anchor p ∧ VarBytesSpec p a.proof q ∧
    Steps RecordSpec actions q a.actionSigs r ∧ RecordSpec r a.binding n

def proofSize (actions : Nat) := 2720 + 2272 * actions

def BodySpec (pool : Pool) (effect auth : Cursor) (v : View) :=
  Exact EffectsSpec effect v.effects ∧ Present pool v.effects ∧
  Exact (AuthSpec v.effects.actions.length) auth v.auth ∧
  v.auth.proof.length = proofSize v.effects.actions.length

def Auth.materialize (bytes : ByteArray) (a : Auth Span) : Auth ByteArray :=
  ⟨a.anchor.extract bytes, a.proof.extract bytes, a.actionSigs.map (Signature.materialize bytes),
    a.binding.materialize bytes⟩

def View.materialize (effect auth : ByteArray) (v : View) : Value :=
  ⟨v.effects.actions.map (Action.View.materialize effect), v.effects.flags.getD 0,
    v.auth.materialize auth⟩

def Value.WellFormed (pool : Pool) (v : Value) :=
  v.actions.length ≤ maxCompactSize64 ∧ 0 < v.actions.length ∧ (∀ x ∈ v.actions, x.WellFormed) ∧
  FlagsShape pool v.flags ∧ v.auth.anchor.size = 32 ∧ v.auth.proof.size ≤ maxCompactSize64 ∧
  v.auth.proof.size = proofSize v.actions.length ∧ v.auth.actionSigs.length = v.actions.length ∧
  (∀ r ∈ v.auth.actionSigs, r.WellFormed) ∧ v.auth.binding.WellFormed

instance (pool : Pool) (v : Value) : Decidable (v.WellFormed pool) := by
  unfold Value.WellFormed; infer_instance

end Protocol
end Zcash.Transaction.V7.Shielded
