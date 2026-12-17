module

public import Zcash.Transaction.Transparent.Wire.Spec
public import Zcash.Transaction.V7.Envelope.Spec

@[expose] public section

/-! ZIPs 248 and 273, fe4349d6. Physical structure of transparent (0,0),
not authorization, funding, spent-coin kind or deployment validity. -/
namespace Zcash.Transaction.V7.Transparent
open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

abbrev LegacyView := Zcash.Transaction.Transparent.Wire.OutputView
abbrev LegacyOutput := Zcash.Transaction.Transparent.Wire.Output

inductive Kind where
  | legacy | pq
  deriving DecidableEq, Repr

/-- The creating/spending list supplies the kind, never the numerical index. -/
structure Input where
  previousOutput : OutPoint
  sequence : UInt32
  deriving DecidableEq

/-- A commitment is a wire word, not a script or the body it may open to. -/
structure PQOutput where
  value : Int
  format : UInt8
  scheme : UInt8
  commitment : Hash32
  deriving DecidableEq

structure Located (α : Type) where
  start : Nat
  data : α
  deriving DecidableEq

abbrev InputView := Located Input
abbrev PQView := Located PQOutput

structure Record (α : Type) where
  info : α
  scriptSig : α
  deriving DecidableEq

abbrev AuthView := Record Span
abbrev AuthValue := Record ByteArray

def lengthSpan (s : Span) : Span := ⟨s.start - compactSizeWidth s.length, s.start⟩
def Record.span (r : AuthView) : Span := ⟨(lengthSpan r.info).start, r.scriptSig.stop⟩
def Record.variant (r : AuthView) (bytes : ByteArray) := byteAt bytes r.info.start
def Record.associatedData (r : AuthView) : Span := ⟨r.info.start + 1, r.info.stop⟩

def InputSpec (c : Cursor) (v : InputView) (n : Cursor) :=
  v.start = c.position ∧ ∃ a b, Hash32WireSpec c v.data.previousOutput.hash a ∧
    UInt32WireSpec a v.data.previousOutput.index b ∧ UInt32WireSpec b v.data.sequence n

def PQSpec (c : Cursor) (v : PQView) (n : Cursor) :=
  v.start = c.position ∧ ∃ a b d, I64Spec c v.data.value a ∧ LESpec 1 a v.data.format.toNat b ∧
    LESpec 1 b v.data.scheme.toNat d ∧ Hash32WireSpec d v.data.commitment n

def RawRecordSpec (c : Cursor) (r : AuthView) (n : Cursor) :=
  ∃ a, VarBytesSpec c r.info a ∧ VarBytesSpec a r.scriptSig n

def Metadata (size : Nat) (first : Option UInt8) : Prop :=
  0 < size ∧ (first = some 0 → size = 1)

instance (size first) : Decidable (Metadata size first) := by unfold Metadata; infer_instance

def RecordSpec (c : Cursor) (r : AuthView) (n : Cursor) :=
  RawRecordSpec c r n ∧ Metadata r.info.length (r.variant c.bytes)

structure Effects where
  inputs : List InputView
  outputs : List LegacyView
  pqInputs : List InputView
  pqOutputs : List PQView
  lockTime : Option UInt32
  deriving DecidableEq

structure Auth (α : Type) where
  legacy : List (Record α)
  pq : List (Record α)
  deriving DecidableEq

structure View where
  effects : Effects
  auth : Option (Auth Span)
  deriving DecidableEq

def Effects.cost (e : Effects) :=
  e.inputs.length + e.outputs.length + e.pqInputs.length + e.pqOutputs.length

def LockSpec (count : Nat) (c : Cursor) (lock : Option UInt32) (n : Cursor) : Prop :=
  if count = 0 then lock = none ∧ n = c else ∃ t, lock = some t ∧ UInt32WireSpec c t n

def EffectsSpec (c : Cursor) (e : Effects) (n : Cursor) :=
  ∃ a b d f, CountedSpec InputSpec c e.inputs a ∧
    CountedSpec Zcash.Transaction.Transparent.Wire.OutputWireSpec a e.outputs b ∧
    CountedSpec InputSpec b e.pqInputs d ∧ CountedSpec PQSpec d e.pqOutputs f ∧
    LockSpec (e.inputs.length + e.pqInputs.length) f e.lockTime n

/-- No additional wire counts. Each list has its own effect-derived cardinality. -/
def AuthSpec (legacy pq : Nat) (c : Cursor) (x : Auth Span) (n : Cursor) :=
  ∃ a, Steps RecordSpec legacy c x.legacy a ∧ Steps RecordSpec pq a x.pq n

def Exact {α} (R : Cursor → α → Cursor → Prop) (c : Cursor) (v : α) :=
  R c v {c with position := c.limit}

def PairSpec (legacy pq : Nat) (a : Option Cursor) (x : Option (Auth Span)) : Prop :=
  if legacy + pq = 0 then a = none ∧ x = none
  else ∃ c v, a = some c ∧ x = some v ∧ Exact (AuthSpec legacy pq) c v

def BodySpec (effect : Cursor) (auth : Option Cursor) (v : View) :=
  Exact EffectsSpec effect v.effects ∧ 0 < v.effects.cost ∧
    PairSpec v.effects.inputs.length v.effects.pqInputs.length auth v.auth

structure Value where
  inputs : List Input
  outputs : List LegacyOutput
  pqInputs : List Input
  pqOutputs : List PQOutput
  lockTime : Option UInt32
  auth : Option (Auth ByteArray)
  deriving DecidableEq

def Record.materialize (bytes : ByteArray) (r : AuthView) : AuthValue :=
  ⟨r.info.extract bytes, r.scriptSig.extract bytes⟩

def Auth.materialize (bytes : ByteArray) (a : Auth Span) : Auth ByteArray :=
  ⟨a.legacy.map (Record.materialize bytes), a.pq.map (Record.materialize bytes)⟩

def View.materialize (effect auth : ByteArray) (v : View) : Value :=
  ⟨v.effects.inputs.map (·.data), v.effects.outputs.map (fun x => x.materialize effect),
   v.effects.pqInputs.map (·.data), v.effects.pqOutputs.map (·.data), v.effects.lockTime,
   v.auth.map (Auth.materialize auth)⟩

def Record.WellFormed (r : AuthValue) :=
  r.info.size ≤ maxCompactSize64 ∧ Metadata r.info.size (byteAt r.info 0) ∧
    r.scriptSig.size ≤ maxCompactSize64

instance (r : AuthValue) : Decidable r.WellFormed := by unfold Record.WellFormed; infer_instance

def Auth.WellFormed (legacy pq : Nat) (a : Auth ByteArray) :=
  a.legacy.length = legacy ∧ a.pq.length = pq ∧
  (∀ r ∈ a.legacy, r.WellFormed) ∧ (∀ r ∈ a.pq, r.WellFormed)

instance (legacy pq) (a : Auth ByteArray) : Decidable (a.WellFormed legacy pq) := by
  unfold Auth.WellFormed; infer_instance

/-- Understood structural writer domain. Fixed widths are enforced by the
word types; signed values and unknown tags need not pass the local policy. -/
def Value.WellFormed (v : Value) :=
  v.inputs.length ≤ maxCompactSize64 ∧ v.outputs.length ≤ maxCompactSize64 ∧
  v.pqInputs.length ≤ maxCompactSize64 ∧ v.pqOutputs.length ≤ maxCompactSize64 ∧
  0 < v.inputs.length + v.outputs.length + v.pqInputs.length + v.pqOutputs.length ∧
  (∀ o ∈ v.outputs, o.WellFormed) ∧ (∀ o ∈ v.pqOutputs, I64InRange o.value) ∧
  (if v.inputs.length + v.pqInputs.length = 0 then v.lockTime = none ∧ v.auth = none
   else v.lockTime.isSome = true ∧ match v.auth with
     | none => False
     | some a => a.WellFormed v.inputs.length v.pqInputs.length)

instance (v : Value) : Decidable v.WellFormed := by
  unfold Value.WellFormed; cases v.auth <;> infer_instance

end Zcash.Transaction.V7.Transparent
