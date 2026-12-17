module

public import Zcash.Encoding.Fields.CompositionSpec

@[expose] public section

namespace Zcash.Transaction.V7.Envelope
open Zcash.Encoding.Fields

/-- ZIP 248, fe4349d6. These words select a format, never a deployment. -/
structure Header where
  word : Nat
  group : Nat
  branch : Nat
  expiry : Nat
  deriving DecidableEq

def Header.Selected (h : Header) : Prop := h.word = 0x80000007 ∧ h.group = 0x8787a320

def Header.Intrinsic (h : Header) : Prop := h.branch ≠ 0 ∧ h.expiry ≤ 499999999

instance (h : Header) : Decidable h.Selected := by unfold Header.Selected; infer_instance
instance (h : Header) : Decidable h.Intrinsic := by unfold Header.Intrinsic; infer_instance

structure Key where
  typeId : Nat
  variant : Nat
  deriving DecidableEq

structure Entry (α : Type) where
  key : Key
  body : α
  deriving DecidableEq

structure Located (α : Type) where
  start : Nat
  item : Entry α
  deriving DecidableEq

inductive Role where
  | delta | effect | auth
  deriving DecidableEq, Repr

def Ordered (xs : List Key) := xs.Pairwise (fun a b => a.typeId < b.typeId)

def Agree (xs ys : List Key) :=
  ∀ x ∈ xs, ∀ y ∈ ys, x.typeId = y.typeId → x.variant = y.variant

/-- Type is the sole sort key. Inclusion here is on *whole* keys. -/
structure Canonical (ds es auth : List Key) : Prop where
  deltas : Ordered ds
  effects : Ordered es
  auths : Ordered auth
  variants : Agree ds es
  covered : ∀ a ∈ auth, a ∈ es

structure Value where
  header : Header
  deltas : List (Entry Int)
  effects : List (Entry ByteArray)
  auths : List (Entry ByteArray)
  deriving DecidableEq

structure View where
  cursor : Cursor
  header : Header
  deltas : List (Located Int)
  deltaEnd : Nat
  effects : List (Located Span)
  effectEnd : Nat
  auths : List (Located Span)
  stop : Nat
  deriving DecidableEq

def View.span (v : View) : Span := ⟨v.cursor.position, v.stop⟩
def View.next (v : View) : Cursor := {v.cursor with position := v.stop}
def View.mapSpan (v : View) : Role → Span
  | .delta => ⟨v.cursor.position + 16, v.deltaEnd⟩
  | .effect => ⟨v.deltaEnd, v.effectEnd⟩
  | .auth => ⟨v.effectEnd, v.stop⟩

def View.countSpan (v : View) (r : Role) : Span :=
  let start := (v.mapSpan r).start
  let n := match r with
    | .delta => v.deltas.length
    | .effect => v.effects.length
    | .auth => v.auths.length
  ⟨start, start + compactSizeWidth n⟩

def Located.typeSpan {α} (l : Located α) : Span := ⟨l.start, l.start + compactSizeWidth l.item.key.typeId⟩
def Located.variantSpan {α} (l : Located α) : Span :=
  ⟨l.typeSpan.stop, l.typeSpan.stop + compactSizeWidth l.item.key.variant⟩
def Located.valueSpan (l : Located Int) : Span := ⟨l.variantSpan.stop, l.variantSpan.stop + 8⟩
def Located.lengthSpan (l : Located Span) : Span := ⟨l.variantSpan.stop, l.item.body.start⟩

def materializeBundle (bytes : ByteArray) (l : Located Span) : Entry ByteArray :=
  ⟨l.item.key, l.item.body.extract bytes⟩

def View.materialize (v : View) : Value :=
  ⟨v.header, v.deltas.map Located.item, v.effects.map (materializeBundle v.cursor.bytes),
    v.auths.map (materializeBundle v.cursor.bytes)⟩

def keys {α} (xs : List (Located α)) := xs.map (fun x => x.item.key)

def HeaderSpec (c : Cursor) (h : Header) (n : Cursor) : Prop :=
  ∃ a b d, LESpec 4 c h.word a ∧ LESpec 4 a h.group b ∧ h.Selected ∧
    LESpec 4 b h.branch d ∧ LESpec 4 d h.expiry n

def RecordSpec {α : Type} (body : Cursor → α → Cursor → Prop) (c : Cursor) (l : Located α) (n : Cursor) : Prop :=
  l.start = c.position ∧ ∃ a b, CompactSize64Spec c l.item.key.typeId a ∧
    CompactSize64Spec a l.item.key.variant b ∧ body b l.item.body n

abbrev DeltaSpec := RecordSpec I64Spec
abbrev BundleSpec := RecordSpec VarBytesSpec

/-- The complete outer grammar, not a budget, registry or body judgment. -/
def ViewWireSpec (c : Cursor) (v : View) (n : Cursor) : Prop :=
  v.cursor = c ∧ v.stop = n.position ∧
  (∃ h d e, HeaderSpec c v.header h ∧ CountedSpec DeltaSpec h v.deltas d ∧
    v.deltaEnd = d.position ∧ CountedSpec BundleSpec d v.effects e ∧
    v.effectEnd = e.position ∧ CountedSpec BundleSpec e v.auths n) ∧
  (∀ l ∈ v.deltas, l.item.body ≠ 0) ∧ Canonical (keys v.deltas) (keys v.effects) (keys v.auths)

def WireSpec (c : Cursor) (value : Value) (n : Cursor) : Prop :=
  ∃ v, ViewWireSpec c v n ∧ v.materialize = value

def Key.Bounded (k : Key) := k.typeId ≤ maxCompactSize64 ∧ k.variant ≤ maxCompactSize64

def FitsMap {α} (valid : α → Prop) (xs : List (Entry α)) :=
  xs.length ≤ maxCompactSize64 ∧ ∀ x ∈ xs, x.key.Bounded ∧ valid x.body

def Value.WellFormed (v : Value) : Prop :=
  v.header.Selected ∧ LEValueInRange 4 v.header.branch ∧ LEValueInRange 4 v.header.expiry ∧
  FitsMap I64InRange v.deltas ∧ FitsMap (fun b => b.size ≤ maxCompactSize64) v.effects ∧
  FitsMap (fun b => b.size ≤ maxCompactSize64) v.auths ∧ (∀ x ∈ v.deltas, x.body ≠ 0) ∧
  Canonical (v.deltas.map Entry.key) (v.effects.map Entry.key) (v.auths.map Entry.key)

/-- Independent per-map and cumulative entry caps, then per-body and cumulative
materialization caps. Identifiers are never used as indices. -/
structure Budget where
  perMap : Nat
  entries : Nat
  payload : Nat
  totalPayload : Nat
  deriving DecidableEq

def Budget.forCursor (c : Cursor) : Budget :=
  ⟨c.remaining, c.remaining, c.remaining, c.remaining⟩

def Budget.cap (b : Budget) (used : Nat) := min b.perMap (b.entries - used)

def payloadBytes (xs : List (Located Span)) : Nat :=
  xs.foldl (fun cost l => cost + l.item.body.length) 0

def Budget.Payloads (b : Budget) (v : View) : Prop :=
  (∀ l ∈ v.effects, l.item.body.length ≤ b.payload) ∧
  (∀ l ∈ v.auths, l.item.body.length ≤ b.payload) ∧
  payloadBytes v.effects + payloadBytes v.auths ≤ b.totalPayload

instance (b : Budget) (v : View) : Decidable (b.Payloads v) := by
  unfold Budget.Payloads
  infer_instance

def Budget.Allows (b : Budget) (v : View) : Prop :=
  v.deltas.length ≤ b.cap 0 ∧ v.effects.length ≤ b.cap v.deltas.length ∧
  v.auths.length ≤ b.cap (v.deltas.length + v.effects.length) ∧ b.Payloads v

def Budget.Extends (large small : Budget) : Prop :=
  small.perMap ≤ large.perMap ∧ small.entries ≤ large.entries ∧
  small.payload ≤ large.payload ∧ small.totalPayload ≤ large.totalPayload

end Zcash.Transaction.V7.Envelope
