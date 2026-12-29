module

public import Zcash.Primitives.Groth16.CodecProofs

@[expose] public section

namespace Zcash.Primitives.Groth16.ParameterWire

/-- `groth16` 0.2.2 `Parameters::write`: after the VK, five length-prefixed
    vectors of uncompressed points, in H, L, A, B(G1), B(G2) order. A
    ceremony file may contain more data after this core. -/
structure Counts where
  h : Nat
  l : Nat
  a : Nat
  bG1 : Nat
  bG2 : Nat
  deriving DecidableEq, Repr

structure Query where
  start : Nat
  count : Nat
  width : Nat
  deriving DecidableEq, Repr

def Query.stop (q : Query) : Nat := q.start + 4 + q.width * q.count

def Query.pointBytes (q : Query) (raw : ByteArray) (i : Nat) : ByteArray :=
  let off := q.start + 4 + q.width * i
  raw.extract off (off + q.width)

structure Layout where
  h : Query
  l : Query
  a : Query
  bG1 : Query
  bG2 : Query
  deriving DecidableEq, Repr

def layout (icCount : Nat) (counts : Counts) : Layout :=
  let h := ⟨keySize icCount, counts.h, 96⟩
  let l := ⟨Query.stop h, counts.l, 96⟩
  let a := ⟨Query.stop l, counts.a, 96⟩
  let bG1 := ⟨Query.stop a, counts.bG1, 96⟩
  let bG2 := ⟨Query.stop bG1, counts.bG2, 192⟩
  ⟨h, l, a, bG1, bG2⟩

/-- Each header is the exact unsigned big-endian word. The end bound
    also covers all earlier headers and points, by construction of `layout`. -/
def Query.HasHeader (q : Query) (raw : ByteArray) : Prop :=
  q.count < 2 ^ 32 ∧ raw.extract q.start (q.start + 4) = KeyWire.countBytes q.count

instance (q : Query) (raw : ByteArray) : Decidable (q.HasHeader raw) :=
  inferInstanceAs (Decidable (_ ∧ _))

structure Layout.HasHeaders (view : Layout) (raw : ByteArray) : Prop where
  h : view.h.HasHeader raw
  l : view.l.HasHeader raw
  a : view.a.HasHeader raw
  bG1 : view.bG1.HasHeader raw
  bG2 : view.bG2.HasHeader raw
  bounded : view.bG2.stop ≤ raw.size

def Layout.checkHeaders (view : Layout) (raw : ByteArray) : Bool :=
  decide (view.bG2.stop ≤ raw.size) && decide (view.h.HasHeader raw) &&
    decide (view.l.HasHeader raw) && decide (view.a.HasHeader raw) &&
    decide (view.bG1.HasHeader raw) && decide (view.bG2.HasHeader raw)

@[simp] theorem Layout.checkHeaders_eq_true {view : Layout} {raw : ByteArray} :
    view.checkHeaders raw = true ↔ view.HasHeaders raw := by
  simp only [checkHeaders, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨⟨limit, h⟩, l⟩, a⟩, b1⟩, b2⟩ => ⟨h, l, a, b1, b2, limit⟩,
    fun h => ⟨⟨⟨⟨⟨h.bounded, h.h⟩, h.l⟩, h.a⟩, h.bG1⟩, h.bG2⟩⟩

/-- Every expected encoded commitment is at its exact slot. This does not
    allocate a second copy of the full proving parameters. -/
def Query.Binds (q : Query) (raw : ByteArray) (points : List ByteArray) : Prop :=
  points.length = q.count ∧ ∀ i (hi : i < points.length), q.pointBytes raw i = points[i]

end Zcash.Primitives.Groth16.ParameterWire
