module

public import Zcash.Pools.Sapling.Circuit.GadgetEdwards
public import Zcash.Primitives.Pedersen.Proofs
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement Statement.Jubjub Zcash.Primitives.Pedersen

/-- Möbius coefficients of a four-entry Bellman lookup table. -/
def window2 (t0 t1 t2 t3 : Fr) (a b ab : Fr) : Fr :=
  t0 + (t1 - t0) * a + (t2 - t0) * b + (t3 - t2 - t1 + t0) * ab

theorem window2_eq (t0 t1 t2 t3 : Fr) (a b : Bool) :
    window2 t0 t1 t2 t3 (bit a) (bit b) (bit (a && b)) =
      if b then (if a then t3 else t2) else (if a then t1 else t0) := by
  cases a <;> cases b <;> simp [window2, bit]; ring

/-- Split the Bellman three-bit multilinear polynomial at its lowest bit.
    `p` and `q` read respectively the even and odd entries of the table. -/
theorem window3_row (p0 p1 p2 p3 q0 q1 q2 q3 o : Fr) (a b c : Bool) :
    (window2 (q0-p0) (q1-p1) (q2-p2) (q3-p3) (bit b) (bit c) (bit (b && c)) * bit a =
      o - window2 p0 p1 p2 p3 (bit b) (bit c) (bit (b && c))) ↔
    o = (if a then window2 q0 q1 q2 q3 (bit b) (bit c) (bit (b && c))
      else window2 p0 p1 p2 p3 (bit b) (bit c) (bit (b && c))) := by
  simp only [window2_eq]
  cases a <;> cases b <;> cases c <;> simp [bit] <;>
    constructor <;> intro h <;> first | linear_combination h | linear_combination -h

theorem signed_y_row (y o : Fr) (s : Bool) :
    (y + y) * bit s = y - o ↔ o = (if s then -y else y) := by
  cases s <;> simp [bit] <;> constructor <;> intro h <;> linear_combination h

/-- Fixed multiplication consumes up to 84 triples, padding the last triple
    with zero bits. Each table contains the eight *full* group multiples of
    its own base, and the next table is at eight times that base. -/
def windowValue : List (Fin 8) → Nat
  | [] => 0
  | digit :: rest => digit.val + 8 * windowValue rest

def FixedTrace : List (Fin 8) → Affine → Affine → Affine → Prop
  | [], _, acc, out => out = acc
  | digit :: rest, base, acc, out => FixedTrace rest ((8 : Nat) • base) (acc + digit.val • base) out

theorem fixedTrace_iff (ds : List (Fin 8)) (base acc out : Affine) :
    FixedTrace ds base acc out ↔ out = acc + windowValue ds • base := by
  induction ds generalizing base acc with
  | nil => simp [FixedTrace, windowValue]
  | cons digit rest ih =>
    rw [FixedTrace, ih, windowValue, add_nsmul, smul_smul, mul_comm (windowValue rest) 8, add_assoc]

/-- Each increment is the table's signed digit at its positional weight;
    aggregating all windows of a segment agrees with the existing Pedersen
    specification. The unwritten exceptional-case obligations at Montgomery
    division sites are not implied by this group-level identity. -/
def signedTrace (bits : BitVec width) (first j : Nat) (base : Affine) : Nat → Affine
  | 0 => 0
  | n+1 => (window bits (first + j) • base) + signedTrace bits first (j+1) ((16 : Int) • base) n

theorem signedTrace_eq (bits : BitVec width) (first j n : Nat) (base : Affine) :
    signedTrace bits first j base n = encode bits (first + j) n • base := by
  induction n generalizing j base with
  | zero => simp [signedTrace, Zcash.Primitives.Pedersen.encode]
  | succ n ih =>
    rw [signedTrace, ih, Zcash.Primitives.Pedersen.encode, add_zsmul, smul_smul,
      mul_comm (16 : Int), Nat.add_assoc]

def groupSegments (bits : BitVec width) (base : Nat → Affine) : Nat → Affine
  | 0 => 0
  | n + 1 => signedTrace bits (63*n) 0 (base n) (segmentLength width n) + groupSegments bits base n

theorem groupSegments_eq (bits : BitVec width) (base : Nat → Affine) (n : Nat) :
    groupSegments bits base n = ((List.range n).map fun i => segment bits i • base i).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [groupSegments, signedTrace_eq, Nat.add_zero, ← segmentScalar, segmentScalar_eq, ih,
      List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_comm]

theorem groupPedersen (bits : BitVec width) (base : Nat → Affine) :
    groupSegments bits base (segmentCount width) = pointSpec bits base := groupSegments_eq bits base _

end Zcash.Pools.Sapling.Circuit
