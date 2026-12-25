import Ironwood.Circuits.Specs.Sinsemilla
import Zcash.Pools.Orchard.Statement.Ironwood.Path
import Zcash.Primitives.Pallas.Concrete

namespace Zcash.Pools.Orchard.Statement.Ironwood

open Zcash.Pools.Orchard.Statement
open Zcash.Primitives.Pallas
open Zcash.Circuits (Fp Fq)
open Zcash.Circuits.Specs.Sinsemilla

abbrev Aff := Zcash.Circuits.Point Fp

/-- The wire and circuit both use (0,0) for the identity. -/
def point (p : Point) : Aff := ⟨toField p.coordinates.1, toField p.coordinates.2⟩

theorem point_eq (p : Point) : point p = Zcash.Circuits.Point.ofSW (toSW p) := by
  simp only [point, Zcash.Circuits.Point.ofSW, toSW_x, toSW_y]

theorem point_injective : Function.Injective point := by
  intro a b h
  apply toSW_injective
  rw [point_eq, point_eq] at h
  exact CompElliptic.CurveForms.ShortWeierstrass.SWPoint.ext_pair
    (congrArg Zcash.Circuits.Point.coords h)

def back (q : Aff) (h : q.Valid) : Point := fromSW (q.toSW h)

@[simp] theorem point_back (q : Aff) (h : q.Valid) : point (back q h) = q := by
  rw [point_eq, back, toSW_fromSW]
  rfl

def nonzero (q : Aff) (h : q.OnCurve) : NonidentityPoint :=
  ⟨back q (.inl h), fun hz => Zcash.Circuits.Point.ne_zero_of_onCurve h
    ((point_back _ _).symm.trans (congrArg point hz))⟩

@[simp] theorem point_nonzero (q : Aff) (h : q.OnCurve) : point (nonzero q h).val = q :=
  point_back q _

theorem extract_back (q : Aff) (h : q.Valid) : (back q h).extract = ofField q.x := by
  rw [back, Point.extract, coordinates_fromSW]
  rfl

@[simp] theorem point_add (a b : Point) : point (group.add a b) = point a + point b := by
  rw [point_eq, point_eq a, point_eq b, toSW_add]
  rfl

@[simp] theorem point_scale (s : Scalar) (p : Point) :
    point (group.scale s p) = s.val • point p := by
  rw [point_eq, point_eq p, toSW_scale]
  have hv : (Zcash.Circuits.Point.ofSW (toSW p)).Valid :=
    (Zcash.Circuits.Point.valid_iff _).mpr (toSW p).onCurve
  exact congrArg Zcash.Circuits.Point.ofSW
    (Zcash.Circuits.Point.toSW_nsmul hv s.val).symm

/-- A canonical representative supplies a valid raw witness. This is not a
claim that every admissible ZPOON representative must be canonical. -/
def bits (s : Fq) : ScalarBits :=
  ⟨s.val, (ZMod.val_lt s).trans (by decide)⟩

theorem bits_val (s : Fq) : (bits s).toScalar.val = s.val :=
  Nat.mod_eq_of_lt (ZMod.val_lt s)

theorem cast_base (n : Nat) : toField (baseOfNat n) = (n : Fp) := by
  apply ZMod.val_injective
  rw [ZMod.val_natCast]
  rfl

/-- One primitive equation for the chosen Merkle domain. Its arguments are
raw representatives, not re-encodings of reduced child fields. -/
def MerkleAgreement (p : Primitives) (g : Generators) (q : Aff) : Prop :=
  ∀ i, i < 32 → ∀ a b : ScalarBits, p.merkleCRH i a b =
    ((hashToPoint g.S q (merkleChunks i a.val b.val)).map (fun x => ofField x.x)).getD 0

theorem trail_valid {p : Primitives} {g : Generators} {q : Aff}
    (agree : MerkleAgreement p g q) (t : Trail) (nodes : Nat → Fp)
    (steps : ∀ i, i < 32 → t.left i < 2 ^ 255 ∧ t.right i < 2 ^ 255 ∧
      (if t.side i then (t.right i : Fp) else (t.left i : Fp)) = nodes i ∧
      ∀ b, hashToPoint g.S q (merkleChunks (0 + i) (t.left i) (t.right i)) = some b →
        nodes (i + 1) = b.x) :
    t.path.Valid p (ofField (nodes 0)) (ofField (nodes 32)) := by
  apply Trail.valid (nodes := fun i => ofField (nodes i))
  intro i hi
  obtain ⟨hl, hr, hnode, hnext⟩ := steps i hi
  refine ⟨⟨t.left i, hl⟩, ⟨t.right i, hr⟩, rfl, rfl, ?_, ?_⟩
  · apply_fun toField using (Function.LeftInverse.injective (f := toField) (g := ofField) ofField_toField)
    rw [apply_ite toField, cast_base, cast_base, toField_ofField]
    exact hnode
  · rw [agree i hi]
    simp only [Nat.zero_add] at hnext
    cases he : hashToPoint g.S q (merkleChunks i (t.left i) (t.right i)) with
    | none => exact Or.inl rfl
    | some b => exact Or.inr (congrArg ofField (hnext b he).symm)

end Zcash.Pools.Orchard.Statement.Ironwood
