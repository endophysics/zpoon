module

public import Zcash.Pools.Sprout.Statement.Ed25519.Field
public import Zcash.Pools.Sapling.Statement.Edwards
import Mathlib.Algebra.Group.TransferInstance

@[expose] public section

namespace Zcash.Pools.Sprout.Statement.Ed25519

open Zcash.Pools.Sapling.Statement

/-- Canonical coordinates of a point on the full Edwards curve. No subgroup
restriction is imposed, so the type also represents all torsion points. -/
abbrev GroupPoint := {q : Point // q.onCurve}

@[ext] theorem Point.ext_coords {a b : Point} (hx : a.x = b.x) (hy : a.y = b.y) : a = b := by
  cases a; cases b; cases hx; cases hy; rfl

instance : DecidableEq Point := fun a b =>
  decidable_of_iff (a.x = b.x ∧ a.y = b.y)
    ⟨fun ⟨hx, hy⟩ => Point.ext_coords hx hy, fun h => h ▸ ⟨rfl, rfl⟩⟩

abbrev Affine := Edwards.Affine df

instance : AddCommGroup Affine := Edwards.group sqrtM1 sqrtM1_sq nonsquare_d

def toAffine (q : GroupPoint) : Affine :=
  ⟨fp q.val.x, fp q.val.y, (q.val.onCurve_iff).mp q.property⟩

def ofAffine (q : Affine) : GroupPoint :=
  ⟨⟨fpFin q.x, fpFin q.y⟩, (Point.onCurve_iff _).mpr (by simpa using q.curve)⟩

@[simp] theorem toAffine_ofAffine (q : Affine) : toAffine (ofAffine q) = q := by
  apply Edwards.Affine.ext <;> simp [toAffine, ofAffine]

@[simp] theorem ofAffine_toAffine (q : GroupPoint) : ofAffine (toAffine q) = q := by
  apply Subtype.ext
  apply Point.ext_coords <;> simp [toAffine, ofAffine]

/-- The concrete coordinate domain is exactly the complete affine Edwards curve. -/
def representation : GroupPoint ≃ Affine :=
  ⟨toAffine, ofAffine, ofAffine_toAffine, toAffine_ofAffine⟩

instance : AddCommGroup GroupPoint := representation.addCommGroup

theorem identity_onCurve : identity.onCurve := by
  rw [Point.onCurve_iff]
  decide

theorem base_onCurve : base.onCurve := by
  rw [Point.onCurve_iff]
  decide

/-- Full-group neutral point in the statement's coordinate convention. -/
def groupIdentity : GroupPoint := ⟨identity, identity_onCurve⟩

/-- The standard Ed25519 base point in canonical coordinates. -/
def groupBase : GroupPoint := ⟨base, base_onCurve⟩

@[simp] theorem zero_eq_groupIdentity : (0 : GroupPoint) = groupIdentity := by
  apply Subtype.ext
  exact Point.ext_coords (by decide) (by decide)

/-- Complete affine addition, using executable finite-field division. -/
def add (a b : GroupPoint) : GroupPoint := a + b

/-- Reflect the x-coordinate of a point, including points of even order. -/
def neg (q : GroupPoint) : GroupPoint := -q

@[simp] theorem toAffine_add (a b : GroupPoint) :
    toAffine (add a b) = toAffine a + toAffine b := toAffine_ofAffine _

@[simp] theorem toAffine_neg (q : GroupPoint) : toAffine (neg q) = -toAffine q :=
  toAffine_ofAffine _

end Zcash.Pools.Sprout.Statement.Ed25519
