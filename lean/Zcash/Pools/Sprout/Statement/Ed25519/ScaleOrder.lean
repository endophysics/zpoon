module

public import Zcash.Pools.Sprout.Statement.Ed25519.Scale
public import Zcash.Pools.Sprout.Statement.Ed25519.FieldOrder

@[expose] public section

namespace Zcash.Pools.Sprout.Statement.Ed25519

/-- The base point has the RFC 8032 ordinate and the even choice of abscissa. -/
theorem base_coordinates : fp base.y = (4 : F) / 5 ∧ base.x.val % 2 = 0 :=
  ⟨(eq_div_iff (by decide : (5 : F) ≠ 0)).mpr (by decide), by decide⟩

set_option maxRecDepth 8192 in
/-- The binary multiplication computes the neutral point at the standard subgroup order. -/
theorem scale_ell_base : scale ell groupBase = groupIdentity := by decide +kernel

/-- Only the base point's order is used here, not the order of every curve point. -/
theorem base_order : addOrderOf groupBase = ell := by
  let _ : Fact ell.Prime := ⟨ell_prime⟩
  apply addOrderOf_eq_prime
  · change scale ell groupBase = (0 : GroupPoint)
    rw [scale_ell_base, zero_eq_groupIdentity]
  · rw [zero_eq_groupIdentity]
    decide

end Zcash.Pools.Sprout.Statement.Ed25519
