module

public import Zcash.Primitives.Pallas.GroupHash.MapSWU
public import Zcash.Primitives.Pallas.Representation
import CompElliptic.Isogenies.Homomorphism

@[expose] public section

namespace Zcash.Primitives.Pallas.GroupHash

open CompElliptic.Fields.Pasta CompElliptic.CurveForms.ShortWeierstrass
open CompElliptic.Curves.Pasta.Pallas (iso iso_map iso_map_coordinates no_onCurve_y_zero no_onIsoCurve_y_zero)

/-- The source applies its isogeny once, after adding the two IsoPallas points. -/
def combine (u v : PallasBaseField) : SW := iso.map (mapToIso u + mapToIso v)

/-- Mapping the two points separately and adding on Pallas is equivalent. -/
theorem combine_eq_map_add (u v : PallasBaseField) :
    combine u v = iso.map (mapToIso u) + iso.map (mapToIso v) :=
  iso.map_add (by decide) no_onIsoCurve_y_zero no_onCurve_y_zero (mapToIso u) (mapToIso v)

/-- The identity is preserved, rather than replaced by an affine point or retry. -/
theorem combine_eq_zero_iff (u v : PallasBaseField) :
    combine u v = 0 ↔ mapToIso u + mapToIso v = 0 := by
  let q : SWPoint iso.domain := mapToIso u + mapToIso v
  change iso.map q = (0 : SWPoint iso.codomain) ↔ q = 0
  exact ⟨fun h => iso.map_injective (by decide) no_onCurve_y_zero (h.trans iso.map_zero.symm),
    fun h => (congrArg iso.map h).trans iso.map_zero⟩

/-- For an affine sum the result uses exactly the protocol's two affine
rational functions, not the identity branch. -/
theorem combine_affine_coordinates (u v : PallasBaseField) (h : mapToIso u + mapToIso v ≠ 0) :
    ((combine u v).x, (combine u v).y) =
      iso_map (mapToIso u + mapToIso v).x (mapToIso u + mapToIso v).y :=
  iso_map_coordinates _ (SWPoint.onCurve_of_ne_zero h)

/-- Opposite nonzero field inputs are a concrete identity case of the final
combination, independently of whether a particular byte input yields such a pair. -/
theorem combine_neg {u : PallasBaseField} (hu : u ≠ 0) : combine u (-u) = 0 :=
  (combine_eq_zero_iff u (-u)).mpr (by rw [mapToIso_neg hu, add_neg_cancel])

end Zcash.Primitives.Pallas.GroupHash
