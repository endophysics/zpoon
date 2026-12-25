import Zcash.Primitives.Ironwood.Input
import Zcash.Primitives.Ironwood.Verifier
import Zcash.Primitives.Pallas.Representation

namespace Zcash.Primitives.Ironwood

open Zcash Zcash.Snark Zcash.Pools.Orchard.Statement
open Zcash.Primitives.Pallas (toField)

/-- The application base field is the verifier *scalar* field. The other
Pasta modulus is used for verifier coordinates, not for instance rows. -/
theorem scalar_identity : pallasQ = Zcash.Arithmetic.scalarFieldOrder := rfl

theorem field_roundtrip (x : BaseField) : (toField x : Fp).val = x.val := rfl

theorem coordinates_identity :
    (toField Point.identity.coordinates.1, toField Point.identity.coordinates.2) =
      ((0 : Fp), (0 : Fp)) := rfl

namespace Input

/-- One column per Action. No short-column padding or row sorting here. -/
def columns (b : Input) (k : Parameters) : RawInstances (k.shape b.actions.length) Fp :=
  fun p => [(b.actions.get p).instanceValues.map toField]

theorem columnAt (b : Input) (k : Parameters) (p : Fin b.actions.length)
    {i : PublicInputs} (atIndex : b.actions[p.val]? = some i) :
    b.columns k p = [i.instanceValues.map toField] := by
  have h : b.actions.get p = i := by
    rw [List.getElem?_eq_getElem p.isLt] at atIndex
    exact Option.some.inj atIndex
  change [(b.actions.get p).instanceValues.map toField] = _
  rw [h]

theorem widths {b : Input} (h : Supported b) (k : Parameters) (p : Fin b.actions.length) :
    (b.columns k p).map List.length = [10] := by
  have len := PublicInputs.instanceValues_length (h.domain _ (List.get_mem b.actions p))
  simp only [columns, List.map_cons, List.map_nil, List.length_map, len]
  rfl

/-- Check only a certified source input. Unsupported revisions, nine-row
instances, and wrong-length spans cannot be promoted by this operation. -/
def check (b : Input) (_ : Supported b) (k : Parameters) : Bool :=
  k.check b.actions.length (b.columns k) b.proof.data.toList

def Accepted (b : Input) (k : Parameters) : Prop :=
  k.Accepts b.actions.length (b.columns k) b.proof.data.toList

theorem check_iff {b : Input} (h : Supported b) (k : Parameters) :
    b.check h k = true ↔ b.Accepted k := k.check_iff _ _ _

end Input
end Zcash.Primitives.Ironwood
