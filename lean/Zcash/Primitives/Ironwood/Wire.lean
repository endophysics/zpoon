import Zcash.Primitives.Ironwood.Invocation
import Zcash.Primitives.Pallas.Wire

namespace Zcash.Primitives.Ironwood

open Zcash.Types Zcash.Pools.Orchard.Statement Zcash.Snark Zcash.Primitives.Pallas

/-- The selected Pallas base element and Halo2 instance scalar have identical
canonical little-endian bytes. The inequality rules out truncation by BitVec. -/
theorem scalar_wire (x : BaseField) :
    (encodeBase x).toWireBytes.data.toList = (scalarRepr (toField x)).toList := by
  have hw : (encodeBase x).toFin =
      (⟨(toField x).val, (ZMod.val_lt (toField x)).trans (by decide)⟩ : Fin (2^256)) := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (x.isLt.trans (by decide))
  rw [wire_eq, hw]
  rfl

theorem scalar_readback {bs : List UInt8} {x : BaseField} :
    decodeScalar32 bs = some (toField x) ↔ bs = (encodeBase x).toWireBytes.data.toList := by
  rw [decodeScalar32_eq_some_iff, scalar_wire]

theorem Input.wireAt (b : Input) (k : Parameters) (p : Fin b.actions.length)
    {i : PublicInputs} (atIndex : b.actions[p.val]? = some i) :
    (b.columns k p).map (·.map (fun x => (scalarRepr x).toList)) =
      [i.instanceValues.map (fun x => (encodeBase x).toWireBytes.data.toList)] := by
  rw [b.columnAt k p atIndex]
  simp only [List.map_cons, List.map_nil, List.map_map, Function.comp_def, scalar_wire]

end Zcash.Primitives.Ironwood
