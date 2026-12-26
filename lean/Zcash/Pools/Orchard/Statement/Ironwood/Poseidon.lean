import Zcash.Pools.Orchard.Nullifier
import Zcash.Pools.Orchard.Statement.Ironwood
import Zcash.Pools.Orchard.Statement.Ironwood.Sinsemilla

namespace Zcash.Pools.Orchard.Statement.Ironwood

open Zcash.Primitives.Pallas (group toField)
open Zcash.Circuits (Fq)
open Zcash.Circuits.Ecc.MulFixed.Certs (nullifierK)

/-- No agreement premise for the used operations. The interpretation of
unsupported calls is irrelevant to `Compatible`. -/
theorem poseidonCompatible (other : Primitives) : Compatible (Nullifier.primitives other) :=
  ConcreteSinsemilla.protocolAgreement {other with poseidon := Zcash.Primitives.Poseidon.hash}
    (fun a b => Zcash.Circuits.Poseidon.Hash.ConstantLength.value #v[a, b])
    Zcash.Primitives.Poseidon.hash_ironwood

/-- The selected Action circuit's nullifier expression, for every canonical
preimage and represented commitment (not just satisfying Action witnesses). -/
theorem concreteNullifier (other : Primitives) (nk rho psi : BaseField) (cm : Point) :
    toField (Nullifier.derive nk rho psi cm) =
      (point cm + ((Zcash.Circuits.Poseidon.Hash.ConstantLength.value #v[toField nk, toField rho] +
        toField psi).val : Fq) • nullifierK).x := by
  rw [← Nullifier.derive_eq other]
  exact (poseidonCompatible other).nullifier nk rho psi cm

end Zcash.Pools.Orchard.Statement.Ironwood
