module

public import Zcash.Primitives.Pallas.GroupHash.Named
public import Zcash.Primitives.Pallas.GroupHash.Sound
public import Zcash.Primitives.RedPallas

public section

namespace Zcash.Primitives.Pallas.GroupHash

open Zcash.Pools.Orchard.Statement
open Zcash.Primitives.RedPallas

/-- The selected interpreter has the three required GroupHash equations. No
    assumption about a foreign hash, Poseidon or Sinsemilla enters the proof. -/
theorem protocolBases (other : Primitives) : (specialize other).ProtocolBases group :=
  ⟨(specialize_eq other Certificate.value.sound).symm,
   (specialize_eq other Certificate.randomness.sound).symm,
   (specialize_eq other Certificate.spend.sound).symm⟩

theorem fixedBaseAgreement (other : Primitives) : FixedBaseAgreement (specialize other) :=
  (protocolBases_iff _).mp (protocolBases other)

theorem nullifierK (other : Primitives) :
    (specialize other).groupHash "z.cash:Orchard" "K" = Generators.nullifierK :=
  specialize_eq other Certificate.k.sound

theorem roleBaseAgreement (other : Primitives) (role : Role) : RoleBaseAgreement (specialize other) role :=
  roleBaseAgreement_of_fixed (fixedBaseAgreement other) role

theorem verify_iff (other : Primitives) (role : Role) (key message signature : ByteArray) :
    verify role key message signature = true ↔ ProtocolValid (specialize other) role key message signature :=
  verify_iff_protocolValid _ _ _ _ _ (roleBaseAgreement other role)

theorem bindingKey_spec (other : Primitives) (points : List Point) (balance : Int) :
    toSW (bindingKey points balance) = (points.map toSW).sum -
      balance • toSW ((specialize other).groupHash "z.cash:Orchard-cv" "v") := by
  rw [← (protocolBases other).1, bindingKey_eq]
  exact Zcash.Primitives.Pallas.bindingKey_spec points balance

end Zcash.Primitives.Pallas.GroupHash
