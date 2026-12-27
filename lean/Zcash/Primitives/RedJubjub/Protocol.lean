module

public import Zcash.Primitives.RedJubjub
public import Zcash.Primitives.Jubjub.GroupHash.SignatureBases

@[expose] public section

namespace Zcash.Primitives.RedJubjub

open Zcash.Pools.Sapling.Statement (Point ScalarBits)
open Zcash.Pools.Sapling.Statement.Coordinates (group)
open Zcash.Primitives.Jubjub.GroupHash

/-- The selected domain and original message for the two RedJubjub roles.
No note commitment, position, proving or segment generator is needed. -/
def Role.domain : Role → Domain
  | .spendAuth => spendDomain
  | .binding => cvDomain

def Role.generatorMessage : Role → ByteArray
  | .spendAuth => ByteArray.empty
  | .binding => "r".toUTF8

theorem Role.base_derived (role : Role) :
    findGroupHash role.domain role.generatorMessage = some role.base := by
  cases role
  · exact spendBase_derived
  · exact randomnessBase_derived

/-- Same signature equation and original bytes, with the base named by the
actual partial FindGroupHash operation rather than a foreign interpretation. -/
def ProtocolValid (role : Role) (key : Point) (message signature : ByteArray) : Prop :=
  ∃ base, findGroupHash role.domain role.generatorMessage = some base ∧
    Valid base key message signature

theorem protocolValid_iff (role : Role) (key : Point) (message signature : ByteArray) :
    ProtocolValid role key message signature ↔ Valid role.base key message signature := by
  unfold ProtocolValid
  simp only [role.base_derived, Option.some.injEq, exists_eq_left']

theorem verifyPoint_protocol_iff (role : Role) (key : Point) (message signature : ByteArray) :
    verifyPoint role.base key message signature = true ↔ ProtocolValid role key message signature :=
  (verifyPoint_iff _ _ _ _).trans (protocolValid_iff _ _ _ _).symm

theorem verify_protocol_iff (role : Role) (key message signature : ByteArray) :
    verify role key message signature = true ↔
      ∃ p : Zcash.Pools.Sapling.Statement.Jubjub.Represented,
        Zcash.Pools.Sapling.Statement.Jubjub.encode p = key ∧ ProtocolValid role p.val message signature := by
  simp only [verify_iff, protocolValid_iff]

theorem valueCommit_protocol (value : UInt64) (randomness : ScalarBits) :
    ∃ valueBase randomnessBase,
      findGroupHash cvDomain "v".toUTF8 = some valueBase ∧
      findGroupHash cvDomain "r".toUTF8 = some randomnessBase ∧
      group.valueCommit value randomness = group.add
        (group.scale (Int.ofNat value.toNat) valueBase)
        (group.scale (Int.ofNat randomness.val) randomnessBase) :=
  ⟨group.valueBase, group.randomnessBase, valueBase_derived, randomnessBase_derived, rfl⟩

/-- The signed commitment sum uses the derived value base. This does not
restrict the supplied commitments or the resulting key to the subgroup. -/
theorem bindingKey_protocol (spends outputs : List Point) (balance : Int) :
    ∃ valueBase, findGroupHash cvDomain "v".toUTF8 = some valueBase ∧
      group.bindingKey spends outputs balance = group.add
        (group.add (group.sum spends) (group.neg (group.sum outputs)))
        (group.neg (group.scale balance valueBase)) :=
  ⟨group.valueBase, valueBase_derived, rfl⟩

end Zcash.Primitives.RedJubjub
