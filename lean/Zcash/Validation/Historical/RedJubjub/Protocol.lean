module

public import Zcash.Validation.Historical.RedJubjub.Balance
public import Zcash.Primitives.RedJubjub.Protocol
public import Zcash.Pools.Sapling.Statement.ProtocolBases

@[expose] public section

namespace Zcash.Validation.Historical.RedJubjub

open Zcash.Pools.Sapling.Statement Zcash.Primitives.Historical
open SaplingAuthorization
open Zcash.Primitives.Jubjub.GroupHash

/-- The selected original Spend signatures and Binding signature, using their
actual generators. The binding key uses every original commitment and the
signed amount with the actual value base. -/
structure ProtocolUse (raw : ByteArray) (source : Occurrence) (plan : Plan) : Prop where
  spend : ∀ (index : Nat) (i : SpendInputs), plan.spends[index]? = some i →
    ∃ span, source.component.spendAuthSigs[index]? = some span ∧
      Zcash.Primitives.RedJubjub.ProtocolValid .spendAuth i.rk plan.message.val (span.extract raw)
  binding : Zcash.Primitives.RedJubjub.ProtocolValid .binding plan.bindingKey plan.message.val
    (source.bindingSig.extract raw)
  key : ∃ valueBase, findGroupHash cvDomain "v".toUTF8 = some valueBase ∧
    plan.bindingKey = group.add
      (group.add (group.sum (plan.spends.map (·.cv))) (group.neg (group.sum (plan.outputs.map (·.cv)))))
      (group.neg (group.scale source.balance valueBase))

/-- Strengthens `Use.protocol` without any generator-identification or
signature-truth premise. Neither original rows nor messages are changed. -/
theorem Use.protocolDerived {result raw source receipt checked}
    (use : Use result raw source receipt checked) : ProtocolUse raw source checked.plan := by
  refine ⟨?_, ?_, ?_⟩
  · intro index i found
    obtain ⟨span, hs, signed⟩ := use.spendSignature found
    exact ⟨span, hs, (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff .spendAuth _ _ _).mp
      ((Zcash.Primitives.RedJubjub.tx_iff _ _ _ _).mpr signed)⟩
  · exact (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff .binding _ _ _).mp
      ((Zcash.Primitives.RedJubjub.tx_iff _ _ _ _).mpr use.bindingSignature)
  · rw [use.bindingKey]
    exact Zcash.Primitives.RedJubjub.bindingKey_protocol _ _ _

/-- Position mixing and the named sites of the legacy string adapter are
specialized. Other circuit and security interpretations are unchanged. -/
def Model.deriveBases (m : Model) : Model :=
  { m with primitives := specializePosition m.primitives, findGroupHash := specializeFind m.findGroupHash }

theorem Model.derivedBases (m : Model) :
    m.deriveBases.primitives.ProtocolBases group m.deriveBases.findGroupHash :=
  protocolBases m.primitives m.findGroupHash

/-- The same accepted occurrence and return pair. Proof-batch soundness,
circuit meanings at the specialized position base, paired extraction and
non-equivocation remain explicit; none is inferred from signature validity. -/
theorem Use.protocolHiddenBalance {result raw source receipt checked} {model : Model}
    (use : Use result raw source receipt checked)
    (events : Residual model.deriveBases (transcript source receipt checked.plan)) :
    ProtocolUse raw source checked.plan ∧
      ∃ w, HiddenBalance model.deriveBases.balance raw source receipt checked.plan w :=
  ⟨use.protocolDerived, use.hiddenBalance events⟩

end Zcash.Validation.Historical.RedJubjub
