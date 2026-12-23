module

public import Zcash.Pools.Orchard.Recovery.ConcreteProofs

@[expose] public section

namespace Tests.ConcreteRecoveryAssumptions
open Zcash.Pools.Orchard.Recovery

def seed : ByteArray := ⟨Array.replicate 32 0⟩
def request : Operation := .Esk seed seed
def bad : Call := ⟨request.role, request.input, ByteArray.empty⟩

/-- A false hash reply can satisfy the residual non-hash contract. Therefore
that contract has not silently retained the old all-operation premise. -/
theorem residual_allows_wrong_hash (p : Primitives) : NonHashTruthful p [bad] := by
  intro c mem op nonlocal domain role input
  have same : c = bad := by simpa using mem
  subst c
  cases op <;> simp_all [concreteAnswer, Operation.role, request, bad]

theorem old_truth_rejects_wrong_hash (p : Primitives) : ¬ Truthful (concretePrimitives p) [bad] := by
  intro truth
  have domain : request.Valid := by decide +kernel
  have answer := truth bad (by simp) request domain rfl rfl
  have personalSize : "Zcash_ExpandSeed".utf8ByteSize = 16 := by decide
  have correct : (Zcash.Primitives.Blake2b512.Model.hash
      ⟨"Zcash_ExpandSeed".toUTF8, by decide⟩ (seed ++ ByteArray.empty.push 4 ++ seed)).val = ByteArray.empty := by
    apply Option.some.inj
    simpa [bad, request, Operation.eval, concretePrimitives, personalSize] using answer
  have width := (Zcash.Primitives.Blake2b512.Model.hash
      ⟨"Zcash_ExpandSeed".toUTF8, by decide⟩ (seed ++ ByteArray.empty.push 4 ++ seed)).property
  rw [correct] at width
  contradiction

end Tests.ConcreteRecoveryAssumptions
