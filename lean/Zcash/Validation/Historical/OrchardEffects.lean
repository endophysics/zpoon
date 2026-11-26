import Zcash.Validation.Historical.CompletionSpec
import Zcash.Validation.Historical.Exec

namespace Zcash.Validation.Historical

private theorem bind_success {ε α β : Type} (action : Except ε α) (f : α → Except ε β) (value : β) :
    (action >>= f) = .ok value ↔ ∃ x, action = .ok x ∧ f x = .ok value := by
  cases action <;> simp [bind, Except.bind]

private theorem require_success {ε : Type} (test : Bool) (reason : ε) :
    require test reason = .ok () ↔ test = true := by
  cases test <;> simp [require]

private theorem exists_unit (p : Unit → Prop) : (∃ x, p x) ↔ p () := by
  constructor
  · rintro ⟨⟨⟩, hp⟩; exact hp
  · intro hp; exact ⟨(), hp⟩

theorem acceptPrepared_success_orchard (prepared : Prepared) (completion : Completion) (after : State)
    (accepted : acceptPrepared prepared completion = .ok after) :
    SourceOrchardEffects prepared completion after ∧
      (0 ≤ prepared.before.orchard.valueBalance + prepared.orchardDelta ∧
        prepared.before.orchard.valueBalance + prepared.orchardDelta ≤ prepared.before.profile.consensus.subsidy.maxMoney) := by
  simp only [acceptPrepared, bind_success, exists_unit, pure, Except.pure,
    Except.ok.injEq, require_success] at accepted
  rcases accepted with ⟨_, _, _, empty, count, _, history, _, coinbase, _, _, _, _, _, funds,
    deferredFunds, _, built⟩
  subst after
  refine ⟨⟨of_decide_eq_true count, ?_, ?_⟩, ?_⟩
  · intro unchanged
    simpa [unchanged] using empty
  · by_cases orchard : prepared.era.hasOrchard = true <;>
      simp [orchard, Prepared.effective, Zcash.Upgrades.Historical.policy]
  · simpa [moneyRange] using funds

end Zcash.Validation.Historical
