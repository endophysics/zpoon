module

public import Zcash.Validation.Historical.CompletionSpec
public import Zcash.Validation.Historical.Exec

@[expose] public section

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
  rcases accepted with ⟨_, _, _, empty, count, _, _, _, _, _, _, _, _, _, _, _, _, funds, _, _, _, _, built⟩
  subst after
  refine ⟨⟨of_decide_eq_true count, ?_, ?_⟩, ?_⟩
  · intro unchanged
    simpa [unchanged] using empty
  · by_cases orchard : prepared.era.hasOrchard = true <;>
      simp [orchard, Prepared.effective, Zcash.Upgrades.Historical.policy]
  · simpa [moneyRange] using funds

/-- Ironwood installation is pool-local: its append result, anchors,
nullifiers, and signed balance cannot be supplied by Orchard. -/
theorem acceptPrepared_success_ironwood (prepared : Prepared) (completion : Completion) (after : State)
    (accepted : acceptPrepared prepared completion = .ok after) :
    SourceIronwoodEffects prepared completion after ∧
      (0 ≤ prepared.before.ironwood.valueBalance + prepared.ironwoodDelta ∧
        prepared.before.ironwood.valueBalance + prepared.ironwoodDelta ≤ prepared.before.profile.consensus.subsidy.maxMoney) := by
  simp only [acceptPrepared, bind_success, exists_unit, pure, Except.pure,
    Except.ok.injEq, require_success] at accepted
  rcases accepted with ⟨_, _, _, _, _, empty, count, _, _, _, _, _, _, _, _, _, _, _, funds, _, _, _, built⟩
  subst after
  refine ⟨⟨of_decide_eq_true count, ?_, ?_⟩, ?_⟩
  · intro unchanged
    simpa [unchanged] using empty
  · by_cases ironwood : prepared.era.hasIronwood = true <;>
      simp [ironwood, Prepared.effective, Zcash.Upgrades.Historical.policy]
  · simpa [moneyRange] using funds
end Zcash.Validation.Historical
