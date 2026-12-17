module

public import Zcash.Chain.Historical.Spec

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Upgrades.Historical Zcash.Primitives.Historical

theorem SourceBlockAdmission.supportedEra {state : State} {block : Block} {receivedAt : Nat}
    {era : Era} {fees deferredNetChange totalSubsidy nextNsm : Int}
    (admitted : SourceBlockAdmission state block receivedAt era fees deferredNetChange totalSubsidy nextNsm) :
    era ≠ .unsupportedNu7 := admitted.supportedNext.1

theorem SourceBlockAdmission.beforeNu7 {state : State} {block : Block} {receivedAt : Nat}
    {era : Era} {fees deferredNetChange totalSubsidy nextNsm : Int} {cutoff : Nat}
    (admitted : SourceBlockAdmission state block receivedAt era fees deferredNetChange totalSubsidy nextNsm)
    (scheduled : state.profile.consensus.activations.nu7 = some cutoff)
    (legacy : state.profile.consensus.nu7 = none) :
    state.height + 1 < cutoff := by
  simpa only [scheduled, legacy] using admitted.supportedNext.2

theorem noSourceAdmission_atOrAfterNu7 {state : State} {block : Block} {receivedAt : Nat}
    {era : Era} {fees deferredNetChange totalSubsidy nextNsm : Int} {cutoff : Nat}
    (scheduled : state.profile.consensus.activations.nu7 = some cutoff)
    (legacy : state.profile.consensus.nu7 = none)
    (atOrAfter : cutoff ≤ state.height + 1) :
    ¬ SourceBlockAdmission state block receivedAt era fees deferredNetChange totalSubsidy nextNsm :=
  fun admitted => Nat.not_lt_of_ge atOrAfter (admitted.beforeNu7 scheduled legacy)

end Zcash.Validation.Historical

namespace Zcash.Chain.Historical

open Zcash.Validation.Historical Zcash.Primitives.Historical

theorem noSourceTransition_atOrAfterNu7 {before after : State} {block : Block} {receivedAt : Nat}
    {receipts : List Receipt} {cutoff : Nat}
    (scheduled : before.profile.consensus.activations.nu7 = some cutoff)
    (legacy : before.profile.consensus.nu7 = none)
    (atOrAfter : cutoff ≤ before.height + 1) :
    ¬ SourceBlockTransition before block receivedAt receipts after :=
  fun ⟨_, step⟩ => noSourceAdmission_atOrAfterNu7 scheduled legacy atOrAfter step.admission

theorem noSourceRawTransition_atOrAfterNu7 {primitives : HistoricalPrimitives} {raw : ByteArray}
    {before after : State} {block : Block} {receivedAt : Nat} {receipts : List Receipt} {cutoff : Nat}
    (scheduled : before.profile.consensus.activations.nu7 = some cutoff)
    (legacy : before.profile.consensus.nu7 = none)
    (atOrAfter : cutoff ≤ before.height + 1) :
    ¬ SourceRawBlockTransition primitives raw before block receivedAt receipts after :=
  fun ⟨_, prepared, step, _⟩ => noSourceTransition_atOrAfterNu7 scheduled legacy atOrAfter ⟨prepared, step⟩

/-- A legacy profile with a scheduled but unsupported upgrade cannot install
its activation tip. Positivity is needed at separately initialized genesis. -/
theorem SourceAcceptedHistory.beforeNu7 {primitives : HistoricalPrimitives} {state : State} {cutoff : Nat}
    (history : SourceAcceptedHistory primitives state)
    (scheduled : state.profile.consensus.activations.nu7 = some cutoff)
    (legacy : state.profile.consensus.nu7 = none) (positive : 0 < cutoff) :
    state.height < cutoff := by
  cases history with
  | genesis _ _ _ _ _ origin _ _ => simpa only [origin.2.1] using positive
  | step _ before _ _ _ _ _ transition =>
      obtain ⟨_, _, step, _⟩ := transition
      obtain ⟨_, _, completed⟩ := step.completion
      obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := completed
      simp only [SourceCompletionEffects, step.binding.1] at effects
      simpa only [effects.2.1] using
        step.admission.beforeNu7 (by simpa only [effects.1] using scheduled) (by simpa only [effects.1] using legacy)

end Zcash.Chain.Historical
