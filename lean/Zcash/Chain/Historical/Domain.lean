import Zcash.Chain.Historical.Spec

namespace Zcash.Validation.Historical

open Zcash.Upgrades.Historical Zcash.Primitives.Historical

theorem SourceBlockAdmission.supportedEra {state : State} {block : Block} {receivedAt : Nat}
    {era : Era} {fees deferredNetChange : Int}
    (admitted : SourceBlockAdmission state block receivedAt era fees deferredNetChange) :
    era ≠ .unsupportedNu6_3 := admitted.supportedNext.1

theorem SourceBlockAdmission.beforeNu6_3 {state : State} {block : Block} {receivedAt : Nat}
    {era : Era} {fees deferredNetChange : Int} {cutoff : Nat}
    (admitted : SourceBlockAdmission state block receivedAt era fees deferredNetChange)
    (scheduled : state.profile.consensus.activations.nu6_3 = some cutoff) :
    state.height + 1 < cutoff := by
  simpa only [scheduled] using admitted.supportedNext.2

theorem noSourceAdmission_atOrAfterNu6_3 {state : State} {block : Block} {receivedAt : Nat}
    {era : Era} {fees deferredNetChange : Int} {cutoff : Nat}
    (scheduled : state.profile.consensus.activations.nu6_3 = some cutoff)
    (atOrAfter : cutoff ≤ state.height + 1) :
    ¬ SourceBlockAdmission state block receivedAt era fees deferredNetChange :=
  fun admitted => Nat.not_lt_of_ge atOrAfter (admitted.beforeNu6_3 scheduled)

end Zcash.Validation.Historical

namespace Zcash.Chain.Historical

open Zcash.Validation.Historical Zcash.Primitives.Historical

theorem noSourceTransition_atOrAfterNu6_3 {before after : State} {block : Block} {receivedAt : Nat}
    {receipts : List Receipt} {cutoff : Nat}
    (scheduled : before.profile.consensus.activations.nu6_3 = some cutoff)
    (atOrAfter : cutoff ≤ before.height + 1) :
    ¬ SourceBlockTransition before block receivedAt receipts after :=
  fun ⟨_, step⟩ => noSourceAdmission_atOrAfterNu6_3 scheduled atOrAfter step.admission

theorem noSourceRawTransition_atOrAfterNu6_3 {primitives : HistoricalPrimitives} {raw : ByteArray}
    {before after : State} {block : Block} {receivedAt : Nat} {receipts : List Receipt} {cutoff : Nat}
    (scheduled : before.profile.consensus.activations.nu6_3 = some cutoff)
    (atOrAfter : cutoff ≤ before.height + 1) :
    ¬ SourceRawBlockTransition primitives raw before block receivedAt receipts after :=
  fun ⟨_, prepared, step, _⟩ => noSourceTransition_atOrAfterNu6_3 scheduled atOrAfter ⟨prepared, step⟩

/-- The installed tip stays below the scheduled cutoff. Positivity is needed
only at genesis, which is initialized separately from successor admission. -/
theorem SourceAcceptedHistory.beforeNu6_3 {primitives : HistoricalPrimitives} {state : State} {cutoff : Nat}
    (history : SourceAcceptedHistory primitives state)
    (scheduled : state.profile.consensus.activations.nu6_3 = some cutoff) (positive : 0 < cutoff) :
    state.height < cutoff := by
  cases history with
  | genesis _ _ _ _ _ origin _ _ => simpa only [origin.2.1] using positive
  | step _ before _ _ _ _ _ transition =>
      obtain ⟨_, _, step, _⟩ := transition
      obtain ⟨_, _, completed⟩ := step.completion
      obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := completed
      simp only [SourceCompletionEffects, step.binding.1] at effects
      simpa only [effects.2.1] using step.admission.beforeNu6_3 (by simpa only [effects.1] using scheduled)

end Zcash.Chain.Historical
