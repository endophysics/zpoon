module

public import Zcash.Header.Historical.Authority
public import Zcash.Validation.Historical.MixedBlockValidationProofs
public import Zcash.Validation.Historical.StateInvariantSpec

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Header.Historical
open Zcash.Header.Compact (encodeCompact)
open Zcash.Network.Historical
open Zcash.Primitives.Historical (Block)

/-- The non-genesis candidate uses its original time and exactly the retained
parent cache, not a second supplied candidate-height difficulty result. -/
abbrev candidateDifficultyInput (state : State) (block : Block) : DifficultyInput :=
  ⟨state.height, state.headers, block.time⟩

structure CandidateDifficulty (state : State) (block : Block) : Prop where
  deployment : validDeployment state.profile = true
  sized : (candidateDifficultyInput state block).sourceContext.WellSized
  calculated : (candidateDifficultyInput state block).calculate state.profile.consensus = some block.nBits

private theorem CandidateDifficulty.ofHeader {state block receivedAt}
    (header : SourceHeaderContext state block receivedAt)
    (deployment : validDeployment state.profile = true)
    (sized : (candidateDifficultyInput state block).sourceContext.WellSized) :
    CandidateDifficulty state block := by
  obtain ⟨_, _, _, _, _, _, _, _, difficulty⟩ := header
  exact ⟨deployment, sized, (candidateDifficultyInput state block).calculate_complete _ difficulty⟩

/-- This is the actual contextual header checker, independent of the later
Equihash/target/commitment receipt or local producer. -/
theorem headerChecks_success_difficulty {state block receivedAt}
    (invariant : StateInvariant state) (checked : headerChecks state block receivedAt = .ok ()) :
    CandidateDifficulty state block :=
  CandidateDifficulty.ofHeader (headerChecks_success_source _ _ _ checked) invariant.profile
    (by simpa [DifficultyContext.WellSized, DifficultyInput.sourceContext] using invariant.headersComplete)

/-- The original preparation result exposes the selected policy through the
same admission predicate on original header fields. Staged and pure
preparation both produce `PreparedSource`; no external difficulty decision is
added to either route. -/
theorem MixedBlockValidation.PreparedSource.difficulty {sha blake state cursor receivedAt scope}
    (prepared : MixedBlockValidation.PreparedSource sha blake state cursor receivedAt scope)
    (invariant : StateInvariant state) : CandidateDifficulty state scope.commitments.projection.block :=
  CandidateDifficulty.ofHeader prepared.admission.header invariant.profile
    (by simpa [DifficultyContext.WellSized, DifficultyInput.sourceContext] using invariant.headersComplete)

/-- The actual accepted compact field is the limit through the selected
window height: 17 before NU7 and 102 after its deployment-selected activation. -/
theorem CandidateDifficulty.short {state block} (checked : CandidateDifficulty state block)
    (short : state.height + 1 ≤ averagingWindowAt state.profile.consensus (state.height + 1)) :
    some block.nBits = encodeCompact state.profile.consensus.pow.powLimit :=
  checked.calculated.symm.trans ((candidateDifficultyInput state block).calculate_short state.profile
    checked.deployment checked.sized short)

theorem CandidateDifficulty.nu7_short {state block} (checked : CandidateDifficulty state block)
    (active : nu7ActiveAt state.profile.consensus (state.height + 1) = true)
    (short : state.height + 1 ≤ postNu7AveragingWindow) :
    some block.nBits = encodeCompact state.profile.consensus.pow.powLimit :=
  checked.short (by simpa [averagingWindowAt, active] using short)

/-- At the original SDK pin, on the aligned inherited retargeting deployment,
the accepted candidate's bits equal the original SDK model. -/
theorem CandidateDifficulty.originalSdk {state block} (checked : CandidateDifficulty state block)
    (legacy : nu7ActiveAt state.profile.consensus (state.height + 1) = false)
    (retarget : state.profile.consensus.pow.noRetargeting = false) :
    (candidateDifficultyInput state block).originalSdkBits state.profile.consensus = some block.nBits :=
  ((candidateDifficultyInput state block).calculate_eq_originalSdk state.profile.consensus legacy retarget).symm.trans
    checked.calculated

/-- Exact domain through the real candidate check, not a prediction about
native total acceptance. The domain applies to the actual parent's header
records and candidate time, including before, at, and after NU7. -/
theorem CandidateDifficulty.zebra_iff {state block} (checked : CandidateDifficulty state block) :
    let input := candidateDifficultyInput state block
    input.zebraBits state.profile.consensus = some block.nBits ↔ input.ZebraAgreementDomain state.profile.consensus := by
  dsimp only
  rw [← checked.calculated]
  exact eq_comm.trans ((candidateDifficultyInput state block).calculate_eq_zebra_iff state.profile
    checked.deployment checked.sized)

/-- At any height with an older index (not necessarily eleven older records),
the actual compact header field agrees with the parameter-aligned Zebra
retarget. -/
theorem CandidateDifficulty.zebra_above_window {state block} (checked : CandidateDifficulty state block)
    (above : averagingWindowAt state.profile.consensus (state.height + 1) < state.height + 1) :
    (candidateDifficultyInput state block).zebraBits state.profile.consensus = some block.nBits :=
  checked.zebra_iff.mpr (Or.inl above)

end Zcash.Validation.Historical
