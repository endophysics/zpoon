module
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Fold
import all Init.Data.String.Defs
import all Zcash.Network.Historical
import all Zcash.Experimental.NU8.Zip219.RuleExec

public import Tests.NU8Witness.Data
public import Zcash.Header.Historical.Proofs
public import Zcash.Header.CompactProofs

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Header.Historical Zcash.Header.Compact
open Zcash.Network.Historical

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem enabled : Deployment.enabled profile 499 = true := by
  simp [Deployment.enabled, Deployment.Parameters, Deployment.Equihash,
    Deployment.WireRepresentable, Deployment.WireIntegers, Deployment.WireEncoding, Deployment.required, profile,
    Zip219.validProfile, validDeployment, validActivations, validLockboxDisbursements,
    validOrchardRestriction, validNu7Parameters, validFundingStreams, fundingRangeConditions,
    fundingRateConditions, fundingCoverageConditions, Zip219.schedule, strictlyBefore, activeAt,
    nu7SpacingRatio, postNu7HalvingInterval, nsmFractionNumerator, nsmFractionDenominator,
    rangeGroups, rateGroups, Deployment.heightLimit, UInt32.size, averagingWindowAt,
    medianTimeWindow, nu7ActiveAt]
  decide +kernel

theorem valid : Zip219.Deployment profile := ((Deployment.enabled_iff ..).mp enabled).1

theorem window (book : Book) (b : Bool) :
    (state book b).headers.size = Deployment.required profile.consensus (height b) := by
  cases b
  · change (state ∅ false).headers.size = 113; decide +kernel
  · change (state ∅ true).headers.size = 113; decide +kernel

private theorem medianBefore (book : Book) (b : Bool) :
    medianTimePast (state book b).headers < height b := by
  cases b
  · change medianTimePast (state ∅ false).headers < 499; decide +kernel
  · change medianTimePast (state ∅ true).headers < 500; decide +kernel

private theorem limitBits : encodeCompact profile.consensus.pow.powLimit = some bits := by decide +kernel

theorem headerReady (book : Book) (b : Bool) {m : Meaning} (calls : Calls m) :
    Header.Admissible m.equihash (job book b) (block b) (record b) := by
  have t : (Header.projected (block b)).time = height b := by cases b <;> rfl
  have target : SourceCompactTarget bits profile.consensus.pow.powLimit :=
    (decodeCompact_eq_some_iff ..).mp (by decide +kernel)
  have work : SourceCompactWork bits 17 := (workFor_eq_some_iff ..).mp (by decide +kernel)
  refine ⟨?_, ?_, ⟨_,medianTimePast_source (state book b).headers,?_,?_,?_⟩,
    .inr ⟨?_,?_,?_⟩,⟨_,target,limitBits,?_,?_⟩,?_,?_,rfl,?_,rfl,work⟩
  · cases b <;> rfl
  · change (4 : Int) ≤ 4; decide
  · rw [t]; cases b <;> decide
  · rw [t]; exact medianBefore book b
  · cases b <;> trivial
  · cases b <;> rfl
  · cases b <;> rfl
  · rfl
  · cases b <;> exact Nat.le_refl _
  · cases b
    · change (headerId false).value ≤ profile.consensus.pow.powLimit; decide +kernel
    · change (headerId true).value ≤ profile.consensus.pow.powLimit; decide +kernel
  · cases b <;> change SourceDifficulty profile.consensus _ (some bits) <;>
      rw [← limitBits] <;> exact .limit (.inl rfl)
  · cases b
    · exact calls.pow0
    · exact calls.pow1
  · cases b <;> rfl

theorem eligible (book : Book) (b : Bool) : Header.Eligible (job book b) (block b) := by
  cases b <;> exact Nat.le_refl _

end Tests.NU8Witness
