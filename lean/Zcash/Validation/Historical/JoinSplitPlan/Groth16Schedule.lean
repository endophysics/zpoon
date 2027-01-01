module

public import Zcash.Validation.Historical.JoinSplitPlan.ProofSchedule

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Primitives.Historical (Job Receipt)
open Zcash.Primitives.Groth16 (SelectedSproutKey)

/-- The standalone Groth16 schedule over an already built ordered plan. Its
binding and failure behavior are shared with the mixed Sprout proof route. -/
@[no_expose] def normalizeGroth16Calls (prepared : Prepared) (compare : Bool) (key : SelectedSproutKey)
    (jobs : List Job) (calls : List ProofCall) (supplied : List Receipt) : Except Error (List Receipt) :=
  (⟨if compare then .compare key else .standalone key, .native⟩ : ProofRoute).normalizeCalls
    prepared jobs calls supplied

end Zcash.Validation.Historical.JoinSplitPlan
