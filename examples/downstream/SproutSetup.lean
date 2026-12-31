module

public import Zcash.Pools.Sprout.Circuit.HistoricalSetupCertificate

@[expose] public section

namespace Downstream.SproutSetup

open Zcash.Pools.Sprout.Circuit Zcash.Primitives.Groth16

/-- This premise is the result of the executable checker, not an uploaded
association or a Rust log. No private scalar or extractor is required. -/
theorem selected {key : SelectedSproutKey} {artifact : Artifact.Validated} {raw radix radixOne}
    {checked : PLift (HistoricalSetup.Certified key artifact raw)}
    (ok : HistoricalSetup.certify key artifact raw radix radixOne = .ok checked) :
    HistoricalSetup.Association key artifact ∧
    raw.extract 0 (keySize (sproutArity + 1)) = sproutKeyBytes ∧
    HistoricalSetup.Algebraic key artifact raw := by
  obtain ⟨facts, algebraic⟩ := HistoricalSetup.certify_sound ok
  exact ⟨checked.down.association, facts.keyPrefix.trans key.exactBytes, algebraic⟩

#print axioms HistoricalSetup.certify_sound
#print axioms HistoricalSetup.Certified.association
#print axioms HistoricalSetup.Algebraic.icCombination_commitment

end Downstream.SproutSetup
