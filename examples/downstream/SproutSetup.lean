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

open Zcash.Pools.Sapling.Circuit SaplingCeremonyWire BellmanSetupPhase2

/-- The two original G2 slots determine the same public τ point used by
all the selected radix's queries, not just some unrelated domain root. -/
theorem checked_anchor {key : SelectedSproutKey} {artifact : Artifact.Validated} {raw radix radixOne}
    {checked : PLift (HistoricalSetup.Certified key artifact raw ∧
      ∃ b m1 final, HistoricalSetup.ReplayPostcondition key artifact raw radix radixOne b m1 final)}
    (_ : HistoricalSetup.certifyWithReplay key artifact raw radix radixOne = .ok checked) :
    ∃ b m1 tau alpha beta, readPhase1 HistoricalSetup.radixExponent radix = .ok b ∧
      readPhase1 1 radixOne = .ok m1 ∧
      BellmanSetupPairing.Rep2 (tauPoint m1) tau ∧
      BellmanSetupBasis.Consistent (points b m1) (HistoricalSetup.sourceSystem artifact) tau alpha beta := by
  obtain ⟨b, m1, _, parsed⟩ := checked.down.2
  obtain ⟨tau, alpha, beta, h⟩ := parsed.basisCoherence
  exact ⟨b, m1, tau, alpha, beta, parsed.radixParse, parsed.radixOneParse, h.tauRep, h⟩

#print axioms checked_anchor
#print axioms HistoricalSetup.certify_sound
#print axioms HistoricalSetup.Certified.association
#print axioms HistoricalSetup.Algebraic.icCombination_commitment
end Downstream.SproutSetup
