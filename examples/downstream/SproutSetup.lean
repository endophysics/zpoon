module

public import Zcash.Validation.Historical.JoinSplitPlan.CertifiedCircuitLoader

@[expose] public section

namespace Downstream.SproutSetup

open Zcash.Validation.Historical.JoinSplitPlan
open Zcash.Pools.Sprout.Circuit Zcash.Primitives Zcash.Primitives.Groth16
open Zcash.Pools.Sapling.Circuit SaplingCeremonyWire BellmanSetupPhase2

/-- Read the association for the certified circuit and its original parameter bytes. -/
theorem selected (c : CertifiedCircuit) :
    HistoricalSetup.Association c.key c.artifact ∧
    c.raw.extract 0 (keySize (sproutArity + 1)) = sproutKeyBytes ∧
    HistoricalSetup.Algebraic c.key c.artifact c.raw :=
  ⟨c.toFileCertificate.association, c.cert.publicFacts.keyPrefix.trans c.key.exactBytes, c.cert.algebraic⟩

/-- Initialize once and pass the returned circuit to the installed, retained
or frozen theorem. This is executable production, not a ground theorem that
the four offline inputs exist or pass. -/
@[no_expose] def loadSelected (matrix params radix radixOne : System.FilePath)
    (eval : BellmanSetupPairing.Evaluator := .lean) :
    IO (Except CertifiedCircuit.LoadError
      { c : CertifiedCircuit // HistoricalSetup.Association c.key c.artifact ∧
        c.raw.extract 0 (keySize (sproutArity + 1)) = sproutKeyBytes ∧
        HistoricalSetup.Algebraic c.key c.artifact c.raw }) := do
  return (← CertifiedCircuit.load matrix params radix radixOne eval).map fun c => ⟨c, selected c⟩

/-- The two original G2 slots determine the same public τ point used by
all the selected radix's queries, not just some unrelated domain root. -/
theorem checked_anchor (c : CertifiedCircuit) :
    ∃ radix radixOne b m1 tau alpha beta,
      (Sha256.Model.hash radix).val = HistoricalSetup.radixDigest ∧
      (Sha256.Model.hash radixOne).val = HistoricalSetup.radixOneDigest ∧
      readPhase1 HistoricalSetup.radixExponent radix = .ok b ∧
      readPhase1 1 radixOne = .ok m1 ∧
      BellmanSetupPairing.Rep2 (tauPoint m1) tau ∧
      BellmanSetupBasis.Consistent (points b m1) (HistoricalSetup.sourceSystem c.artifact) tau alpha beta := by
  obtain ⟨radix, radixOne, b, m1, _, parsed⟩ := c.cert.replay
  obtain ⟨tau, alpha, beta, h⟩ := parsed.basisCoherence
  exact ⟨radix, radixOne, b, m1, tau, alpha, beta, parsed.radixHash, parsed.radixOneHash,
    parsed.radixParse, parsed.radixOneParse, h.tauRep, h⟩

#print axioms checked_anchor
#print axioms HistoricalSetup.certify_sound
#print axioms HistoricalSetup.Certified.association
#print axioms HistoricalSetup.Algebraic.icCombination_commitment
end Downstream.SproutSetup
