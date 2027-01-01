module

public import Zcash.Validation.Historical.JoinSplitPlan.SelectedCircuit

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan.CertifiedCircuit

open Zcash.Pools.Sprout.Circuit
open Zcash.Pools.Sapling.Circuit.BellmanSetupPairing (Evaluator)

/-- The setup checker and the ordered circuit recognizer are independent checks. -/
inductive LoadError where
  | setup (cause : HistoricalSetup.Error)
  | unrecognizedArtifact
  deriving Repr

/-- Recognize exactly the ordered artifact certified by the offline producer.
The caller supplies neither another circuit nor a structural success premise. -/
def ofFileCertificate (files : HistoricalSetup.FileCertificate) : Except LoadError CertifiedCircuit :=
  if recognized : JoinSplit.check files.artifact = true then
    .ok ⟨files, recognized⟩
  else
    .error .unrecognizedArtifact

/-- Recognition adds a proof without replacing any data from the producer. -/
theorem ofFileCertificate_preserves {files : HistoricalSetup.FileCertificate} {c : CertifiedCircuit}
    (ok : ofFileCertificate files = .ok c) : c.toFileCertificate = files := by
  unfold ofFileCertificate at ok
  split at ok
  · exact (congrArg CertifiedCircuit.toFileCertificate (Except.ok.inj ok)).symm
  · contradiction

/-- Check the pinned files and recognize their circuit once, offline. File IO
exceptions are separate from negative verdicts. A successful result can be
reused in installed-proof and inventory reasoning without opening any files
again. The evaluator is subject to the setup checker's exact pairing contract. -/
@[no_expose] def load (matrix params radix radixOne : System.FilePath) (eval : Evaluator := .lean) :
    IO (Except LoadError CertifiedCircuit) := do
  let files ← HistoricalSetup.certifyFiles matrix params radix radixOne eval
  return (files.mapError .setup).bind ofFileCertificate

end Zcash.Validation.Historical.JoinSplitPlan.CertifiedCircuit
