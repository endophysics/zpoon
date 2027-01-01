module

public import Zcash.Validation.Historical.JoinSplitPlan.SelectedCircuit
public import Zcash.Pools.SetupInputFiles

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan.CertifiedCircuit

open Zcash.Pools (SetupInputFiles)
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

/-- Check the pinned files and recognize their circuit once, offline. This
generic loader returns a certificate relation, not evidence of which execution
mode produced it. File IO exceptions are separate from negative verdicts. A
foreign evaluator must implement the exact pairing contract at runtime; its
Lean equation alone gives no such guarantee about compiled code. Use
`loadReference` when choosing the Lean reference implementation. -/
@[no_expose] def load (matrix params radix radixOne : System.FilePath) (eval : Evaluator := .lean) :
    IO (Except LoadError CertifiedCircuit) := do
  let files ← HistoricalSetup.certifyFiles matrix params radix radixOne eval
  return (files.mapError .setup).bind ofFileCertificate

/-- Load the exact four file roles using Lean pairing. The caller needs no
evaluator and this API does not import an accelerated executable or its output. -/
@[no_expose] def loadReference (files : SetupInputFiles) : IO (Except LoadError CertifiedCircuit) :=
  load files.matrix files.parameters files.phase1Radix files.phase1RadixOne .lean

end Zcash.Validation.Historical.JoinSplitPlan.CertifiedCircuit
