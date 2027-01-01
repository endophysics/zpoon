import Zcash.Validator.NU8.Proofs

namespace Downstream.NU8Validator

open Zcash.Validator.NU8

/-- The caller supplies only the deployment policy and original bytes. A
publication can report an installed decision even if output was interrupted. -/
private def advance (h : Handle) (raw : ByteArray) (receivedAt : Nat) : ExceptT Error IO Publication := do
  let parent ← ExceptT.mk (current h)
  let occurrence ← ExceptT.mk (receive h parent ⟨raw, receivedAt⟩)
  let _ ← ExceptT.mk (validate h occurrence)
  let choice ← ExceptT.mk (nominate h)
  ExceptT.mk (install h choice)

def fromGenesis (config : Config) (genesis raw : ByteArray) (receivedAt : Nat) : IO (Except Error Publication) := do
  match ← openGenesis config genesis with
  | .error e => return .error e
  | .ok h =>
    try (advance h raw receivedAt).run
    finally discard (close h)

open Zcash.Validator.NU8.Proofs

open Zcash.Experimental.NU8 Acceptance
open Zcash.Runtime Zcash.Runtime.NU8SourceSupply Zcash.Runtime.NU8SourceOpening
open Zcash.Runtime.NU8AcceptanceSession Zcash.Runtime.NU8Capacity
open Zcash.Runtime.NU8Capacity.SourceHistorical (OriginalPrefix)
open Zcash.Validation.Historical.Ironwood

/-- The selected realization is produced at the original parent, input,
generation and session. No decoded rows or verdicts are required here. -/
theorem realized {p residual parent generation raw i} {profile : Selected p}
    (edge : Valid profile residual parent generation raw i) (session : Nat) :
    ∃ plan, NU8SelectedEvidence.Realization (concreteMeaning profile.keys residual)
      p.localSapling (some LocalDecision.check) plan := by
  obtain ⟨_,_,plan,_,_,_,ready,_⟩ := realize edge session
  exact ⟨plan,ready⟩

/-- The real worker consumes all supported frames, including refused
commands. The host supplies reached operations, not a successful prefix. -/
theorem serve {startup profileBytes genesis live paths lines headerCommand deadline limits oldLimit
    frames s workers frameBytes spendBatch legacy sdk}
    (opening : LocalOpening startup sdk profileBytes genesis legacy none live) (residual : Meaning)
    (original : ∀ setup, (opening.worker workers frameBytes spendBatch).Established setup →
      OriginalPrefix setup lines sdk opening.keys.sapling opening.keys.phgr opening.keys.groth16)
    (history : PrefixHost opening
      (opening.originalSource (concreteMeaning.operations opening.keys.sapling residual) original) paths)
    (effects : LocalOpeningHost (opening.worker workers frameBytes spendBatch) spendBatch)
    (script : Script) (deterministic : Retained.Controller → Prop)
    (operating : LocalRuntime (opening.worker workers frameBytes spendBatch) paths
      (concreteMeaning opening.keys.sapling residual) lines headerCommand deadline limits oldLimit frames
      (ActionRules.concrete _) script deterministic) (initial : live s) :
    let m := concreteMeaning opening.keys.sapling residual
    At (NU8Acceptance.runWorker
        (NU8Acceptance.localWorkerOptions startup LocalDecision.check workers frameBytes spendBatch legacy)
        paths id .historical headerCommand deadline limits oldLimit) s
      (WorkerSession (opening.worker workers frameBytes spendBatch) m lines paths headerCommand deadline limits oldLimit
        frames (fun cfg => expected m cfg.providers.scripts.pq.identity script)) :=
  runWorker_original_complete opening (concreteMeaning.operations opening.keys.sapling residual) original history
    effects script deterministic operating initial

end Downstream.NU8Validator
