module

public import Zcash.Validation.Historical.ScriptExecutionExec
public import Zcash.Validation.Historical.ScriptDigestProofs

@[expose] public section

namespace Zcash.Validation.Historical.ScriptExecution

open Zcash.Primitives.Historical
open Zcash.Primitives.Blake2b256 (Interpretation)
open Zcash.Primitives.Blake2b256.Batch (Request Reply)

attribute [local simp] bind Except.bind pure Except.pure Except.mapError

private theorem staged (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ req, Zcash.Primitives.Blake2b256.Batch.Truthful hash req (exchange req))
    (job : Nat) (work : List Work) (ok : messagesM (m := Id) exchange job work = .ok ()) :
    messages hash work = .ok () := by
  induction work with
  | nil => rfl
  | cons w tail ih =>
    cases passed : ScriptDigest.checkM (m := Id) exchange job w.job.txIndex w.tx w.job.previousOutputs
        w.input w.events w.signing with
    | error e => simp [messagesM, passed] at ok
    | ok u =>
      cases u
      have good := ScriptDigest.checkM_sound hash exchange truth job _ _ _ _ _ _ passed
      have rest : messagesM (m := Id) exchange job tail = .ok () := by simpa [messagesM, passed] using ok
      simp [messages, good, ih rest]

theorem checkM_sound (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ req, Zcash.Primitives.Blake2b256.Batch.Truthful hash req (exchange req))
    (job : Nat) (projection : MixedBlockProjection.Projection) (prepared : Prepared) (receipts : List Receipt)
    (ok : checkM (m := Id) exchange job projection prepared receipts = .ok ()) :
    check hash projection prepared receipts = .ok () := by
  cases made : collect projection prepared receipts with
  | error e =>
    cases e <;> simp [checkM, made] at ok
    split at ok <;> simp_all
  | ok work =>
    simp only [checkM, made] at ok
    simpa [check, made] using staged hash exchange truth job work ok

private theorem messagesM_error_signing (exchange : List Request → List Reply) (job : Nat)
    (work : List Work) (e : Error)
    (failed : messagesM (m := Id) exchange job work = .error e) :
    ∃ cause, e = .signing cause := by
  induction work with
  | nil => simp [messagesM] at failed
  | cons w tail ih =>
    cases result : ScriptDigest.checkM (m := Id) exchange job w.job.txIndex w.tx w.job.previousOutputs
        w.input w.events w.signing with
    | error cause =>
      simp [messagesM, result] at failed
      cases failed
      exact ⟨cause, rfl⟩
    | ok u =>
      cases u
      exact ih (by simpa [messagesM, result] using failed)

/-- Message checking itself can only produce signing errors, so a staged
Script error necessarily originated in replay. -/
theorem checkM_script_error_replayed (exchange : List Request → List Reply)
    (job : Nat) (projection : MixedBlockProjection.Projection) (prepared : Prepared) (receipts : List Receipt)
    (tx i : Nat) (cause : Zcash.Pools.Transparent.Script.VM.Failure)
    (rejected : checkM (m := Id) exchange job projection prepared receipts = .error (.script tx i cause)) :
    collect projection prepared receipts = .error (.script tx i cause) := by
  cases collected : collect projection prepared receipts with
  | ok work =>
    have failed : messagesM (m := Id) exchange job work = .error (.script tx i cause) := by
      simpa [checkM, collected] using rejected
    obtain ⟨_, impossible⟩ := messagesM_error_signing exchange job work _ failed
    cases impossible
  | error e =>
    cases e with
    | script tx' i' cause' =>
      cases checked : messagesM (m := Id) exchange job (failedPrefix projection prepared receipts) with
      | error e =>
        obtain ⟨_, rfl⟩ := messagesM_error_signing exchange job _ e checked
        simp only [checkM, collected, checked] at rejected
        cases rejected
      | ok u =>
        cases u
        simp only [checkM, collected, checked, Except.error.injEq, Error.script.injEq] at rejected
        obtain ⟨rfl, rfl, rfl⟩ := rejected
        rfl
    | context => simp only [checkM, collected] at rejected; cases rejected
    | association => simp only [checkM, collected] at rejected; cases rejected
    | cardinality => simp only [checkM, collected] at rejected; cases rejected
    | transcript e => simp only [checkM, collected] at rejected; cases rejected
    | signing e => simp only [checkM, collected] at rejected; cases rejected

/-- A staged Script rejection has passed source-message checks for every
verification row in the reached prefix, assuming truthful batch replies. -/
theorem checkM_script_error_sound (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ req, Zcash.Primitives.Blake2b256.Batch.Truthful hash req (exchange req))
    (job : Nat) (projection : MixedBlockProjection.Projection) (prepared : Prepared) (receipts : List Receipt)
    (tx i : Nat) (cause : Zcash.Pools.Transparent.Script.VM.Failure)
    (replayed : collect projection prepared receipts = .error (.script tx i cause))
    (rejected : checkM (m := Id) exchange job projection prepared receipts = .error (.script tx i cause)) :
    messages hash (failedPrefix projection prepared receipts) = .ok () := by
  cases checked : messagesM (m := Id) exchange job (failedPrefix projection prepared receipts) with
  | ok u =>
    cases u
    exact staged hash exchange truth job _ checked
  | error e =>
    obtain ⟨_, rfl⟩ := messagesM_error_signing exchange job _ e checked
    simp only [checkM, replayed, checked] at rejected
    cases rejected

end Zcash.Validation.Historical.ScriptExecution
