module

import Zcash.Runtime.Historical.WorkerAttemptOwned

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Runtime.Historical.BranchProbe
open Zcash.Runtime.Historical.BranchProbe.WorkerAttempt
open Zcash.Runtime.Historical.BranchProbe.WorkerAuthorization
open Zcash.Runtime.Historical.WorkerScriptCapture Zcash.Runtime.Historical.WorkerScriptVM

/-- The selected standalone signature occupies a real normalized slot but
has no wire observation. Supply only reached host leaves: the worker's
compatible service must keep that exact row through vacant capture and
return the woven finishing vector. This is the JoinSplit case of the
authorization obligation, not a premise that authorization already ran. -/
example {p providers equihash replay x after b s inspected live deployment} {c : Controller} {i : Nat} {row : Receipt}
    (source : LocalPlan p providers equihash replay c.active.state x after)
    (mode : providers.joinSplitSignatures = some (.standalone deployment))
    (kind : row.job.kind = .joinSplitSignature)
    (bound : source.signedRows[i]? = some row) (signature : row.sproutSignature.isSome = true)
    (localVerdicts : providers.state.verdicts = true) (hash : p.blake = Blake2b256.hash)
    (challenge : providers.scriptChallenge = none) (issued : Returned (backend providers) b)
    (cells : HistoricalCaptureCells live) (retire : ∀ t, live t → inspected t)
    (host : LocalVerdictHost source b s cells) :
    ∃ compatible : LocalPlan p providers equihash replay c.active.state x after,
      AuthorizationSupply compatible b s inspected ∧ compatible.capturedRows[i]? = some row ∧
      row ∉ compatible.proofRows ∧ row.sproutSignature.isSome = true ∧
      ∃ (calls : Exchanges Transport) (t : WorkerReplay.World),
        ((configured providers equihash replay b).authorize compatible.scope x.receipts).run s = .ok (.ok calls) t ∧
        calls.receipts = compatible.finishedRows := by
  have supply := AuthorizationSupply.ofLocalVerdicts source localVerdicts hash challenge cells retire host
  obtain ⟨calls,t,ran,_,rows,_⟩ := supply.authorizes issued
  refine ⟨source,supply,(source.captureSchedule.owned_eq localVerdicts).symm ▸ bound,?_,signature,calls,t,ran,rows⟩
  rw [source.signatureSchedule.standalone_wire mode]
  simp [JoinSplitPlan.LocalSignatureMode.wireReceipts, kind,
    show (JobKind.joinSplitSignature != JobKind.joinSplitSignature) = false from rfl]

/-- Native capture may replace a stale coinbase transcript with the fresh
original-site transcript. It cannot change even an opaque annotation on
that same row. This is the actual zero-input branch of `ReceiptInventory`. -/
example {p : Providers} {scope : MixedBlockValidation.Prepared} {r : Receipt}
    {tx : ScriptDigest.TxView} (sha : Sha256.Interpretation) (raw : ByteArray)
    (prim : Zcash.Pools.Transparent.Script.VM.Primitives) (job : Nat)
    (native : p.state.verdicts = false)
    (chosen : ScriptExecution.selected scope.commitments.projection scope.prepared r.job = some tx)
    (admission : ScriptExecution.admitted scope.prepared tx = true)
    (coinbase : r.job.txIndex = 0) (coins : r.job.previousOutputs = [])
    (ordered : ExactSuccessfulReceipts (externalJobs p.state (p.receiptMode.jobs scope)) [r]) :
    let fresh := { r with scriptExecution := some ⟨r.job, ScriptExecution.version tx, tx.branch, []⟩ }
    CaptureRows p scope [r] [fresh] ∧
      ∀ changed : List ByteArray, changed ≠ r.orchardPlaintexts →
        ¬ CaptureRows p scope [r] [{ fresh with orchardPlaintexts := changed }] := by
  let fact := VMFact sha raw scope.commitments.projection scope.prepared prim job p.script false
  let inputs : InputInventory fact r.job tx 0 (ScriptExecution.spends tx r.job.txIndex)
      r.job.previousOutputs [] #[] #[] false := InputInventory.coinbase coinbase coins
  let tail : ReceiptInventory fact scope.commitments.projection scope.prepared false [] [] #[] #[] := .nil
  let inventory := ReceiptInventory.selected chosen admission inputs tail
  let original := CaptureSource.ofInventory ordered inventory
  have clean : inventory.SurvivorsClean :=
    .selected (chosen := chosen) (allowed := admission) (inputs := inputs) (tail := tail) .nil
  refine ⟨CaptureRows.scripted original native rfl (nonvacant_of_selected (by simp) chosen) clean, ?_⟩
  intro changed different incompatible
  have immutable := congrArg (List.map Receipt.orchardPlaintexts) incompatible.immutable
  exact different (by simpa using immutable)
