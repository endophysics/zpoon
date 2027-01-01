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

/-- Retained native capture replaces the coinbase transcript in its original
slot, between the header-leading rows and an independently captured tail.
Even on that selected row it cannot change an opaque annotation. -/
example {p : Providers} {scope : MixedBlockValidation.Prepared} {header r next : Receipt}
    {leading trailing enriched replies hashes} {tx : ScriptDigest.TxView}
    (sha : Sha256.Interpretation) (raw : ByteArray) (prim : Zcash.Pools.Transparent.Script.VM.Primitives)
    (job oldVersion oldBranch : Nat)
    (native : p.state.verdicts = false) (isHeader : header.job.kind = .header)
    (quiet : ∀ row ∈ leading, ScriptExecution.selected scope.commitments.projection scope.prepared row.job = none)
    (headerClean : header.scriptExecution = none)
    (prefixClean : ∀ row ∈ leading, row.scriptExecution = none)
    (chosen : ScriptExecution.selected scope.commitments.projection scope.prepared r.job = some tx)
    (admission : ScriptExecution.admitted scope.prepared tx = true)
    (coinbase : r.job.txIndex = 0) (coins : r.job.previousOutputs = [])
    (ordered : ExactSuccessfulReceipts (externalJobs p.state (p.receiptMode.jobs scope))
      ((header :: leading) ++ { r with scriptExecution := some ⟨r.job, oldVersion, oldBranch, []⟩ } :: next :: trailing))
    (tail : ReceiptInventory (VMFact sha raw scope.commitments.projection scope.prepared prim job p.script false)
      scope.commitments.projection scope.prepared false (next :: trailing) enriched replies hashes)
    (tailClean : tail.SurvivorsClean) :
    let beforeRows := header :: leading
    let stale := { r with scriptExecution := some ⟨r.job, oldVersion, oldBranch, []⟩ }
    let fresh := { r with scriptExecution := some ⟨r.job, ScriptExecution.version tx, tx.branch, []⟩ }
    CaptureRows p scope (beforeRows ++ stale :: next :: trailing) (beforeRows ++ fresh :: enriched) ∧
      ∀ changed : List ByteArray, changed ≠ r.orchardPlaintexts →
        ¬ CaptureRows p scope (beforeRows ++ stale :: next :: trailing)
          (beforeRows ++ { fresh with orchardPlaintexts := changed } :: enriched) := by
  let stale := { r with scriptExecution := some ⟨r.job, oldVersion, oldBranch, []⟩ }
  have prefixQuiet : ∀ row ∈ header :: leading,
      ScriptExecution.selected scope.commitments.projection scope.prepared row.job = none := by
    intro row mem
    rcases List.mem_cons.mp mem with rfl | later
    · simp [ScriptExecution.selected, isHeader]
    · exact quiet row later
  have prefixUnannotated : ∀ row ∈ header :: leading, row.scriptExecution = none := by
    intro row mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact headerClean
    · exact prefixClean row later
  let original := retainedCoinbaseSource ordered prefixQuiet chosen admission coinbase coins tail
  have clean : original.inventory.SurvivorsClean :=
    ReceiptInventory.SurvivorsClean.prependUnselected
      (.selected (r := stale) (chosen := chosen) (allowed := admission)
        (inputs := InputInventory.coinbase (j := stale.job) coinbase coins) tailClean)
      prefixQuiet prefixUnannotated
  refine ⟨CaptureRows.scripted original native rfl (nonvacant_of_selected (r := stale) (by simp [stale]) chosen) clean, ?_⟩
  intro changed different incompatible
  have immutable := congrArg (List.map Receipt.orchardPlaintexts) incompatible.immutable
  have fields : (header :: leading).map Receipt.orchardPlaintexts ++ changed :: enriched.map Receipt.orchardPlaintexts =
      (header :: leading).map Receipt.orchardPlaintexts ++ r.orchardPlaintexts :: (next :: trailing).map Receipt.orchardPlaintexts := by
    simpa [List.map_map, Function.comp_def] using immutable
  exact different (List.cons.inj (List.append_cancel_left fields)).1
