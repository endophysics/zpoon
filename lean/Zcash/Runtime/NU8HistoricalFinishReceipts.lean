module

public import Zcash.Validation.Historical.CompletionProofs

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Primitives.Historical
open Zcash.Pools.Orchard.Historical (actionCount)

private theorem recovered_indices_iff (index : Nat) (outputs : List RecoveredOutput) :
    consecutiveRecoveredIndices index outputs = true ↔ SourceRecoveredIndices index outputs := by
  induction outputs generalizing index with
  | nil => simp [consecutiveRecoveredIndices, SourceRecoveredIndices]
  | cons output outputs ih => simp [consecutiveRecoveredIndices, SourceRecoveredIndices, ih]

private theorem sourceShape_checked {prepared : Prepared} {job : Job} {receipt : Receipt}
    (shape : SourceReceiptShape prepared job receipt) : successfulReceiptFor prepared job receipt = true := by
  cases kind : job.kind <;>
    simp_all [successfulReceiptFor, emptyReceiptData, noTreeResult, noModernTrees,
      actionSignatureData, zeroCryptoCounts, SourceReceiptShape, SuccessfulNativeReceipt,
      SourceEmptyReceiptData, SourceNoTreeResult, SourceNoModernResult, SourceActionSignatureData,
      SourceZeroCryptoCounts, actionCount, and_assoc]
  all_goals
    cases lookup : prepared.block.transactions[job.txIndex]? with
    | none => simp_all
    | some transaction =>
      cases orchard : transaction.orchard <;> cases ironwood : transaction.ironwood <;>
        simp_all [recovered_indices_iff, SourceRecoveredIndices]

/-- The semantic fold determines the executable fold and excludes even a
failed prefix, not just a particular terminal tree refusal. -/
theorem SourceReceiptCompletion.finishFacts {prepared : Prepared} {jobs : List Job} {receipts : List Receipt}
    {sigops : Nat} {completion : Completion}
    (source : SourceReceiptCompletion prepared jobs receipts sigops completion) :
    completeReceipts prepared jobs receipts sigops = .ok completion ∧
      exactFailedPrefix prepared jobs receipts = false := by
  induction jobs generalizing receipts sigops completion with
  | nil =>
    cases receipts with
    | nil => exact ⟨congrArg Except.ok source.symm, rfl⟩
    | cons => cases source
  | cons job jobs ih =>
    cases receipts with
    | nil => cases source
    | cons row rest =>
      obtain ⟨shape, tail, tailSource, result⟩ := source
      obtain ⟨folded, notFailed⟩ := ih tailSource
      have rowOk := sourceShape_checked shape
      have rowPositive := shape.1.2.1
      refine ⟨?_, ?_⟩
      · cases kind : job.kind <;> simp only [kind] at result
        all_goals first
          | obtain ⟨root, frontier, rootEq, bytesEq, rfl⟩ := result
            simp [completeReceipts, rowOk, kind, rootEq, bytesEq, folded, Except.map]
          | obtain ⟨history, historyEq, rfl⟩ := result
            simp [completeReceipts, rowOk, kind, historyEq, folded, Except.map]
          | subst completion
            simp [completeReceipts, rowOk, kind, folded, Except.map]
      · cases rest <;> simp [exactFailedPrefix, failedReceiptFor, rowPositive, rowOk, notFailed]

end Zcash.Validation.Historical
