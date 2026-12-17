module

public import Zcash.Validation.Offline.Exec

@[expose] public section

namespace Zcash.Validation.Offline

open Zcash.Primitives.Offline

inductive FinalError where
  | missingResult
  | unexpectedResult
  | invalidResult
  | invalidCommitment
  | incompleteWork
  | sigopsLimit
  deriving DecidableEq, BEq

/-- One pass over the exact job/result bijection. No zip truncation, duplicate
acceptance, missing-work defaults, or backend-reported count shortcuts. -/
def verifyReceipts (input : Input) (before : Summary) :
    List Job → List Receipt → Except FinalError Summary
  | [], [] => .ok before
  | [], _ :: _ => .error .unexpectedResult
  | _ :: _, [] => .error .missingResult
  | job :: jobs, receipt :: receipts => do
      if ¬ ReceiptFor (primitiveContext input) job receipt then
        if ConsensusCommitmentMismatch (primitiveContext input) job receipt then .error .invalidCommitment
        else .error .invalidResult
      verifyReceipts input (recordReceipt before receipt.output) jobs receipts


/-- Finalization consumes receipts only after retained preparation has already
established header/work applicability. It does not defer a native precondition
until after native history or cryptographic work has run. -/
def finalize (input : Input) (cached : PreparedCertificate input) (receipts : List Receipt) :
    Except FinalError Accepted := do
  let summary ← verifyReceipts input emptySummary (requiredJobs input) receipts
  if ¬ SummaryReady input summary then .error .incompleteWork
  if ¬ summary.sigops ≤ 20000 then .error .sigopsLimit
  pure { prepared := cached.plan, summary }

end Zcash.Validation.Offline
