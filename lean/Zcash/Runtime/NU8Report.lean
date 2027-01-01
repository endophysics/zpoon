module

public import Zcash.Runtime.Report
import all Zcash.Runtime.Report

public section
namespace Zcash.Runtime.Report
open Lean

def protocol : String := "nu8-report-v1"

private def summaryKeys : List String := [
  "session","generation","treeJob","parent","height","receivedAt","profile","raw","earlySource","scope",
  "status","reason","cause","charges","execution","signatureDeployment","phase","block",
  "externalOperations","externalJobs","receiptKinds","receiptJobs"]

private def attemptSummary (row : Json) (reason : String) : Json :=
  Json.mkObj (("diagnosticsOmitted",toJson reason) :: summaryKeys.filterMap fun name =>
    (row.getObjVal? name).toOption.map (name, ·))

private def selectedAttempt (summary : Json) (body : Document) (width : Option Nat) : Document :=
  if width.isSome then body else json (attemptSummary summary "limit")

private def recordFailed (before : AttemptStats) (summary : Json) : AttemptStats :=
  {before with dropped := before.dropped + 1, lastFailed := some (attemptSummary summary "spool")}

private def byteSizeWithin (limit : Nat) (body : Document) : IO (Option Nat) := do
  let size ← IO.mkRef 0
  try
    body fun fragment => do
      let n ← size.modifyGet fun n => let next := n + fragment.size; (next, next)
      if n > limit then throw (IO.userError "optional diagnostics extent")
    return some (← size.get)
  catch _ => return none

structure AttemptRecord where
  fields : Json
  extra : List (String × Document) := []

def AttemptRecord.document (r : AttemptRecord) : Document :=
  match r.fields with
  | .obj fields =>
    object ((fields.toList.map fun (name,val) => (name,json val)) ++ r.extra)
  | other => json other

private def attemptWidth (remaining : Nat) (row : AttemptRecord) : IO (Option Nat) :=
  if remaining == 0 then pure none else byteSizeWithin remaining row.document

/-- Returns false on spool failure, before the checker has returned its
certificate to the installer. Batch issuance remains in its independent owner. -/
def Attempts.record (a : Attempts) (row : AttemptRecord) : IO Bool := do
  let before ← a.stats.get
  let remaining := a.optionalBytes - before.retainedBytes
  let width ← attemptWidth remaining row
  a.append before (selectedAttempt row.fields row.document width)
    (recorded before width) (fun _ => recordFailed before row.fields)

end Zcash.Runtime.Report
