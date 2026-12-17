module

public import Zcash.Runtime.Transparent.Protocol

public section

namespace Tests.Controls.Transparent

open Zcash.Types Zcash.Pools.Transparent Zcash.Validation.Seeded Zcash.Chain.Seeded

open Zcash.Runtime.Transparent.Protocol

/-- The selectors accepted by the separate native control executable. -/
def names : List String := [
  "ignore-maturity",
  "ignore-parent",
  "ignore-journal-before",
  "ignore-plan-binding",
  "invent-results",
  "drop-duplicate-results",
  "drop-unexpected-results",
  "ignore-script-failure",
  "accept-stale-commit",
  "accept-stale-undo",
]

private def withoutCoinbase (entry : ReadEntry) : ReadEntry :=
  match entry.value with
  | none => entry
  | some utxo => { entry with value := some { utxo with coinbase := false } }

/-- Ignore only journal-before equality, reading each predecessor after prior effects. -/
private def journalIgnoringBefore (entries : List ReadEntry) (changes : List Change) :
    Except KernelError (List ReadEntry) := do
  let table ← entries.foldlM (fun table entry =>
    match table.get? entry.point.key with
    | none => .ok (table.insert entry.point.key entry)
    | some _ => .error .invalidSnapshot) (∅ : UtxoTable)
  let next ← changes.foldlM (fun table change =>
    match table.get? change.point.key with
    | none => .error .missingContext
    | some entry => applyJournalChange table { change with before := entry.value }) table
  pure (tableEntries next)

private def zeroDigestOutput : ByteArray :=
  go 32 ByteArray.empty
where
  go : Nat → ByteArray → ByteArray
    | 0, bytes => bytes
    | remaining + 1, bytes => go remaining (bytes.push 0)

private def inventedFor (job : Job) : PrimitiveResult :=
  { job, output := if job.kind = 0 then zeroDigestOutput else scriptSuccess }

private def hasJob (results : List PrimitiveResult) (job : Job) : Bool :=
  results.any fun result => result.job == job

/-- Add only missing required results; existing duplicates and unexpected results remain observable. -/
private def inventMissing (jobs : List Job) (results : List PrimitiveResult) : List PrimitiveResult :=
  results ++ go jobs []
where
  go : List Job → List PrimitiveResult → List PrimitiveResult
    | [], inventedRev => inventedRev.reverse
    | job :: remaining, inventedRev =>
        if hasJob results job then
          go remaining inventedRev
        else
          go remaining (inventedFor job :: inventedRev)

/-- Stable exact-result deduplication used by the duplicate-result mutant only. -/
private def dropExactDuplicates (results : List PrimitiveResult) : List PrimitiveResult :=
  go results []
where
  go : List PrimitiveResult → List PrimitiveResult → List PrimitiveResult
    | [], keptRev => keptRev.reverse
    | result :: remaining, keptRev =>
        if keptRev.any (fun kept => kept == result) then
          go remaining keptRev
        else
          go remaining (result :: keptRev)

private def dropUnexpected (jobs : List Job) (results : List PrimitiveResult) : List PrimitiveResult :=
  results.filter fun result => jobs.any (fun job => job == result.job)

private def scriptFailuresAsSuccess (results : List PrimitiveResult) : List PrimitiveResult :=
  results.map fun result =>
    if result.job.kind = 1 && result.output == scriptFailure then
      { result with output := scriptSuccess }
    else
      result

private def prepared (input : PreparationInput) : Except KernelError Zcash.Runtime.Transparent.Protocol.Output := do
  pure (.plan (← prepare input))

private def finalized (input : PreparationInput) (plan : Plan)
    (results : List PrimitiveResult) : Except KernelError Zcash.Runtime.Transparent.Protocol.Output := do
  pure (.transition (← finalize input plan results))

private def ignoreMaturity (request : Request) : Except KernelError Zcash.Runtime.Transparent.Protocol.Output :=
  match request with
  | .coinbaseSpend network package height utxo hasOutputs => do
      checkSelectedCoinbaseSpend network package height { utxo with coinbase := false } hasOutputs
      pure .empty
  | .prepare input =>
      let snapshot := { input.snapshot with entries := input.snapshot.entries.map withoutCoinbase }
      prepared { input with snapshot := snapshot }
  | _ => Zcash.Runtime.Transparent.Protocol.evaluate request

private def ignoreParent (request : Request) : Except KernelError Zcash.Runtime.Transparent.Protocol.Output :=
  match request with
  | .prepare input =>
      let block := { input.block with parentHash := input.snapshot.identity.blockHash }
      prepared { input with block := block }
  | _ => Zcash.Runtime.Transparent.Protocol.evaluate request

private def ignoreJournalBefore (request : Request) : Except KernelError Zcash.Runtime.Transparent.Protocol.Output :=
  match request with
  | .applyJournal entries changes => do
      pure (.entries (← journalIgnoringBefore entries changes))
  | .reverseJournal entries changes => do
      pure (.entries (← journalIgnoringBefore entries (reverseChanges changes)))
  | _ => Zcash.Runtime.Transparent.Protocol.evaluate request

private def ignorePlanBinding (request : Request) : Except KernelError Zcash.Runtime.Transparent.Protocol.Output :=
  match request with
  | .finalize input _ results => do
      let canonical ← prepare input
      finalized input canonical results
  | _ => Zcash.Runtime.Transparent.Protocol.evaluate request

private def inventResults (request : Request) : Except KernelError Zcash.Runtime.Transparent.Protocol.Output :=
  match request with
  | .finalize input plan results => do
      let canonical ← prepare input
      finalized input plan (inventMissing canonical.jobs results)
  | _ => Zcash.Runtime.Transparent.Protocol.evaluate request

private def dropDuplicateResults (request : Request) : Except KernelError Zcash.Runtime.Transparent.Protocol.Output :=
  match request with
  | .finalize input plan results => finalized input plan (dropExactDuplicates results)
  | _ => Zcash.Runtime.Transparent.Protocol.evaluate request

private def dropUnexpectedResults (request : Request) : Except KernelError Zcash.Runtime.Transparent.Protocol.Output :=
  match request with
  | .finalize input plan results => do
      let canonical ← prepare input
      finalized input plan (dropUnexpected canonical.jobs results)
  | _ => Zcash.Runtime.Transparent.Protocol.evaluate request

private def ignoreScriptFailure (request : Request) : Except KernelError Zcash.Runtime.Transparent.Protocol.Output :=
  match request with
  | .finalize input plan results => finalized input plan (scriptFailuresAsSuccess results)
  | _ => Zcash.Runtime.Transparent.Protocol.evaluate request

private def acceptStaleCommit (request : Request) : Except KernelError Zcash.Runtime.Transparent.Protocol.Output :=
  match request with
  | .commit _ input transition => do
      pure (.commit (← checkCommit transition.plan.binding.parent input transition))
  | _ => Zcash.Runtime.Transparent.Protocol.evaluate request

private def acceptStaleUndo (request : Request) : Except KernelError Zcash.Runtime.Transparent.Protocol.Output :=
  match request with
  | .undo _ input record => do
      pure (.undo (← checkUndo record.committed input record))
  | _ => Zcash.Runtime.Transparent.Protocol.evaluate request

/-- Test-only structured transformations. Every branch invokes the production seeded validator. -/
def evaluate (mutant : String) (request : Request) : Except KernelError Zcash.Runtime.Transparent.Protocol.Output :=
  if mutant = "ignore-maturity" then ignoreMaturity request
  else if mutant = "ignore-parent" then ignoreParent request
  else if mutant = "ignore-journal-before" then ignoreJournalBefore request
  else if mutant = "ignore-plan-binding" then ignorePlanBinding request
  else if mutant = "invent-results" then inventResults request
  else if mutant = "drop-duplicate-results" then dropDuplicateResults request
  else if mutant = "drop-unexpected-results" then dropUnexpectedResults request
  else if mutant = "ignore-script-failure" then ignoreScriptFailure request
  else if mutant = "accept-stale-commit" then acceptStaleCommit request
  else if mutant = "accept-stale-undo" then acceptStaleUndo request
  else Zcash.Runtime.Transparent.Protocol.evaluate request

end Tests.Controls.Transparent
