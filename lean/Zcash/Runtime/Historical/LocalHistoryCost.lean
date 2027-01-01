module

public import Zcash.Runtime.Historical.LocalHistoryExecution
public import Zcash.Runtime.Historical.WorkerPreparationResources
public import Zcash.Runtime.Historical.WorkerCompletion

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalHistory

open WorkerPreparation WorkerResources WorkerCompletion WorkerPublication WorkerDocument WorkerAttempt WorkerReplay
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Runtime.ReportRefinement

/-- Logical demand of one occurrence. Hash traffic is charged as in-process
work, including preimage and batch sizes but not an external frame. Jobs
preserve the original authorization and state-operation inventory; `count`
can price either local proofs or other jobs without traversing raw wire again. -/
structure OccurrenceNeed where
  originalBytes : Nat
  headerBytes : Nat
  transactionSpans : List Nat
  transactions : Nat
  previousCoins : Nat
  spentScripts : Nat
  shieldedAppends : Nat
  historyRequests : Nat
  preparation : Traffic
  jobs : List Job
  parent : ParentInventory

/-- Derive the logical demand from the original occurrence and actual
parent-bound scope. Unlike `inputInventory` this counts prevouts resolved
from state even when the candidate supplies no receipt rows. -/
def occurrenceNeed (p : Interpreters) (backend : Backend Transport) (noteJob : Nat)
    {providers equihash replay parent input after} (plan : LocalPlan p providers equihash replay parent input after) :
    OccurrenceNeed :=
  let scope := plan.scope
  let prepared := scope.prepared
  ⟨input.source.raw.size,scope.commitments.projection.view.header.span.length,
    scope.commitments.projection.view.transactions.map (fun tx => tx.span.length),prepared.block.transactions.length,
    prepared.scriptContexts.foldl (fun n coins => n + coins.length) 0,
    prepared.scriptContexts.foldl (fun n coins => coins.foldl (fun n coin => n + coin.scriptPubKey.size) n) 0,
    prepared.sproutCommitments + prepared.saplingCommitments + prepared.orchardCommitments + prepared.ironwoodCommitments,
    (historyDemand p providers.receiptMode backend.job noteJob scope plan.finishedRows plan.sprout).length,
    (demand p backend input.source).traffic true,prepared.jobs,parentInventory parent⟩

theorem occurrenceNeed_local {p backend noteJob providers equihash replay parent input after}
    (plan : LocalPlan p providers equihash replay parent input after) :
    (occurrenceNeed p backend noteJob plan).preparation.wire = 0 ∧
      (occurrenceNeed p backend noteJob plan).historyRequests ≤ 2 * HistoryStaged.maxRounds := by
  refine ⟨?_,(historyDemand_capacity p _ _ _ _ _ _).1⟩
  change ((demand p backend input.source).traffic true).wire = _
  rw [localPreparation_traffic]

/-- Exact, nonrefundable mandatory charges on the physically reached
attempt prefix. No caller-supplied count of serialized callbacks enters
this calculation, and the decision has not yet been added. -/
theorem acknowledged_attempt_bytes {origin checker context spool failed pending c rest job bytes world} {rows : CommandRows}
    (cut : AttemptPrefix origin rows.attempts checker context spool failed pending c rest job bytes world)
    (done : rest = []) (measured : rows.attempts.length = origin.blocks.length) :
    bytes = rows.attempts.foldl rowCharge origin.bytes := by
  have none : pending = [] := List.length_eq_zero_iff.mp (by simpa only [done,List.length_nil] using cut.remaining measured)
  simpa only [none,List.foldl_nil] using cut.fold

/-- A backed retained command has one real rewind and a private replacement;
selection cost measures both rather than a copy of the active chain. -/
theorem retained_backing {source : Source} {root book tip} (functional : Functional source)
    (current : SourceSpine source root book.current.active) (contender : SourceSpine source root tip.path) :
    ∃ common, rewind book.current.generation book.current.active (handles book tip) = .ok common ∧
      (selectionInventory book tip common).predecessor = parentInventory common.state ∧
      (selectionInventory book tip common).replay = (replacement book tip).length ∧
      (selectionInventory book tip common).undo = (handles book tip).length ∧
      common.records.length = cut book.current.active tip.path := by
  obtain ⟨common,restored,_,length,_⟩ := SourceSpine.replacement (source := source) functional current contender
  exact ⟨common,restored,rfl,rfl,rfl,length⟩

end Zcash.Runtime.Historical.BranchProbe.LocalHistory
