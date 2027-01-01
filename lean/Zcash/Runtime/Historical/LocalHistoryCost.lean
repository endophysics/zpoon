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
