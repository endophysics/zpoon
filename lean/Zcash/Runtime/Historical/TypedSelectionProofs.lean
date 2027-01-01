module

public import Zcash.Runtime.Historical.TypedSelection
public import Zcash.Runtime.Historical.WorkerServed
import all Zcash.Runtime.Historical.WorkerServed
import all Zcash.Runtime.Historical.SelectionProbe
import all Zcash.Runtime.Historical.WorkerDocumentProofs
import all Zcash.Runtime.Historical.BranchProbe
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.TypedSelection

open WorkerReplay WorkerPublication WorkerDocument WorkerAuthorization
open Zcash.Runtime.Report Zcash.Runtime.ReportRefinement
open Zcash.Chain.Historical Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection

/-- CLI parsing is outside the typed source contract. A decoded request with
the given owner, original and budget invokes exactly the library check. -/
structure CheckCommand (p : Providers) (run : SelectionProbe.Session) (frame : Lean.Json)
    (rank : Nat) (x : Candidate) (budget : Option Nat) : Prop where
  operation : frame.getObjValAs? String "op" = .ok "workCheck"
  generation : frame.getObjValAs? Nat "generation" = .ok run.book.current.generation
  revision : frame.getObjValAs? Nat "revision" = .ok run.book.revision
  observation : (frame.getObjValAs? Bool "observe").isOk = true
  allowance : (frame.getObjValAs? Nat "budget").toOption = budget
  position : frame.getObjValAs? Nat "rank" = .ok rank
  block : (frame.getObjVal? "block").bind (candidateWith p.joinSplitSignatures) = .ok x
  shape : ∃ fields, frame.getObj? = .ok fields ∧ fields.size = 6 + (if budget.isSome then 1 else 0)

theorem check_dispatch {p run frame rank x budget context spool failed}
    (command : CheckCommand p run frame rank x budget) :
    WorkerServed.dispatch p false context spool failed run frame =
      execute p context spool failed run (.check rank x budget) := by
  obtain ⟨fields,obj,count⟩ := command.shape
  have allowance := command.allowance
  simp only [Except.toOption] at allowance
  simp [WorkerServed.dispatch, SelectionProbe.operate, command.operation, command.generation,
    command.revision, command.observation, allowance, command.position, command.block, obj, count, Except.toOption]
  rfl

theorem publish_dispatch {p run frame key budget context spool failed}
    (command : PublishCommand run frame key budget) :
    WorkerServed.dispatch p false context spool failed run frame =
      execute p context spool failed run (.publish key budget) := by
  unfold WorkerServed.dispatch
  rw [operate_publish command]
  rfl

/-- No stored child is used for installation. The same proof-producing
publisher is called on the saved ticket and current book. -/
theorem execute_publish (p context spool failed run key budget) :
    execute p context spool failed run (.publish key budget) = (do
      let result ← chooseRetained p (configured p false false) (persistAttempt context spool failed)
        (run.book.current.generation + SelectionProbe.publishAllowance run.book key budget) run.book key
      pure (publishTransition key result)) := by rfl

private theorem bindIO (act : IO α) (next : α → IO β) (s : WorkerReplay.World) :
    (act >>= next) s = EST.bind act next s := rfl

private theorem pureIO (a : α) (s : WorkerReplay.World) :
    (pure a : IO α) s = .ok a s := rfl

/-- The selected validation result enters the private comparison set. The
current generation advances but the installed path does not change. -/
def retained (run : SelectionProbe.Session) (rank : Nat) {parent x} (ok : Checked parent x) :
    SelectionProbe.Transition :=
  let book := {run.book with
    current := retire run.book.current
    revision := run.book.revision + 1
    tips := ⟨rank, (install ok).active⟩ :: run.book.tips}
  ⟨some {run with book}, .checked, some rank, 0, false, none⟩

theorem execute_check {p context spool failed run rank x budget parent s t} {ok : Checked parent x}
    (registered : checkedAt run.book rank x = .ok (parent, x))
    (actual : persistAttempt context spool failed
      (attemptWith p (run.book.current.generation + SelectionProbe.checkAllowance budget)
        (configured p false false)) parent x s = .ok (.ok ok) t) :
    execute p context spool failed run (.check rank x budget) s = .ok (retained run rank ok) t := by
  change persistAttempt context spool failed
    (attemptWith p (run.book.current.generation + SelectionProbe.checkAllowance budget)
      (withSelectedState p)) parent x s = _ at actual
  simp only [execute, SelectionProbe.perform, completeM, registered, bindIO, EST.bind, actual, pureIO,
    show (Status.checked == Status.stale) = false by decide,
    show (Status.checked != Status.checked) = false by decide, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Two ordered writes at the real spool cursor. The physical laws apply only
at the reached checked state, and account for the comma before the decision.
They do not supply a successful checker, serializer, append or install. -/
structure CheckStorage (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool)
    (run : SelectionProbe.Session) (rank : Nat) {parent x} (ok : Checked parent x)
    (s : WorkerReplay.World) (capacity : Nat) : Prop where
  attempt : ∃ cursor, RowPrimitives spool failed capacity s 0
    (attemptDocumentBytes (AttemptTrace.canonical context parent x (.ok ok))) cursor
  decision : ∀ t, persistPublication spool failed (attemptDocument context parent x (.ok ok)) s = .ok true t →
    let outcome := historicalOutcome context.invocation context.owner context.operation
    let trace := SelectionDecisionTrace.canonical run.book.current outcome (retained run rank ok)
    ∃ cursor, RowPrimitives spool failed capacity t
      (attemptDocumentBytes (AttemptTrace.canonical context parent x (.ok ok))) (fragmentBytes trace.fragments) cursor

theorem checked_at {p context spool failed run rank x budget parent s t capacity} {ok : Checked parent x}
    (registered : checkedAt run.book rank x = .ok (parent, x))
    (actual : attemptWith p (run.book.current.generation + SelectionProbe.checkAllowance budget)
      (configured p false false) parent x s = .ok (.ok ok) t)
    (space : CheckStorage context spool failed run rank ok t capacity) :
    ∃ u, runSealed p context spool failed run (.check rank x budget) s = .ok (retained run rank ok, true) u := by
  let attempt := AttemptTrace.canonical context parent x (.ok ok)
  obtain ⟨cursor,first⟩ := space.attempt
  obtain ⟨v,saved⟩ := first.record (fun w _ => attemptDocument_append (trace := attempt) w)
  have executed := execute_check registered (persistAttempt_at actual saved)
  let outcome := historicalOutcome context.invocation context.owner context.operation
  have changed : ∃ row, selectionEvidence run.book.current (some run) context.operation outcome
      (retained run rank ok) = some row := by
    simp [selectionEvidence, retained, retire, bne]
  obtain ⟨body,evidence⟩ := changed
  let trace := SelectionDecisionTrace.canonical run.book.current outcome (retained run rank ok)
  obtain ⟨_,second⟩ := space.decision v saved
  obtain ⟨u,stored⟩ := second.record (fun w _ => selectionEvidence_append (trace := trace) evidence w)
  exact ⟨u, sealSelected_at executed evidence stored⟩

theorem retained_result (run : SelectionProbe.Session) (rank : Nat) {parent x} (ok : Checked parent x) :
    let selected := selectedInstall run.book.current (some run) (retained run rank ok) true
    selected.controller.active = run.book.current.active ∧ selected.committed = false ∧
      ∃ next, selected.selection = some next ∧ findTip next.book rank = some ⟨rank,(install ok).active⟩ := by
  simp [selectedInstall, retained, retire, findTip]

/-- The selected original suffix, with no caller-supplied JSON frame. The
default ticket budget is derived from the unique represented rank. -/
theorem publish_at {p context spool failed run tip s t result capacity priorBytes}
    (unique : ∀ a ∈ run.book.tips, a.rank = tip.rank → a = tip)
    (nominated : nominate run.book = .ok tip)
    (chosen : chooseRetained p (configured p false false) (persistAttempt context spool failed)
      (run.book.current.generation + (replacement run.book tip).length) run.book (ticket run.book tip) s = .ok result t)
    (retired : run.book.current.generation < result.book.current.generation)
    (space : let outcome := historicalOutcome context.invocation context.owner context.operation
      let trace := SelectionDecisionTrace.canonical run.book.current outcome
        (publishTransition (ticket run.book tip) result)
      ∃ cursor, RowPrimitives spool failed capacity t priorBytes (fragmentBytes trace.fragments) cursor) :
    ∃ u, runSealed p context spool failed run (.publish (ticket run.book tip) none) s =
      .ok (publishTransition (ticket run.book tip) result,true) u := by
  let outcome := historicalOutcome context.invocation context.owner context.operation
  let trace := SelectionDecisionTrace.canonical run.book.current outcome
    (publishTransition (ticket run.book tip) result)
  obtain ⟨_,evidence⟩ := WorkerSelected.selectedEvidence_some (run := run) (key := ticket run.book tip)
    (op := context.operation) (outcome := outcome) retired
  obtain ⟨_,ready⟩ := space
  obtain ⟨u,stored⟩ := ready.record (fun w _ => selectionEvidence_append (trace := trace) evidence w)
  refine ⟨u, sealSelected_at ?_ evidence stored⟩
  rw [execute_publish, publishAllowance_default unique nominated]
  simp only [bindIO, EST.bind, chosen, pureIO]
end Zcash.Runtime.Historical.BranchProbe.TypedSelection
