import Zcash.Runtime.Historical.WorkerLocalExecution

namespace Downstream.LocalExecution

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Runtime.Historical.BranchProbe.WorkerPublication
open Zcash.Runtime.Historical.BranchProbe.WorkerAuthorization (configured)
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood

/-- One complete local route. Changing the SDK here changes the invocation,
not the adapter selected for an individual transaction. -/
def selection : ExecutionConfig := .local .modern

def start (profile : Zcash.Network.Historical.Profile) (genesis : ByteArray) :=
  startLocal LocalDecision.check selection profile genesis

def check (providers : Providers) (c : Controller) (input : Candidate) :
    IO (Except Failure (Checked c input)) :=
  attemptWith providers (c.generation + 1) (configured providers false false) c input

/-- Raw genesis and the first raw candidate use the real worker. The complete
route has no external consensus-verdict slots; the candidate's receipts are
therefore empty, while the returned edge retains its internal results. -/
def first (profile : Zcash.Network.Historical.Profile) (genesis : ByteArray) (input : Input) :
    IO (Except LocalStartupError (Providers × (Σ c : Controller, Except Failure (Checked c ⟨input, []⟩)))) := do
  match ← start profile genesis with
  | .error error => return .error error
  | .ok (p,c) => return .ok (p, ⟨c, ← check p c ⟨input, []⟩⟩)

/-- The selected SHA and state/authorization facts come from startup and the
actual returned attempt, not from assumptions about a native provider. -/
theorem checked {profile genesis p c input} {out : Checked c input}
    (started : Returned (start profile genesis) (.ok (p,c)))
    (ran : Returned (check p c input) (.ok out)) :
    LocalProofObserved WorkerLocalExecution.interpretations LocalDecision.check .fullLocal p.localSapling (recorded out) ∧
      LocalStateObserved WorkerLocalExecution.interpretations p.state p.receiptMode (recorded out) := by
  have opened := (startLocal_returned started).1
  exact WorkerLocalExecution.configured_attempt (.ofStartup opened) opened.sprout ran

/-- An empty finalize input follows from the owners of the original prepared
schedule. It is not a caller assertion that the schedule happened to be empty. -/
theorem no_external_jobs {profile genesis p c input} {out : Checked c input}
    (started : Returned (start profile genesis) (.ok (p,c)))
    (ran : Returned (check p c input) (.ok out)) :
    p.wireJobs (p.receiptMode.jobs out.result.checked.scope) = [] := by
  obtain ⟨scope, _, _, ready, installed, _⟩ := (checked started ran).2
  have same : out.result.checked.scope = scope := installed.scope_eq
  rw [same]
  exact WorkerInventory.configured_wire (startLocal_returned started).1 ready

/-- The actor's retained publication operation recomputes prior local rows
on the selected branch and persists every reached attempt. -/
def replace (p : Providers) (context : AttemptContext) (spool : Zcash.Runtime.Report.Attempts)
    (failed : IO.Ref Bool) (limit : Nat) (book : Book) (key : Ticket) : IO Result :=
  chooseRetained p (configured p false false) (persistAttempt context spool failed) limit book key

/-- Each new edge is tied to the exact original replacement candidate in the
returned book. The input registry and selected parent remain explicit. -/
theorem replacement_original {profile genesis p c context spool failed limit root book key result}
    (started : Returned (start profile genesis) (.ok (p,c)))
    (registry : Registry WorkerLocalExecution.interpretations root book)
    (ran : Returned (replace p context spool failed limit book key) result)
    (published : result.status = .published) :
    ∃ tip base fresh, key = ticket book tip ∧ Suffix base fresh result.book.current.active ∧
      fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
      ∀ e ∈ fresh, MixedBlockValidation.PreparedSource WorkerLocalExecution.interpretations.sha
        WorkerLocalExecution.interpretations.blake e.before ⟨e.source.raw, 0, e.source.raw.size⟩
        e.source.receivedAt e.result.checked.scope := by
  have opened := (startLocal_returned started).1
  obtain ⟨tip,base,fresh,picked,_,_,_,suffix,sources,_,seen⟩ :=
    WorkerLocalExecution.configured_retained (.ofStartup opened) opened.sprout registry ran published
  exact ⟨tip,base,fresh,picked,suffix,sources,fun edge mem => (seen edge mem).2.original⟩

end Downstream.LocalExecution
