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

/-- The filtered worker installs the locally checked replacement on the
actual retained parent. Work comes from the eligible contenders' headers;
no native acceptance of their filtered authorization records is needed. -/
theorem replacement_original {profile genesis p c context spool failed limit book key result}
    (started : Returned (start profile genesis) (.ok (p,c)))
    (before : RetainedProofs WorkerLocalExecution.interpretations LocalDecision.check .fullLocal p.localSapling
      book.current.active)
    (contenders : ∀ tip ∈ eligible book,
      RetainedProofs WorkerLocalExecution.interpretations LocalDecision.check .fullLocal p.localSapling tip.path)
    (ran : Returned (replace p context spool failed limit book key) result)
    (published : result.status = .published) :
    RetainedProofs WorkerLocalExecution.interpretations LocalDecision.check .fullLocal p.localSapling
      result.book.current.active ∧
    ∃ tip base fresh, key = ticket book tip ∧ Greatest book.tips book.limits book.current.active tip ∧
      Matches result.book.current.active tip.path ∧
      rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
      Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
      result.progress = (replacement book tip).length ∧
      ∀ e ∈ fresh,
        LocalProofObserved WorkerLocalExecution.interpretations LocalDecision.check .fullLocal p.localSapling e ∧
        LocalStateObserved WorkerLocalExecution.interpretations p.state (.actionFull true) e ∧
        Zcash.Chain.Historical.InstalledDeferred e.before e.result.prepared e.after ∧ EdgeModernPresence e ∧
        MixedBlockValidation.PreparedSource WorkerLocalExecution.interpretations.sha
          WorkerLocalExecution.interpretations.blake e.before ⟨e.source.raw, 0, e.source.raw.size⟩
          e.source.receivedAt e.result.checked.scope := by
  have opened := (startLocal_returned started).1
  obtain ⟨tip,base,fresh,picked,best,matched,cut,suffix,sources,progress,seen⟩ :=
    WorkerLocalExecution.configured_retained (.ofStartup opened) opened.sprout contenders ran published
  refine ⟨suffix.localProofs (before.rewind cut) (fun e mem => (seen e mem).1),
    tip,base,fresh,picked,best,matched,cut,suffix,sources,progress,?_⟩
  intro e mem
  obtain ⟨proof, state⟩ := seen e mem
  obtain ⟨installed, presence⟩ := proof.sourceAuthority
  exact ⟨proof, opened.receiptMode ▸ state, installed, presence, state.original⟩

/-- The selected ticket determines the exact checked replacement, in
chronological order. Proofs come from the acknowledged attempts in this
return, not from the earlier contender or a parallel unwrapped replay. -/
theorem retained_phgr {profile genesis providers initial context spool failed limit book key result}
    (started : Returned (start profile genesis) (.ok (providers, initial)))
    (ran : Returned (replace providers context spool failed limit book key) result)
    (success : result.status = .published) :
    ∃ tip base fresh, nominate book = .ok tip ∧ key = ticket book tip ∧
      Matches result.book.current.active tip.path ∧
      rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
      Suffix base fresh result.book.current.active ∧
      WorkerPhgr.Fresh WorkerLocalExecution.interpretations (replacement book tip) fresh ∧
      result.progress = (replacement book tip).length := by
  have opened := (startLocal_returned (config := .local .modern) started).1
  have selected : providers.proofRoute.phgr.mode ≠ .native := by
    rw [opened.phgr]
    decide
  have localIO := WorkerLocalExecution.configuredLocalIO (.ofStartup opened) false true
  exact WorkerPhgr.chooseRetained_phgr (realize := configured providers false false)
    ⟨localIO.resources, localIO.preparation, localIO.completion⟩
    (fun _ issued => WorkerPhgr.configured_phgrAuthorizer selected issued false) ran success

#print axioms retained_phgr

end Downstream.LocalExecution
