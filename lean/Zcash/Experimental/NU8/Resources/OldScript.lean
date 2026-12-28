module

public import Zcash.Experimental.NU8.Resources.Legacy
public import Zcash.Experimental.NU8.Acceptance.OldScriptProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.OldScript

open Zcash.Experimental.NU8
open Zcash.Pools.Transparent.Script
open Zcash.Validation.Historical
attribute [local simp] bind Except.bind pure Except.pure throw Except.mapError


/-- The scripts and context are taken from the original old-format job, not
from a modern signing record. The digest is irrelevant to VM evaluation. -/
def asLegacy (j : Acceptance.OldScript.Job) (digest : Zcash.Primitives.Blake2b256.Digest) : Authorization.Legacy.Job :=
  ⟨j.occurrence, ScriptExecution.context j.signing j.input j.wire,
    j.wire.scriptSig.extract j.tx.bytes, j.coin.scriptPubKey, digest⟩

def jobEventBudget (j : Acceptance.OldScript.Job) : Nat :=
  Legacy.signingEventBudget *
    ((j.wire.scriptSig.extract j.tx.bytes).size + j.coin.scriptPubKey.size + 10000)

def jobsEventBudget (jobs : List Acceptance.OldScript.Job) : Nat :=
  (jobs.map jobEventBudget).sum
/-- Computed from resolved rows before any Script execution or transcript.
A rejected row yields zero because the collector performs no Script jobs
unless the entire plan succeeds. -/
def sourceBudget (epoch : Nat) (rows : List Coins.Resolved) : Nat :=
  (rows.map fun row =>
    match Acceptance.OldScript.jobsFor epoch row with
    | .ok jobs => jobsEventBudget jobs
    | .error _ => 0).sum

theorem planRows_budget {epoch rows jobs}
    (plan : Acceptance.OldScript.planRows epoch rows = .ok jobs) :
    jobsEventBudget jobs = sourceBudget epoch rows := by
  induction rows generalizing jobs with
  | nil =>
    simp [Acceptance.OldScript.planRows] at plan
    subst jobs
    rfl
  | cons row rows ih =>
    cases first : Acceptance.OldScript.jobsFor epoch row with
    | error e => simp [Acceptance.OldScript.planRows, first] at plan
    | ok front =>
      cases rest : Acceptance.OldScript.planRows epoch rows with
      | error e => simp [Acceptance.OldScript.planRows, first, rest] at plan
      | ok back =>
        simp [Acceptance.OldScript.planRows, first, rest] at plan
        subst jobs
        have tail := ih rest
        simp [sourceBudget, jobsEventBudget] at tail
        simp [sourceBudget, jobsEventBudget, List.map_append, first, tail]


/-- Includes a failed evaluation and all failed candidate trials. -/
theorem evaluation_length (j : Acceptance.OldScript.Job) (digest : Zcash.Primitives.Blake2b256.Digest)
    {events result}
    (run : VM.Evaluation (ScriptExecution.context j.signing j.input j.wire)
      (j.wire.scriptSig.extract j.tx.bytes) j.coin.scriptPubKey events result) :
    events.length ≤ jobEventBudget j := by
  simpa [asLegacy, jobEventBudget, Legacy.jobEventBudget] using
    (Legacy.evaluation_length (job := asLegacy j digest) run)

/-- Replay covers successful and failed script verdicts alike. -/
theorem replay_length (j : Acceptance.OldScript.Job) (digest : Zcash.Primitives.Blake2b256.Digest)
    {events result} (run : VM.replay (Acceptance.OldScript.program j) events = .ok result) :
    events.length ≤ jobEventBudget j := by
  apply evaluation_length j digest
  have h := (ScriptExecution.replay_exact j.signing j.input j.wire j.coin events result).mp run
  simpa only [Acceptance.OldScript.Job.signing_bytes] using h

/-- A suspended collector prefix is bounded provided its continuation is a
valid VM execution; the prefix may end at any primitive suspension. -/
theorem prefix_length (j : Acceptance.OldScript.Job) (digest : Zcash.Primitives.Blake2b256.Digest)
    {pre suffix rest result}
    (cut : Authorization.Legacy.Consumed (Acceptance.OldScript.program j) pre rest)
    (tail : VM.Runs rest suffix result) : pre.length ≤ jobEventBudget j := by
  have h := Legacy.prefix_length (job := asLegacy j digest) (by
    simpa [asLegacy, Authorization.Legacy.program, Acceptance.OldScript.program, ScriptExecution.program,
      Acceptance.OldScript.Job.signing_bytes] using cut) tail
  simpa [asLegacy, Legacy.jobEventBudget, jobEventBudget] using h

/-- Each successfully replayed record is associated with its original job;
the digest parameter is merely a witness for the generic VM theorem. -/
theorem scan_success_budget
    (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    {jobs : List Acceptance.OldScript.Job} {records : List Acceptance.OldScript.Record}
    (scan : Acceptance.OldScript.scan hash jobs records = .ok ()) :
    (records.map (fun r => r.events.length)).sum ≤ jobsEventBudget jobs := by
  induction jobs generalizing records with
  | nil =>
    cases records <;> simp [Acceptance.OldScript.scan, jobsEventBudget] at *
  | cons j js ih =>
    cases records with
    | nil => simp [Acceptance.OldScript.scan] at scan
    | cons r rs =>
      simp only [Acceptance.OldScript.scan] at scan
      split at scan
      · simp at scan
      · cases replayed : VM.replay (Acceptance.OldScript.program j) r.events with
        | error e => simp [replayed] at scan
        | ok verdict =>
          cases checked : ScriptDigest.check hash j.signing j.previous j.input r.events [] with
          | error e => simp [replayed, checked] at scan
          | ok checkedUnit =>
            cases checkedUnit
            cases verdict with
            | error e => simp [replayed, checked] at scan; split at scan <;> contradiction
            | ok verdictUnit =>
              cases verdictUnit
              have tail : Acceptance.OldScript.scan hash js rs = .ok () := by
                simpa [replayed, checked] using scan
              have head := replay_length j digest replayed
              have rest := ih tail
              simp only [jobsEventBudget, List.map_cons, List.sum_cons] at *
              omega

/-- A semantic script failure retains exactly the successful preceding
records and the failing record, not later jobs. -/
theorem scan_script_budget
    (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    {jobs : List Acceptance.OldScript.Job} {records : List Acceptance.OldScript.Record}
    {occurrence input cause}
    (scan : Acceptance.OldScript.scan hash jobs records =
      .error (.script occurrence input cause)) :
    (records.map (fun r => r.events.length)).sum ≤ jobsEventBudget jobs := by
  induction jobs generalizing records with
  | nil => cases records <;> simp [Acceptance.OldScript.scan] at scan
  | cons j js ih =>
    cases records with
    | nil => simp [Acceptance.OldScript.scan] at scan
    | cons r rs =>
      simp only [Acceptance.OldScript.scan] at scan
      split at scan
      · change Except.error Acceptance.OldScript.Error.association =
          Except.error (.script occurrence input cause) at scan
        cases scan
      · cases replayed : VM.replay (Acceptance.OldScript.program j) r.events with
        | error e => simp [replayed] at scan
        | ok verdict =>
          cases checked : ScriptDigest.check hash j.signing j.previous j.input r.events [] with
          | error e => simp [replayed, checked] at scan
          | ok value =>
            cases value
            have head := replay_length j digest replayed
            cases verdict with
            | error e =>
              cases rs with
              | nil =>
                simp only [jobsEventBudget, List.map_cons, List.map_nil, List.sum_cons,
                  List.sum_nil] at *
                omega
              | cons r rs =>
                simp only [replayed, checked, Except.mapError, bind, Except.bind] at scan
                change Except.error Acceptance.OldScript.Error.association =
                  Except.error (.script occurrence input cause) at scan
                cases scan
            | ok value =>
              cases value
              have tail : Acceptance.OldScript.scan hash js rs =
                  .error (.script occurrence input cause) := by
                simpa [replayed, checked] using scan
              have rest := ih tail
              simp only [jobsEventBudget, List.map_cons, List.sum_cons] at *
              omega

/-- The selected inventory is exactly the production plan, which is tied by
the owner's soundness theorem to decoded old rows and resolved coins. -/
theorem planned_scan_budget
    (p : Policy.Prepared) (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    {jobs : List Acceptance.OldScript.Job} {records : List Acceptance.OldScript.Record}
    (plan : Acceptance.OldScript.plan p = .ok jobs)
    (scan : Acceptance.OldScript.scan hash jobs records = .ok ()) :
    Acceptance.OldScript.RowsCoverage p.request.parameters.epoch p.proposal.rows jobs ∧
      (records.map (fun r => r.events.length)).sum ≤ jobsEventBudget jobs :=
  ⟨Acceptance.OldScript.planRows_sound plan, scan_success_budget hash digest scan⟩

/-- The same source association holds on a semantic Script failure. -/
theorem planned_failure_budget
    (p : Policy.Prepared) (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    {jobs : List Acceptance.OldScript.Job} {records : List Acceptance.OldScript.Record}
    {occurrence input cause}
    (plan : Acceptance.OldScript.plan p = .ok jobs)
    (scan : Acceptance.OldScript.scan hash jobs records =
      .error (.script occurrence input cause)) :
    Acceptance.OldScript.RowsCoverage p.request.parameters.epoch p.proposal.rows jobs ∧
      (records.map (fun r => r.events.length)).sum ≤ jobsEventBudget jobs :=
  ⟨Acceptance.OldScript.planRows_sound plan, scan_script_budget hash digest scan⟩

/-- Each reached verify, including a failed key trial, invokes the old
signing-message construction once in each pass which checks messages. -/
def verifyCount (events : List VM.Event) : Nat :=
  (events.filter fun event => match event with | .verify .. => true | _ => false).length

theorem verifyCount_le_length (events : List VM.Event) :
    verifyCount events ≤ events.length := by
  induction events with
  | nil => simp [verifyCount]
  | cons event rest ih =>
    cases event <;> simp [verifyCount] at * <;> omega

theorem recordVerifyCount_le (records : List Acceptance.OldScript.Record) :
    (records.map (fun r => verifyCount r.events)).sum ≤
      (records.map (fun r => r.events.length)).sum := by
  induction records with
  | nil => simp
  | cons record rest ih =>
    have head := verifyCount_le_length record.events
    simp only [List.map_cons, List.sum_cons]
    omega

theorem planned_source_success
    (p : Policy.Prepared) (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    {jobs : List Acceptance.OldScript.Job} {records : List Acceptance.OldScript.Record}
    (plan : Acceptance.OldScript.plan p = .ok jobs)
    (scan : Acceptance.OldScript.scan hash jobs records = .ok ()) :
    (records.map (fun r => r.events.length)).sum ≤
      sourceBudget p.request.parameters.epoch p.proposal.rows := by
  rw [← planRows_budget plan]
  exact scan_success_budget hash digest scan

theorem planned_source_failure
    (p : Policy.Prepared) (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    {jobs : List Acceptance.OldScript.Job} {records : List Acceptance.OldScript.Record}
    {occurrence input cause}
    (plan : Acceptance.OldScript.plan p = .ok jobs)
    (scan : Acceptance.OldScript.scan hash jobs records =
      .error (.script occurrence input cause)) :
    (records.map (fun r => r.events.length)).sum ≤
      sourceBudget p.request.parameters.epoch p.proposal.rows := by
  rw [← planRows_budget plan]
  exact scan_script_budget hash digest scan

theorem planned_source_verify_success
    (p : Policy.Prepared) (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    {jobs : List Acceptance.OldScript.Job} {records : List Acceptance.OldScript.Record}
    (plan : Acceptance.OldScript.plan p = .ok jobs)
    (scan : Acceptance.OldScript.scan hash jobs records = .ok ()) :
    (records.map (fun r => verifyCount r.events)).sum ≤
      sourceBudget p.request.parameters.epoch p.proposal.rows :=
  Nat.le_trans (recordVerifyCount_le records) (planned_source_success p hash digest plan scan)

theorem planned_source_verify_failure
    (p : Policy.Prepared) (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    {jobs : List Acceptance.OldScript.Job} {records : List Acceptance.OldScript.Record}
    {occurrence input cause}
    (plan : Acceptance.OldScript.plan p = .ok jobs)
    (scan : Acceptance.OldScript.scan hash jobs records =
      .error (.script occurrence input cause)) :
    (records.map (fun r => verifyCount r.events)).sum ≤
      sourceBudget p.request.parameters.epoch p.proposal.rows :=
  Nat.le_trans (recordVerifyCount_le records) (planned_source_failure p hash digest plan scan)

end Zcash.Experimental.NU8.Resources.OldScript
