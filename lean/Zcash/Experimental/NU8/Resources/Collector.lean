module

public import Zcash.Experimental.NU8.Resources.LegacyWalk
public import Zcash.Experimental.NU8.Resources.PQWalk
public import Zcash.Experimental.NU8.Resources.Replacement

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.Collector
open Zcash.Pools.Transparent.Script
open Zcash.Validation.Historical
open Zcash.Transaction.Digest.V5 (Node)
open Zcash.Primitives.Blake2b256 (Digest)

/-- A visit to an event in a replay is not a new provider call. `issued`
includes a suspended request; `events` counts only the consumed prefix.
Instantiate `sign` with OldDigest.calls, .bytes or .blocks independently. -/
inductive Unit where
  | advances | issued | events | sign (measure : Node → Nat)
  | callbacks | elements | admissionBytes | unlockingBytes

abbrev Cost := Unit → Nat

def zero : Cost := fun _ => 0
def add (a b : Cost) : Cost := fun i => a i + b i
def Below (a b : Cost) := ∀ i, a i ≤ b i

theorem plus {a b c d} (h : Below a b) (k : Below c d) : Below (add a c) (add b d) :=
  fun i => Nat.add_le_add (h i) (k i)

def charge (steps issued events : Nat) (sign : (Node → Nat) → Nat := fun _ => 0) : Cost
  | .advances => steps | .issued => issued | .events => events | .sign m => sign m
  | _ => 0

theorem charge_le {s t a b e f x y} (hs : s ≤ t) (ha : a ≤ b) (he : e ≤ f)
    (hx : ∀ m, x m ≤ y m) : Below (charge s a e x) (charge t b f y) := by
  intro i
  cases i <;> first | exact hs | exact ha | exact he | exact hx _ | exact Nat.le_refl _

abbrev LegacyJob := Authorization.Legacy.Job
abbrev OldJob := Acceptance.OldScript.Job
abbrev PQJob := Authorization.PQ.Job

/-- This is an instruction execution trace, not an asserted scalar count.
One chunk may produce many candidate trials (or no events at all). -/
inductive LegacyVisit : LegacyJob → List VM.Event → Bool → Cost → Prop where
  | finished {j : LegacyJob} (exec : VM.Runs (Authorization.Legacy.program j) es result)
      (trace : LegacyWalk.EvaluationTrace j.context j.unlock j.lock es result chunks) :
      LegacyVisit j es false (charge chunks.length es.length es.length)
  | suspended {j : LegacyJob} (trace : LegacyWalk.PendingTrace j.context j.unlock j.lock
      (Authorization.Legacy.program j) es rest n) :
      LegacyVisit j es true (charge n (es.length + 1) es.length)

def legacyLimit (j : LegacyJob) :=
  charge (j.unlock.size + j.lock.size + 10000) (Legacy.jobEventBudget j + 1) (Legacy.jobEventBudget j)

theorem legacyBound (prim : VM.Primitives) {j es waiting c} (run : LegacyVisit j es waiting c) :
    Below c (legacyLimit j) := by
  cases run with
  | finished exec trace =>
    have e := Legacy.plan_length exec
    exact charge_le (LegacyWalk.trace_length trace) (Nat.le_succ_of_le e) e (fun _ => Nat.le_refl _)
  | suspended trace =>
    have e := LegacyWalk.legacy_pending_events j prim trace.1 trace.2.1
    exact charge_le (LegacyWalk.pending_length trace) e.2 e.1 (fun _ => Nat.le_refl _)

/-- Pending data is identified by the actual continuation. The unanswered
output and truth value do not enter the signing plan. -/
inductive Request : VM.Plan _root_.Unit → VM.Event → Prop where
  | hash : Request (.hash site alg input next) (.hash site alg input .empty)
  | verify : Request (.verify trial next) (.verify trial .empty false)

inductive OldVisit : OldJob → List VM.Event → Bool → Cost → Prop where
  | finished {j : OldJob} (exec : VM.Runs (Acceptance.OldScript.program j) es result)
      (trace : LegacyWalk.EvaluationTrace (ScriptExecution.context j.signing j.input j.wire)
        (j.wire.scriptSig.extract j.tx.bytes) j.coin.scriptPubKey es result chunks) :
      OldVisit j es false (charge chunks.length es.length es.length (fun m => OldDigest.eventsWork m j es))
  | suspended {j : OldJob} (trace : LegacyWalk.PendingTrace (ScriptExecution.context j.signing j.input j.wire)
      (j.wire.scriptSig.extract j.tx.bytes) j.coin.scriptPubKey (Acceptance.OldScript.program j) es rest n)
      (dispatch : Request rest event) : OldVisit j es true (charge n (es.length + 1) es.length
        (fun m => OldDigest.eventsWork m j es + OldDigest.eventWork m j event))

def oldLimit (j : OldJob) :=
  charge ((j.wire.scriptSig.extract j.tx.bytes).size + j.coin.scriptPubKey.size + 10000)
    (OldScript.jobEventBudget j + 1) (OldScript.jobEventBudget j)
    (fun m => (OldScript.jobEventBudget j + 1) * OldDigest.tagBudget m j)

theorem oldBound (prim : VM.Primitives) (digest : Digest) {j es waiting c} (run : OldVisit j es waiting c) :
    Below c (oldLimit j) := by
  cases run with
  | finished exec trace =>
    have replay := (VM.replay_iff ..).mpr exec
    have e := OldScript.replay_length j digest replay
    apply charge_le (LegacyWalk.trace_length trace) (Nat.le_succ_of_le e) e
    intro m
    exact Nat.le_trans (OldDigest.replay_work_bound m j digest replay)
      (Nat.mul_le_mul_right _ (Nat.le_succ _))
  | suspended trace dispatch =>
    have e := LegacyWalk.old_pending_events j digest prim trace.1 trace.2.1
    exact charge_le (LegacyWalk.pending_length trace) e.2 e.1
      (fun m => LegacyWalk.old_pending_work m j digest prim trace.1 _)

inductive PQVisit : PQJob → List Authorization.PQ.VM.Event → Bool → Cost → Prop where
  | finished (run : PQWalk.JobRun job es result n) : PQVisit job es false (charge n es.length es.length)
  | suspended (run : PQWalk.JobStop job es n)
      (cut : Authorization.PQ.Consumed (Authorization.PQ.program job opened) es rest) :
      PQVisit job es true (charge n (es.length + 1) es.length)

def pqLimit (_ : PQJob) := charge 10000 10001 10000

theorem pqBound {j es waiting c} (run : PQVisit j es waiting c) : Below c (pqLimit j) := by
  cases run with
  | finished path =>
    have e : es.length ≤ 10000 := by
      cases path with
      | parseError => simp
      | executed parsed counted =>
        have original := PQWalk.runs_erases counted
        rw [PQWalk.program,PQWalk.erase_execute] at original
        exact PQ.execute_event_cap original
    exact charge_le (PQWalk.job_cap path) (Nat.le_succ_of_le e) e (fun _ => Nat.le_refl _)
  | suspended path cut =>
    have e := PQ.stopped_event_cap cut
    exact charge_le (PQWalk.job_stop_cap path) (Nat.add_le_add_right e 1) e (fun _ => Nat.le_refl _)

/-- A pass is indexed by the original job inventory, not by a list of
prices. A suspension is terminal. A completed prefix may end before the
next job (semantic stop, retention refusal or a later unavailable role). -/
inductive Pass {J E : Type} (visit : J → List E → Bool → Cost → Prop) :
    List J → List (List E) → Bool → Cost → Prop where
  | stop : Pass visit jobs [] false zero
  | pending (last : visit j es true cost) : Pass visit (j :: js) [es] true cost
  | next (first : visit j es false cost) (rest : Pass visit js tail waiting other) :
      Pass visit (j :: js) (es :: tail) waiting (add cost other)

def total {J} (limit : J → Cost) (jobs : List J) : Cost := fun i => (jobs.map (fun j => limit j i)).sum

theorem passBound {J E : Type} {visit : J → List E → Bool → Cost → Prop} {limit : J → Cost}
    (each : ∀ {j es waiting c}, visit j es waiting c → Below c (limit j))
    {js records waiting c} (pass : Pass visit js records waiting c) : Below c (total limit js) := by
  induction pass with
  | stop => exact fun _ => Nat.zero_le _
  | pending last => exact fun i => Nat.le_trans (each last i) (Nat.le_add_right ..)
  | next first _ ih => exact plus (each first) ih

def oldJobs (p : Policy.Prepared) : List OldJob :=
  match Acceptance.OldScript.plan p with | .ok js => js | .error _ => []

def allowance (p : Policy.Prepared) : Cost :=
  add (total legacyLimit (Authorization.Legacy.jobs p.proposal))
    (add (total pqLimit (Authorization.PQ.jobs p.proposal)) (total oldLimit (oldJobs p)))

structure Records where
  legacy : List (List VM.Event)
  pq : List (List Authorization.PQ.VM.Event)
  old : List (List VM.Event)

def records (a : Acceptance.Answers) : Records :=
  ⟨a.scripts.legacy.records.map (·.events),a.scripts.pq.records.map (·.events),a.old.records.map (·.events)⟩

/-- Interrupted collection at an unanswered request excludes all subsequent
roles. A stopped family may have no events, including for a parse error. -/
def Walk (p : Policy.Prepared) (r : Records) (waiting : Bool) (c : Cost) : Prop :=
  ∃ l q o a b d, Pass LegacyVisit (Authorization.Legacy.jobs p.proposal) r.legacy a l ∧
    Pass PQVisit (Authorization.PQ.jobs p.proposal) r.pq b q ∧ Pass OldVisit (oldJobs p) r.old d o ∧
    (a = true → r.pq = [] ∧ r.old = []) ∧ (b = true → r.old = []) ∧
    waiting = (a || b || d) ∧ c = add l (add q o)

theorem walkBound (prim : VM.Primitives) (digest : Digest) {p r waiting c} (h : Walk p r waiting c) :
    Below c (allowance p) := by
  obtain ⟨_,_,_,_,_,_,l,q,o,_,_,_,rfl⟩ := h
  exact plus (passBound (limit := legacyLimit) (legacyBound prim) l)
    (plus (passBound (limit := pqLimit) pqBound q) (passBound (limit := oldLimit) (oldBound prim digest) o))

/-- The extra replay used by a failed PQ diagnosis is separate from the
ordinary checker. Algorithm-specific diagnostic-loop steps are refined in
Runtime.NU8PQDiagnosis, not counted as another successful checker here. -/
inductive Collected (p : Policy.Prepared) : Except Acceptance.Failure Acceptance.Answers → Cost → Prop where
  | interrupted (driver : Walk p r true d) : Collected p (.error e) d
  | stopped (driver : Walk p r false d) (checked : Walk p pre false c) :
      Collected p (.error e) (add d c)
  | diagnosed {i : Nat} (driver : Walk p r false d) (checked : Walk p pre false c)
      (site : (Authorization.PQ.jobs p.proposal)[i]? = some j)
      (last : r.pq[i]? = some es) (replay : PQVisit j es false f) :
      Collected p (.error e) (add d (add c f))
  | returned (driver : Walk p (records a) false d) (checked : Walk p (records a) false c)
      (authorize : Walk p (records a) false f) : Collected p (.ok a) (add d (add c f))

def limit (p : Policy.Prepared) : Cost := add (allowance p) (add (allowance p) (allowance p))

theorem pqSite {p : Policy.Prepared} {i : Nat} {j es c}
    (site : (Authorization.PQ.jobs p.proposal)[i]? = some j) (run : PQVisit j es false c) :
    Below c (allowance p) := by
  intro u
  have mem := List.mem_of_getElem? site
  obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp mem
  have h := pqBound run u
  simp only [allowance,add,total,eq,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

theorem collectedBound (prim : VM.Primitives) (digest : Digest) {p result c} (run : Collected p result c) :
    Below c (limit p) := by
  have step {r waiting cost} (w : Walk p r waiting cost) := walkBound prim digest w
  cases run with
  | interrupted d => exact fun i => Nat.le_trans (step d i) (Nat.le_add_right ..)
  | stopped d c => exact plus (step d) (fun i => Nat.le_trans (step c i) (Nat.le_add_right ..))
  | diagnosed d c site _ f => exact plus (step d) (plus (step c) (pqSite site f))
  | returned d c f => exact plus (step d) (plus (step c) (step f))

open Acceptance.AuthorizationProgress

private theorem legacy_pass (rs : List Authorization.Legacy.Record)
    (h : ∀ r ∈ rs, Authorization.Legacy.Execution r (.ok ())) :
    ∃ c, Pass LegacyVisit (rs.map (·.input)) (rs.map (·.events)) false c := by
  induction rs with
  | nil => exact ⟨_,.stop⟩
  | cons r rs ih =>
    obtain ⟨_,tail⟩ := ih (fun x mem => h x (List.mem_cons_of_mem _ mem))
    have eval := (h r List.mem_cons_self).1
    have ran : VM.Runs (Authorization.Legacy.program r.input) r.events (.ok ()) :=
      (VM.execute_iff ..).mpr eval
    obtain ⟨chunks,trace,_⟩ := LegacyWalk.legacy_complete_trace ran
    exact ⟨_,.next (.finished ran trace) tail⟩

private theorem old_pass {hash prim js rs} (h : Acceptance.OldScript.Covered hash prim js rs) :
    ∃ c, Pass OldVisit js (rs.map (·.events)) false c := by
  induction h with
  | nil => exact ⟨_,.stop⟩
  | @cons j r js rs input covered ih =>
    obtain ⟨_,tail⟩ := ih
    have replay := (ScriptExecution.replay_exact j.signing j.input j.wire j.coin r.events (.ok ())).mpr
      (by simpa only [Acceptance.OldScript.Job.signing_bytes] using input.2.2.1)
    have ran : VM.Runs (Acceptance.OldScript.program j) r.events (.ok ()) := (VM.replay_iff ..).mp replay
    obtain ⟨chunks,trace,_⟩ := LegacyWalk.evaluation_trace input.2.2.1
    exact ⟨_,.next (.finished ran trace) tail⟩

private theorem pq_pass (s : Authorization.PQ.Session) (rs : List Authorization.PQ.Record)
    (h : ∀ r ∈ rs, PQRecordSource s r) :
    ∃ c, Pass PQVisit (rs.map (·.input)) (rs.map (·.events)) false c := by
  induction rs with
  | nil => exact ⟨_,.stop⟩
  | cons r rs ih =>
    obtain ⟨_,tail⟩ := ih (fun x mem => h x (List.mem_cons_of_mem _ mem))
    obtain ⟨_,_,parsed,_,_,run⟩ := (h r List.mem_cons_self).execution_complete
    obtain ⟨_,counted,_⟩ := PQWalk.job_run parsed run
    exact ⟨_,.next (.finished counted) tail⟩

/-- On prescribed success even the pass witnesses are constructed from
ordered source executions, not supplied by an observation or cost oracle. -/
theorem prescribed {m q x plan build r} (o : Acceptance.Obligations m q x plan build r) :
    ∃ c, Walk (x.view q) (records r) false c := by
  obtain ⟨_,l⟩ := legacy_pass _ o.modern.legacyRun
  obtain ⟨_,p⟩ := pq_pass _ _ o.modern.pqRun
  obtain ⟨_,jobs,source,covered⟩ := o.historical.coverage
  obtain ⟨_,old⟩ := old_pass covered
  have eq : oldJobs (x.view q) = jobs := by
    simp [oldJobs,Acceptance.OldScript.plan,rows_complete source]
  rw [o.modern.legacyOrder] at l
  rw [o.modern.pqOrder] at p
  rw [← eq] at old
  exact ⟨_,_,_,_,false,false,false,l,p,old,by simp,by simp,rfl,rfl⟩

end Zcash.Experimental.NU8.Resources.Collector
