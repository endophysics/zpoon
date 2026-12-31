module

import all Init.System.ST
import all Zcash.Runtime.NU8LegacyWork
import all Zcash.Runtime.NU8PQWork
import all Zcash.Runtime.NU8ParallelVM
import all Zcash.Runtime.NU8PolicyProviders
import all Zcash.Runtime.NU8Transparent
import all Zcash.Runtime.V7PQDriver
public import Zcash.Runtime.NU8LegacyWork
public import Zcash.Runtime.NU8ParallelVM

@[expose] public section

namespace Zcash.Runtime.NU8ParallelSerial

open Lean Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Experimental.NU8.Authorization Zcash.Pools.Transparent.Script
open Zcash.Runtime.Historical NU8ParallelVM
open NU8Transparent (CollectFailure Collected)

abbrev World := ST.Internal.Void IO.RealWorld
private abbrev Out (α : Type) := EST.Out IO.Error IO.RealWorld α

/-- The typed outcomes of fixed inputs, indexed by source jobs rather than worker slots. -/
structure Leaves where
  legacy : Legacy.Job → Outcome Legacy.Record VM.Failure
  pq : PQ.Job → Outcome PQ.Record PQ.VM.Failure
  old : OldScript.Job → Outcome OldScript.Record VM.Failure

def interpret (p : Policy.Prepared) (build : PQ.Build) (cap : Nat) (a : Leaves) :
    Except CollectFailure (Policy.Answers × OldScript.Transcript) := do
  let binding := Legacy.binding p.flight.context.profile p.request
  let l ← legacyPrefix ((Legacy.jobs p.proposal).map a.legacy)
  let q ← pqPrefix ((PQ.jobs p.proposal).map a.pq)
  let jobs ← (OldScript.plan p).mapError .oldPlan
  let t ← oldPrefix binding cap (jobs.map a.old)
  return (⟨⟨binding,l.records⟩,⟨⟨binding,build⟩,q.records⟩⟩,t)

def scriptFault (fallback : String) (e : IO.Error) : Option ScriptBackend.Failure → CollectFailure
  | none => .provider s!"{fallback}: {e}"
  | some fault => match NU8PolicyProviders.scriptFailure fault with
    | .operational detail => .operational detail
    | .provider detail => .provider detail

private def row (record : α) (observation : Json) (failure : Report ε) : Outcome α ε :=
  .ok ⟨record,observation,(NU8Compact.render observation).utf8ByteSize,rfl,failure⟩

@[no_expose] def legacyOutcome (j : Legacy.Job) (es : List VM.Event) (v : Except VM.Failure Unit) :
    Outcome Legacy.Record VM.Failure :=
  let r : Legacy.Record := ⟨j,es⟩
  row r (V7LegacyProbe.render r v) (NU8ParallelVM.report (NU8ParallelVM.legacySite j) v)

@[no_expose] def oldOutcome (j : OldScript.Job) (es : List VM.Event) (v : Except VM.Failure Unit) :
    Outcome OldScript.Record VM.Failure :=
  row ⟨j.occurrence,j.input,es⟩ (NU8OldScript.observation es)
    (NU8ParallelVM.report (NU8ParallelVM.oldSite j) v)

private def pqRow (j : PQ.Job) (body : Option ByteArray) (calls : List PQ.Receipt)
    (detail : Option Json) (verdict : Except PQ.VM.Failure Nat) : Outcome PQ.Record PQ.VM.Failure :=
  let r : PQ.Record := ⟨j,body,calls⟩
  row r (V7PQ.render r detail) (NU8ParallelVM.report (NU8ParallelVM.pqSite j) verdict)

private def parseDetail (e : PQ.VM.Failure) : Json :=
  V7PQ.Diagnosis.json ⟨e, if e == .commitment then "commitment" else "parse", none⟩

@[no_expose] def pqParseFailure (j : PQ.Job) (e : PQ.VM.Failure) : Outcome PQ.Record PQ.VM.Failure :=
  pqRow j none [] (some (parseDetail e)) (.error e)

@[no_expose] def pqDrivenOutcome (j : PQ.Job) (opened : PQ.VM.Input) :
    Except String (List PQ.Receipt × Except PQ.VM.Failure Nat) → Outcome PQ.Record PQ.VM.Failure
  | .error e => .error (NU8ParallelVM.pqError e)
  | .ok (calls, verdict) =>
    match verdict with
    | .ok _ => pqRow j (some opened.body.data) calls none verdict
    | .error e =>
      match V7PQ.diagnose j opened (calls.map PQ.Receipt.event) e with
      | none => .error (NU8ParallelVM.pqError "driver")
      | some d => pqRow j (some opened.body.data) calls (some d.json) verdict

/-- Only per-input driver returns and the actual fault-slot read after an IO
exception are identified with the fixed leaves. Local parsing and diagnosis
are interpreted from the input and replies. Quotas, loop control, and any
transcripts for the entire families are not part of this premise. -/
structure Fixed (b : NU8PolicyProviders.Backends) (id : String) (original : Json)
    (p : Policy.Prepared) (a : Leaves) : Prop where
  legacy : ∀ j ∈ Legacy.jobs p.proposal, ∀ w,
    match ScriptTrace.drive (NU8LegacyWork.legacyCall b.legacy id p.request.parameters.job j)
        (Legacy.program j) #[] w with
    | .ok (es,v) _ => a.legacy j = legacyOutcome j es v
    | .error e w' => ∀ fault after, b.legacy.takeFailure w' = .ok fault after →
        a.legacy j = .error (scriptFault "legacy-provider" e fault)
  pq : ∀ j ∈ PQ.jobs p.proposal, ∀ w,
    match PQ.VM.parse j.script j.commitment with
    | .error e => a.pq j = pqParseFailure j e
    | .ok opened =>
      let session : PQ.Session := ⟨Legacy.binding p.flight.context.profile p.request,b.pq.identity⟩
      match drivePQ b.pq id session j opened w with
      | .ok result _ => a.pq j = pqDrivenOutcome j opened result
      | .error e w' => ∀ fault after, b.legacy.takeFailure w' = .ok fault after →
          a.pq j = .error (scriptFault "legacy-provider" e fault)
  old : ∀ jobs, OldScript.plan p = .ok jobs → ∀ j ∈ jobs, ∀ w,
    match ScriptTrace.drive (NU8LegacyWork.oldCall b.legacy original p.request.parameters.job j)
        (OldScript.program j) #[] w with
    | .ok (es,v) _ => a.old j = oldOutcome j es v
    | .error e w' => ∀ fault after, b.legacy.takeFailure w' = .ok fault after →
        a.old j = .error (scriptFault "old-script-provider" e fault)

private def caught {α : Type} (b : ScriptBackend.Backend) (fallback : String)
    (e : IO.Error) (w : World) : Out (Except CollectFailure α) :=
  match b.takeFailure w with
  | .ok fault after => .ok (.error (scriptFault fallback e fault)) after
  | .error err after => .error err after

private def normalize (b : ScriptBackend.Backend) (fallback : String)
    (project : α → Except CollectFailure β) : Out α → Out (Except CollectFailure β)
  | .ok result w => .ok (project result) w
  | .error e w => caught b fallback e w

private def Agrees (out : Out (Except CollectFailure α)) (expected : Except CollectFailure α) : Prop :=
  ∀ result w, out = .ok result w → result = expected

private theorem caught_agrees {b : ScriptBackend.Backend} {expected : Except CollectFailure α}
    (h : ∀ fault after, b.takeFailure w = .ok fault after →
      expected = .error (scriptFault fallback e fault)) :
    Agrees (α := α) (caught b fallback e w) expected := by
  intro result after ran
  cases hr : b.takeFailure w with
  | error err t => simp only [caught, hr] at ran; cases ran
  | ok fault t =>
    simp only [caught, hr] at ran
    cases ran
    exact (h fault _ hr).symm

private def legacyQuota : CollectFailure := .operational "script resource: legacy transcript limit"
private def oldQuota : CollectFailure := .oldResource "script resource: old-script transcript limit"

private def legacyResult : Option V7LegacyProbe.Attempt → Except CollectFailure V7LegacyProbe.Attempt
  | none => .error legacyQuota
  | some attempt => .ok attempt

private def pqResult : Except String α → Except CollectFailure α := (·.mapError NU8ParallelVM.pqError)

private def oldResult : Except NU8OldScript.CollectFailure OldScript.Transcript →
    Except CollectFailure OldScript.Transcript := (·.mapError fun
  | .plan e => .oldPlan e
  | .resource e => .oldResource ("script resource: " ++ e))

variable {b : NU8PolicyProviders.Backends} {id : String} {original : Json}
  {p : Policy.Prepared} {a : Leaves}

private theorem legacyExec_agrees (fixed : Fixed b id original p a)
    (jobs : List Legacy.Job) (source : ∀ j ∈ jobs, j ∈ Legacy.jobs p.proposal)
    (records : Array Legacy.Record) (observations : Array Json) (used : Nat) (w : World) :
    Agrees (normalize b.legacy "legacy-provider" legacyResult
        (NU8LegacyWork.legacyExec b.legacy id p.request.parameters.job jobs records observations used none w))
      ((retainedPrefix V7LegacyProbe.maxBytes legacyQuota ⟨records,observations,used,none⟩
        (jobs.map a.legacy)).map fun r => ⟨r.records.toList,r.observations,r.failure⟩) := by
  induction jobs generalizing records observations used w with
  | nil => intro result after ran; cases ran; rfl
  | cons j js ih =>
    have leaf := fixed.legacy j (source j (List.mem_cons_self)) w
    have tail : ∀ i ∈ js, i ∈ Legacy.jobs p.proposal :=
      fun i hi => source i (List.mem_cons_of_mem j hi)
    simp only [NU8LegacyWork.legacyExec, List.map_cons]
    cases drive : ScriptTrace.drive (NU8LegacyWork.legacyCall b.legacy id p.request.parameters.job j)
        (Legacy.program j) #[] w with
    | error err t =>
      simp only [drive] at leaf
      change Agrees (caught b.legacy "legacy-provider" err t) _
      apply caught_agrees
      intro fault after h
      rw [leaf fault after h]
      rfl
    | ok run t =>
      obtain ⟨es,v⟩ := run
      simp only [drive] at leaf
      rw [leaf]
      simp only [legacyOutcome, row, retainedPrefix, retain_serial_bytes,
        NU8ParallelVM.report, NU8ParallelVM.legacySite]
      cases keep : NU8Framing.retain V7LegacyProbe.maxBytes used
          (V7LegacyProbe.render ⟨j,es⟩ v) with
      | none =>
        intro result after ran
        cases ran
        rfl
      | some next =>
        cases v with
        | error reason =>
          intro result after ran
          cases ran
          rfl
        | ok u =>
          cases u
          exact ih tail _ _ _ _

private theorem legacy_agrees (fixed : Fixed b id original p a) (w : World) :
    Agrees (normalize b.legacy "legacy-provider" legacyResult
      (V7LegacyProbe.collect b.legacy id p.request.parameters.job p.proposal w))
      (legacyPrefix ((Legacy.jobs p.proposal).map a.legacy)) := by
  rw [← NU8LegacyWork.legacyFor_collect, NU8LegacyWork.legacyFor_eq_exec]
  exact legacyExec_agrees fixed _ (fun _ h => h) _ _ _ _

private theorem oldExec_agrees (fixed : Fixed b id original p a)
    (planned : OldScript.plan p = .ok inventory)
    (jobs : List OldScript.Job) (source : ∀ j ∈ jobs, j ∈ inventory)
    (records : Array OldScript.Record) (observations : Array Json) (used : Nat) (w : World)
    (cap : Nat) :
    Agrees (normalize b.legacy "old-script-provider" oldResult
        (NU8LegacyWork.oldExec b.legacy original p cap jobs records.toList.reverse used w))
      ((retainedPrefix cap oldQuota ⟨records,observations,used,none⟩
        (jobs.map a.old)).map fun r => ⟨Legacy.binding p.flight.context.profile p.request,r.records.toList⟩) := by
  induction jobs generalizing records observations used w with
  | nil =>
    simp only [NU8LegacyWork.oldExec, List.reverse_reverse]
    intro result after ran
    cases ran
    rfl
  | cons j js ih =>
    have leaf := fixed.old inventory planned j (source j List.mem_cons_self) w
    have tail : ∀ i ∈ js, i ∈ inventory := fun i hi => source i (List.mem_cons_of_mem j hi)
    simp only [NU8LegacyWork.oldExec, List.map_cons]
    cases drive : ScriptTrace.drive (NU8LegacyWork.oldCall b.legacy original p.request.parameters.job j)
        (OldScript.program j) #[] w with
    | error err t =>
      simp only [drive] at leaf
      change Agrees (caught b.legacy "old-script-provider" err t) _
      apply caught_agrees
      intro fault after h
      rw [leaf fault after h]
      rfl
    | ok run t =>
      obtain ⟨es,v⟩ := run
      simp only [drive] at leaf
      rw [leaf]
      simp only [oldOutcome, row, retainedPrefix, retain_serial_bytes,
        NU8ParallelVM.report, NU8ParallelVM.oldSite]
      cases keep : NU8Framing.retain cap used (NU8OldScript.observation es) with
      | none =>
        intro result after ran
        cases ran
        rfl
      | some next =>
        cases v with
        | error reason =>
          simp only [← List.reverse_concat, List.reverse_reverse, ← Array.toList_push]
          intro result after ran
          cases ran
          rfl
        | ok u =>
          cases u
          simp only [← List.reverse_concat, ← Array.toList_push]
          exact ih tail _ _ _ _

private theorem old_agrees (fixed : Fixed b id original p a) (cap : Nat) (w : World) :
    Agrees (normalize b.legacy "old-script-provider" oldResult
      (NU8OldScript.collect b.legacy original p cap w))
      (do
        let jobs ← (OldScript.plan p).mapError .oldPlan
        oldPrefix (Legacy.binding p.flight.context.profile p.request) cap (jobs.map a.old)) := by
  cases plan : OldScript.plan p with
  | error e =>
    simp only [NU8OldScript.collect,plan]
    intro result after ran
    cases ran
    rfl
  | ok js =>
    rw [← NU8LegacyWork.oldFor_collect _ _ _ _ _ plan, NU8LegacyWork.oldFor_eq_exec]
    exact oldExec_agrees fixed plan _ (fun _ h => h) #[] #[] 0 w cap

private def session (b : NU8PolicyProviders.Backends) (p : Policy.Prepared) : PQ.Session :=
  ⟨Legacy.binding p.flight.context.profile p.request,b.pq.identity⟩

private abbrev PQState := NU8PQWork.State
private abbrev PQPrefix := Prefix PQ.Record PQ.VM.Failure
private def asState (r : PQPrefix) : PQState := (r.records,r.observations,r.used,r.failure)
private def asPrefix (s : PQState) : PQPrefix := ⟨s.1,s.2.1,s.2.2.1,s.2.2.2⟩

private def pqDecision : ForInStep PQState → ForInStep PQPrefix
  | .done st => .done (asPrefix st)
  | .yield st => .yield (asPrefix st)

private def pqStepResult (r : Except String (ForInStep PQState)) :
    Except CollectFailure (ForInStep PQPrefix) :=
  pqResult (r.map pqDecision)

private abbrev PQPayload :=
  Option ByteArray × List PQ.Receipt × Except PQ.VM.Failure Nat × Option Json

private def payload (b : V7PQ.Backend) (id : String) (s : PQ.Session) (j : PQ.Job) :
    V7PQ.Driver PQPayload := do
  match PQ.VM.parse j.script j.commitment with
  | .error e => pure (none,[],.error e,some (parseDetail e))
  | .ok opened => do
    let body := opened.body.data
    let (calls, verdict) ← V7PQ.drive b id (PQ.header s j body) (PQ.program j opened)
    let detail ← match verdict with
    | .ok _ => pure none
    | .error e =>
      let some d := V7PQ.diagnose j opened (calls.map PQ.Receipt.event) e | throw "driver"
      pure (some d.json)
    pure (some body,calls,verdict,detail)

private def emit (j : PQ.Job) (st : PQState) (x : PQPayload) :
    V7PQ.Driver (ForInStep PQState) := do
  let (body,calls,verdict,detail) := x
  let r : PQ.Record := ⟨j,body,calls⟩
  let observation := V7PQ.render r detail
  let some next := NU8Framing.retain V7PQ.maxBytes st.2.2.1 observation
    | do
      throw "limit"
      pure (.yield st)
  let records := st.1.push r
  let observations := NU8Framing.observe st.2.2.1 next st.2.1 observation
  if let .error e := verdict then
    return .done (records,observations,next,some (j.occurrence,j.index,e))
  return .yield (records,observations,next,st.2.2.2)

private theorem run_bind (x : V7PQ.Driver α) (f : α → V7PQ.Driver β) (w : World) :
    (x >>= f).run w = match x.run w with
    | .error e t => .error e t
    | .ok (.error e) t => .ok (.error e) t
    | .ok (.ok v) t => (f v).run t := by
  change EST.bind x.run (ExceptT.bindCont f) w = _
  unfold EST.bind
  cases x.run w with
  | error => rfl
  | ok r => cases r <;> rfl

private theorem step_factor (b id s j st) :
    NU8PQWork.step b id s j st = payload b id s j >>= emit j st := by
  change (NU8PQWork.step b id s j st).run = (payload b id s j >>= emit j st).run
  funext w
  obtain ⟨records,observations,used,failure⟩ := st
  unfold NU8PQWork.step payload emit
  cases parsed : PQ.VM.parse j.script j.commitment with
  | error e => rfl
  | ok opened =>
    simp only [run_bind]
    cases drive : (V7PQ.drive b id (PQ.header s j opened.body.data) (PQ.program j opened)).run w with
    | error err t => rfl
    | ok run t =>
      cases run with
      | error e => rfl
      | ok pair =>
        obtain ⟨calls,v⟩ := pair
        cases v with
        | ok n => rfl
        | error e =>
          cases d : V7PQ.diagnose j opened (calls.map PQ.Receipt.event) e <;> simp only [d] <;> rfl

private theorem emit_agrees (j : PQ.Job) (body : Option ByteArray) (calls : List PQ.Receipt)
    (verdict : Except PQ.VM.Failure Nat) (detail : Option Json) (kept : PQPrefix)
    (clean : kept.failure = none) (w : World) :
    Agrees (normalize b.legacy "legacy-provider" pqStepResult
      ((emit j (asState kept) (body,calls,verdict,detail)).run w))
      (retain V7PQ.maxBytes (NU8ParallelVM.pqError "limit") kept (pqRow j body calls detail verdict)) := by
  rcases kept with ⟨records,observations,used,failure⟩
  change failure = none at clean
  subst failure
  simp only [pqRow, row, retain_serial_bytes, NU8ParallelVM.pqSite,
    emit, asState]
  cases keep : NU8Framing.retain V7PQ.maxBytes used (V7PQ.render ⟨j,body,calls⟩ detail) with
  | none => intro result after ran; cases ran; rfl
  | some next =>
    cases verdict <;> intro result after ran <;> cases ran <;> rfl

private theorem drive_run (b id s j opened w) :
    (V7PQ.drive b id (PQ.header s j opened.body.data) (PQ.program j opened)).run w =
      drivePQ b id s j opened w := rfl

private theorem pqStep_agrees (fixed : Fixed b id original p a) (j : PQ.Job)
    (source : j ∈ PQ.jobs p.proposal) (kept : PQPrefix) (clean : kept.failure = none) (w : World) :
    Agrees (normalize b.legacy "legacy-provider" pqStepResult
      ((NU8PQWork.step b.pq id (session b p) j (asState kept)).run w))
      (retain V7PQ.maxBytes (NU8ParallelVM.pqError "limit") kept (a.pq j)) := by
  have leaf := fixed.pq j source w
  rw [step_factor, run_bind]
  unfold payload
  cases parsed : PQ.VM.parse j.script j.commitment with
  | error e =>
    simp only [parsed] at leaf
    rw [leaf]
    exact emit_agrees j none [] (.error e) (some (parseDetail e)) kept clean w
  | ok opened =>
    simp only [parsed] at leaf
    change (match drivePQ b.pq id (session b p) j opened w with
      | .ok result _ => a.pq j = pqDrivenOutcome j opened result
      | .error e w' => ∀ fault after, b.legacy.takeFailure w' = .ok fault after →
          a.pq j = .error (scriptFault "legacy-provider" e fault)) at leaf
    simp only [run_bind, drive_run]
    cases drive : drivePQ b.pq id (session b p) j opened w with
    | error err t =>
      simp only [drive] at leaf
      change Agrees (caught b.legacy "legacy-provider" err t) _
      apply caught_agrees
      intro fault after h
      rw [leaf fault after h]
      rfl
    | ok run t =>
      simp only [drive] at leaf
      rw [leaf]
      cases run with
      | error e => intro result after ran; cases ran; rfl
      | ok pair =>
        obtain ⟨calls,v⟩ := pair
        cases v with
        | ok n => exact emit_agrees j _ calls (.ok n) none kept clean t
        | error e =>
          simp only [pqDrivenOutcome]
          cases diagnosis : V7PQ.diagnose j opened (calls.map PQ.Receipt.event) e with
          | none => intro result after ran; cases ran; rfl
          | some d => exact emit_agrees j _ calls (.error e) (some d.json) kept clean t

private def pqAttempt (r : PQPrefix) : V7PQ.Attempt := ⟨r.records.toList,r.observations,r.failure⟩

private theorem pqYield_clean
    (step : retain V7PQ.maxBytes (NU8ParallelVM.pqError "limit") kept out = .ok (.yield next)) :
    next.failure = none := by
  cases out with
  | error e => cases step
  | ok r =>
    simp only [retain] at step
    cases debit : NU8Framing.debit V7PQ.maxBytes kept.used r.bytes with
    | none => simp [debit] at step
    | some used =>
      cases tag : r.failure with
      | none =>
        simp [debit, tag] at step
        rw [← step]
      | some e => simp [debit, tag] at step

private theorem pqIterate_agrees (fixed : Fixed b id original p a)
    (jobs : List PQ.Job) (source : ∀ j ∈ jobs, j ∈ PQ.jobs p.proposal)
    (kept : PQPrefix) (clean : kept.failure = none) (w : World) :
    Agrees (normalize b.legacy "legacy-provider" pqResult
        (NU8PQWork.finish ((NU8PQWork.iterate b.pq id (session b p) jobs (asState kept)).run w)))
      ((retainedPrefix V7PQ.maxBytes (NU8ParallelVM.pqError "limit") kept
        (jobs.map a.pq)).map pqAttempt) := by
  induction jobs generalizing kept w with
  | nil => intro result after ran; cases ran; rfl
  | cons j js ih =>
    have step := pqStep_agrees fixed j (source j List.mem_cons_self) kept clean w
    have tail : ∀ i ∈ js, i ∈ PQ.jobs p.proposal := fun i hi => source i (List.mem_cons_of_mem j hi)
    simp only [NU8PQWork.iterate, List.forIn_cons, run_bind, List.map_cons, retainedPrefix]
    cases raw : (NU8PQWork.step b.pq id (session b p) j (asState kept)).run w with
    | error err t =>
      rw [raw] at step
      intro result after ran
      change caught b.legacy "legacy-provider" err t = _ at ran
      cases read : b.legacy.takeFailure t with
      | error e w' => simp only [caught, read] at ran; cases ran
      | ok fault w' =>
        have observed := step (.error (scriptFault "legacy-provider" err fault)) w'
          (by simp only [normalize,caught,read])
        simp only [caught,read] at ran
        cases ran
        rw [← observed]
        rfl
    | ok run t =>
      rw [raw] at step
      cases run with
      | error e =>
        have observed := step (pqStepResult (.error e)) t rfl
        rw [← observed]
        intro result after ran
        cases ran
        rfl
      | ok decision =>
        have observed := step (pqStepResult (.ok decision)) t rfl
        rw [← observed]
        cases decision with
        | done st => intro result after ran; cases ran; rfl
        | yield st =>
          have next := pqYield_clean (show
              retain V7PQ.maxBytes (NU8ParallelVM.pqError "limit") kept (a.pq j) =
                .ok (.yield (asPrefix st)) from observed.symm)
          obtain ⟨records,observations,used,failure⟩ := st
          exact ih tail _ next t

private theorem pq_agrees (fixed : Fixed b id original p a) (w : World) :
    Agrees (normalize b.legacy "legacy-provider" pqResult
      ((V7PQ.collect b.pq id (session b p) p.proposal).run w))
      (pqPrefix ((PQ.jobs p.proposal).map a.pq)) := by
  rw [NU8PQWork.collect_factor]
  exact pqIterate_agrees fixed _ (fun _ h => h) {} rfl w

private def modernError : NU8PolicyProviders.CollectFailure → CollectFailure
  | .operational e => .operational e
  | .provider e => .provider e

private def modernResult : Out (Except NU8PolicyProviders.CollectFailure α) →
    Out (Except CollectFailure α)
  | .error e w => .error e w
  | .ok r w => .ok (r.mapError modernError) w

private def forward (out : Out (Except CollectFailure α))
    (next : α → World → Out (Except CollectFailure β)) : Out (Except CollectFailure β) :=
  match out with
  | .error e w => .error e w
  | .ok (.error e) w => .ok (.error e) w
  | .ok (.ok r) w => next r w

private def afterReset (b : ScriptBackend.Backend) (w : World)
    (next : World → Out (Except CollectFailure α)) : Out (Except CollectFailure α) :=
  match b.takeFailure w with
  | .error e w' => .error e w'
  | .ok _ w' => next w'

private def observedLegacy (b : NU8PolicyProviders.Backends) (id : String) (p : Policy.Prepared)
    (w : World) : Out (Except CollectFailure V7LegacyProbe.Attempt) :=
  normalize b.legacy "legacy-provider" legacyResult
    (V7LegacyProbe.collect b.legacy id p.request.parameters.job p.proposal w)

private def observedPQ (b : NU8PolicyProviders.Backends) (id : String) (p : Policy.Prepared)
    (w : World) : Out (Except CollectFailure V7PQ.Attempt) :=
  normalize b.legacy "legacy-provider" pqResult ((V7PQ.collect b.pq id (session b p) p.proposal).run w)

private def observedOld (b : NU8PolicyProviders.Backends) (original : Json) (p : Policy.Prepared)
    (cap : Nat) (w : World) : Out (Except CollectFailure OldScript.Transcript) :=
  normalize b.legacy "old-script-provider" oldResult (NU8OldScript.collect b.legacy original p cap w)

private def modernFinish (b : NU8PolicyProviders.Backends) (p : Policy.Prepared)
    (l : V7LegacyProbe.Attempt) (q : V7PQ.Attempt) : NU8PolicyProviders.Collected :=
  ⟨⟨Legacy.binding p.flight.context.profile p.request,l.records⟩,⟨session b p,q.records⟩,l,q⟩

private def oldFinish (b : NU8PolicyProviders.Backends) (id : String) (original : Json)
    (m : NU8PolicyProviders.Collected) (o : OldScript.Transcript) : Collected :=
  ⟨id,original,b.pq.identity,⟨m.legacy,m.pq⟩,o,m⟩

private theorem io_bind_apply (x : IO α) (next : α → IO β) (w : World) :
    (x >>= next) w = match x w with
    | .error e v => .error e v
    | .ok r v => next r v := by
  change EST.bind x next w = _
  unfold EST.bind
  cases x w <;> rfl

private theorem io_pure_apply (x : α) (w : World) : (pure x : IO α) w = .ok x w := rfl

private theorem io_catch_apply (x : IO α) (handle : IO.Error → IO α) (w : World) :
    (tryCatch x handle) w = match x w with
    | .error e v => handle e v
    | .ok r v => .ok r v := by
  change EST.tryCatch x handle w = _
  unfold EST.tryCatch
  cases x w <;> rfl

private theorem modern_factor (b : NU8PolicyProviders.Backends) (id : String) (p : Policy.Prepared)
    (w : World) :
    modernResult (NU8PolicyProviders.collect b id p.flight.context.profile p.request p.proposal w) =
      afterReset b.legacy w fun v =>
        forward (observedLegacy b id p v) fun l t =>
          forward (observedPQ b id p t) fun q u => .ok (.ok (modernFinish b p l q)) u := by
  unfold NU8PolicyProviders.collect afterReset
  simp only [io_bind_apply]
  cases reset : b.legacy.takeFailure w with
  | error e t => rfl
  | ok _ v =>
    simp only [io_bind_apply, io_catch_apply, observedLegacy, normalize]
    cases legacy : V7LegacyProbe.collect b.legacy id p.request.parameters.job p.proposal v with
    | error e t =>
      simp only [caught, forward]
      cases read : b.legacy.takeFailure t with
      | error e u => rfl
      | ok f u =>
        cases f with
        | none => rfl
        | some f =>
          cases h : NU8PolicyProviders.scriptFailure f <;> simp [scriptFault, h] <;> rfl
    | ok l t =>
      simp only [forward]
      cases l with
      | none => rfl
      | some l =>
        simp only [legacyResult, observedPQ, normalize, session, io_bind_apply]
        cases pq : (V7PQ.collect b.pq id
            ⟨Legacy.binding p.flight.context.profile p.request,b.pq.identity⟩ p.proposal).run t with
        | error e u =>
          simp only [caught]
          cases read : b.legacy.takeFailure u with
          | error e z => rfl
          | ok f z =>
            cases f with
            | none => rfl
            | some f =>
              cases h : NU8PolicyProviders.scriptFailure f <;> simp [scriptFault, h] <;> rfl
        | ok q u =>
          cases q with
          | ok q => rfl
          | error e =>
            by_cases hlimit : e = "limit"
            · subst e; rfl
            by_cases htimeout : e = "timeout"
            · subst e; rfl
            by_cases hcapability : e = "capability"
            · subst e; rfl
            simp only
            change (.ok (.error (.provider e)) u : Out (Except CollectFailure NU8PolicyProviders.Collected)) =
              .ok (.error (NU8ParallelVM.pqError e)) u
            unfold NU8ParallelVM.pqError
            split <;> first | rfl | contradiction

private theorem transparent_factor (b : NU8PolicyProviders.Backends) (id : String) (original : Json)
    (p : Policy.Prepared) (cap : Nat) (w : World) :
    NU8Transparent.collect b id original p cap w =
      forward (modernResult (NU8PolicyProviders.collect b id p.flight.context.profile p.request p.proposal w))
        fun m v => afterReset b.legacy v fun t =>
          forward (observedOld b original p cap t) fun o u => .ok (.ok (oldFinish b id original m o)) u := by
  unfold NU8Transparent.collect
  simp only [io_bind_apply]
  cases modern : NU8PolicyProviders.collect b id p.flight.context.profile p.request p.proposal w with
  | error e v => rfl
  | ok r v =>
    cases r with
    | error e => cases e <;> rfl
    | ok m =>
      simp only [io_bind_apply, io_pure_apply, forward, modernResult, Except.mapError, afterReset]
      cases reset : b.legacy.takeFailure v with
      | error e t => rfl
      | ok _ t =>
        simp only [io_bind_apply, io_catch_apply, observedOld, normalize]
        cases old : NU8OldScript.collect b.legacy original p cap t with
        | error e u =>
          simp only [caught]
          cases read : b.legacy.takeFailure u with
          | error e z => rfl
          | ok f z =>
            cases f with
            | none => rfl
            | some f =>
              cases h : NU8PolicyProviders.scriptFailure f <;> simp [scriptFault, h] <;> rfl
        | ok o u =>
          cases o with
          | error e => cases e <;> rfl
          | ok o => rfl

private theorem afterReset_agrees {next : World → Out (Except CollectFailure α)}
    (agrees : ∀ v, Agrees (next v) expected) :
    Agrees (afterReset backend w next) expected := by
  intro r t ran
  unfold afterReset at ran
  split at ran
  · cases ran
  · exact agrees _ r t ran

private theorem forward_agrees {next : α → World → Out (Except CollectFailure β)}
    (agrees : Agrees out expected) (rest : ∀ x w, Agrees (next x w) (interpretNext x)) :
    Agrees (forward out next) (expected >>= interpretNext) := by
  intro r w ran
  cases h : out with
  | error e t => simp only [forward, h] at ran; cases ran
  | ok o t =>
    have got := agrees o t h
    cases o with
    | error e => simp only [forward, h] at ran; cases ran; rw [← got]; rfl
    | ok a =>
      rw [← got]
      exact rest a t r w (by simpa only [forward, h] using ran)

private def modernModel (b : NU8PolicyProviders.Backends) (p : Policy.Prepared) (a : Leaves) :
    Except CollectFailure NU8PolicyProviders.Collected := do
  let l ← legacyPrefix ((Legacy.jobs p.proposal).map a.legacy)
  let q ← pqPrefix ((PQ.jobs p.proposal).map a.pq)
  return modernFinish b p l q

private def oldModel (p : Policy.Prepared) (cap : Nat) (a : Leaves) :
    Except CollectFailure OldScript.Transcript := do
  let jobs ← (OldScript.plan p).mapError .oldPlan
  oldPrefix (Legacy.binding p.flight.context.profile p.request) cap (jobs.map a.old)

private theorem modern_agrees (fixed : Fixed b id original p a) (w : World) :
    Agrees (modernResult (NU8PolicyProviders.collect b id p.flight.context.profile p.request p.proposal w))
      (modernModel b p a) := by
  rw [modern_factor]
  apply afterReset_agrees
  intro v
  apply forward_agrees (legacy_agrees fixed v)
  intro l t
  apply forward_agrees (pq_agrees fixed t)
  intro q u result after ran
  cases ran
  rfl

private theorem collects_agree (fixed : Fixed b id original p a) (cap : Nat) (w : World) :
    Agrees (NU8Transparent.collect b id original p cap w) (do
      let m ← modernModel b p a
      let o ← oldModel p cap a
      return oldFinish b id original m o) := by
  rw [transparent_factor]
  apply forward_agrees (modern_agrees fixed w)
  intro m v
  apply afterReset_agrees
  intro t
  apply forward_agrees (old_agrees fixed cap t)
  intro o u result after ran
  cases ran
  rfl

/-- An actual serial invocation (including a returned collection error) has
exactly the same retained input prefixes as the fixed-input interpretation.
No premise fixes the family inventory, byte debit, or stopping point. -/
theorem serial (fixed : Fixed b id original p a)
    (ran : NU8Transparent.collect b id original p cap s = .ok result t) :
    (result.map fun x => (x.answers,x.old)) = interpret p b.pq.identity cap a := by
  rw [collects_agree fixed cap s result t ran]
  unfold modernModel oldModel interpret
  cases legacyPrefix ((Legacy.jobs p.proposal).map a.legacy) with
  | error e => rfl
  | ok l =>
    cases pqPrefix ((PQ.jobs p.proposal).map a.pq) with
    | error e => rfl
    | ok q =>
      cases OldScript.plan p with
      | error e => rfl
      | ok js =>
        simp only [bind, Except.bind, Except.mapError]
        cases oldPrefix (Legacy.binding p.flight.context.profile p.request) cap (js.map a.old) <;> rfl

end Zcash.Runtime.NU8ParallelSerial
