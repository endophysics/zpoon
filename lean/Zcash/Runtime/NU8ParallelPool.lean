module

public import Lean.Data.Json
public import Zcash.Experimental.NU8.Parallel.Plan
public import Zcash.Runtime.NU8ParallelDispatch
import all Init.System.IO
import all Init.System.ST

public section

namespace Zcash.Runtime.NU8ParallelPool
open Lean Zcash.Experimental.NU8

def options : List String → Except String (Option Nat × List String)
  | "--parallel" :: n :: rest => do
    let some k := n.toNat? | throw "expected worker count"
    unless 1 ≤ k && k ≤ 8 do throw "expected 1..8 workers"
    return (some k,rest)
  | args => .ok (none,args)

/-- Only the dispatching thread writes these observations. No worker gets
any of the controller's references or a state installation capability. -/
structure Pool where private mk ::
  plan : Parallel.Plan
  started : Nat
  tasks : IO.Ref (Array Json)
  stages : IO.Ref (Array Json)

def create (plan : Parallel.Plan) : IO Pool := do
  unless 1 ≤ plan.owner.limits.workers && plan.owner.limits.workers ≤ 8 do
    throw (IO.userError "parallel capacity")
  return ⟨plan,← IO.monoNanosNow,← IO.mkRef #[],← IO.mkRef #[]⟩

def Pool.mark (p : Pool) (name : String) : IO Unit := do
  let now ← IO.monoNanosNow
  p.stages.modify (·.push (.arr #[.str name,toJson now]))

def Pool.report (p : Pool) : IO Json := do
  let o := p.plan.owner
  return .mkObj [("session",toJson o.session),("generation",toJson o.generation),
    ("workers",toJson o.limits.workers),("startedNs",toJson p.started),("finishedNs",toJson (← IO.monoNanosNow)),
    ("tasks",.arr (← p.tasks.get)),("stages",.arr (← p.stages.get))]

structure Entry (α : Type) where
  value : α
  status : String
  observation : Json
  operations : Nat
  requestBytes : Nat := 0
  responseBytes : Nat := 0
  retainedBytes : Nat := 0
  stop : Bool := false
  localDiagnosticBytes : Option Nat := none

structure Receipt (β : Type) where
  start : Nat
  finish : Nat
  reply : Except IO.Error (Entry β)

/-- A private, single-assignment capability, not a lookup by hash or by
worker-supplied ordinal. Equal jobs at adjacent sites have different handle
types. The native transcript must still pass the original echo checks. -/
private structure Handle (p : Pool) (family : String) (slot : Nat) (job : α) (β : Type) where
  sent : Nat
  task : Task (Receipt β)

private def perform (work : α → IO (Entry β)) (job : α) : BaseIO (Receipt β) := do
  let start ← IO.monoNanosNow
  let reply ← (work job).toBaseIO
  return ⟨start,← IO.monoNanosNow,reply⟩

private def launch (p : Pool) (family : String) (work : α → IO (Entry β))
    (slot : Nat) (job : α) : BaseIO (Handle p family slot job β) := do
  let sent ← IO.monoNanosNow
  let handle ← BaseIO.asTask (perform work job) (prio := .dedicated)
  return ⟨sent,handle⟩

/-- The offending record belongs to the logical prefix. The unchanged
family reducer, not the scheduler, reports its provider/limit/VM outcome. -/
structure Cut (β : Type) where
  values : List β := []
  bytes : Nat := 0
  closed : Bool := false
  raised : Bool := false

@[expose] def push (cap : Nat) (s : Cut β) (e : Except IO.Error (Entry β)) : Cut β :=
  if s.closed then s else
  match e with
  | .error _ => {s with closed := true, raised := true}
  | .ok r => {s with
      values := r.value :: s.values
      bytes := s.bytes + r.retainedBytes
      closed := r.stop || decide (cap ≠ 0 ∧ s.bytes + r.retainedBytes > cap)}

theorem retired (cap : Nat) (s : Cut β) (h : s.closed = true) (tail : List (Except IO.Error (Entry β))) :
    tail.foldl (push cap) s = s := by
  induction tail with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldl_cons,show ∀ e, push cap s e = s from fun e => by simp [push,h],ih]

/-- Splitting at any wave boundary leaves the semantic prefix unchanged,
including a refusal on the last record or inside the first wave. -/
theorem wave (cap : Nat) (s : Cut β) (xs ys : List (Except IO.Error (Entry β))) :
    (xs ++ ys).foldl (push cap) s =
      let first := xs.foldl (push cap) s
      if first.closed then first else ys.foldl (push cap) first := by
  rw [List.foldl_append]
  dsimp only
  split
  · exact retired _ _ (by assumption) _
  · rfl

private def observe (p : Pool) (family : String) (slot sent : Nat)
    (r : Receipt β) (site : Nat × Nat) (speculative : Bool) : BaseIO Unit := do
  let e := r.reply.toOption
  let joined ← IO.monoNanosNow
  let fields := [("family",Json.str family),("slot",toJson slot),("occurrence",toJson site.1),
    ("input",toJson site.2),("dispatchNs",toJson sent),("startNs",toJson r.start),
    ("endNs",toJson r.finish),("joinNs",toJson joined),("speculative",toJson speculative),
    ("status",.str ((e.map (·.status)).getD "worker-error")),("operations",toJson ((e.map (·.operations)).getD 0)),
    ("requestBytes",toJson ((e.map (·.requestBytes)).getD 0)),("responseBytes",toJson ((e.map (·.responseBytes)).getD 0)),
    ("retainedBytes",toJson ((e.map (·.retainedBytes)).getD 0)),
    ("extra",if speculative then (e.map (·.observation)).getD .null else .null)]
  let fields := match e.bind (·.localDiagnosticBytes) with
    | none => fields
    | some size => ("localDiagnosticBytes",toJson size) :: fields
  p.tasks.modify (·.push (Json.mkObj fields))

open NU8ParallelDispatch (Driver Executed Summary World)

def driver (pool : Pool) (family : String) (site : α → Nat × Nat)
    (work : α → IO (Entry β)) (capacity : Nat) : Driver α (Receipt β) (Cut β) where
  Handle := fun slot job => Handle pool family slot job β
  launch := launch pool family work
  wait := fun h => IO.wait h.task
  observe := fun {slot job} h r speculative => observe pool family slot h.sent r (site job) speculative
  push := fun c r => push capacity c r.reply
  closed := Cut.closed

private def finish (cut : Cut β) : Except String (List β) :=
  if cut.raised then .error "parallel worker" else .ok cut.values.reverse

/-- Zero pending-work queue: issue one wave of borrowed immutable jobs and
join every slot, even after errors. A raised worker error is a joined value. -/
def run (pool : Pool) (family : String) (jobs : List α) (site : α → Nat × Nat)
    (work : α → IO (Entry β)) (capacity : Nat := 16 * 1024 * 1024) : IO (Except String (List β)) :=
  match pool.plan.owner.limits.workers with
  | 0 => pure (.ok []) -- `create` forbids zero width.
  | extra + 1 => do
    let cut ← NU8ParallelDispatch.run (driver pool family site work capacity) extra 0 jobs {}
    return finish cut

/-- The runtime boundary is one dedicated launch and one wait on the returned
handle. No progress, work validity, scheduler enumeration, reducer outcome or
collector equality is assumed. The actual work runs on its own world token. -/
structure Handles : Prop where
  returned {γ : Type} {task : BaseIO γ} {s h t u val v}
      (sent : BaseIO.asTask task (prio := .dedicated) s = ⟨h,t⟩)
      (got : IO.wait h u = ⟨val,v⟩) :
      ∃ before after, task before = ⟨val,after⟩

@[expose] def Emitted (work : α → IO (Entry β)) (job : α) (row : Except IO.Error (Entry β)) : Prop :=
  ∃ before after, (work job).toBaseIO before = ⟨row,after⟩

variable {α β : Type} {pool : Pool} {family : String} {jobs : List α} {site : α → Nat × Nat}
    {work : α → IO (Entry β)} {cap : Nat} {out : Except String (List β)} {s t : World}

/-- Both successful and raised worker outcomes have an actual IO equation.
A raised outcome need not carry its worker's partial transcript. -/
theorem emitted_world {job : α} {row} (h : Emitted work job row) :
    ∃ before after, work job before = (match row with
      | .ok e => .ok e after
      | .error err => .error err after) := by
  obtain ⟨before,after,observed⟩ := h
  cases actual : work job before <;>
    simp only [EIO.toBaseIO,actual,ST.Out.mk.injEq] at observed <;>
    obtain ⟨rfl,rfl⟩ := observed <;> exact ⟨_,_,actual⟩

private theorem authenticated (handles : Handles) :
    NU8ParallelDispatch.Authentic (driver pool family site work cap) (fun j r => Emitted work j r.reply) := by
  intro f s u v t receipt sent got
  change ST.bind IO.monoNanosNow (fun n =>
    ST.bind (BaseIO.asTask (perform work f.job) (prio := .dedicated))
      (fun task => ST.pure (⟨n,task⟩ : Handle pool family f.slot f.job β))) s = _ at sent
  change IO.wait f.handle.task v = _ at got
  cases h : IO.monoNanosNow s with
  | mk n q =>
    cases a : BaseIO.asTask (perform work f.job) (prio := .dedicated) q with
    | mk task after =>
      simp only [ST.bind,ST.pure,h,a] at sent
      have same : (⟨n,task⟩ : Handle pool family f.slot f.job β) = f.handle :=
        congrArg ST.Out.val sent
      obtain ⟨before,after,ran⟩ := handles.returned a (by simpa only [← same] using got)
      change ST.bind IO.monoNanosNow (fun start =>
        ST.bind (work f.job).toBaseIO (fun reply =>
          ST.bind IO.monoNanosNow (fun finish => ST.pure (⟨start,finish,reply⟩ : Receipt β))))
        before = _ at ran
      cases opened : IO.monoNanosNow before with
      | mk start started =>
        cases worked : (work f.job).toBaseIO started with
        | mk reply done =>
          cases ended : IO.monoNanosNow done with
          | mk stop closed =>
            have exactRow : (⟨start,stop,reply⟩ : Receipt β) = receipt := by
              exact congrArg ST.Out.val (by
                simpa only [ST.bind,ST.pure,opened,worked,ended] using ran)
            exact ⟨started,done,by simpa only [← exactRow] using worked⟩

/-- The concrete controller ledger, with exact launch, wait and observation
worlds; this extraction itself needs no assumptions about task semantics. -/
theorem run_records (positive : 0 < pool.plan.owner.limits.workers)
    (ran : run pool family jobs site work cap s = .ok out t) :
    ∃ waves final, Executed (driver pool family site work cap) (pool.plan.owner.limits.workers - 1)
      0 jobs {} s waves final t ∧
        out = (if final.raised then .error "parallel worker" else .ok final.values.reverse) := by
  cases hw : pool.plan.owner.limits.workers with
  | zero => omega
  | succ n =>
    simp only [run,hw,Nat.add_sub_cancel] at ran ⊢
    let d := driver pool family site work cap
    let x := NU8ParallelDispatch.run d n 0 jobs {}
    change (match x s with | ⟨c,w⟩ => EST.Out.ok (finish c) w) = _ at ran
    cases took : x s with
    | mk final world =>
      rw [took] at ran
      cases ran
      obtain ⟨waves,record⟩ := NU8ParallelDispatch.run_records d n took
      exact ⟨waves,final,record,rfl⟩

/-- Source-ordered, physically joined replies. The fold ignores speculative
replies after the cut, but they are retained in `rows` for physical accounting. -/
structure Produced (pool : Pool) (family : String) (jobs : List α) (work : α → IO (Entry β))
    (cap : Nat) (out : Except String (List β)) (rows : List (Except IO.Error (Entry β))) : Prop where
  size : rows.length ≤ jobs.length
  drained : rows.length = jobs.length ∨ (rows.foldl (push cap) {}).closed = true
  result : out = (if (rows.foldl (push cap) {}).raised then .error "parallel worker"
    else .ok (rows.foldl (push cap) {}).values.reverse)
  slot : ∀ (i : Nat) r, rows[i]? = some r → ∃ j, jobs[i]? = some j ∧ Emitted work j r

/-- The same actual waves supply width/retirement/once-only evidence and the
per-source replies consumed by family reconstruction. -/
theorem run_with_ledger (handles : Handles) (positive : 0 < pool.plan.owner.limits.workers)
    (ran : run pool family jobs site work cap s = .ok out t) :
    ∃ waves final, Executed (driver pool family site work cap) (pool.plan.owner.limits.workers - 1)
        0 jobs {} s waves final t ∧
      Summary (driver pool family site work cap) pool.plan.owner.limits.workers
        0 jobs {} waves final (fun job r => Emitted work job r.reply) ∧
      Produced pool family jobs work cap out (waves.flatten.map (fun e => e.reply.reply)) := by
  obtain ⟨waves,final,record,answer⟩ := run_records positive ran
  have summary := record.summarize (authenticated handles)
  have widthEq : pool.plan.owner.limits.workers - 1 + 1 = pool.plan.owner.limits.workers := by omega
  rw [widthEq] at summary
  let rows := waves.flatten.map (fun e => e.reply.reply)
  have fold : final = rows.foldl (push cap) {} := by
    simpa only [rows,List.foldl_map,driver] using summary.fold
  obtain ⟨pending,source,drained⟩ := summary.source
  have len : jobs.length = rows.length + pending.length := by
    simpa only [rows,List.length_append,List.length_map] using congrArg List.length source
  refine ⟨waves,final,record,summary,⟨?_,?_,?_,?_⟩⟩
  · change rows.length ≤ jobs.length
    omega
  · rcases drained with empty | closed
    · simp [empty] at len
      exact .inl len.symm
    · exact .inr (fold ▸ closed)
  · simpa only [fold] using answer
  · intro i r hit
    have inRange : i < waves.flatten.length := by
      simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp hit).1
    let e := waves.flatten[i]
    have row : e.reply.reply = r := by
      simpa only [List.getElem?_map,List.getElem?_eq_getElem inRange,Option.map_some,Option.some.injEq]
        using hit
    refine ⟨e.job,?_,row ▸ summary.authentic e (List.getElem_mem inRange)⟩
    rw [source,List.getElem?_append_left (by simpa only [List.length_map] using inRange),List.getElem?_map,
      List.getElem?_eq_getElem inRange]
    rfl

theorem run_produces (handles : Handles) (positive : 0 < pool.plan.owner.limits.workers)
    (ran : run pool family jobs site work cap s = .ok out t) :
    ∃ rows, Produced pool family jobs work cap out rows := by
  obtain ⟨_,_,_,_,produced⟩ := run_with_ledger handles positive ran
  exact ⟨_,produced⟩

end Zcash.Runtime.NU8ParallelPool
