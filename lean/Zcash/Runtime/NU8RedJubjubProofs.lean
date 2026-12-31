module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8RedJubjub
import all Zcash.Experimental.NU8.Acceptance.RedJubjub.Check
public import Zcash.Runtime.NU8RedJubjub
public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Coverage
import all Zcash.Experimental.NU8.Acceptance.RedJubjub.Plan
import all Zcash.Experimental.NU8.Acceptance.RedPallas.Check
import all Zcash.Experimental.NU8.Authorization.Shielded.Pallas.Plan
public import Zcash.Experimental.NU8.Acceptance.RedPallas.Trace

public section
namespace Zcash.Runtime.NU8RedJubjub
open Zcash.Experimental.NU8 Acceptance

private theorem entered {x : IO α} {f : α → IO β} {s b t} (ok : (x >>= f) s = .ok b t) :
    ∃ a w, x s = .ok a w ∧ f a w = .ok b t := by
  change EST.bind x f s = _ at ok
  cases h : x s with
  | error => simp [EST.bind,h] at ok
  | ok a w => exact ⟨a,w,rfl,by simpa only [EST.bind,h] using ok⟩

/-- The actual serial and parallel canonical join share this primitive
comparison. A returned Sapling success has written exactly the independent
local per-site results, before recovery or any publication can occur. The
observer has no output into the checked decision. -/
theorem checked_success {observe i j e s t} (pool : MixedShielded.Job.pool j = .sapling)
    (ok : check observe i j e s = .ok (.ok ()) t) :
    RedJubjub.Checked i j e ∧ ∃ (w : RedJubjub.Wire) (x : RedJubjub.Inputs w), ∃ u,
      RedJubjub.prepare j = .ok (some ⟨w,x⟩) ∧ RedJubjub.CheckedInputs i j e x ∧
      observe.sapling (RedJubjub.observations i j x.steps) s = .ok () u := by
  simp only [check,pool,bne_self_eq_false,Bool.false_eq_true,ite_false] at ok
  obtain ⟨⟨⟩,u,written,ret⟩ := entered ok
  have passed : (RedJubjub.checkJob i j e).result = .ok () := by
    change EST.Out.ok ((RedJubjub.checkJob i j e).result.mapError code) u = _ at ret
    cases hx : (RedJubjub.checkJob i j e).result with
    | error f => simp [hx,Except.mapError] at ret
    | ok z => cases z; rfl
  have checked := RedJubjub.checkJob_sound passed
  obtain ⟨w,x,built,localFacts⟩ := checked.sapling pool
  refine ⟨checked,w,x,u,built,localFacts,?_⟩
  simpa only [RedJubjub.checkJob,built,localFacts.observed] using written

private theorem passed {r : RedJubjub.Report} (h : r.result.mapError code = .ok ()) : r.result = .ok () := by
  cases h₁ : r.result with
  | error f => simp [h₁,Except.mapError] at h
  | ok x => cases x; rfl

private theorem skipped {j : MixedShielded.Job} (h : j.pool ≠ .sapling) :
    RedJubjub.prepare j = .ok none := by
  cases j with
  | old r pool =>
    cases pool <;> first | contradiction | rfl
  | modern j =>
    cases hb : j.bundle with
    | sapling b => exact False.elim (h (by simp [MixedShielded.Job.pool,hb]))
    | protocol p => simp [RedJubjub.prepare,RedJubjub.wire,hb,bind,Except.bind,pure,Except.pure]

private theorem checkedAction {observe i j e s t log}
    (ok : check observe i j e s = .ok (.ok ()) t)
    (pool : j.pool ≠ .sapling) (enabled : observe.action = some log) :
    RedPallas.Checked i j e := by
  have action : (j.pool != .sapling) = true := by simpa using pool
  simp only [check,action,enabled,↓reduceIte] at ok
  obtain ⟨⟨⟩,_,_,ret⟩ := entered ok
  apply RedPallas.checkJob_sound
  have h := (EST.Out.ok.inj ret).1
  cases result : (RedPallas.checkJob i j e).result with
  | error f => simp [result,Except.mapError] at h
  | ok x => cases x; rfl

-- The RedPallas interface has no signature operation on a Sapling job.
-- Its association comes from the ordinary shielded finish, not from a
-- fictitious invocation of the Action observer.
private theorem saplingPallas {i j e} (pool : j.pool = .sapling)
    (associated : MixedShielded.association j e = true)
    (accepted : e.receipts.all Authorization.Shielded.Receipt.accepted = true) :
    RedPallas.Checked i j e := by
  apply RedPallas.checkJob_sound
  cases j with
  | old r q =>
    cases q <;> try contradiction
    simp [RedPallas.checkJob,RedPallas.supported,Pallas.prepareJob,Pallas.PreparedJob.check,
      MixedShielded.Job.pool,associated,accepted]
  | modern j =>
    obtain ⟨cut,tag,ordinal,txid,auth,bundle⟩ := j
    cases bundle with
    | sapling b =>
      simp [RedPallas.checkJob,RedPallas.supported,Pallas.prepareJob,Pallas.PreparedJob.check,
        MixedShielded.Job.pool,associated,accepted]
    | protocol b =>
      cases h : b.pool <;> simp [MixedShielded.Job.pool,h] at pool

/-- Every successful turn has consumed its genuine typed reply and made the
local decision. Sapling observation effects are produced by this invocation of
`check`, not reconstructed from the accepted native bits. -/
structure Turn (observe : Observers) (i : Nat) (j : MixedShielded.Job) (e : MixedShielded.Evidence) : Prop where
  returned : ∃ s t, check observe i j e s = .ok (.ok ()) t
  passed : (RedJubjub.checkJob i j e).result = .ok ()
  wrote : j.pool = .sapling → ∃ s t,
    observe.sapling (RedJubjub.checkJob i j e).observations s = .ok () t

/-- An enabled observer exposes the local Action verdict from this very turn. -/
theorem Turn.action_checked {observe i j e} (h : Turn observe i j e)
    (enabled : observe.action.isSome = true) (pool : j.pool ≠ .sapling) :
    RedPallas.Checked i j e := by
  obtain ⟨_,_,ran⟩ := h.returned
  cases ob : observe.action with
  | none => simp [ob] at enabled
  | some log => exact checkedAction ran pool ob

private theorem Turn.redPallas_checked {observe i j e} (h : Turn observe i j e)
    (enabled : observe.action.isSome = true) (associated : MixedShielded.association j e = true) :
    RedPallas.Checked i j e := by
  by_cases pool : j.pool = .sapling
  · exact saplingPallas pool associated (RedJubjub.checkJob_sound h.passed).native
  · exact h.action_checked enabled pool

private theorem turn {observe i j e s t} (ok : check observe i j e s = .ok (.ok ()) t) :
    Turn observe i j e := by
  by_cases pool : j.pool = .sapling
  · have h := ok
    simp only [check,pool,bne_self_eq_false,Bool.false_eq_true,ite_false] at h
    obtain ⟨⟨⟩,u,wrote,ret⟩ := entered h
    exact ⟨⟨s,t,ok⟩,passed (EST.Out.ok.inj ret).1,fun _ => ⟨s,u,wrote⟩⟩
  cases ob : observe.action with
  | none =>
    have action : (j.pool != .sapling) = true := by simpa using pool
    have h := ok
    simp only [check,action,ob,↓reduceIte] at h
    obtain ⟨⟨⟩,_,_,ret⟩ := entered h
    exact ⟨⟨s,t,ok⟩,passed (EST.Out.ok.inj ret).1,fun h => False.elim (pool h)⟩
  | some log =>
    have inspected := checkedAction ok pool ob
    exact ⟨⟨s,t,ok⟩,by simp [RedJubjub.checkJob,skipped pool,RedJubjub.unrelated,
      inspected.associated,inspected.accepted],fun h => False.elim (pool h)⟩

/-- Position-preserving effect evidence of the reached prefix. A proof of one
arbitrary local invocation cannot construct this list for a successful run. -/
inductive Writes (observe : Observers) :
    Nat → List MixedShielded.Job → List MixedShielded.Evidence → List RedJubjub.Observation → Prop
  | nil : Writes observe i [] [] []
  | cons : Turn observe i j e → Writes observe (i+1) js es tail →
    Writes observe i (j :: js) (e :: es) ((RedJubjub.checkJob i j e).observations ++ tail)

theorem Writes.scan {observe i js es log} (h : Writes observe i js es log) :
    RedJubjub.scan i js es = ⟨.ok (),log⟩ := by
  induction h with
  | nil => rfl
  | cons first _ ih => simp [RedJubjub.scan,RedJubjub.Report.before,first.passed,ih]

/-- Index the actual turn by its position, even when jobs or replies repeat. -/
theorem Writes.turn_at {observe start js es log} (h : Writes observe start js es log)
    {i : Nat} {j : MixedShielded.Job} {e : MixedShielded.Evidence}
    (job : js[i]? = some j) (answer : es[i]? = some e) : Turn observe (start + i) j e := by
  induction h generalizing i j e with
  | nil => simp at job
  | cons first _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at job answer
      subst j e
      exact first
    | succ i =>
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1 i] using ih (i := i) job answer

private theorem join_success {limits native observe trace i used rows parallel jobs s es rs t}
    (ok : join limits native observe trace i used rows parallel jobs s = .ok (.ok (es,rs)) t) :
    ∃ log, Writes observe i (jobs.map Prod.fst) es log := by
  induction jobs generalizing i used rows parallel s es rs t with
  | nil =>
    rw [join] at ok
    split at ok
    · obtain ⟨⟨⟩,_,_,ret⟩ := entered ok
      cases ret
      exact ⟨[],.nil⟩
    · cases ok
  | cons job jobs ih =>
    obtain ⟨j,emit⟩ := job
    rw [join] at ok
    dsimp only at ok
    obtain ⟨packet,u,_,next⟩ := entered ok
    rcases packet with _ | ⟨r,rest⟩
    · cases next
    dsimp only at next
    cases spent : debit limits used r with
    | none => simp only [spent] at next; cases next
    | some bytes =>
      simp only [spent] at next
      generalize frame (emit ()) r rows = result at next
      obtain ⟨cells,decoded⟩ := result
      cases decoded with
      | error f =>
        obtain ⟨⟨⟩,_,_,ret⟩ := entered next
        cases ret
      | ok e =>
        obtain ⟨checked,v,called,resume⟩ := entered next
        cases checked with
        | error f =>
          obtain ⟨⟨⟩,_,_,ret⟩ := entered resume
          cases ret
        | ok value =>
          cases value
          obtain ⟨later,w,got,ret⟩ := entered resume
          cases later with
          | error f => cases ret
          | ok tail =>
            obtain ⟨ls,frames⟩ := tail
            cases ret
            obtain ⟨log,trace⟩ := ih got
            exact ⟨_,.cons (turn called) trace⟩

private theorem send_jobs {session p limits}
    {zs : List (MixedShielded.Job × Nat)} {sent : List NU8ParallelWire.LazySend}
    (h : zs.mapM (sendJob session p limits) = .ok sent) :
    sent.map Prod.fst = zs.map Prod.fst := by
  induction zs generalizing sent with
  | nil => cases h; rfl
  | cons head rest ih =>
    obtain ⟨j,i⟩ := head
    cases req : sendJob session p limits (j,i) with
    | error f => simp [List.mapM_cons,req,bind,Except.bind] at h
    | ok q =>
      have owner : q.1 = j := by
        unfold sendJob at req
        cases hv : prepareRequest session p limits i j with
        | error f => simp [hv,Except.map] at req
        | ok val => simp [hv,Except.map] at req; cases req; rfl
      simp only [List.mapM_cons,req,bind,Except.bind] at h
      cases tail : rest.mapM (sendJob session p limits) with
      | error f => simp [tail] at h
      | ok more =>
        simp only [tail,pure,Except.pure] at h
        cases h
        simp [owner,ih tail]

/-- Success through either real collector implies the exact source-ordered
observation spine and concrete gate, on the returned evidence itself. -/
theorem collected {session pool observe limits native p trace s es rows t}
    (ok : run session pool observe limits native p trace s = .ok (.ok (es,rows)) t) :
    ∃ log, Writes observe 0 (MixedShielded.jobs p) es log ∧
      RedJubjub.inspect p es = ⟨.ok (),log⟩ := by
  cases encoded : (MixedShielded.jobs p).zipIdx.mapM (sendJob session p limits) with
  | error f => simp only [run,encoded] at ok; cases ok
  | ok sent =>
    have haveJobs : sent.map Prod.fst = MixedShielded.jobs p := by simpa using send_jobs encoded
    by_cases cap : NU8ParallelWire.admitFrom limits.requestBytes
        (some ∘ NU8ParallelWire.LazySend.packet) sent = true
    · simp only [run,encoded,cap,Bool.not_true,Bool.false_eq_true,ite_false] at ok
      have collected : ∃ log, Writes observe 0 (sent.map Prod.fst) es log := by
        cases pool with
        | none => exact join_success ok
        | some pool =>
          rcases NU8ParallelWire.withSpool_returned ok with denied | ⟨_,_,_,_,ok⟩
          · cases denied
          obtain ⟨⟨⟩,_,_,ok⟩ := entered ok
          obtain ⟨⟨⟩,_,_,ok⟩ := entered ok
          obtain ⟨out,_,_,ok⟩ := entered ok
          obtain ⟨⟨⟩,_,_,ok⟩ := entered ok
          cases out with
          | error _ => cases ok
          | ok _ => exact join_success ok
      rw [haveJobs] at collected
      obtain ⟨log,writes⟩ := collected
      exact ⟨log,writes,writes.scan⟩
    · simp only [run,encoded,Bool.not_eq_true',cap,↓reduceIte] at ok
      cases ok

end Zcash.Runtime.NU8RedJubjub
