module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8ParallelPool
import all Zcash.Runtime.NU8RedJubjubProofs
import Zcash.Transaction.V7.Shielded.ReaderProofs
public import Zcash.Runtime.NU8RedJubjubProofs
public import Zcash.Runtime.NU8Acceptance

public section
namespace Zcash.Runtime.NU8RedJubjub

open Lean Zcash.Experimental.NU8 Acceptance
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

private abbrev World := ST.Internal.Void IO.RealWorld

private def Returns (x : IO α) (s : World) (P : α → Prop) : Prop :=
  ∀ a t, x s = .ok a t → P a

private theorem ret {v : α} {s : World} {P : α → Prop} (h : P v) : Returns (pure v) s P := by
  intro a t eq
  cases eq
  exact h

private theorem pureIO {v : α} {s : World} {f : α → IO β} {P : β → Prop}
    (k : Returns (f v) s P) : Returns (pure v >>= f) s P := k

private theorem bindIO {x : IO α} {s : World} {f : α → IO β} {P : β → Prop}
    (k : ∀ a t, Returns (f a) t P) : Returns (x >>= f) s P := by
  intro r t ok
  obtain ⟨a,u,_,next⟩ := entered ok
  exact k a u r t next

abbrev Bundles := NU8MixedShieldedWire.Limits → String → MixedShielded.Plan → IO.Ref (List Json) →
  IO (Except Failure (List MixedShielded.Evidence × List Json))

/-- The returned `Answers` refer to this actual successful invocation of the
selected shields engine, not another call with the same arguments. -/
def EnteredBundles (b : Bundles) (p : NU8Acceptance.Providers) (plan : MixedShielded.Plan)
    (result : Except Failure Answers) : Prop :=
  ∀ a, result = .ok a → ∃ limits ref s t rows,
    b limits p.shielded plan ref s = .ok (.ok (a.shielded,rows)) t

@[expose] def EnteredRecovery (collect : NU8ParallelWire.RecoveryCollector) (c : Economics.Candidate)
    (result : Except Failure Answers) : Prop :=
  ∀ a, result = .ok a → ∃ ref s t, collect c.job ref s = .ok (.ok a.recovery) t

private def Families (run : NU8Acceptance.Engines) (p : NU8Acceptance.Providers)
    (c : Economics.Candidate) (plan : MixedShielded.Plan) (result : Except Failure Answers) : Prop :=
  EnteredBundles run.bundles p plan result ∧ EnteredRecovery (run.recovery p.recoveryMode p.shielded) c result ∧
  ∀ a, result = .ok a → Transparent.scriptCheck p.scripts.legacy.script a.scripts a.old = true

private theorem failed {run p c plan e} : Families run p c plan (.error e) :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem script_guard {script p build answers old checked}
    (ran : (Transparent.checkLocal script p build answers old).mapError transparentError = .ok checked) :
    Transparent.scriptCheck script answers old = true := by
  unfold Transparent.checkLocal Transparent.guardResult at ran
  split at ran
  · split at ran <;> cases ran
  · split at ran <;> cases ran
  · split at ran
    · assumption
    · cases ran

private theorem reached {α : Type} {x : IO α} {f : α → IO β} {s : World} {P : β → Prop}
    (k : ∀ a t, (∃ u, x s = .ok a u) → Returns (f a) t P) : Returns (x >>= f) s P := by
  intro r t ok
  obtain ⟨a,u,io,rest⟩ := entered ok
  exact k a u ⟨u,io⟩ r t rest

/-- The production stages may report a transparent refusal, a bounded provider
failure or a recovery failure. A returned success necessarily used the exact
bundles returned by the one scheduled engine call in `collectWith`. -/
private theorem collectWith_reached {run : NU8Acceptance.Engines} {p session log c plan s result t}
    (ran : NU8Acceptance.collectWith run p session log c plan s = .ok result t) :
    Families run p c plan result := by
  revert result t
  change Returns (NU8Acceptance.collectWith run p session log c plan) s _
  unfold NU8Acceptance.collectWith NU8Acceptance.collectWithGate NU8Acceptance.withTransparent
  dsimp only
  split
  · rename_i coins decoded
    refine bindIO ?_; intro _ _ -- Record the typed coin document and scope.
    refine bindIO ?_; intro cap _
    refine bindIO ?_; intro a _
    cases a with
    | error e =>
      cases e
      case' oldResource => refine bindIO ?_; intro _ _
      all_goals exact ret failed
    | ok t =>
      dsimp only
      split
      case' isFalse => refine bindIO ?_; intro _ _
      all_goals
        refine bindIO ?_; intro _ _
        refine bindIO ?_; intro _ _
        split
        · exact ret failed
        rename_i charged gate
        have guarded := script_guard gate
        refine bindIO ?_; intro trace _
        refine bindIO ?_; intro limits _
        split
        case' isFalse => refine bindIO ?_; intro _ _
      all_goals
        refine reached ?_; intro bundle _ ranBundle
        refine bindIO ?_; intro rs _
        by_cases empty : rs.isEmpty = true <;> simp only [empty,↓reduceIte]
        case' neg => refine bindIO ?_; intro _ _
      all_goals
        cases bundle with
        | error f => exact ret failed
        | ok pair =>
          obtain ⟨es,rows⟩ := pair
          refine pureIO ?_
          by_cases empty : rows.isEmpty = true <;> simp only [empty,↓reduceIte]
          case' pos => refine bindIO ?_; intro _ _
          all_goals
            refine bindIO ?_; intro checked _
            cases checked with
            | error f => exact ret failed
            | ok u =>
              cases u
              refine bindIO (x := IO.mkRef ([] : List Json)) ?_; intro rec _
              refine reached ?_; intro values _ ranRecovery
              refine bindIO ?_; intro _ _
              refine bindIO ?_; intro _ _
              apply ret
              cases values with
              | error f => exact failed
              | ok replies =>
                refine ⟨?_,?_,?_⟩
                · intro ans ok
                  cases ok
                  obtain ⟨u,ran⟩ := ranBundle
                  exact ⟨limits,trace,_,u,rows,ran⟩
                · intro ans ok
                  cases ok
                  obtain ⟨u,ran⟩ := ranRecovery
                  exact ⟨rec,_,u,ran⟩
                · intro ans ok
                  cases ok
                  exact guarded
  · exact ret failed

/-- All collector engines, including both worker modes and local signatures,
reach the same source-checked local Script gate before returning `Answers`. -/
private theorem collectWith_script_checked {run : NU8Acceptance.Engines} {p session log c plan s a t}
    (ran : NU8Acceptance.collectWith run p session log c plan s = .ok (.ok a) t) :
    Transparent.scriptCheck p.scripts.legacy.script a.scripts a.old = true :=
  (collectWith_reached ran).2.2 _ rfl

/-- Strengthening discharged by the production concrete serial or bounded
parallel engine. No premise asserts local signature validity or presence. -/
@[expose] def CheckedAnswers (observe : Observers) (plan : MixedShielded.Plan) (a : Answers) : Prop :=
  ∃ rows, Writes observe 0 (MixedShielded.jobs plan) a.shielded rows ∧
    RedJubjub.inspect plan a.shielded = ⟨.ok (),rows⟩

/-- A non-Sapling job reached the local RedPallas gate when the observer was
enabled, regardless of which worker mode supplied the associated reply. -/
theorem CheckedAnswers.action_at {observe plan a} (h : CheckedAnswers observe plan a)
    (enabled : observe.action.isSome = true) {i : Nat} {j : MixedShielded.Job} {e : MixedShielded.Evidence}
    (job : (MixedShielded.jobs plan)[i]? = some j) (answer : a.shielded[i]? = some e)
    (pool : j.pool ≠ .sapling) : RedPallas.Checked i j e := by
  obtain ⟨_,writes,_⟩ := h
  simpa only [Nat.zero_add] using (writes.turn_at job answer).action_checked enabled pool

/-- Obtain per-job RedPallas evidence for the entire accepted mixed schedule.
For Sapling, which has no Action operations, use the association established by
that same validation's successful `authorize`. -/
theorem CheckedAnswers.redPallas_at {observe a build c w auth} (h : CheckedAnswers observe w.plan a)
    (enabled : observe.action.isSome = true) (authorized : authorize build c w a = .ok auth)
    {i : Nat} {j : MixedShielded.Job} {e : MixedShielded.Evidence}
    (job : (MixedShielded.jobs w.plan)[i]? = some j) (answer : a.shielded[i]? = some e) :
    RedPallas.Checked i j e := by
  simp only [authorize,authorizeWith,bind_ok,map_ok,pure_ok] at authorized
  obtain ⟨_,_,⟨⟩,finished,_,_,_⟩ := authorized
  obtain ⟨e',atReply,associated,_⟩ := (MixedShielded.finish_sound (p := w.plan) finished).at job
  rw [answer] at atReply
  cases atReply
  obtain ⟨_,writes,_⟩ := h
  simpa only [Nat.zero_add] using (writes.turn_at job answer).redPallas_checked enabled associated

private theorem native_returned {native limits command plan trace s out t}
    (ran : NU8Acceptance.nativeBundles native limits command plan trace s = .ok (.ok out) t) :
    native limits command plan trace s = .ok (.ok out) t := by
  unfold NU8Acceptance.nativeBundles at ran
  obtain ⟨r,u,captured,finished⟩ := entered ran
  cases r with
  | error => cases finished
  | ok pair => cases finished; exact captured

private theorem serial_answers {p session log c plan observe s a t}
    (ran : NU8Acceptance.collectComparison session observe p session log c plan s = .ok (.ok a) t) :
    CheckedAnswers observe plan a := by
  obtain ⟨_,_,_,_,_,actual⟩ := (collectWith_reached ran).1 a rfl
  exact collected (session := session) (pool := none) (observe := observe) (native_returned actual)

private theorem after_cleanup {x : IO α} {cleanup : IO Unit} {s out t}
    (h : tryFinally x cleanup s = .ok out t) : ∃ w, x s = .ok out w ∧ cleanup w = .ok () t := by
  change EST.bind (tryFinally' x (fun _ => cleanup)) (EST.pure ∘ Prod.fst) s = _ at h
  simp only [EST.bind,tryFinally',Function.comp_apply,EST.pure] at h
  cases hx : x s with
  | error e w => cases hc : cleanup w <;> simp only [hx,hc] at h <;> cases h
  | ok a w =>
    cases hc : cleanup w
    case error => simp only [hx,hc] at h; cases h
    case ok u v =>
      cases u
      simp only [hx,hc] at h
      cases h
      exact ⟨w,rfl,hc⟩

private theorem scheduled_script_checked {p session width log c plan observe localAuth s a t}
    (ran : NU8Acceptance.schedule p session width log c plan observe localAuth s = .ok (.ok a) t) :
    Transparent.scriptCheck p.scripts.legacy.script a.scripts a.old = true := by
  unfold NU8Acceptance.schedule at ran
  obtain ⟨_,_,_,ran⟩ := entered ran
  obtain ⟨_,_,_,ran⟩ := entered ran
  obtain ⟨_,_,_,ran⟩ := entered ran
  obtain ⟨_,body,_⟩ := after_cleanup ran
  exact collectWith_script_checked body

private theorem parallel_answers {p session width log c plan observe s a t}
    (ran : NU8Acceptance.schedule p session width log c plan (some observe) none s = .ok (.ok a) t) :
    CheckedAnswers observe plan a := by
  unfold NU8Acceptance.schedule at ran
  obtain ⟨_,_,_,ran⟩ := entered ran
  obtain ⟨_,_,_,ran⟩ := entered ran
  obtain ⟨pool,_,_,ran⟩ := entered ran
  obtain ⟨_,body,_⟩ := after_cleanup ran
  obtain ⟨_,_,_,_,_,actual⟩ := (collectWith_reached body).1 a rfl
  exact collected (session := session) (pool := some pool) (observe := observe) (native_returned actual)

/-- The concrete branch of the production attempt's collector: dispatch
depends solely on the configured worker mode. -/
def configuredCollect (p : NU8Acceptance.Providers) (session : Nat)
    (log : NU8Acceptance.Log) (observe : Observers)
    (c : Economics.Candidate) (plan : MixedShielded.Plan) : IO (Except Failure Answers) :=
  match p.workers with
  | none => NU8Acceptance.collectComparison session observe p session log c plan
  | some workers => NU8Acceptance.schedule p session workers log c plan (some observe)

theorem configured_answers {p session log observe c plan s a t}
    (ran : configuredCollect p session log observe c plan s = .ok (.ok a) t) :
    CheckedAnswers observe plan a := by
  cases workers : p.workers with
  | none => exact serial_answers (by simpa only [configuredCollect,workers] using ran)
  | some width => exact parallel_answers (by simpa only [configuredCollect,workers] using ran)

theorem configured_script_checked {p session log observe c plan s a t}
    (ran : configuredCollect p session log observe c plan s = .ok (.ok a) t) :
    Transparent.scriptCheck p.scripts.legacy.script a.scripts a.old = true := by
  cases workers : p.workers with
  | none =>
    simp only [configuredCollect,workers,NU8Acceptance.collectComparison] at ran
    exact collectWith_script_checked ran
  | some width => exact scheduled_script_checked (by simpa only [configuredCollect,workers] using ran)

/-- The non-RedJubjub branch still uses the selected Script collector.
RedPallas and the tree observers may wrap this collector but cannot replace
its returned transparent answers. -/
def ordinaryCollect (p : NU8Acceptance.Providers) (session : Nat)
    (log : NU8Acceptance.Log) :
    Economics.Candidate → MixedShielded.Plan → IO (Except Failure Answers) :=
  match p.workers with
  | none => NU8Acceptance.collect p session log
  | some workers => fun c plan => NU8Acceptance.schedule p session workers log c plan

theorem ordinary_script_checked {p session log c plan s a t}
    (ran : ordinaryCollect p session log c plan s = .ok (.ok a) t) :
    Transparent.scriptCheck p.scripts.legacy.script a.scripts a.old = true := by
  cases workers : p.workers with
  | none =>
    simp only [ordinaryCollect,workers,NU8Acceptance.collect] at ran
    exact collectWith_script_checked ran
  | some width => exact scheduled_script_checked (by simpa only [ordinaryCollect,workers] using ran)

private theorem created {plan : Parallel.Plan} {pool s t}
    (ran : NU8ParallelPool.create plan s = .ok pool t) :
    pool.plan = plan ∧ 0 < plan.owner.limits.workers := by
  unfold NU8ParallelPool.create at ran
  split at ran
  · rename_i valid
    obtain ⟨_,_,_,ran⟩ := entered ran
    obtain ⟨_,_,_,ran⟩ := entered ran
    obtain ⟨_,_,_,ran⟩ := entered ran
    cases ran
    simp at valid
    exact ⟨rfl,valid.1⟩
  · cases ran

/-- Reach the actual single recovery exchange even with local signature
observers enabled. In parallel it is the very exchange owned by that pool. -/
theorem configured_recovery {p session log observe c plan s a t}
    (ran : configuredCollect p session log observe c plan s = .ok (.ok a) t) :
    (match p.workers with
     | none => EnteredRecovery (NU8Recovery.selected p.recoveryMode p.shielded) c (.ok a)
     | some _ => ∃ pool, pool.plan.owner.candidate = c ∧ 0 < pool.plan.owner.limits.workers ∧
        EnteredRecovery (NU8ParallelWire.recoverySelected pool p.recoveryMode p.shielded) c (.ok a)) := by
  cases workers : p.workers with
  | none =>
    simp only [configuredCollect,workers] at ran
    exact (collectWith_reached ran).2.1
  | some width =>
    simp only [configuredCollect,workers] at ran
    unfold NU8Acceptance.schedule at ran
    obtain ⟨_,_,_,ran⟩ := entered ran
    obtain ⟨_,_,_,ran⟩ := entered ran
    obtain ⟨pool,_,launched,ran⟩ := entered ran
    obtain ⟨_,body,_⟩ := after_cleanup ran
    obtain ⟨poolPlan,positive⟩ := created launched
    exact ⟨pool,by rw [poolPlan]; rfl,by rw [poolPlan]; exact positive,(collectWith_reached body).2.1⟩

end Zcash.Runtime.NU8RedJubjub
