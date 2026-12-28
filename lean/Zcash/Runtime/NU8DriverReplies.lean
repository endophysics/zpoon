module

import all Init.System.ST
import all Init.System.IO
import all Zcash.Runtime.NU8DriverWork
public import Zcash.Runtime.NU8DriverWork
public import Zcash.Runtime.NU8LegacyReplies
public import Zcash.Runtime.NU8PQReplies

public section

namespace Zcash.Runtime.NU8DriverReplies
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Resources Acceptance
open Zcash.Pools.Transparent.Script NU8CostIO NU8DriverWork

private def Returns (x : IO α) (s : World) (P : α → Prop) : Prop :=
  ∀ v w, x s = .ok v w → P v

private def Safe {cap} (x : Action α cap) (s : World) (P : α → Prop) :=
  x.validAt s ∧ Returns x.code s P

private def OnOk (P : α → Prop) : Except ε α → Prop
  | .error _ => True
  | .ok x => P x

private theorem ret {v : α} {s : World} {P : α → Prop} (h : P v) : Returns (pure v) s P := by
  intro a w eq
  change EST.Out.ok v s = EST.Out.ok a w at eq
  cases eq; exact h

private theorem bindIO {x : IO α} {s : World} {f : α → IO β} {P : β → Prop}
    (next : ∀ a w, Returns (f a) w P) : Returns (x >>= f) s P := by
  intro v t eq
  change EST.bind x f s = _ at eq
  cases h : x s with
  | error => simp [EST.bind,h] at eq
  | ok a w => exact next a w v t (by simpa only [EST.bind,h] using eq)

private theorem setup {x : IO α} {cap} {f : α → Action β cap} {P : β → Prop} {s}
    (next : ∀ a w, Safe (f a) w P) : Safe (Action.before x f) s P := by
  constructor
  · simp only [Action.before]; split
    · trivial
    · exact (next _ _).1
  · exact bindIO (x := x) (f := fun a => (f a).code) (fun a w => (next a w).2)

private theorem thenRun {lim cap} {x : Action α lim} {f : α → Action β cap} {P : α → Prop} {Q : β → Prop} {s}
    (first : Safe x s P) (next : ∀ a w, P a → Safe (f a) w Q) : Safe (Action.seq x f) s Q := by
  cases h : x.code s with
  | error =>
    refine ⟨⟨first.1,by simp [h]⟩,?_⟩
    intro v t eq
    change EST.bind x.code _ s = _ at eq
    simp [EST.bind,h] at eq
  | ok a w =>
    have step := next a w (first.2 a w h)
    refine ⟨⟨first.1,by simpa only [h] using step.1⟩,?_⟩
    intro v t eq
    change EST.bind x.code _ s = _ at eq
    exact step.2 v t (by simpa only [EST.bind,h] using eq)

private theorem finishWith {lim} {x : Action α lim} {f : α → IO β} {P : α → Prop} {Q : β → Prop} {s}
    (first : Safe x s P) (next : ∀ a w, P a → Returns (f a) w Q) : Safe (Action.after x f) s Q := by
  refine ⟨first.1,?_⟩
  intro v t eq
  change EST.bind x.code f s = _ at eq
  cases h : x.code s with
  | error => simp [EST.bind,h] at eq
  | ok a w => exact next a w (first.2 a w h) v t (by simpa only [EST.bind,h] using eq)

private theorem catchIO {cap} {x : Action α cap} {f : IO.Error → IO α} {P : α → Prop} {s}
    (entered : Safe x s P) (handler : ∀ err w, Returns (f err) w P) : Safe (Action.recover x f) s P := by
  refine ⟨entered.1,?_⟩
  intro v t eq
  change EST.tryCatch x.code f s = _ at eq
  cases h : x.code s with
  | error e w => exact handler e w v t (by simpa only [EST.tryCatch,h] using eq)
  | ok a w => exact entered.2 v t (by simpa only [EST.tryCatch,h] using eq)

private theorem fail {cap} {P : α → Prop} {err : ε} {s} :
    Safe (Action.other (a := cap) (pure (.error err))) s (OnOk P) := ⟨trivial,ret trivial⟩

private def LegacyRecords (a : V7LegacyProbe.Attempt) :=
  ∀ r ∈ a.records, ∃ verdict, VM.Runs (Authorization.Legacy.program r.input) r.events verdict

private def PQRecords (a : V7PQ.Attempt) :=
  ∀ r ∈ a.records, ∀ opened, Authorization.PQ.VM.parse r.input.script r.input.commitment = .ok opened →
    ∃ verdict, Authorization.PQ.VM.Runs (Authorization.PQ.program r.input opened) r.events verdict

private def ModernRecords (a : NU8PolicyProviders.Collected) :=
  LegacyRecords a.legacyAttempt ∧ PQRecords a.pqAttempt ∧
  a.legacy.records = a.legacyAttempt.records ∧ a.pq.records = a.pqAttempt.records

variable (prim : VM.Primitives)

private theorem legacy_safe (b : NU8PolicyProviders.Backends) (assoc : NU8LegacyWork.Associated b.legacy)
    (id job o s) : Safe (legacy prim b id job o) s (fun a => ∀ t, a = some t → LegacyRecords t) := by
  obtain ⟨_,walk,_⟩ := NU8LegacyWork.legacy_bound prim b.legacy assoc id job o s
  refine ⟨assoc,?_⟩
  intro a w h t eq
  subst a
  exact NU8LegacyReplies.legacy_records walk h

private theorem pq_safe (b : NU8PolicyProviders.Backends) (id session o s) :
    Safe (pq b id session o) s (OnOk PQRecords) := by
  obtain ⟨_,walk,_⟩ := NU8PQWork.bound b.pq id session o s
  refine ⟨trivial,?_⟩
  intro r w h
  cases r with
  | error => trivial
  | ok a => exact NU8PQReplies.records walk h

private theorem modern_safe (b : NU8PolicyProviders.Backends) (assoc : NU8LegacyWork.Associated b.legacy)
    (id p s) : Safe (modern prim b id p) s (OnOk ModernRecords) := by
  unfold modern
  apply setup
  intro _ _
  apply catchIO
  · apply thenRun (legacy_safe prim b assoc ..)
    intro l w good
    cases l with
    | none => exact fail
    | some a =>
      apply finishWith (pq_safe b ..)
      intro r t ok
      split <;> apply ret <;> try trivial
      exact ⟨good a rfl,ok,rfl,rfl⟩
  · intro _ _
    apply bindIO
    intro r _
    cases r <;> exact ret trivial

private def Complete (p : Policy.Prepared) (t : NU8Transparent.Collected) :=
  ∀ build, ReplayWork.WellFormed p build t.answers t.old

private theorem drivers_safe (b : NU8PolicyProviders.Backends) (assoc : NU8LegacyWork.Associated b.legacy)
    (id identity p cap s) : Safe (drivers prim b id identity p cap) s (OnOk (Complete p)) := by
  unfold drivers
  apply thenRun (modern_safe prim b assoc ..)
  intro r w ok
  cases r with
  | error e => cases e <;> exact fail
  | ok obs =>
    obtain ⟨l,q,el,eq⟩ := ok
    apply setup
    intro _ world
    apply catchIO
    · have h : Safe (old prim b identity p cap) world (OnOk fun t => ReplayWork.OldReplies
          Zcash.Primitives.Blake2b256.Model.hash (Collector.oldJobs p) t.records) := by
        obtain ⟨_,walk,_⟩ := NU8LegacyWork.old_bound prim b.legacy assoc identity p cap world
        refine ⟨assoc,?_⟩
        intro result after returned
        cases result with
        | error => trivial
        | ok => exact NU8LegacyReplies.old_replies assoc walk returned
      apply finishWith h
      intro result after replies
      cases result with
      | error e => cases e <;> exact ret trivial
      | ok t =>
        apply ret
        intro build
        refine ⟨fun _ => ReplayWork.legacyReplies_of_records _ _ ?_,
          fun _ => ReplayWork.pqReplies_of_records _ _ _ ?_,fun _ => replies⟩
        · simp only [el]; exact l
        · simp only [eq]; exact q
    · intro err w
      apply bindIO
      intro result _
      cases result with
      | none => exact ret trivial
      | some x => simp only; cases NU8PolicyProviders.scriptFailure x <;> exact ret trivial

private def ReadyAnswers (p : Policy.Prepared) (r : Answers) :=
  ∀ build, ReplayWork.WellFormed p build r.scripts r.old

private theorem keep (p : Policy.Prepared) (t : NU8Transparent.Collected)
    (h : Complete p t) (shielded : List MixedShielded.Evidence)
    (recovery : Except Failure Economics.Replies) (s) :
    Returns (pure (recovery.map fun replies => ⟨t.answers,t.old,shielded,replies⟩)) s
      (OnOk (ReadyAnswers p)) := by
  cases recovery with
  | error => exact ret trivial
  | ok => exact ret h

set_option maxHeartbeats 900000 in
private theorem remaining_returns (p log c plan t s) (h : Complete c.prepared t) :
    Returns (remaining p log c plan t) s (OnOk (ReadyAnswers c.prepared)) := by
  unfold remaining
  apply bindIO
  intro trace _
  apply bindIO
  intro limits _
  dsimp only
  split
  case' isFalse => apply bindIO; intro _ _
  all_goals
    apply bindIO
    intro result _
    apply bindIO
    intro rows _
    by_cases empty : rows.isEmpty = true <;> simp only [empty,↓reduceIte]
    case' neg => apply bindIO; intro _ _
  all_goals
    split <;> try exact ret trivial
    apply bindIO
    intro pair _
    obtain ⟨evidence,rs⟩ := pair
    by_cases empty' : rs.isEmpty = true <;> simp only [empty',↓reduceIte]
    case' pos => apply bindIO; intro _ _
    all_goals
      refine bindIO ?_; intro checked _
      cases checked with
      | error => exact ret trivial
      | ok u =>
        cases u
        refine bindIO (x := IO.mkRef ([] : List Lean.Json)) ?_; intro trace _
        refine bindIO (x := NU8Recovery.selected p.recoveryMode p.shielded c.job trace) ?_
        intro recovery _
        refine bindIO ?_; intro _ _
        refine bindIO ?_; intro _ _
        exact keep _ _ h _ recovery _

private theorem checked_safe (p log c plan t s) (h : Complete c.prepared t) :
    Safe (checked prim p log c plan t) s (OnOk (ReadyAnswers c.prepared)) := by
  unfold checked
  apply setup
  intro _ w
  apply finishWith (P := fun _ => True)
  · exact ⟨h _,fun _ _ _ => trivial⟩
  · intro _ _ _
    split
    · exact ret trivial
    · exact remaining_returns _ _ _ _ _ _ h

private theorem collect_safe (p : NU8Acceptance.Providers) (assoc : NU8LegacyWork.Associated p.scripts.legacy)
    (session log c plan s) : Safe (collect prim p session log c plan) s (OnOk (ReadyAnswers c.prepared)) := by
  unfold collect
  dsimp only
  split
  · exact fail
  · apply setup
    intro _ _
    apply setup
    intro cap w
    apply thenRun (drivers_safe prim p.scripts assoc ..)
    intro result _ safe
    apply setup
    intro _ _
    cases result with
    | error e => cases e <;> exact fail
    | ok => exact checked_safe prim _ _ _ _ _ _ safe

def authorizationEntries (p : NU8Acceptance.Providers) (session : Nat) (log : Log)
    (c : Economics.Candidate) (plan : MixedShielded.Plan) (s : World) : Nat :=
  match production p session log c plan s with
  | .ok (.ok _) _ => 1
  | _ => 0

/-- Neither a trace nor an assumption about the behavior of a local
collector is needed. Each entered IO stage supplies all replay premises of
its successor. The authorization multiplicity is an equality, not merely
an upper bound which would allow dropping the final check. -/
theorem post_bound (p : NU8Acceptance.Providers) (assoc : NU8LegacyWork.Associated p.scripts.legacy)
    (session log c w s) : ∃ n, (post prim p session log c w).spent s n ∧ Below n (total c.prepared) ∧
      n (.entries .authorize) = authorizationEntries p session log c w.plan s := by
  have h := collect_safe prim p assoc session log c w.plan s
  obtain ⟨erase,n,walk,cap⟩ := collect_bound prim p session log c w.plan s h.1
  have absent : n (.entries .authorize) = 0 := Nat.eq_zero_of_le_zero (cap (.entries .authorize))
  simp only [post,Action.seq,authorizationEntries,← erase]
  cases eq : (collect prim p session log c w.plan).code s with
  | error => exact ⟨n,walk,left cap _,absent⟩
  | ok r after =>
    cases r with
    | error =>
      refine ⟨add n zero,⟨n,zero,walk,rfl,rfl⟩,plus cap (fun _ => Nat.zero_le _),?_⟩
      exact absent
    | ok ans =>
      let a := authorization prim p.scripts.pq.identity c w ans
      obtain ⟨k,entered,cost⟩ := a.bound after (h.2 _ _ eq p.scripts.pq.identity)
      have once : k (.entries .authorize) = 1 := by
        obtain ⟨_,_,rfl⟩ := entered
        rfl
      refine ⟨add n k,⟨n,k,walk,entered,rfl⟩,plus cap cost,?_⟩
      simp only [add,absent,once,Nat.zero_add]

end Zcash.Runtime.NU8DriverReplies
