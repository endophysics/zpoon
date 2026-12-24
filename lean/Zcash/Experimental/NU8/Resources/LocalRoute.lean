module

import all Zcash.Experimental.NU8.Acceptance.Ready
public import Zcash.Experimental.NU8.Resources.Collector

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.LocalRoute
open Acceptance Collector

/-- Outer list operations have an input-count bound. The two narrower byte
coordinates use post-decode lists and the reached sigops projection, not a
claim about every heap copy or hidden work of a callback. -/
def preflight (reserve : Bool) (d : Policy.Deployment) (q : Block.Input) : Collector.Cost
  | .callbacks => if reserve then 4 * q.countBudget else (SourceWalk.run d q).work.calls
  | .elements => if reserve then 4 * q.countBudget else (SourceWalk.run d q).work.elements
  | .admissionBytes => if reserve then (SourceWalk.budget d q).admissionBytes else (SourceWalk.run d q).work.admissionBytes
  | .unlockingBytes => if reserve then (SourceWalk.budget d q).unlockingBytes else (SourceWalk.run d q).work.unlockingBytes
  | _ => 0

/-- Same entry gates as Attempt.run and ResolutionRoute.run. No successful
preflight premise: in particular the rejecting map/inspect call is charged. -/
@[no_expose] def opening (reserve : Bool) (q : Scope) : Collector.Cost :=
  match admit q with
  | .error _ => zero
  | .ok () => match Economics.plan q.before with
    | .error _ => zero
    | .ok schedule => preflight reserve (q.request schedule.scope).deployment q.input

theorem opening_bound (q : Scope) : Below (opening false q) (opening true q) := by
  unfold opening
  cases admit q with
  | error => exact fun _ => Nat.le_refl _
  | ok u =>
    cases u
    cases Economics.plan q.before with
    | error => exact fun _ => Nat.le_refl _
    | ok schedule =>
      let d := (q.request schedule.scope).deployment
      intro i
      cases i with
      | callbacks => exact SourceWalk.run_call_bound d q.input
      | elements => exact SourceWalk.run_element_bound d q.input
      | admissionBytes => exact SourceWalk.run_admission_bytes d q.input
      | unlockingBytes => exact SourceWalk.run_unlocking_bytes d q.input
      | _ => exact Nat.le_refl _

/-- Trace refinement condition at the exact backend invocation. It records
only source-indexed evaluation/continuation witnesses, never a cost inequality.
An errored backend is not charged a successful or a full-inventory pass. -/
@[no_expose] def Trace (m : Meaning) (b : Backend Id) (q : Scope) (w : Collector.Cost) : Prop :=
  match admit q with
  | .error _ => w = zero
  | .ok () => match (Attempt.prepare m.sha q).result with
    | .error _ => w = zero
    | .ok c => match (Attempt.beginStage b q c).result with
      | .error _ => w = zero
      | .ok stage => Collected c.prepared (b.collect c stage.plan) w

def budget (q : Scope) (src : Option Policy.Prepared) :=
  add (opening true q) (src.map Collector.limit |>.getD zero)

def spent (q : Scope) (w : Collector.Cost) := add (opening false q) w

theorem trace_bound {m b q src w} (d : Attempt.Domain m b q src) (t : Trace m b q w) :
    Below (spent q w) (budget q src) := by
  refine plus (opening_bound q) ?_
  unfold Trace at t
  split at t
  · subst w; exact fun _ => Nat.zero_le _
  split at t
  · subst w; exact fun _ => Nat.zero_le _
  rename_i c reached
  have stage := (ResolutionRoute.erases m.sha q).symm.trans reached
  rw [d.projection c stage]
  split at t
  · subst w; exact fun _ => Nat.zero_le _
  exact collectedBound m.transparent.script ⟨⟨Array.replicate 32 0⟩,by decide⟩ t

theorem attempt_bound {m b q src w} (d : Attempt.Domain m b q src) (t : Trace m b q w) :
    (Attempt.run m.sha b q).result = validateM (m := Id) b q ∧
    Attempt.Below (Attempt.run m.sha b q).spent (Attempt.budget m.sha q src) ∧
    Below (spent q w) (budget q src) :=
  ⟨Attempt.erases d.send,Attempt.bound d,trace_bound d t⟩

/-- Construct the three successful logical walks at the unique reached
demand. This does not infer a runtime pass count from an opaque IO answer. -/
theorem prescribed_bound {m q x plan b r}
    (admission : Admitted m q x plan b.build r) (env : Realizes m q x plan r b) :
    ∃ w, Trace m b q w ∧ Below (spent q w) (budget q (some (x.view q))) := by
  obtain ⟨c,_,staged,demand⟩ := admission.toPreparedSource.complete
  have resolved : (Attempt.prepare m.sha q).result = .ok c :=
    (ResolutionRoute.erases m.sha q).trans staged
  have done : ∃ w, Trace m b q w ∧ Below w (Collector.limit (x.view q)) := by
    unfold Trace
    split
    · exact ⟨_,rfl,fun _ => Nat.zero_le _⟩
    rw [resolved]
    simp only
    cases hs : (Attempt.beginStage b q c).result with
    | error => exact ⟨_,rfl,fun _ => Nat.zero_le _⟩
    | ok stage =>
      change beginWithHeader q c _ = .ok stage at hs
      have same := Except.ok.inj ((Attempt.opened hs).2.symm.trans (admission.authorized demand stage.effects).1)
      obtain ⟨cost,walk⟩ := Collector.prescribed admission.obligations
      have counted := Collected.returned walk walk walk
      simp only [same,env.collect c demand,demand.prepared]
      exact ⟨_,counted,collectedBound m.transparent.script ⟨⟨Array.replicate 32 0⟩,by decide⟩ counted⟩
  obtain ⟨_,t,h⟩ := done
  exact ⟨_,t,plus (opening_bound q) h⟩

open Selection
variable {m : Meaning}

/-- Each cut reselects its own private parent, generation, source and
collector. Historical checks have no NU8 local execution. -/
def Edge (v : Replacement.Host m) (c : Controller) (x : Selection.Request) (work : Collector.Cost) : Prop :=
  match route c.active.image with
  | .error _ | .ok .historical => work = zero
  | .ok .activation | .ok .modern =>
    if x.block.receipts.isEmpty then
      let q := modernScope c x
      ∃ w, Trace m (v.backend c.session q) q w ∧ work = spent q w
    else work = zero

def edgeLimit (c : Controller) (x : Selection.Request) (src : Option Policy.Prepared) :=
  match route c.active.image with
  | .error _ | .ok .historical => zero
  | .ok .activation | .ok .modern => if x.block.receipts.isEmpty then budget (modernScope c x) src else zero

theorem edge_bound {v : Replacement.Host m} {c x w src} (t : Edge v c x w)
    (domain : ∀ lane, route c.active.image = .ok lane → lane ≠ .historical →
        x.block.receipts.isEmpty = true →
        Attempt.Domain m (v.backend c.session (modernScope c x)) (modernScope c x) src) :
    Below w (edgeLimit c x src) := by
  unfold Edge at t
  unfold edgeLimit
  cases h : route c.active.image with
  | error => simp [h] at t; subst w; exact fun _ => Nat.le_refl _
  | ok lane =>
    cases lane with
    | historical => simp [h] at t; subst w; exact fun _ => Nat.le_refl _
    | activation | modern =>
      cases e : x.block.receipts.isEmpty with
      | false => simp [h,e] at t; subst w; exact fun _ => Nat.zero_le _
      | true =>
        simp only [h,e,↓reduceIte] at t ⊢
        obtain ⟨_,walk,rfl⟩ := t
        exact trace_bound (domain _ h (by decide) e) walk

/-- The failed edge contributes its reached prefix and ends the trace.
No observation or parent projection is demanded after this point. -/
def Branch (v : Replacement.Host m) (c : Controller) : List Selection.Request → Collector.Cost → Prop
  | [], total => total = zero
  | x :: xs, total => ∃ first, Edge v c x first ∧
    match checkM v.validators c x with
    | .error _ => total = first
    | .ok ok => ∃ rest, Branch v (install ok) xs rest ∧ total = add first rest

def ceiling : List Selection.Request → List Replacement.Parent → Collector.Cost
  | x :: xs, (c,src) :: rest => add (edgeLimit c x src) (ceiling xs rest)
  | _, _ => zero

theorem branch_bound {v : Replacement.Host m} {c xs parents w}
    (source : Replacement.Evolves v c xs parents) (run : Branch v c xs w) :
    Below w (ceiling xs parents) := by
  induction source generalizing w with
  | nil => rw [Branch] at run; subst w; exact fun _ => Nat.le_refl _
  | @cons c x xs src rest _ domain tail ih =>
    rw [Branch] at run
    obtain ⟨first,walk,next⟩ := run
    have bound := edge_bound walk domain
    rw [ceiling]
    cases h : checkM v.validators c x with
    | error =>
      simp only [h] at next
      subst w
      exact fun i => Nat.le_trans (bound i) (Nat.le_add_right ..)
    | ok ok =>
      simp only [h] at next
      obtain ⟨_,more,rfl⟩ := next
      exact plus bound (ih ok h more)

def ReplacementTrace (v : Replacement.Host m) (s : Book) (key : Ticket) (w : Collector.Cost) :=
  match Replacement.selected s key with
  | none => w = zero
  | some t => match rewind s.current.session s.current.generation s.current.active (handles s.current.active t.path) with
    | .error _ => w = zero
    | .ok base => Branch v ⟨base,s.current.generation,s.current.session⟩ (replacement s.current.active t.path) w

def suffixLimit (s : Book) (key : Ticket) (parents : List Replacement.Parent) :=
  match Replacement.selected s key with
  | none => zero
  | some t => ceiling (replacement s.current.active t.path) parents

theorem replacement_bound {v : Replacement.Host m} {s key parents w}
    (source : Replacement.Sources v s key parents) (t : ReplacementTrace v s key w) :
    (Replacement.execute v s key).1 = publishM v.validators s key ∧
    Attempt.Below (Replacement.execute v s key).2 (Replacement.ceiling v s key parents) ∧
    Below w (suffixLimit s key parents) := by
  refine ⟨Replacement.erases ..,Replacement.bound source,?_⟩
  unfold ReplacementTrace at t
  unfold suffixLimit
  cases h : Replacement.selected s key with
  | none => simp [h] at t; subst w; exact fun _ => Nat.le_refl _
  | some choice =>
    simp only [h] at t
    split at t
    · subst w; exact fun _ => Nat.zero_le _
    · rename_i base reached
      exact branch_bound (source choice h base reached) t

end Zcash.Experimental.NU8.Resources.LocalRoute
