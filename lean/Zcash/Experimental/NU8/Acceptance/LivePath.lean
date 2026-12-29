module

import all Init.System.IO
import all Init.System.ST
import Zcash.Experimental.NU8.Acceptance.ReadyIO
public import Zcash.Experimental.NU8.Selection.Work

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LivePath

open Zcash.Chain.Historical Parallel.SpendBatch

abbrev World := ST.Internal.Void IO.RealWorld

def ReadyFact (m : Meaning) (paid : OwnedEntry → Prop) {q : Scope} (ok : Ready q) : Prop :=
  (∀ e ∈ ok.assurance.entries, paid e) ∧
    (¬ TranscriptBad ok.batch → Selection.ModernStep m q ok.after)

/-- The selected occurrence stack, with the original certificate and its
assurance at each edge. No checker or current mode is fixed by the invariant. -/
inductive Accepted (m : Meaning) (root : Branch.Path) (paid : OwnedEntry → Prop) : Retained.Path → Prop
  | root : Accepted m root paid ⟨.historical root.state, []⟩
  | next {prior : Retained.Path} {issued : Nat} {source : Retained.Input}
      (history : Accepted m root paid prior) (ok : Ready (scope prior.state.view issued source))
      (fact : ReadyFact m paid ok) :
      Accepted m root paid ⟨.modern ok.after, ⟨issued, source, prior.state, ok⟩ :: prior.records⟩

def entries (path : Retained.Path) : List OwnedEntry :=
  path.records.flatMap (·.checked.assurance.entries)

def batch (path : Retained.Path) : List Observation :=
  (entries path).map OwnedEntry.observation

theorem Accepted.start {m root paid} (session : Nat) :
    Accepted m root paid (Retained.Controller.start session root.state).active := .root

theorem Accepted.retire {m root paid} {c : Retained.Controller} (prior : Accepted m root paid c.active) :
    Accepted m root paid (RetainedCore.retire c).active := prior

theorem Accepted.rewind {m root paid session generation path keys cut}
    (prior : Accepted m root paid path)
    (selected : RetainedCore.rewind session generation path keys = .ok cut) :
    Accepted m root paid cut := by
  induction keys generalizing path with
  | nil =>
    simp [RetainedCore.rewind] at selected
    subst path
    exact prior
  | cons key keys ih =>
    cases prior with
    | root => simp [RetainedCore.rewind, RetainedCore.undo] at selected
    | @next path issued source prior ok fact =>
      by_cases good : RetainedCore.applicable
          ⟨⟨.modern ok.after, ⟨issued, source, path.state, ok⟩ :: path.records⟩, generation, session⟩
          ⟨issued, source, path.state, ok⟩ key = true
      · exact ih prior (by simpa [RetainedCore.rewind, RetainedCore.undo, good] using selected)
      · simp [RetainedCore.rewind, RetainedCore.undo, good] at selected

theorem Accepted.ready_fact {m root paid path edge} (h : Accepted m root paid path)
    (member : edge ∈ path.records) : ReadyFact m paid edge.checked := by
  induction h with
  | root => simp at member
  | next _ ok fact ih =>
    rcases List.mem_cons.mp member with rfl | earlier
    · exact fact
    · exact ih earlier

theorem Accepted.paid_entries {m root paid path} (h : Accepted m root paid path) :
    ∀ e ∈ entries path, paid e := by
  intro e member
  obtain ⟨edge, retained, used⟩ := List.mem_flatMap.mp member
  exact (h.ready_fact retained).1 e used

theorem Accepted.active_outside {m root paid path} (h : Accepted m root paid path)
    (safe : ¬ TranscriptBad (batch path)) : Active m root path := by
  induction h with
  | root => exact .root rfl
  | @next prior _ _ _ ok fact ih =>
    simp only [batch, entries, List.flatMap_cons, List.map_append] at safe
    have earlier : ¬ TranscriptBad (batch prior) := by
      rintro ⟨o, seen, bad⟩
      exact safe ⟨o, List.mem_append_right _ seen, bad⟩
    have current : ¬ TranscriptBad ok.batch := by
      rintro ⟨o, seen, bad⟩
      exact safe ⟨o, List.mem_append_left _ seen, bad⟩
    exact .next (ih earlier) ok (fact.2 current).sound

theorem Accepted.history_outside {m root paid path} (h : Accepted m root paid path)
    (start : Fidelity m (embed root.state)) (safe : ¬ TranscriptBad (batch path)) :
    ∃ xs, Chain m (embed root.state) xs path.state.view ∧
      xs.map Occurrence.request = path.records.map (fun e => scope e.before.view e.issued e.source) :=
  accept_history_of_fidelity start (h.active_outside safe)

/-- A reached success carries the very certificate and both world tokens
from this invocation of the selected checker. -/
structure CheckReturn (check : Retained.Checker IO) where
  request : Scope
  ready : Ready request
  before : World
  after : World
  returned : check request before = .ok (.ok ready) after

/-- Successful suffix reconstruction, in call order. Each call starts at the
previous call's returned world and uses the actual previous installation. -/
inductive Replay (check : Retained.Checker IO) :
    Retained.Controller → List Retained.Input → Retained.Controller →
      World → World → List (CheckReturn check) → Prop
  | nil : Replay check c [] c s s []
  | cons {c x xs next s u t seen} (ok : Ready (scope c.active.state.view c.generation x))
      (returned : check (scope c.active.state.view c.generation x) s = .ok (.ok ok) u)
      (tail : Replay check (RetainedCore.install ok) xs next u t seen) :
      Replay check c (x :: xs) next s t (⟨_, ok, s, u, returned⟩ :: seen)

theorem rebuild_trace {check : Retained.Checker IO} {work progress inputs next s t}
    (ran : RetainedCore.rebuildM check work progress inputs s = .ok (.ok next) t) :
    ∃ seen, Replay check work inputs next s t seen := by
  induction inputs generalizing work progress next s t with
  | nil =>
    simp only [RetainedCore.rebuildM, Zcash.Chain.Retained.rebuildM] at ran
    cases ran
    exact ⟨[], .nil⟩
  | cons x xs ih =>
    simp only [RetainedCore.rebuildM, Zcash.Chain.Retained.rebuildM, RetainedCore.checkAt] at ran
    obtain ⟨step, u, checked, rest⟩ := returned_bind ran
    cases step with
    | error e => cases rest
    | ok ok =>
      obtain ⟨seen, tail⟩ := ih (show RetainedCore.rebuildM check (RetainedCore.install ok)
        (progress + 1) xs u = .ok (.ok next) t from rest)
      exact ⟨_, .cons ok checked tail⟩

theorem Replay.preserve {m root paid check work inputs next s t seen}
    (h : Replay check work inputs next s t seen) (prior : Accepted m root paid work.active)
    (fresh : ∀ r ∈ seen, ReadyFact m paid r.ready) : Accepted m root paid next.active := by
  induction h with
  | nil => exact prior
  | cons ok returned _ ih =>
    exact ih (.next prior ok (fresh _ List.mem_cons_self))
      (fun r present => fresh r (List.mem_cons_of_mem _ present))

/-- A command either refuses without changing the exact active path or
publishes the installed result of replaying the alternative from its cut.
The list is empty on refusal: speculative work is not retained evidence. -/
inductive Command (check : Retained.Checker IO) (c : Retained.Controller)
    (keys : List Retained.Handle) (inputs : List Retained.Input) (s t : World)
    (out : Retained.Outcome) : List (CheckReturn check) → Prop
  | refused (failure : out.failure ≠ none) (same : out.published.active = c.active) :
      Command check c keys inputs s t out []
  | accepted {base next seen}
      (cut : Retained.rewind c keys = .ok base)
      (replay : Replay check ⟨base, c.generation, c.session⟩ inputs next s t seen)
      (success : out.failure = none)
      (installed : out.published.active = next.active)
      (progress : out.progress = inputs.length) : Command check c keys inputs s t out seen

theorem switch_trace {check : Retained.Checker IO} {c keys inputs s t out}
    (ran : Retained.switchM check c keys inputs s = .ok out t) :
    ∃ seen, Command check c keys inputs s t out seen := by
  unfold Retained.switchM RetainedCore.switchM Zcash.Chain.Retained.switchM at ran
  cases cut : RetainedCore.rewind c.session c.generation c.active keys with
  | error reason =>
    simp only [cut] at ran
    cases ran
    exact ⟨[], .refused (by simp) rfl⟩
  | ok base =>
    simp only [cut] at ran
    obtain ⟨result, u, rebuilt, settled⟩ := returned_bind ran
    cases result with
    | error stop =>
      cases settled
      exact ⟨[], .refused (by simp [RetainedCore.settle]) rfl⟩
    | ok next =>
      obtain ⟨seen, replay⟩ := rebuild_trace rebuilt
      cases settled
      refine ⟨seen, .accepted cut replay rfl ?_ rfl⟩
      simp only [RetainedCore.settle, Zcash.Chain.Retained.settle]
      split <;> rfl

theorem resume_trace {check : Retained.Checker IO} {c p session generation source s t out}
    (ran : Retained.resumeM check c p session generation source s = .ok out t) :
    ∃ seen, Command check c [] [source] s t out seen := by
  unfold Retained.resumeM RetainedCore.resumeM at ran
  by_cases live : RetainedCore.current c p session generation source = true
  · rw [ite_eq_left live] at ran
    exact switch_trace ran
  · rw [ite_eq_right live] at ran
    cases ran
    exact ⟨[], .refused (by simp) rfl⟩

theorem Command.refusal {check c keys inputs s t out seen}
    (h : Command check c keys inputs s t out seen) (failed : out.failure ≠ none) :
    out.published.active = c.active := by
  cases h with
  | refused _ same => exact same
  | accepted _ _ success _ _ => exact (failed success).elim

/-- Prior edges use their own stored facts. Only the exact fresh successful
calls from this command require interpretation under its current checker. -/
theorem Command.preserve {m root paid check c keys inputs s t out seen}
    (h : Command check c keys inputs s t out seen) (prior : Accepted m root paid c.active)
    (fresh : ∀ r ∈ seen, ReadyFact m paid r.ready) : Accepted m root paid out.published.active := by
  cases h with
  | refused _ same => exact same.symm ▸ prior
  | accepted cut replay _ installed _ =>
    exact installed.symm ▸ replay.preserve (prior.rewind cut) fresh

end Zcash.Experimental.NU8.Acceptance.LivePath
