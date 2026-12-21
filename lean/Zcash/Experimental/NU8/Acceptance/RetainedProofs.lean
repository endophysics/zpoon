module

public import Zcash.Experimental.NU8.Acceptance.RetainedCore

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.RetainedCore


@[simp] theorem applicable_self (c : Controller) (edge : Edge)
    (child : c.active.state = Edge.after edge) :
    applicable c edge (handle c edge) = true := by
  simp [applicable, handle, child, Phase.ConsensusEq.refl]

theorem undo_install {c : Controller} {x : Input}
    (ok : Ready (scope c.active.state.view c.generation x)) :
    let next := install ok
    let edge : Edge := ⟨c.generation, x, c.active.state, ok⟩
    undo next.session next.generation next.active
      (handle next edge) = .ok c.active := by
  simp [install, undo, applicable, handle, Phase.ConsensusEq.refl]

/-- Independent branch-local relation, indexed by the exact scope. The base
predicate is supplied by the historical ancestry theorem, not by an imported
snapshot's mere existence. -/
inductive History (base : Phase → Prop) (step : Scope → State → Prop) : Path → Prop where
  | root {p} : base p → History base step ⟨p, []⟩
  | next {path issued source} (h : History base step path)
      (ok : Ready (scope path.state.view issued source))
      (sound : step (scope path.state.view issued source) (ok.after)) :
      History base step ⟨.modern (ok.after), ⟨issued, source, path.state, ok⟩ :: path.records⟩

theorem rewind_history {base step session generation path keys cut}
    (h : History base step path)
    (success : rewind session generation path keys = .ok cut) :
    History base step cut := by
  induction keys generalizing path with
  | nil =>
    simp [rewind, Zcash.Chain.Retained.rewind] at success
    subst path
    exact h
  | cons key keys ih =>
    cases h with
    | root root => simp [rewind, Zcash.Chain.Retained.rewind, undo] at success
    | @next path issued source previous ok sound =>
      by_cases good : applicable
          ⟨⟨.modern (ok.after), ⟨issued, source, path.state, ok⟩ :: path.records⟩, generation, session⟩
          ⟨issued, source, path.state, ok⟩ key = true
      · apply ih previous
        simpa [rewind, Zcash.Chain.Retained.rewind, undo, good] using success
      · simp [rewind, Zcash.Chain.Retained.rewind, undo, good] at success

def Refines (step : Scope → State → Prop) (check : Checker Id) : Prop :=
  ∀ q ok, check q = .ok ok → step q (ok.after)

theorem rebuild_history {base step} {check : Checker Id}
    (sound : Refines step check) {work progress inputs result}
    (history : History base step work.active)
    (success : rebuildM check work progress inputs = .ok result) :
    History base step result.active := by
  induction inputs generalizing work progress with
  | nil =>
    simp [rebuildM, Zcash.Chain.Retained.rebuildM, pure, bind] at success
    cases success
    exact history
  | cons x xs ih =>
    cases h : check (scope work.active.state.view work.generation x) with
    | error e => simp [rebuildM, Zcash.Chain.Retained.rebuildM, checkAt, h, pure, bind] at success
    | ok ok =>
      apply ih (work := install ok) (progress := progress + 1)
      · exact History.next history ok (sound _ _ h)
      · simpa [rebuildM, Zcash.Chain.Retained.rebuildM, checkAt, h, pure, bind] using success

theorem atomic_failure {check : Checker Id} {c keys inputs}
    (failed : (switchM check c keys inputs).failure ≠ none) :
    (switchM check c keys inputs).published.active = c.active := by
  cases cut : rewind c.session c.generation c.active keys with
  | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, retire, pure, bind]
  | ok path =>
    cases h : rebuildM check ⟨path, c.generation, c.session⟩ 0 inputs <;>
      simp [switchM, Zcash.Chain.Retained.switchM, cut, h, settle, Zcash.Chain.Retained.settle, pure, bind] at failed ⊢

theorem switch_history {base step} {check : Checker Id}
    (sound : Refines step check) {c keys inputs}
    (history : History base step c.active) :
    History base step (switchM check c keys inputs).published.active := by
  cases cut : rewind c.session c.generation c.active keys with
  | error e => simpa [switchM, Zcash.Chain.Retained.switchM, cut, retire, pure, bind] using history
  | ok path =>
    have prior := rewind_history history cut
    cases h : rebuildM check ⟨path, c.generation, c.session⟩ 0 inputs with
    | error e => simpa [switchM, Zcash.Chain.Retained.switchM, cut, h, settle, Zcash.Chain.Retained.settle, pure, bind] using history
    | ok result =>
      have next := rebuild_history sound prior h
      simp only [switchM, Zcash.Chain.Retained.switchM, cut, h, settle, Zcash.Chain.Retained.settle, pure, bind]
      split <;> exact next

/-- Each cut retains actual before-images; occurrence handles are in reverse
chronological order and are always minted for the current owner. -/
inductive Suffix : Path → List (Edge) → Path → Prop where
  | here : Suffix base [] base
  | next {base earlier parent issued source}
      (prior : Suffix base earlier parent)
      (ok : Ready (scope parent.state.view issued source)) :
      Suffix base (earlier ++ [⟨issued, source, parent.state, ok⟩])
        ⟨.modern (ok.after), ⟨issued, source, parent.state, ok⟩ :: parent.records⟩

theorem Suffix.restore_all {base edges tip} (h : Suffix base edges tip)
    (session generation : Nat) :
    rewind session generation tip
      (edges.reverse.map (handle ⟨tip, generation, session⟩)) = .ok base := by
  induction h with
  | here => rfl
  | @next earlier parent issued source prior ok ih =>
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      rewind, Zcash.Chain.Retained.rewind, undo]
    have same : applicable
        ⟨⟨.modern (ok.after), ⟨issued, source, parent.state, ok⟩ :: parent.records⟩, generation, session⟩
        ⟨issued, source, parent.state, ok⟩
        (handle
          ⟨⟨.modern (ok.after), ⟨issued, source, parent.state, ok⟩ :: parent.records⟩, generation, session⟩
          ⟨issued, source, parent.state, ok⟩) = true :=
      applicable_self _ _ rfl
    rw [ite_eq_left same]
    have eqHandles : handle
        ⟨⟨.modern (ok.after), ⟨issued, source, parent.state, ok⟩ :: parent.records⟩, generation, session⟩ =
        handle ⟨parent, generation, session⟩ := by
      funext edge
      rfl
    rw [eqHandles]
    simpa [rewind] using ih

/-- State properties can be lifted from source soundness independently of the
choice of branch, including activation and an arbitrary retained cut. -/
theorem History.invariant {base step} {P : Phase → Prop}
    (initial : ∀ p, base p → P p)
    (preserved : ∀ p generation source child, P p →
      step (scope p.view generation source) child → P (.modern child))
    {path : Path} (history : History base step path) : P path.state := by
  induction history with
  | root h => exact initial _ h
  | next prior ok sound ih => exact preserved _ _ _ _ ih sound

theorem stale_generation {c : Controller} {p : Pending} {session generation source}
    (old : generation ≠ c.generation) :
    current c p session generation source = false := by
  simp [current, old]

theorem stale_session {c : Controller} {p : Pending} {session generation source}
    (foreign : session ≠ c.session) :
    current c p session generation source = false := by
  simp [current, foreign]

theorem stale_resume {check : Checker Id} {c : Controller} {p : Pending}
    {session generation source} (old : generation ≠ c.generation) :
    resumeM check c p session generation source =
      ⟨retire c, some (.stale "pending owner"), 0⟩ := by
  simp [resumeM, stale_generation old, pure]

/-- Cold replay rechecks each original source at the newly issued scope.
It never treats an old live reply as a certificate at a new generation. -/
inductive Replay (check : Checker Id) : Controller → List Input → Controller → Prop where
  | nil : Replay check c [] c
  | cons {c x xs final} (ok : Ready (scope c.active.state.view c.generation x))
      (checked : check (scope c.active.state.view c.generation x) = .ok ok)
      (rest : Replay check (install ok) xs final) :
      Replay check c (x :: xs) final

theorem replay_equivalence {check : Checker Id} {work progress inputs result target}
    (built : rebuildM check work progress inputs = .ok result)
    (replay : Replay check work inputs target) : result = target := by
  induction replay generalizing progress with
  | nil =>
    change Except.ok _ = _ at built
    cases built
    rfl
  | @cons c x xs target ok checked rest ih =>
    apply ih (progress := progress + 1)
    simpa [rebuildM, Zcash.Chain.Retained.rebuildM, checkAt, checked, pure, bind] using built

/-- A successful alternative is exactly cold replay from the selected cut.
An empty alternative retires its owner but keeps the same consensus phase. -/
theorem switch_replay {check : Checker Id} {c : Controller}
    {base old inputs target}
    (cut : Suffix base old c.active)
    (replay : Replay check ⟨base, c.generation, c.session⟩ inputs target)
    (success : (switchM check c
      (old.reverse.map (handle c)) inputs).failure = none) :
    (switchM check c
      (old.reverse.map (handle c)) inputs).published.active = target.active := by
  have restored : rewind c.session c.generation c.active
      (old.reverse.map (handle c)) = .ok base := by
    simpa only using cut.restore_all c.session c.generation
  cases h : rebuildM check ⟨base, c.generation, c.session⟩ 0 inputs with
  | error e =>
    simp only [switchM, Zcash.Chain.Retained.switchM, restored, h, settle,
      Zcash.Chain.Retained.settle, pure, bind, reduceCtorEq] at success
  | ok result =>
    have same := replay_equivalence h replay
    simp only [switchM, Zcash.Chain.Retained.switchM, restored, h, settle,
      Zcash.Chain.Retained.settle, pure, bind]
    split <;> simpa [retire] using congrArg Controller.active same

def nextUnused : Except Stop (Controller) → Nat
  | .error stop => stop.issued + 1
  | .ok work => work.generation

theorem rebuild_monotone (check : Checker Id) (work : Controller)
    (progress : Nat) (inputs : List Input) :
    work.generation ≤ nextUnused (rebuildM check work progress inputs) := by
  induction inputs generalizing work progress with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    cases h : check (scope work.active.state.view work.generation x) with
    | error e => simp [rebuildM, Zcash.Chain.Retained.rebuildM, checkAt, h, pure, bind, nextUnused]
    | ok ok =>
      simp only [rebuildM, Zcash.Chain.Retained.rebuildM, checkAt, h, bind]
      exact Nat.le_trans (Nat.le_succ _) (ih (install ok) (progress + 1))

/-- Issuance includes the failing scope, not merely successful edges. -/
inductive Issued (check : Checker Id) : Controller → List Input → Controller → Input → Prop where
  | here : Issued check work (x :: rest) work x
  | next {work x} {ok : Ready (scope work.active.state.view work.generation x)} :
      check (scope work.active.state.view work.generation x) = .ok ok →
      Issued check (install ok) rest owner input → Issued check work (x :: rest) owner input

theorem Issued.bound {check work inputs owner x} (issued : Issued check work inputs owner x)
    (progress : Nat) :
    owner.generation < nextUnused (rebuildM check work progress inputs) := by
  induction issued generalizing progress with
  | @here work x rest =>
    cases h : check (scope work.active.state.view work.generation x) with
    | error e => simp [rebuildM, Zcash.Chain.Retained.rebuildM, checkAt, h, pure, bind, nextUnused]
    | ok ok =>
      simp only [rebuildM, Zcash.Chain.Retained.rebuildM, checkAt, h, bind]
      exact rebuild_monotone check (install ok) (progress + 1) rest
  | next h _ ih =>
    simpa only [rebuildM, Zcash.Chain.Retained.rebuildM, checkAt, h, pure, bind] using ih (progress + 1)

theorem issued_before_publication {check : Checker Id} {c : Controller} {keys inputs base owner x}
    (cut : rewind c.session c.generation c.active keys = .ok base)
    (issued : Issued check ⟨base, c.generation, c.session⟩ inputs owner x) :
    owner.generation < (switchM check c keys inputs).published.generation := by
  have bound := issued.bound 0
  cases h : rebuildM check ⟨base, c.generation, c.session⟩ 0 inputs with
  | error stop =>
    rw [h] at bound
    simpa only [switchM, Zcash.Chain.Retained.switchM, cut, h, pure, bind, settle,
      Zcash.Chain.Retained.settle, nextUnused] using bound
  | ok work =>
    rw [h] at bound
    change owner.generation < work.generation at bound
    simp only [switchM, Zcash.Chain.Retained.switchM, cut, h, pure, bind, settle,
      Zcash.Chain.Retained.settle]
    split
    · exact Nat.lt_succ_of_lt bound
    · exact bound

theorem switch_fresh (check : Checker Id) (c : Controller)
    (keys : List Handle) (inputs : List Input) :
    c.generation < (switchM check c keys inputs).published.generation := by
  cases cut : rewind c.session c.generation c.active keys with
  | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, retire, pure]
  | ok base =>
    cases inputs with
    | nil => simp [switchM, Zcash.Chain.Retained.switchM, cut, rebuildM,
        Zcash.Chain.Retained.rebuildM, settle, Zcash.Chain.Retained.settle, retire, pure, bind]
    | cons x xs =>
      cases first : check (scope base.state.view c.generation x) with
      | error e =>
        simp [switchM, Zcash.Chain.Retained.switchM, cut, rebuildM, Zcash.Chain.Retained.rebuildM,
          checkAt, first, settle, Zcash.Chain.Retained.settle, pure, bind]
      | ok ok =>
        have bound := rebuild_monotone check
          (install (c := ⟨base, c.generation, c.session⟩) (x := x) ok) 1 xs
        have rebuilt : rebuildM check ⟨base, c.generation, c.session⟩ 0 (x :: xs) =
            rebuildM check
              (install (c := ⟨base, c.generation, c.session⟩) (x := x) ok) 1 xs := by
          simp only [rebuildM, Zcash.Chain.Retained.rebuildM, checkAt, first, bind]
        cases rest : rebuildM check
            (install (c := ⟨base, c.generation, c.session⟩) (x := x) ok) 1 xs with
        | error stop =>
          rw [rest] at bound
          simp only [nextUnused, install] at bound
          simp [switchM, Zcash.Chain.Retained.switchM, cut, rebuilt, rest,
            settle, Zcash.Chain.Retained.settle, pure, bind]
          omega
        | ok work =>
          rw [rest] at bound
          simp only [nextUnused, install] at bound
          simp [switchM, Zcash.Chain.Retained.switchM, cut, rebuilt, rest,
            settle, Zcash.Chain.Retained.settle, pure, bind]
          omega

end Zcash.Experimental.NU8.Acceptance.RetainedCore
