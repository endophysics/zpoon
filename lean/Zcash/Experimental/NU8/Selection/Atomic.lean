module

public import Zcash.Experimental.NU8.Selection.History
public import Zcash.Chain.Historical.CutProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Selection.Atomic

open Zcash.Chain.Historical
open Zcash.Chain.Historical.Selection (Status shared_le_left shared_le_right shared_prefix)
open Zcash.Experimental.NU8.Selection

/-- A chronological replay invokes the real indexed checker at each freshly
issued generation. It is not a replay of the retained certificates. -/
inductive Replay (v : Validators Id) (session : Nat) : Controller → List Request → Controller → Prop where
  | nil {c} (same : c.session = session) : Replay v session c [] c
  | cons {c x xs result} (same : c.session = session) (ok : Checked c x)
      (checked : checkM v c x = .ok ok)
      (rest : Replay v session (install ok) xs result) : Replay v session c (x :: xs) result

theorem Replay.valid {v root session c xs result} (history : Valid v root session c.active)
    (trace : Replay v session c xs result) : Valid v root session result.active := by
  revert history
  induction trace with
  | nil => intro history; exact history
  | @cons c x xs result same ok checked rest ih =>
    intro history
    have step : Valid v root session (install ok).active := by
      cases c with
      | mk p g sess =>
        simp only at same
        subst sess
        exact .next history ok checked
    exact ih step

theorem Replay.session {v session c xs result} (trace : Replay v session c xs result) :
    result.session = session := by
  induction trace with
  | nil same => exact same
  | cons _ _ _ _ ih => exact ih

theorem Replay.generation {v session c xs result} (trace : Replay v session c xs result) :
    result.generation = c.generation + xs.length := by
  induction trace with
  | nil => simp
  | @cons c x xs result same ok checked rest ih =>
    simp only [List.length_cons, install] at ih ⊢
    omega

/-- The newly installed frames are exactly the chronological replay requests;
the old retained frames are neither copied into nor mistaken for that suffix. -/
theorem Replay.journal {v session c xs result} (trace : Replay v session c xs result) :
    ∃ fresh : List Frame, result.active.frames = fresh.reverse ++ c.active.frames ∧
      fresh.map Frame.request = xs := by
  induction trace with
  | nil => exact ⟨[], by simp, rfl⟩
  | @cons c x xs result same ok checked rest ih =>
    obtain ⟨fresh, frames, requests⟩ := ih
    refine ⟨before c x :: fresh, ?_, ?_⟩
    · simpa [install, List.reverse_cons, List.append_assoc] using frames
    · simpa [before] using requests

/-- Successful rewind can only pop actual ancestors of the valid path. -/
theorem rewind_valid {v root session tip keys base generation}
    (history : Valid v root session tip)
    (success : rewind session generation tip keys = .ok base) :
    Valid v root session base ∧ base.frames = tip.frames.drop keys.length := by
  induction keys generalizing tip with
  | nil =>
    simp only [rewind, Zcash.Chain.Retained.rewind, Except.ok.injEq] at success
    subst tip
    exact ⟨history, by simp⟩
  | cons key rest ih =>
    cases history with
    | start => simp [rewind, Zcash.Chain.Retained.rewind, pop] at success
    | @next p g x prior ok checked =>
      by_cases good : session = session ∧ g < generation ∧ x.rank = key
      · have tail : rewind session generation p rest = .ok base := by
          simpa [rewind, Zcash.Chain.Retained.rewind, pop, install, before, good] using success
        obtain ⟨valid, frames⟩ := ih prior tail
        exact ⟨valid, by simpa [install] using frames⟩
      · have bad : ¬(g < generation ∧ x.rank = key) := by simpa using good
        simp [rewind, Zcash.Chain.Retained.rewind, pop, install, before, bad] at success

theorem rebuild_trace {v : Validators Id} {session work progress xs result}
    (same : work.session = session)
    (success : rebuildM v work progress xs = .ok result) :
    Replay v session work xs result := by
  induction xs generalizing work progress with
  | nil =>
    change Except.ok work = _ at success
    cases success
    exact .nil same
  | cons x rest ih =>
    cases h : checkM v work x with
    | error e => simp [rebuildM, Zcash.Chain.Retained.rebuildM, h, bind, pure] at success
    | ok ok =>
      have tail : rebuildM v (install ok) (progress + 1) rest = .ok result := by
        simpa [rebuildM, Zcash.Chain.Retained.rebuildM, h, bind, pure] using success
      exact .cons same ok h (ih (by simpa [install] using same) tail)

def nextUnused : Except Stop Controller → Nat
  | .error stop => stop.issued + 1
  | .ok work => work.generation

theorem rebuild_monotone (v : Validators Id) (work : Controller) (progress : Nat)
    (xs : List Request) : work.generation ≤ nextUnused (rebuildM v work progress xs) := by
  induction xs generalizing work progress with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    cases h : checkM v work x with
    | error e => simp [rebuildM, Zcash.Chain.Retained.rebuildM, h, pure, bind, nextUnused]
    | ok ok =>
      simp only [rebuildM, Zcash.Chain.Retained.rebuildM, h, bind]
      exact Nat.le_trans (Nat.le_succ _) (ih (install ok) (progress + 1))

/-- An attempted scope includes a final check that fails. -/
inductive Attempt (v : Validators Id) : Controller → List Request → Controller → Request → Prop where
  | here {c x xs} : Attempt v c (x :: xs) c x
  | next {c x xs scope request} (ok : Checked c x)
      (checked : checkM v c x = .ok ok)
      (later : Attempt v (install ok) xs scope request) :
      Attempt v c (x :: xs) scope request

theorem Attempt.session {v work xs scope x} (issued : Attempt v work xs scope x) :
    scope.session = work.session := by
  induction issued with
  | here => rfl
  | next ok checked later ih => simpa [install] using ih

theorem Attempt.bound {v work xs scope x} (issued : Attempt v work xs scope x)
    (progress : Nat) : scope.generation < nextUnused (rebuildM v work progress xs) := by
  induction issued generalizing progress with
  | @here work x rest =>
    cases h : checkM v work x with
    | error e => simp [rebuildM, Zcash.Chain.Retained.rebuildM, h, pure, bind, nextUnused]
    | ok ok =>
      simp only [rebuildM, Zcash.Chain.Retained.rebuildM, h, bind]
      exact rebuild_monotone v (install ok) (progress + 1) rest
  | next ok h later ih =>
    simpa only [rebuildM, Zcash.Chain.Retained.rebuildM, h, pure, bind] using ih (progress + 1)

theorem issued_before_publication {v : Validators Id} {c : Controller} {keys xs base scope x}
    (cut : rewind c.session c.generation c.active keys = .ok base)
    (issued : Attempt v ⟨base,c.generation,c.session⟩ xs scope x) :
    scope.generation < (switchM v c keys xs).published.generation := by
  have bound := issued.bound 0
  cases h : rebuildM v ⟨base,c.generation,c.session⟩ 0 xs with
  | error stop =>
    rw [h] at bound
    simpa only [switchM, Zcash.Chain.Retained.switchM, cut, h, pure, bind,
      settle, Zcash.Chain.Retained.settle, nextUnused] using bound
  | ok work =>
    rw [h] at bound
    change scope.generation < work.generation at bound
    simp only [switchM, Zcash.Chain.Retained.switchM, cut, h, pure, bind,
      settle, Zcash.Chain.Retained.settle]
    split
    · exact Nat.lt_succ_of_lt bound
    · exact bound

theorem switch_fresh (v : Validators Id) (c : Controller) (keys : List Nat) (xs : List Request) :
    c.generation < (switchM v c keys xs).published.generation := by
  cases cut : rewind c.session c.generation c.active keys with
  | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, retire, pure]
  | ok base =>
    cases xs with
    | nil => simp [switchM, Zcash.Chain.Retained.switchM, cut, rebuildM,
        Zcash.Chain.Retained.rebuildM, settle, Zcash.Chain.Retained.settle, retire, pure, bind]
    | cons x xs =>
      exact issued_before_publication (v := v) (xs := x :: xs)
        (scope := ⟨base,c.generation,c.session⟩) (x := x) cut .here

def publish (v : Validators Id) (s : Book) (key : Ticket) : Result := publishM v s key

theorem stale {v : Validators Id} {s : Book} {key : Ticket} (old : plan s ≠ .ok key) :
    publish v s key = ⟨s, .stale, 0⟩ := by
  cases n : nominate s with
  | error e => simp [publish, publishM, n, pure]
  | ok t =>
    have diff : key ≠ ticket s t := by
      intro eq
      exact old (by simp [plan, n, eq, Except.map])
    simp [publish, publishM, n, diff, pure]

theorem stale_owner {v : Validators Id} {s : Book} {key : Ticket}
    (old : key.owner.session ≠ s.current.session ∨
      key.owner.generation ≠ s.current.generation ∨ key.owner.revision ≠ s.journal.revision ∨
      key.limits ≠ s.journal.limits ∨ key.profile ≠ s.current.active.image.profile ∨
      key.active ≠ sequence s.current.active) : publish v s key = ⟨s, .stale, 0⟩ := by
  apply stale
  intro eq
  cases n : nominate s with
  | error e => simp [plan, n, Except.map] at eq
  | ok t =>
    have same : ticket s t = key := by simpa [plan, n, Except.map] using eq
    subst key
    simp [ticket, owner] at old

theorem bound {v : Validators Id} {s : Book} {key : Ticket} (live : plan s = .ok key) :
    ∃ t, nominate s = .ok t ∧ key = ticket s t ∧
      publish v s key = finish s t (switchM v s.current (handles s.current.active t.path)
        (replacement s.current.active t.path)) := by
  cases n : nominate s with
  | error e => simp [plan, n, Except.map] at live
  | ok t =>
    have same : ticket s t = key := by simpa [plan, n, Except.map] using live
    subst key
    exact ⟨t, rfl, rfl, by simp [publish, publishM, n, pure, bind]⟩

theorem finish_generation (s : Book) (t : Tip) (out : Outcome) :
    (finish s t out).book.current.generation = out.published.generation := by
  cases h : out.failure with
  | some e => simp [finish, h]
  | none => by_cases same : Matches out.published.active t.path <;> simp [finish, h, same]

/-- This includes the failed final invocation, even when publication refuses
the whole speculative path. -/
theorem attempt_retired {v : Validators Id} {s : Book} {key : Ticket} {t : Tip}
    {base scope x} (nominated : nominate s = .ok t) (keyEq : key = ticket s t)
    (cut : rewind s.current.session s.current.generation s.current.active
      (handles s.current.active t.path) = .ok base)
    (attempt : Attempt v ⟨base,s.current.generation,s.current.session⟩
      (replacement s.current.active t.path) scope x) :
    scope.generation < (publish v s key).book.current.generation := by
  have issued := issued_before_publication cut attempt
  have live : plan s = .ok key := by simp [plan, nominated, keyEq, Except.map]
  obtain ⟨selected, selectedEq, _, out⟩ := bound (v := v) live
  rw [nominated] at selectedEq
  cases selectedEq
  rw [out, finish_generation]
  exact issued

private theorem classify_ne (f : Refusal) : classify f ≠ .published := by
  cases f with
  | historical e =>
    change Zcash.Chain.Historical.Selection.classify e ≠ .published
    unfold Zcash.Chain.Historical.Selection.classify
    split <;> first | decide | split <;> decide
  | modern e =>
    cases e <;> simp [classify]
    rename_i reason
    cases reason <;> simp [classify]
  | context => decide

private theorem finish_success {s : Book} {t : Tip} {o : Outcome}
    (h : (finish s t o).status = .published) :
    o.failure = none ∧ Matches o.published.active t.path ∧
      (finish s t o).book = {s with current := o.published} := by
  cases fail : o.failure with
  | some e => exact False.elim (classify_ne e (by simpa [finish, fail] using h))
  | none =>
    by_cases same : Matches o.published.active t.path
    · exact ⟨rfl, same, by simp [finish, fail, same]⟩
    · simp [finish, fail, same] at h

theorem preserved {v : Validators Id} {s : Book} {key : Ticket} :
    (publish v s key).book.tips = s.tips ∧ (publish v s key).book.journal = s.journal := by
  by_cases live : plan s = .ok key
  · obtain ⟨t, _, _, out⟩ := bound (v := v) live
    rw [out]
    unfold finish
    split <;> try split
    all_goals exact ⟨rfl, rfl⟩
  · rw [stale live]
    exact ⟨rfl, rfl⟩

theorem refused {v : Validators Id} {s : Book} {key : Ticket}
    (failed : (publish v s key).status ≠ .published) :
    let next := (publish v s key).book
    next.current.active = s.current.active ∧ next.current.session = s.current.session ∧
    (plan s = .ok key → s.current.generation < next.current.generation) := by
  by_cases live : plan s = .ok key
  · obtain ⟨t, _, _, out⟩ := bound (v := v) live
    have fresh := switch_fresh v s.current (handles s.current.active t.path) (replacement s.current.active t.path)
    rw [out] at failed ⊢
    simp only [finish] at failed ⊢
    split <;> simp_all
    split <;> simp_all
  · rw [stale live]
    exact ⟨rfl, rfl, fun h => (live h).elim⟩

theorem cut_bounds (a b : Path) :
    cut a b ≤ a.frames.length ∧ cut a b ≤ b.frames.length := by
  constructor
  · simpa [cut, originals] using shared_le_left (originals a) (originals b)
  · simpa [cut, originals] using shared_le_right (originals a) (originals b)

theorem cut_prefix (a b : Path) :
    (originals a).take (cut a b) = (originals b).take (cut a b) :=
  shared_prefix (originals a) (originals b)

theorem rewind_common {v root session a b base generation}
    (history : Valid v root session a)
    (success : rewind session generation a (handles a b) = .ok base) :
    Valid v root session base ∧ base.frames.length = cut a b ∧
      originals base = (originals a).take (cut a b) ∧
      originals base = (originals b).take (cut a b) := by
  obtain ⟨valid, frames⟩ := rewind_valid history success
  have bound := (cut_bounds a b).1
  have count : (handles a b).length = a.frames.length - cut a b := by
    simp [handles, List.length_take]
  have length : base.frames.length = cut a b := by
    rw [frames, List.length_drop, count]
    omega
  have common : originals base = (originals a).take (cut a b) := by
    simp [originals, frames, count, List.reverse_drop, Nat.sub_sub_self bound]
  exact ⟨valid, length, common, common.trans (cut_prefix a b)⟩

/-- The selected replay consists of actual checker invocations on the
restored common prefix. The phase/state agreement is the full `Matches`,
not just agreement of a tip identifier. -/
theorem publication {v : Validators Id} {root : Branch.Path} {s : Book} {key : Ticket}
    (history : Valid v root s.current.session s.current.active)
    (ok : (publish v s key).status = .published) :
    let next := (publish v s key).book
    ∃ t base work,
      nominate s = .ok t ∧ key = ticket s t ∧
      rewind s.current.session s.current.generation s.current.active
        (handles s.current.active t.path) = .ok base ∧
      Valid v root s.current.session base ∧ base.frames.length = key.common ∧
      originals base = (originals s.current.active).take key.common ∧
      originals base = (originals t.path).take key.common ∧
      rebuildM v ⟨base,s.current.generation,s.current.session⟩ 0
        (replacement s.current.active t.path) = .ok work ∧
      Replay v s.current.session ⟨base,s.current.generation,s.current.session⟩
        (replacement s.current.active t.path) work ∧
      next.current.active = work.active ∧ next.current.session = s.current.session ∧
      Valid v root s.current.session next.current.active ∧ Matches next.current.active t.path ∧
      s.current.generation < next.current.generation ∧
      next.journal = s.journal ∧ next.tips = s.tips := by
  have live : plan s = .ok key := by
    apply Classical.byContradiction
    intro miss
    rw [stale miss] at ok
    contradiction
  obtain ⟨t, nominated, eq, out⟩ := bound (v := v) live
  have fresh := switch_fresh v s.current (handles s.current.active t.path)
    (replacement s.current.active t.path)
  rw [out] at ok ⊢
  obtain ⟨success, agreement, published⟩ := finish_success ok
  rw [published]
  cases cutResult : rewind s.current.session s.current.generation s.current.active
      (handles s.current.active t.path) with
  | error e =>
    simp [switchM, Zcash.Chain.Retained.switchM, cutResult, pure] at success
  | ok base =>
    obtain ⟨baseValid, length, left, right⟩ := rewind_common history cutResult
    cases built : rebuildM v ⟨base,s.current.generation,s.current.session⟩ 0
        (replacement s.current.active t.path) with
    | error e =>
      simp [switchM, Zcash.Chain.Retained.switchM, cutResult, built, bind, pure,
        settle, Zcash.Chain.Retained.settle] at success
    | ok work =>
      have trace := rebuild_trace (work := ⟨base,s.current.generation,s.current.session⟩)
        (session := s.current.session) rfl built
      have valid := trace.valid baseValid
      have sess := trace.session
      have active : (switchM v s.current (handles s.current.active t.path)
          (replacement s.current.active t.path)).published.active = work.active := by
        simp only [switchM, Zcash.Chain.Retained.switchM, cutResult, built, bind, pure,
          settle, Zcash.Chain.Retained.settle]
        split <;> rfl
      have sessionEq : (switchM v s.current (handles s.current.active t.path)
          (replacement s.current.active t.path)).published.session = s.current.session := by
        simp only [switchM, Zcash.Chain.Retained.switchM, cutResult, built, bind, pure,
          settle, Zcash.Chain.Retained.settle]
        split <;> simpa [retire] using sess
      refine ⟨t, base, work, nominated, eq, cutResult, baseValid, ?_, ?_, ?_, built,
        trace, active, sessionEq, ?_, agreement, fresh, rfl, rfl⟩
      · simpa [eq, ticket] using length
      · simpa [eq, ticket] using left
      · simpa [eq, ticket] using right
      · simpa [active] using valid

/-- Offline detach publishes the actual validated ancestor and does not
rewrite the reception journal or the table of checked descendants. -/
theorem detach_success {v : Validators Id} {root : Branch.Path} {s next : Book} {rank : Nat}
    (history : Valid v root s.current.session s.current.active)
    (success : detach s rank = .ok next) :
    ∃ t base,
      findTip s rank = some t ∧
      assess s.journal.limits s.current.active s.current.active = .checked ∧
      assess s.journal.limits s.current.active t.path = .checked ∧
      cut s.current.active t.path = t.path.frames.length ∧
      rewind s.current.session s.current.generation s.current.active
        (handles s.current.active t.path) = .ok base ∧
      Matches base t.path ∧ next.current.active = base ∧
      Valid v root s.current.session base ∧ next.current.session = s.current.session ∧
      next.current.generation = s.current.generation + 1 ∧
      next.journal = s.journal ∧ next.tips = s.tips := by
  cases found : findTip s rank with
  | none => simp [detach, found, throw] at success
  | some t =>
    by_cases active : assess s.journal.limits s.current.active s.current.active = .checked
    · by_cases policy : assess s.journal.limits s.current.active t.path = .checked
      · by_cases ancestor : cut s.current.active t.path = t.path.frames.length
        · cases cutResult : rewind s.current.session s.current.generation s.current.active
            (handles s.current.active t.path) with
          | error e => simp [detach, found, active, policy, ancestor, cutResult, throw] at success
          | ok base =>
            by_cases same : Matches base t.path
            · simp [detach, found, active, policy, ancestor, cutResult, same, pure, Except.pure] at success
              subst next
              exact ⟨t, base, rfl, active, policy, ancestor, cutResult, same, rfl,
                (rewind_valid history cutResult).1, rfl, rfl, rfl, rfl⟩
            · simp [detach, found, active, policy, ancestor, cutResult, same, bind, Except.bind, throw] at success
        · simp [detach, found, active, policy, ancestor, bind, Except.bind, throw] at success
      · simp [detach, found, active, policy, bind, Except.bind, throw] at success
    · simp [detach, found, active, bind, Except.bind, throw] at success

end Zcash.Experimental.NU8.Selection.Atomic
