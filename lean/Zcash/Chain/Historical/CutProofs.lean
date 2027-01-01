module

public import Zcash.Chain.Historical.SelectionExec
public import Zcash.Chain.Historical.BranchSourceProofs

@[expose] public section

namespace Zcash.Chain.Historical.Selection

open Branch Zcash.Validation.Historical

theorem assess_iff {limits : Limits} {a b : Path} :
    assess limits a b = .checked ↔ Permitted limits a b := by
  cases limits with
  | mk anchor retained horizon =>
    cases anchor <;> cases horizon <;>
      simp [assess, Permitted, Anchored, Option.any] <;> (split <;> simp_all)
    split <;> simp_all

theorem eligible_iff {s : Book} {t : Tip} :
    t ∈ eligible s ↔ t ∈ s.tips ∧ Permitted s.limits s.current.active t.path := by
  simp only [eligible, List.mem_filter]
  have h := assess_iff (limits := s.limits) (a := s.current.active) (b := t.path)
  cases eq : assess s.limits s.current.active t.path <;> simp_all <;> intro _ <;> rfl

private theorem shared_le_left (xs ys : List Input) : shared xs ys ≤ xs.length := by
  induction xs generalizing ys with
  | nil => simp [shared]
  | cons x xs ih =>
    cases ys with
    | nil => simp [shared]
    | cons y ys =>
      simp only [shared, List.length_cons]
      split <;> simp_all

private theorem shared_le_right (xs ys : List Input) : shared xs ys ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp [shared]
  | cons x xs ih =>
    cases ys with
    | nil => simp [shared]
    | cons y ys =>
      simp only [shared, List.length_cons]
      split <;> simp_all

private theorem shared_prefix (xs ys : List Input) :
    xs.take (shared xs ys) = ys.take (shared xs ys) := by
  induction xs generalizing ys with
  | nil => simp [shared]
  | cons x xs ih =>
    cases ys with
    | nil => simp [shared]
    | cons y ys =>
      simp only [shared]
      split
      · rename_i h
        simp [h, ih]
      · simp

/-- The selected common length is bounded by both actual occurrence lists. -/
theorem cut_bounds (a b : Path) : cut a b ≤ a.records.length ∧ cut a b ≤ b.records.length := by
  constructor
  · simpa [cut, originals] using shared_le_left (originals a) (originals b)
  · simpa [cut, originals] using shared_le_right (originals a) (originals b)

/-- A certified path has a connected, newest-first spine. This projection
does not depend on the kind of authorization used to traverse the spine. -/
theorem _root_.Zcash.Chain.Historical.Branch.Certified.spine {p : Interpreters} {tip : Path}
    (history : Certified p tip) : ∃ start edges, Suffix ⟨start, []⟩ edges tip := by
  induction history with
  | genesis => exact ⟨_, [], .here⟩
  | step _ _ ih =>
    obtain ⟨start, edges, path⟩ := ih
    exact ⟨start, _, .next path⟩

private theorem rewind_take {root tip : Path} {edges : List Edge} (spine : Suffix root edges tip)
    (empty : root.records = []) (generation n : Nat) (bound : n ≤ tip.records.length) :
    ∃ base, rewind generation tip ((tip.records.take n).map (handle generation)) = .ok base ∧
      base.records = tip.records.drop n := by
  induction spine generalizing n with
  | here =>
    have : n = 0 := by simpa [empty] using bound
    subst n
    exact ⟨_, rfl, by simp⟩
  | @next earlier parent issued source result _ ih =>
    cases n with
    | zero => exact ⟨_, rfl, by simp⟩
    | succ n =>
      have bound' : n ≤ parent.records.length := by simpa using bound
      obtain ⟨base, restored, records⟩ := ih n bound'
      refine ⟨base, ?_, by simpa using records⟩
      have applies : applicable generation result.after ⟨issued, source, parent.state, result⟩
          (handle generation ⟨issued, source, parent.state, result⟩) = true :=
        applicable_self generation _
      simp only [List.take_succ_cons, List.map_cons, rewind, undo]
      rw [ite_eq_left applies]
      exact restored

/-- Selecting the common cut uses the actual parent links and original
occurrences, not the authorization protocol that produced those links. -/
theorem common_cut_of_spine {s : Book}
    (history : ∃ start edges, Suffix ⟨start, []⟩ edges s.current.active) (t : Tip) :
    ∃ base, rewind s.current.generation s.current.active (handles s t) = .ok base ∧
      base.records.length = cut s.current.active t.path ∧
      originals base ++ (replacement s t).map Candidate.source = originals t.path := by
  let a := s.current.active
  let b := t.path
  let k := cut a b
  have bound : k ≤ a.records.length := (cut_bounds a b).1
  obtain ⟨_, _, spine⟩ := history
  obtain ⟨base, restored, records⟩ :=
    rewind_take spine rfl s.current.generation (a.records.length - k) (by dsimp [a]; omega)
  refine ⟨base, ?_, ?_, ?_⟩
  · simpa [handles, a, b, k] using restored
  · rw [records, List.length_drop]
    dsimp [a, b, k] at *
    omega
  · have commonPrefix := shared_prefix (originals a) (originals b)
    have baselist : originals base = (originals a).take k := by
      simp [originals, records, List.reverse_drop, k, a, b, Nat.sub_sub_self bound]
    rw [baselist]
    have commonPrefix : (originals a).take k = (originals b).take k := commonPrefix
    change (originals a).take k ++
      ((b.records.reverse.drop k).map (fun e => (⟨e.source, e.result.receipts⟩ : Candidate))).map Candidate.source =
      originals b
    simp only [List.map_map, Function.comp_def]
    rw [List.map_drop]
    change (originals a).take k ++ (originals b).drop k = originals b
    rw [commonPrefix]
    exact List.take_append_drop k (originals b)

theorem common_cut {p : Interpreters} {s : Book} (history : Certified p s.current.active)
    (t : Tip) : ∃ base old,
    rewind s.current.generation s.current.active (handles s t) = .ok base ∧
    Extension p base old s.current.active ∧
    base.records.length = cut s.current.active t.path ∧
    originals base ++ (replacement s t).map Candidate.source = originals t.path := by
  obtain ⟨base, restored, length, sources⟩ := common_cut_of_spine history.spine t
  obtain ⟨_, old, ext, _⟩ := rewind_cut history restored
  exact ⟨base, old, restored, ext, length, sources⟩

/-- Both sides agree on the entire selected chronological prefix. -/
theorem cut_prefix (a b : Path) :
    (originals a).take (cut a b) = (originals b).take (cut a b) :=
  shared_prefix (originals a) (originals b)

/-- No longer common chronological prefix exists, even when inputs repeat. -/
theorem shared_greatest (xs ys : List Input) (n : Nat)
    (left : n ≤ xs.length) (right : n ≤ ys.length)
    (equal : xs.take n = ys.take n) : n ≤ shared xs ys := by
  induction n generalizing xs ys with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => simp at left
    | cons x xs =>
      cases ys with
      | nil => simp at right
      | cons y ys =>
        simp only [List.take_succ_cons, List.cons.injEq] at equal
        obtain ⟨rfl, equal⟩ := equal
        simp only [shared, ↓reduceIte]
        have h := ih xs ys (by simpa using left) (by simpa using right) equal
        omega

theorem cut_greatest (a b : Path) (n : Nat)
    (left : n ≤ a.records.length) (right : n ≤ b.records.length)
    (equal : (originals a).take n = (originals b).take n) : n ≤ cut a b := by
  apply shared_greatest (originals a) (originals b) n
  · simpa [originals] using left
  · simpa [originals] using right
  · exact equal

/-- A successful handle rewind cannot invent a parent outside the certified spine. -/
theorem no_fabricated_cut {p : Interpreters} {s : Book} (history : Certified p s.current.active)
    (t : Tip) {base : Path}
    (success : rewind s.current.generation s.current.active (handles s t) = .ok base) :
    Certified p base ∧ ∃ old, Extension p base old s.current.active ∧
      base.records.length = cut s.current.active t.path := by
  obtain ⟨actual, old, selected, ext, length, _⟩ := common_cut history t
  rw [success] at selected
  cases selected
  exact ⟨(rewind_cut history success).1, old, ext, length⟩

private theorem shared_self (xs : List Input) : shared xs xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [shared, ih]

/-- Input agreement alone makes the derived switch an exact operational no-op;
the generation is still retired. -/
theorem same_inputs_switch {check : Checker Id} {s : Book} {t : Tip}
    (same : originals s.current.active = originals t.path) :
    switchM check s.current (handles s t) (replacement s t) = ⟨retire s.current, none, 0⟩ := by
  have length : cut s.current.active t.path = s.current.active.records.length := by
    unfold cut
    rw [← same, shared_self]
    simp [originals]
  have selectedLength : cut s.current.active t.path = t.path.records.length := by
    unfold cut
    rw [same, shared_self]
    simp [originals]
  have noHandles : handles s t = [] := by simp [handles, length]
  have noReplacement : replacement s t = [] := by simp [replacement, selectedLength]
  simp [switchM, noHandles, noReplacement, rewind, rebuildM, settle, pure, bind]

theorem matches_switch {check : Checker Id} {s : Book} {t : Tip}
    (same : Matches s.current.active t.path) :
    switchM check s.current (handles s t) (replacement s t) = ⟨retire s.current, none, 0⟩ :=
  same_inputs_switch same.1

/-- At the horizon the exact allowed depth passes; one less does not. -/
theorem permitted_horizon {limits : Limits} {a b : Path} {n : Nat}
    (selected : limits.maxUndo = some n) :
    Permitted limits a b ↔ Anchored limits.anchor b.state ∧
      limits.retainedFrom ≤ cut a b ∧ a.records.length - cut a b ≤ n := by
  simp [Permitted, selected]

/-- The selected cut preserves a full native/source certificate when the active
history has one; it does not assert such a certificate for the new suffix. -/
theorem common_cut_fullSource {p : Interpreters} {s : Book} {primitives}
    (history : Certified p s.current.active) (source : FullSource primitives s.current.active)
    (t : Tip) :
    ∃ base old, rewind s.current.generation s.current.active (handles s t) = .ok base ∧
      Certified p base ∧ FullSource primitives base ∧ Extension p base old s.current.active ∧
      base.records.length = cut s.current.active t.path ∧
      originals base ++ (replacement s t).map Candidate.source = originals t.path := by
  obtain ⟨base, old, selected, ext, length, inputs⟩ := common_cut history t
  exact ⟨base, old, selected, (rewind_cut history selected).1,
    source.cut ext.suffix, ext, length, inputs⟩

/-- Pruning and excessive rollback are distinct operational outcomes, not
claims that a candidate is consensus-invalid. -/
theorem assess_horizon {limits : Limits} {a b : Path} {n : Nat}
    (anchor : Anchored limits.anchor b.state)
    (retained : limits.retainedFrom ≤ cut a b)
    (horizon : limits.maxUndo = some n)
    (excess : n < a.records.length - cut a b) :
    assess limits a b = .horizon := by
  cases limits with
  | mk policy retainedFrom maxUndo =>
    cases policy <;> simp_all [Anchored, assess, Option.any]

/-- If replay succeeds, its published original occurrences are exactly the
selected tip's occurrences, not merely the same count or tip hash. -/
theorem replay_originals {p : Interpreters} {check : Checker Id} (sound : Refines p check)
    {s : Book} (history : Certified p s.current.active) (t : Tip)
    (success : (switchM check s.current (handles s t) (replacement s t)).failure = none) :
    originals (switchM check s.current (handles s t) (replacement s t)).published.active =
      originals t.path := by
  obtain ⟨base, _, restored, _, _, sources⟩ := common_cut history t
  cases built : rebuildM check ⟨base, s.current.generation⟩ 0 (replacement s t) with
  | error stop => simp [switchM, restored, built, bind, pure, settle] at success
  | ok result =>
    obtain ⟨fresh, path, originalSources, _⟩ := rebuild_history sound (base := base) .here built
    simp only [List.nil_append] at path
    have output : originals result.active = originals base ++ (replacement s t).map Candidate.source := by
      simp [originals, path.records, List.map_append, originalSources]
    have published : (switchM check s.current (handles s t) (replacement s t)).published.active =
        result.active := by
      simp only [switchM, restored, built, bind, pure, settle]
      split <;> rfl
    rw [published, output, sources]

end Zcash.Chain.Historical.Selection
