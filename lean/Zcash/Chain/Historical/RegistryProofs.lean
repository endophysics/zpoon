module

public import Zcash.Chain.Historical.SelectionExec
public import Zcash.Chain.Historical.BranchProofs

@[expose] public section

namespace Zcash.Chain.Historical.Selection

open Branch Zcash.Validation.Historical Zcash.Primitives.Historical

/-- The registry describes only the retained observations and checked tips;
operational state can change independently. -/
structure Registry (p : Interpreters) (root : Path) (s : Book) : Prop where
  rootHistory : Certified p root
  rootMember : (⟨0, root⟩ : Tip) ∈ s.tips
  rooted : ∀ t ∈ s.tips, ∃ edges, Extension p root edges t.path
  unique : ∀ a ∈ s.tips, ∀ b ∈ s.tips, a.rank = b.rank → a = b
  associated : ∀ t ∈ s.tips, t.rank = 0 ∨ ∃ n, (t.rank, n) ∈ s.notices
  origin : ∀ t ∈ s.tips, t.rank ≠ 0 → ∃ n parent, (t.rank, n) ∈ s.notices ∧
    parent ∈ s.tips ∧ parent.rank = n.parent ∧ ∃ e,
      t.path.records = e :: parent.path.records ∧ AttemptFor n e.source ∧
      e.before = parent.path.state ∧ t.path.state = e.after
  numbers : ∀ r n, (r, n) ∈ s.notices → 0 < r ∧ r ≤ s.notices.length
  rankUnique : ∀ r a b, (r, a) ∈ s.notices → (r, b) ∈ s.notices → a = b
  keyUnique : ∀ r a q b, (r, a) ∈ s.notices → (q, b) ∈ s.notices →
    a.key = b.key → r = q
  ranksNodup : (s.notices.map Prod.fst).Nodup
  keysNodup : (s.notices.map (fun entry => entry.2.key)).Nodup

 theorem Registry.sameTips {p root s s'} (h : Registry p root s)
    (tips : s'.tips = s.tips) (notices : s'.notices = s.notices) : Registry p root s' := by
  cases h with
  | mk history rootMember rooted unique associated origin numbers rankUnique keyUnique ranksNodup keysNodup =>
    exact ⟨history, by simpa [tips] using rootMember, by simpa [tips] using rooted, by simpa [tips] using unique,
      by simpa [tips, notices] using associated, by simpa [tips, notices] using origin,
      by simpa [notices] using numbers, by simpa [notices] using rankUnique,
      by simpa [notices] using keyUnique, by simpa [notices] using ranksNodup,
      by simpa [notices] using keysNodup⟩

theorem Registry.certified {p root s} (h : Registry p root s) {t : Tip}
    (mem : t ∈ s.tips) : Certified p t.path := by
  obtain ⟨_, ext⟩ := h.rooted t mem
  exact ext.history h.rootHistory

theorem registry_start (p : Interpreters) (c : Controller) (limits : Limits)
    (history : Certified p c.active) : Registry p c.active (start c limits) := by
  refine ⟨history, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [start]
  · intro t mem
    simp only [start, List.mem_singleton] at mem
    subst t
    exact ⟨[], .here⟩
  · simp [start]
  · simp [start]
  · simp [start]
  · simp [start]
  · simp [start]
  · simp [start]
  · simp [start]
  · simp [start]

theorem registry_configure {p root s} (h : Registry p root s) (limits : Limits) :
    Registry p root (configure s limits) := h.sameTips rfl rfl

theorem register_keeps (s : Book) (n : Notice) :
    (register s n).1.tips = s.tips ∧
    ∀ item ∈ s.notices, item ∈ (register s n).1.notices := by
  unfold register
  split <;> simp_all

private theorem absent_key {s : Book} {n : Notice} (absent : first s n = none)
    {r : Nat} {a : Notice} (mem : (r, a) ∈ s.notices) : a.key ≠ n.key := by
  intro eq
  have found : (s.notices.find? (fun item => decide (item.2.key = n.key))).isSome := by
    rw [List.find?_isSome]
    exact ⟨(r, a), mem, by simpa using eq⟩
  unfold first at absent
  cases result : s.notices.find? (fun item => decide (item.2.key = n.key)) with
  | none => simp [result] at found
  | some x => simp [result] at absent

theorem registry_register {p root s} (h : Registry p root s) (n : Notice) :
    Registry p root (register s n).1 := by
  unfold register
  split
  · exact h
  · rename_i absent
    refine ⟨h.rootHistory, h.rootMember, h.rooted, h.unique, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t mem
      rcases h.associated t mem with z | ⟨notice, hn⟩
      · exact Or.inl z
      · exact Or.inr ⟨notice, by simp [hn]⟩
    · intro t mem nonzero
      obtain ⟨notice, parent, hn, hp, rank, edge, records, source, before, state⟩ :=
        h.origin t mem nonzero
      exact ⟨notice, parent, by simp [hn], hp, rank, edge, records, source, before, state⟩
    · intro r a mem
      simp only [List.mem_cons, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | mem
      · simp
      · have bounds := h.numbers r a mem
        simp only [List.length_cons]
        omega
    · intro r a b ma mb
      simp only [List.mem_cons, Prod.mk.injEq] at ma mb
      rcases ma with ⟨ra, aa⟩ | ma <;> rcases mb with ⟨rb, ab⟩ | mb
      · exact aa.trans ab.symm
      · have bound := (h.numbers r b mb).2
        omega
      · have bound := (h.numbers r a ma).2
        omega
      · exact h.rankUnique r a b ma mb
    · intro r a q b ma mb eq
      simp only [List.mem_cons, Prod.mk.injEq] at ma mb
      rcases ma with ⟨ra, aa⟩ | ma <;> rcases mb with ⟨rb, ab⟩ | mb
      · exact ra.trans rb.symm
      · subst a
        exact False.elim (absent_key absent mb eq.symm)
      · subst b
        exact False.elim (absent_key absent ma eq)
      · exact h.keyUnique r a q b ma mb eq
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, h.ranksNodup⟩
      intro existsRank
      obtain ⟨⟨r, a⟩, mem, eq⟩ := List.mem_map.mp existsRank
      have bound := (h.numbers r a mem).2
      simp only at eq
      omega
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, h.keysNodup⟩
      intro existsKey
      obtain ⟨⟨r, a⟩, mem, eq⟩ := List.mem_map.mp existsKey
      exact absent_key absent mem eq

theorem complete_keeps (check : Checker Id) (s : Book) (rank : Nat) (attempt : Candidate) :
    s.current.active = (completeM check s rank attempt).1.current.active ∧
    ∀ t ∈ s.tips, t ∈ (completeM check s rank attempt).1.tips := by
  cases h : checkedAt s rank attempt with
  | error e => simp [completeM, h, pure]
  | ok pair =>
    rcases pair with ⟨parent, candidate⟩
    cases hc : check parent candidate with
    | error e => simp [completeM, h, hc, bind, pure, retire]
    | ok ok =>
      simp only [completeM, h, hc, bind, pure, retire, List.mem_cons]
      exact ⟨True.intro, fun _ mem => Or.inr mem⟩

private theorem lookup_mem {rank : Nat} {n : Notice} {xs : List (Nat × Notice)}
    (h : xs.lookup rank = some n) : (rank, n) ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons pair rest ih =>
    rcases pair with ⟨k, v⟩
    by_cases eq : k = rank
    · subst k
      simp at h
      subst v
      simp
    · have ne : (rank == k) = false := by simp [Ne.symm eq]
      simp only [List.lookup, ne] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem checkedAt_info {s : Book} {rank : Nat} {attempt : Candidate} {parent candidate}
    (h : checkedAt s rank attempt = .ok (parent, candidate)) :
    (∀ t ∈ s.tips, t.rank ≠ rank) ∧
    ∃ n, (rank, n) ∈ s.notices ∧ ∃ t ∈ s.tips,
      t.rank = n.parent ∧ parent = ⟨t.path, s.current.generation⟩ ∧
      candidate = attempt ∧ AttemptFor n attempt.source := by
  cases absent : (findTip s rank).isSome with
  | true => simp [checkedAt, absent, bind, Except.bind, throw] at h
  | false =>
    cases lookup : s.notices.lookup rank with
    | none => simp [checkedAt, absent, lookup, throw] at h
    | some n =>
      by_cases valid : AttemptFor n attempt.source
      · cases found : findTip s n.parent with
        | none => simp [checkedAt, absent, lookup, valid, found, throw] at h
        | some t =>
          simp [checkedAt, absent, lookup, valid, found, pure] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨?_, n, ?_, t, ?_, ?_, rfl, rfl, valid⟩
          · intro a mem eq
            have hit : (findTip s rank).isSome = true := by
              simp only [findTip, List.find?_isSome]
              exact ⟨a, mem, by simp [eq]⟩
            simp_all
          · exact lookup_mem lookup
          · exact List.mem_of_find?_eq_some found
          · have := List.find?_some found
            simpa using this
      · simp [checkedAt, absent, lookup, valid, bind, Except.bind, throw] at h

theorem first_observed {s : Book} {n : Notice} {rank : Nat}
    (h : first s n = some rank) :
    ∃ actual, (rank, actual) ∈ s.notices ∧ actual.key = n.key := by
  unfold first at h
  cases found : s.notices.find? (fun item => decide (item.2.key = n.key)) with
  | none => simp [found] at h
  | some item =>
    have mem := List.mem_of_find?_eq_some found
    have key := List.find?_some found
    cases item with
    | mk r actual =>
      simp [found] at h
      subst r
      exact ⟨actual, mem, by simpa using key⟩

theorem register_rank (s : Book) (n : Notice) :
    first (register s n).1 n = some (register s n).2 := by
  unfold register
  split
  · assumption
  · simp [first]

theorem register_preserves_first {s : Book} {old n : Notice} {rank : Nat}
    (seen : first s old = some rank) : first (register s n).1 old = some rank := by
  cases h : first s n with
  | some r => simpa [register, h] using seen
  | none =>
    have different : n.key ≠ old.key := by
      intro eq
      have same : first s n = first s old := by simp only [first, eq]
      rw [same, seen] at h
      contradiction
    simp only [register, h]
    change (((s.notices.length + 1, n) :: s.notices).find?
      (fun item => decide (item.2.key = old.key))).map Prod.fst = some rank
    simpa [different, first] using seen

theorem register_idempotent (s : Book) (n : Notice) :
    register (register s n).1 n = register s n := by
  have found := register_rank s n
  cases result : register s n with
  | mk next rank =>
    simp only [result] at found ⊢
    simp [register, found]

/-- A new identity is ordered after every retained notice and checked tip. -/
theorem register_fresh_rank {p root s} (h : Registry p root s) (n : Notice)
    (fresh : first s n = none) :
    (∀ r a, (r, a) ∈ s.notices → r < (register s n).2) ∧
    (∀ t ∈ s.tips, t.rank < (register s n).2) := by
  simp only [register, fresh]
  constructor
  · intro r a mem
    have bound := (h.numbers r a mem).2
    omega
  · intro t mem
    rcases h.associated t mem with zero | ⟨a, notice⟩
    · omega
    · have bound := (h.numbers t.rank a notice).2
      omega

/-- Re-observation of the same parent and original bytes never refreshes
the book, regardless of the new observation's timing metadata. -/
theorem register_same_key {s : Book} {old new : Notice} {rank : Nat}
    (seen : first s old = some rank) (same : old.key = new.key) :
    register s new = (s, rank) := by
  have found : first s new = some rank := by
    simpa [first, ← same] using seen
  simp [register, found]

theorem registry_receive {p root s} (h : Registry p root s) {n : Notice} {s' rank}
    (result : receive s n = .ok (s', rank)) : Registry p root s' := by
  by_cases bound : n.parent > s.notices.length
  · simp [receive, receiveWith, receiveExact, Except.mapError, bound, bind, Except.bind, throw] at result
  · cases decoded : Zcash.Block.Supported.decodeExact
        ⟨n.source.raw, 0, n.source.raw.size⟩ with
    | error e => simp [receive, receiveWith, receiveExact, Except.mapError, bound, decoded, throw] at result
    | ok value =>
      simp [receive, receiveWith, receiveExact, Except.mapError, bound, decoded, pure] at result
      change Except.ok (register s n) = Except.ok (s', rank) at result
      have eq := congrArg Prod.fst (Except.ok.inj result)
      simpa only [eq] using registry_register h n

theorem Registry.first_of_notice {p root s} (h : Registry p root s) {rank : Nat} {n : Notice}
    (mem : (rank, n) ∈ s.notices) : first s n = some rank := by
  have found : (s.notices.find? (fun item => decide (item.2.key = n.key))).isSome := by
    rw [List.find?_isSome]
    exact ⟨(rank, n), mem, by simp⟩
  cases result : first s n with
  | none =>
    unfold first at result
    cases search : s.notices.find? (fun item => decide (item.2.key = n.key)) with
    | none => simp [search] at found
    | some item => simp [search] at result
  | some r =>
    obtain ⟨actual, observed, key⟩ := first_observed result
    have same := h.keyUnique r actual rank n observed mem key
    simp [same]

theorem registered_observation (s : Book) (n : Notice) :
    ∃ actual, ((register s n).2, actual) ∈ (register s n).1.notices ∧
      actual.key = n.key :=
  first_observed (register_rank s n)

theorem complete_duplicate (check : Checker Id) (s : Book) (rank : Nat) (attempt : Candidate)
    (t : Tip) (mem : t ∈ s.tips) (eq : t.rank = rank) :
    completeM check s rank attempt = (s, .duplicate) := by
  have found : (findTip s rank).isSome = true := by
    simp only [findTip, List.find?_isSome]
    exact ⟨t, mem, by simp [eq]⟩
  simp [completeM, checkedAt, found, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure]

theorem complete_success {check : Checker Id} {s : Book} {rank : Nat} {attempt : Candidate}
    {parent : Controller} {candidate : Candidate} {ok : Checked parent candidate}
    (ready : checkedAt s rank attempt = .ok (parent, candidate))
    (accepted : check parent candidate = .ok ok) :
    (completeM check s rank attempt).2 = .checked ∧
    (completeM check s rank attempt).1.tips =
      ⟨rank, (install ok).active⟩ :: s.tips ∧
    (completeM check s rank attempt).1.notices = s.notices := by
  simp [completeM, ready, accepted, bind, pure]

/-- The newly installed occurrence and the checker invocation are tied to the
entire submitted attempt and the current parent scope, not just its hash. -/
theorem complete_attempt_binding {check : Checker Id} {s : Book} {rank : Nat}
    {attempt : Candidate} {parent : Controller} {candidate : Candidate}
    {ok : Checked parent candidate}
    (ready : checkedAt s rank attempt = .ok (parent, candidate))
    (accepted : check parent candidate = .ok ok) :
    ∃ n, (rank, n) ∈ s.notices ∧ ∃ t ∈ s.tips,
      t.rank = n.parent ∧ AttemptFor n attempt.source ∧
      ∃ (checked : Checked ⟨t.path, s.current.generation⟩ attempt),
        check ⟨t.path, s.current.generation⟩ attempt = .ok checked ∧
        (completeM check s rank attempt).1.tips =
          ⟨rank, (install checked).active⟩ :: s.tips ∧
        (install checked).active.records = recorded checked :: t.path.records ∧
        (recorded checked).source = attempt.source ∧
        (recorded checked).before = t.path.state ∧
        (recorded checked).issued = s.current.generation + 1 := by
  obtain ⟨_, n, notice, t, mem, parentRank, rfl, rfl, valid⟩ := checkedAt_info ready
  exact ⟨n, notice, t, mem, parentRank, valid, ok, accepted,
    (complete_success ready accepted).2.1, rfl, rfl, rfl, rfl⟩

/-- Every call which reaches the checker retires the scope and advances the
book revision, including a refused check. -/
theorem complete_attempt_advances {check : Checker Id} {s : Book} {rank : Nat}
    {attempt : Candidate} {parent : Controller} {candidate : Candidate}
    (ready : checkedAt s rank attempt = .ok (parent, candidate)) :
    (completeM check s rank attempt).1.revision = s.revision + 1 ∧
    (completeM check s rank attempt).1.current.generation = s.current.generation + 1 := by
  cases result : check parent candidate <;>
    simp [completeM, ready, result, bind, pure, retire]

theorem complete_preserves_first (check : Checker Id) (s : Book) (rank : Nat)
    (attempt : Candidate) (n : Notice) :
    first (completeM check s rank attempt).1 n = first s n := by
  cases h : checkedAt s rank attempt with
  | error e => simp [completeM, h, pure]
  | ok pair =>
    rcases pair with ⟨parent, candidate⟩
    cases checked : check parent candidate <;>
      simp [completeM, h, checked, bind, pure, first]

/-- Completion never replaces the ordinal assigned to an earlier observation,
including when a later validation attempt supplies different timing evidence. -/
theorem complete_preserves_observation (check : Checker Id) (s : Book) (rank : Nat)
    (attempt : Candidate) {old new : Notice} {firstRank : Nat}
    (seen : first s old = some firstRank) (same : old.key = new.key) :
    register (completeM check s rank attempt).1 new =
      ((completeM check s rank attempt).1, firstRank) := by
  apply register_same_key
  · simpa [complete_preserves_first] using seen
  · exact same

theorem Registry.root_unique {p root s} (h : Registry p root s) {t : Tip}
    (mem : t ∈ s.tips) (zero : t.rank = 0) : t.path = root := by
  have equal := h.unique t mem ⟨0, root⟩ h.rootMember zero
  exact congrArg Tip.path equal

theorem registry_complete {p root s} (h : Registry p root s) {check : Checker Id}
    (sound : Refines p check) (rank : Nat) (attempt : Candidate) :
    Registry p root (completeM check s rank attempt).1 := by
  cases hc : checkedAt s rank attempt with
  | error e => simpa [completeM, hc, pure] using h
  | ok pair =>
    rcases pair with ⟨parent, candidate⟩
    obtain ⟨fresh, n, notice, t, mem, parentRank, rfl, rfl, valid⟩ := checkedAt_info hc
    cases checked : check ⟨t.path, s.current.generation⟩ candidate with
    | error e =>
      apply h.sameTips <;> simp [completeM, hc, checked, bind, pure]
    | ok ok =>
      obtain ⟨edges, ext⟩ := h.rooted t mem
      have extended : Extension p root (edges ++ [recorded ok]) (install ok).active :=
        .next ext (sound _ _ ok checked)
      simp only [completeM, hc, checked, bind, pure]
      refine ⟨h.rootHistory, by simp [h.rootMember], ?_, ?_, ?_, ?_, h.numbers, h.rankUnique, h.keyUnique,
        h.ranksNodup, h.keysNodup⟩
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact ⟨_, extended⟩
        · exact h.rooted a ha
      · intro a ha b hb eq
        simp only [List.mem_cons] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · rfl
        · exact False.elim (fresh b hb eq.symm)
        · exact False.elim (fresh a ha eq)
        · exact h.unique a ha b hb eq
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact Or.inr ⟨n, notice⟩
        · exact h.associated a ha
      · intro a ha nonzero
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact ⟨n, t, notice, by simp [mem], parentRank, recorded ok, rfl, valid, rfl, rfl⟩
        · obtain ⟨notice', parent', hn, hp, rank', edge, records, source, before, state⟩ :=
            h.origin a ha nonzero
          exact ⟨notice', parent', hn, by simp [hp], rank', edge, records, source, before, state⟩

end Zcash.Chain.Historical.Selection
