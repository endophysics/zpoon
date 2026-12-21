module

public import Zcash.Experimental.NU8.Selection.History
public import Zcash.Chain.Historical.RegistryProofs
public import Zcash.Chain.Historical.PreferenceProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Selection.Registry

open Zcash.Chain.Historical
open Zcash.Chain.Historical.Selection (Limits Notice AttemptFor Status choose)

/-- The journal and the mixed-phase checked tips share the same observation
root.  An installed occurrence retains its exact parent, attempt and scope. -/
structure Sound (v : Validators Id) (p : Branch.Interpreters) (root : Branch.Path)
    (s : Book) : Prop where
  journal : Zcash.Chain.Historical.Selection.Registry p root s.journal
  rootMember : (⟨0, ⟨⟨root, []⟩, []⟩⟩ : Tip) ∈ s.tips
  valid : ∀ t ∈ s.tips, Valid v root s.current.session t.path
  unique : ∀ a ∈ s.tips, ∀ b ∈ s.tips, a.rank = b.rank → a = b
  origin : ∀ t ∈ s.tips, t.rank ≠ 0 → ∃ n parent,
    (t.rank, n) ∈ s.journal.notices ∧ parent ∈ s.tips ∧ parent.rank = n.parent ∧
    ∃ (g : Nat) (x : Request) (ok : Checked ⟨parent.path,g,s.current.session⟩ x),
      x.rank = t.rank ∧ AttemptFor n x.block.source ∧
      checkM v ⟨parent.path,g,s.current.session⟩ x = .ok ok ∧
      t.path = (install ok).active

 theorem Sound.same {v p root s s'} (h : Sound v p root s)
    (journal : s'.journal = s.journal) (session : s'.current.session = s.current.session)
    (tips : s'.tips = s.tips) : Sound v p root s' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [journal] using h.journal
  · simpa only [tips] using h.rootMember
  · simpa only [tips, session] using h.valid
  · simpa only [tips] using h.unique
  · rw [session]
    simpa only [tips, journal] using h.origin

theorem sound_start (v : Validators Id) (p : Branch.Interpreters)
    (c : Branch.Controller) (session : Nat) (limits : Limits)
    (history : Branch.Certified p c.active) : Sound v p c.active (start c session limits) := by
  refine ⟨Zcash.Chain.Historical.Selection.registry_start p c limits history, ?_, ?_, ?_, ?_⟩
  · simp [start]
  · intro t mem
    simp only [start, List.mem_singleton] at mem
    subst t
    exact .start
  · simp [start]
  · simp [start]

/-- Each non-root ordinal is the journal's immutable first observation. -/
theorem Sound.first_of_tip {v p root s} (h : Sound v p root s) {t : Tip}
    (mem : t ∈ s.tips) (nonzero : t.rank ≠ 0) :
    ∃ n, (t.rank, n) ∈ s.journal.notices ∧
      Zcash.Chain.Historical.Selection.first s.journal n = some t.rank := by
  obtain ⟨n, _, hn, _, _, _, _, _, _, _, _, _⟩ := h.origin t mem nonzero
  exact ⟨n, hn, h.journal.first_of_notice hn⟩

theorem Sound.root_unique {v p root s} (h : Sound v p root s) {t : Tip}
    (mem : t ∈ s.tips) (zero : t.rank = 0) :
    t.path = ⟨⟨root, []⟩, []⟩ := by
  have eq := h.unique t mem ⟨0, ⟨⟨root, []⟩, []⟩⟩ h.rootMember zero
  exact congrArg Tip.path eq

theorem Sound.configure {v p root s} (h : Sound v p root s) (limits : Limits) :
    Sound v p root (Selection.configure s limits) := by
  exact ⟨Zcash.Chain.Historical.Selection.registry_configure h.journal limits,
    h.rootMember, h.valid, h.unique, h.origin⟩

theorem Sound.register {v p root s} (h : Sound v p root s) (n : Notice) :
    Sound v p root (Selection.register s n).1 := by
  have keep := Zcash.Chain.Historical.Selection.register_keeps s.journal n
  have journal := Zcash.Chain.Historical.Selection.registry_register h.journal n
  cases eq : Zcash.Chain.Historical.Selection.register s.journal n with
  | mk next rank =>
    simp only [eq] at keep journal
    simp only [Selection.register, eq]
    refine ⟨journal, h.rootMember, h.valid, h.unique, ?_⟩
    intro t mem nz
    obtain ⟨notice, parent, hn, hp, parentRank, g, x, ok, xr, attempt, checked, path⟩ := h.origin t mem nz
    exact ⟨notice, parent, keep.2 _ hn, hp, parentRank, g, x, ok, xr, attempt, checked, path⟩

theorem Sound.receive {v p root s} (h : Sound v p root s) {n : Notice} {s' rank}
    (result : Selection.receive s n = .ok (s', rank)) : Sound v p root s' := by
  unfold Selection.receive at result
  split at result
  · contradiction
  · split at result
    · contradiction
    · have eq := congrArg Prod.fst (Except.ok.inj result)
      simpa only [eq] using h.register n

private theorem lookup_mem {rank : Nat} {n : Notice} {xs : List (Nat × Notice)}
    (h : xs.lookup rank = some n) : (rank, n) ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons pair rest ih =>
    rcases pair with ⟨k, value⟩
    by_cases eq : k = rank
    · subst k
      simp at h
      subst value
      simp
    · have ne : (rank == k) = false := by simp [Ne.symm eq]
      simp only [List.lookup, ne] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem checkedAt_info {s : Book} {key : Owner} {x : Request} {parent : Tip}
    (h : checkedAt s key x = .ok parent) :
    (∀ t ∈ s.tips, t.rank ≠ x.rank) ∧
    ∃ n, (x.rank, n) ∈ s.journal.notices ∧ parent ∈ s.tips ∧
      parent.rank = n.parent ∧ AttemptFor n x.block.source := by
  by_cases ownerEq : key = owner s
  · cases absent : (findTip s x.rank).isSome with
    | true => simp [checkedAt, ownerEq, absent, bind, Except.bind, throw] at h
    | false =>
      cases lookup : s.journal.notices.lookup x.rank with
      | none => simp [checkedAt, ownerEq, absent, lookup, throw] at h
      | some n =>
        by_cases valid : AttemptFor n x.block.source
        · cases found : findTip s n.parent with
          | none => simp [checkedAt, ownerEq, absent, lookup, valid, found, throw] at h
          | some t =>
            simp [checkedAt, ownerEq, absent, lookup, valid, found, pure, Except.pure] at h
            subst parent
            refine ⟨?_, n, lookup_mem lookup, List.mem_of_find?_eq_some found, ?_, valid⟩
            · intro a mem eq
              have hit : (findTip s x.rank).isSome = true := by
                simp only [findTip, List.find?_isSome]
                exact ⟨a, mem, by simp [eq]⟩
              simp_all
            · have := List.find?_some found
              simpa using this
        · simp [checkedAt, ownerEq, absent, lookup, valid, bind, Except.bind, throw] at h
  · simp [checkedAt, ownerEq, bind, Except.bind, throw] at h

theorem Sound.complete {v p root s} (h : Sound v p root s) (key : Owner) (x : Request) :
    Sound v p root (completeM v s key x).1 := by
  cases ready : checkedAt s key x with
  | error e => simpa [completeM, ready, pure] using h
  | ok parent =>
    obtain ⟨fresh, n, notice, mem, parentRank, attempt⟩ := checkedAt_info ready
    cases checked : checkM v (parentAt s parent) x with
    | error e =>
      simp only [completeM, ready, checked, bind, pure]
      exact ⟨h.journal.sameTips rfl rfl, h.rootMember, h.valid, h.unique, h.origin⟩
    | ok ok =>
      simp only [completeM, ready, checked, bind, pure]
      refine ⟨h.journal.sameTips rfl rfl, by simp [h.rootMember], ?_, ?_, ?_⟩
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact .next (h.valid parent mem) ok checked
        · exact h.valid t ht
      · intro a ha b hb eq
        simp only [List.mem_cons] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · rfl
        · exact False.elim (fresh b hb eq.symm)
        · exact False.elim (fresh a ha eq)
        · exact h.unique a ha b hb eq
      · intro t ht nz
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact ⟨n, parent, notice, by simp [mem], parentRank, s.current.generation,
            x, ok, rfl, attempt, checked, rfl⟩
        · obtain ⟨n', parent', hn, hp, rank, g, y, cert, yr, source, success, path⟩ := h.origin t ht nz
          exact ⟨n', parent', hn, by simp [hp], rank, g, y, cert, yr, source, success, path⟩

theorem assess_iff {limits : Limits} {a b : Path} :
    assess limits a b = .checked ↔ Permitted limits a b := by
  cases limits with
  | mk anchor retained horizon =>
    cases anchor <;> cases horizon <;> cases h : b.image.phase <;>
      simp [assess, anchored, Permitted, Zcash.Chain.Historical.Selection.Anchored,
        h, Option.any, Acceptance.RetainedCore.Phase.view, Acceptance.State.asState,
        Acceptance.embed] <;> try (split <;> simp_all) <;> try omega
    all_goals split <;> simp_all <;> try omega
    all_goals split <;> simp_all <;> omega

theorem eligible_iff {s : Book} {t : Tip} :
    t ∈ eligible s ↔ t ∈ s.tips ∧ Permitted s.journal.limits s.current.active t.path := by
  simp only [eligible, List.mem_filter, decide_eq_true_eq, assess_iff]

theorem nomination {s : Book} {t : Tip} (n : nominate s = .ok t) :
    winner s = some t ∧ Permitted s.journal.limits s.current.active s.current.active := by
  unfold nominate at n
  split at n
  · split at n <;> contradiction
  · rename_i u selected
    split at n
    · rename_i permitted
      cases n
      exact ⟨selected, assess_iff.mp permitted⟩
    · contradiction

theorem excluded {s : Book} {t : Tip}
    (notAllowed : ¬ Permitted s.journal.limits s.current.active s.current.active)
    (someWinner : winner s = some t) : nominate s = .error .activeExcluded := by
  simp [nominate, someWinner, assess_iff, notAllowed]

theorem reorder {v p root s} (h : Sound v p root s) {other : List Tip}
    (perm : (eligible s).Perm other) : winner s = choose score Tip.rank other :=
  Zcash.Chain.Historical.Selection.choose_perm perm
    (fun a ha b hb => h.unique a (eligible_iff.mp ha).1 b (eligible_iff.mp hb).1)

theorem attempt_ready {s : Book} {x : Request} {n : Notice} {t : Tip}
    (pending : findTip s x.rank = none) (notice : s.journal.notices.lookup x.rank = some n)
    (parent : findTip s n.parent = some t) (valid : AttemptFor n x.block.source) :
    checkedAt s (owner s) x = .ok t := by
  simp [checkedAt, pending, notice, parent, valid, pure, Except.pure]

theorem register_rank (s : Book) (n : Notice) :
    Zcash.Chain.Historical.Selection.first (Selection.register s n).1.journal n =
      some (Selection.register s n).2 := by
  simpa [Selection.register] using Zcash.Chain.Historical.Selection.register_rank s.journal n

theorem register_preserves_first {s : Book} {old n : Notice} {rank : Nat}
    (seen : Zcash.Chain.Historical.Selection.first s.journal old = some rank) :
    Zcash.Chain.Historical.Selection.first (Selection.register s n).1.journal old = some rank := by
  simpa [Selection.register] using
    Zcash.Chain.Historical.Selection.register_preserves_first (n := n) seen

theorem complete_preserves_first (v : Validators Id) (s : Book) (key : Owner)
    (x : Request) (n : Notice) :
    Zcash.Chain.Historical.Selection.first (completeM v s key x).1.journal n =
      Zcash.Chain.Historical.Selection.first s.journal n := by
  cases ready : checkedAt s key x with
  | error e => simp [completeM, ready, pure]
  | ok parent =>
    cases checked : checkM v (parentAt s parent) x <;>
      simp [completeM, ready, checked, bind, pure, attempted,
        Zcash.Chain.Historical.Selection.first]

/-- A refused check keeps the original observation and checked tips, while
retiring its operational owner. -/
theorem complete_refused {v : Validators Id} {s : Book} {key : Owner} {x : Request}
    {parent : Tip} {e : Refusal}
    (ready : checkedAt s key x = .ok parent)
    (refused : checkM v (parentAt s parent) x = .error e) :
    (completeM v s key x).2 = classify e ∧
    (completeM v s key x).1.tips = s.tips ∧
    (completeM v s key x).1.journal.notices = s.journal.notices ∧
    (completeM v s key x).1.current.generation = s.current.generation + 1 := by
  simp [completeM, ready, refused, bind, pure, attempted, retire]

/-- Deferral changes the checking clock, never the received ordinal. -/
theorem retry_after_deferral {v : Validators Id} {s : Book} {x : Request}
    {n : Notice} {t : Tip} {e : Refusal}
    (pending : findTip s x.rank = none)
    (notice : s.journal.notices.lookup x.rank = some n)
    (parent : findTip s n.parent = some t)
    (valid : AttemptFor n x.block.source)
    (deferred : checkM v (parentAt s t) x = .error e)
    (status : classify e = .timeDeferred)
    (later : Nat) (forward : x.block.source.receivedAt ≤ later) (bound : later < 2^64) :
    let next := (completeM v s (owner s) x).1
    let retry : Request := ⟨x.rank, ⟨⟨x.block.source.raw, later⟩, x.block.receipts⟩⟩
    (completeM v s (owner s) x).2 = .timeDeferred ∧
    next.tips = s.tips ∧ next.journal.notices = s.journal.notices ∧
    checkedAt next (owner next) retry = .ok t := by
  have ready := attempt_ready pending notice parent valid
  simp only [completeM, ready, deferred, bind, pure]
  refine ⟨status, rfl, rfl, ?_⟩
  apply attempt_ready (n := n)
  · exact pending
  · exact notice
  · exact parent
  · exact ⟨valid.1, Nat.le_trans valid.2.1 forward, bound⟩

theorem stale_attempt {v : Validators Id} {s : Book} {key : Owner} {x : Request}
    (stale : key ≠ owner s) : completeM v s key x = (s, .stale) := by
  simp [completeM, checkedAt, stale, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure]

theorem duplicate_attempt {v : Validators Id} {s : Book} {x : Request} {t : Tip}
    (mem : t ∈ s.tips) (rank : t.rank = x.rank) :
    completeM v s (owner s) x = (s, .duplicate) := by
  have found : (findTip s x.rank).isSome = true := by
    simp only [findTip, List.find?_isSome]
    exact ⟨t, mem, by simp [rank]⟩
  simp [completeM, checkedAt, found, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure]

theorem pending_attempt {v : Validators Id} {s : Book} {x : Request} {n : Notice}
    (absent : findTip s x.rank = none)
    (notice : s.journal.notices.lookup x.rank = some n)
    (valid : AttemptFor n x.block.source) (parent : findTip s n.parent = none) :
    completeM v s (owner s) x = (s, .pending) := by
  simp [completeM, checkedAt, absent, notice, valid, parent, throw, throwThe, MonadExceptOf.throw, pure]

/-- Every tip ruled out by the actual policy is absent from selection. -/
theorem excluded_tip {s : Book} {t : Tip}
    (excluded : ¬ Permitted s.journal.limits s.current.active t.path) :
    t ∉ eligible s := by
  intro mem
  exact excluded (eligible_iff.mp mem).2

theorem missing_anchor_excludes {s : Book}
    (missing : s.journal.limits.anchor = .missing) : eligible s = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t mem
  have allowed := (eligible_iff.mp mem).2.1
  simp [Zcash.Chain.Historical.Selection.Anchored, missing] at allowed

/-- Unsupported, rejected and blocked attempts do not add a candidate.
Their common property is operational refusal, not consensus invalidity. -/
theorem refusal_does_not_add {v : Validators Id} {s : Book} {key : Owner}
    {x : Request} {parent : Tip} {e : Refusal}
    (ready : checkedAt s key x = .ok parent)
    (refused : checkM v (parentAt s parent) x = .error e)
    (absent : findTip s x.rank = none) :
    findTip (completeM v s key x).1 x.rank = none := by
  simpa [findTip, (complete_refused ready refused).2.1] using absent

theorem winner_best {s : Book} {t : Tip} (selected : winner s = some t) :
    Zcash.Chain.Historical.Selection.Best score Tip.rank (eligible s) t :=
  Zcash.Chain.Historical.Selection.choose_best selected

end Zcash.Experimental.NU8.Selection.Registry
