module

public import Zcash.Chain.Historical.CutProofs
public import Zcash.Chain.Historical.RegistryProofs
public import Zcash.Chain.Historical.PreferenceProofs
public import Zcash.Chain.Historical.WorkProofs
public import Zcash.Chain.Historical.SeedBranchProofs

@[expose] public section

namespace Zcash.Chain.Historical.Selection

open Branch Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Network.Historical Zcash.Validation.Historical.UtxoProvenance

variable {p : Interpreters} {root : Path} {s : Book} {t : Tip} {key : Ticket} {check : Checker Id}

/-- The active controller holds the fresh journal, not necessarily the old
issuance numbers in the admission table. It must still be represented there. -/
structure Managed (p : Interpreters) (root : Path) (s : Book) : Prop where
  registry : Registry p root s
  history : Certified p s.current.active
  represented : ∃ t ∈ s.tips, Matches s.current.active t.path

theorem managed_start (c : Controller) (limits : Limits) (hc : Certified p c.active) :
    Managed p c.active (start c limits) :=
  ⟨registry_start _ _ _ hc, hc, ⟨0,c.active⟩, by simp [start], rfl, ConsensusEq.refl _⟩

theorem Managed.afterConfigure (h : Managed p root s) (limits : Limits) :
    Managed p root (configure s limits) := ⟨registry_configure h.registry limits, h.history, h.represented⟩

theorem Managed.afterRegister (h : Managed p root s) (n : Notice) :
    Managed p root (register s n).1 := by
  refine ⟨registry_register h.registry n, ?_, ?_⟩
  · unfold register; split <;> exact h.history
  · unfold register; split <;> exact h.represented

theorem Managed.afterReceive (h : Managed p root s) {n : Notice} {s' : Book} {rank : Nat}
    (result : receive s n = .ok (s', rank)) : Managed p root s' := by
  by_cases bound : n.parent > s.notices.length
  · simp [receive, receiveWith, receiveExact, Except.mapError, bound, bind, Except.bind, throw] at result
  · cases decoded : Zcash.Block.Supported.decodeExact ⟨n.source.raw, 0, n.source.raw.size⟩ with
    | error e => simp [receive, receiveWith, receiveExact, Except.mapError, bound, decoded, throw] at result
    | ok value =>
      simp [receive, receiveWith, receiveExact, Except.mapError, bound, decoded, pure] at result
      change Except.ok (register s n) = Except.ok (s', rank) at result
      have eq := congrArg Prod.fst (Except.ok.inj result)
      simpa only [eq] using h.afterRegister n

theorem Managed.afterComplete (h : Managed p root s) (sound : Refines p check)
    (rank : Nat) (attempt : Candidate) : Managed p root (completeM check s rank attempt).1 := by
  obtain ⟨same, keep⟩ := complete_keeps check s rank attempt
  obtain ⟨u, mem, rep⟩ := h.represented
  refine ⟨registry_complete h.registry sound rank attempt, ?_, u, keep _ mem, ?_⟩
  · rw [← same]; exact h.history
  · rw [← same]; exact rep

theorem clock_status_iff (e : RuleError) :
    classify (.prepare (.prepare e)) = .timeDeferred ↔ RetryableHeader e := by
  cases e with
  | unsupported _ => simp [classify, RetryableHeader]
  | localFuture => simp [classify, RetryableHeader]
  | rejected _ reason => cases reason <;> simp [classify, RetryableHeader]

theorem consensus_time_rejected :
    classify (.prepare (.prepare (.rejected .prepare .headerTime))) = .rejected := rfl

/-- A pending notice permits a new validation, not just a successful
postcondition. All parent and scope information comes from the live book. -/
theorem attempt_ready {rank : Nat} {n : Notice} {x : Candidate}
    (pending : findTip s rank = none) (notice : s.notices.lookup rank = some n)
    (parent : findTip s n.parent = some t) (valid : AttemptFor n x.source) :
    checkedAt s rank x = .ok (⟨t.path, s.current.generation⟩, x) := by
  simp [checkedAt, pending, notice, parent, valid, pure, Except.pure]

/-- At the next scope the same pending identity is ready again with a fresh
clock. This says nothing about whether the checker will succeed. -/
theorem retry_after_deferral {rank : Nat} {n : Notice} {x : Candidate}
    (pending : findTip s rank = none) (notice : s.notices.lookup rank = some n)
    (parent : findTip s n.parent = some t) (valid : AttemptFor n x.source)
    (deferred : check ⟨t.path, s.current.generation⟩ x = .error (.prepare (.prepare .localFuture)))
    (later : Nat) (forward : x.source.receivedAt ≤ later) (bound : later < 2^64) :
    let next := (completeM check s rank x).1
    let retry : Candidate := ⟨⟨x.source.raw, later⟩, x.receipts⟩
    (completeM check s rank x).2 = .timeDeferred ∧
    next.tips = s.tips ∧ next.notices = s.notices ∧ next.current.active = s.current.active ∧
    checkedAt next rank retry = .ok (⟨t.path, s.current.generation + 1⟩, retry) := by
  have ready := attempt_ready pending notice parent valid
  simp only [completeM, ready, deferred, bind, pure]
  refine ⟨rfl, trivial, trivial, rfl, ?_⟩
  refine attempt_ready (n := n) (t := t) ?_ ?_ ?_ ?_
  · exact pending
  · exact notice
  · exact parent
  exact ⟨valid.1, Nat.le_trans valid.2.1 forward, bound⟩

/-- For the pure checker the submitted receipts themselves are installed.
The staged checker instead uses Script-enriched evidence from `authorize`. -/
theorem pure_attempt_receipts {rank : Nat} {x : Candidate} {c : Controller}
    {ok : Checked c x} (ready : checkedAt s rank x = .ok (c, x))
    (accepted : validate p c x = .ok ok) :
    (completeM (m := Id) (validate p) s rank x).1.tips =
      ⟨rank, (install ok).active⟩ :: s.tips ∧ (recorded ok).result.receipts = x.receipts := by
  obtain ⟨scope, _, done⟩ := validate_steps accepted
  exact ⟨(complete_success (check := validate p) ready accepted).2.1,
    (MixedBlockValidation.finish_success_steps p.blake scope x.receipts ok.result done).2.2.1⟩

theorem permitted_match {a b c : Path} {limits : Limits} (same : Matches a b) :
    Permitted limits c a ↔ Permitted limits c b := by
  obtain ⟨eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, prefixEq⟩ := same
  have anchor : Anchored limits.anchor a.state ↔ Anchored limits.anchor b.state := by
    cases limits.anchor with
    | research | missing => rfl
    | settled height block =>
      have field := (mapEnumeration_iff_equiv _ _).mp prefixEq
      simp only [Anchored, Std.TreeMap.Equiv.getElem?_eq (k := height) field]
  simp only [Permitted, cut, eq, anchor]

theorem Managed.afterRewind (h : Managed p root s) {r : Nat} {s' : Book}
    (ok : rewindKnown s r = .ok s') :
    Managed p root s' ∧ s'.tips = s.tips ∧ s'.notices = s.notices ∧
    s'.current.generation = s.current.generation + 1 ∧
    Permitted s.limits s.current.active s'.current.active ∧
    ∃ old, Extension p s'.current.active old s.current.active := by
  cases found : findTip s r with
  | none => simp [rewindKnown, found, throw] at ok
  | some u =>
    obtain ⟨base, old, cutOk, ext, length, _⟩ := common_cut h.history u
    have mem : u ∈ s.tips := List.mem_of_find?_eq_some found
    by_cases active : assess s.limits s.current.active s.current.active = .checked
    · by_cases policy : assess s.limits s.current.active u.path = .checked
      · by_cases ancestor : cut s.current.active u.path = u.path.records.length
        · by_cases same : Matches base u.path
          · simp [rewindKnown, found, active, policy, ancestor, cutOk, same, pure, Except.pure] at ok
            subst s'
            exact ⟨⟨h.registry.sameTips rfl rfl, (rewind_cut h.history cutOk).1, u, mem, same⟩,
              rfl, rfl, rfl, (permitted_match same).mpr (assess_iff.mp policy), old, ext⟩
          · simp [rewindKnown, found, active, policy, ancestor, cutOk, same, bind, Except.bind, throw] at ok
        · simp [rewindKnown, found, active, policy, ancestor, bind, Except.bind, throw] at ok
      · simp [rewindKnown, found, active, policy, bind, Except.bind, throw] at ok
    · simp [rewindKnown, found, active, bind, Except.bind, throw] at ok

theorem incumbent (h : Managed p root s)
    (ok : Permitted s.limits s.current.active s.current.active) :
    ∃ u ∈ eligible s, Matches s.current.active u.path ∧ score u = s.current.active.state.chainWork := by
  obtain ⟨u, mem, same⟩ := h.represented
  exact ⟨u, eligible_iff.mpr ⟨mem, (permitted_match same).mp ok⟩, same, same.2.2.2.2.1.symm⟩

/-- The selected score is greatest among permitted contenders with work from
their retained headers, independently of their authorization mode. -/
theorem greatest_of_eligible_work (stored : ∀ u ∈ eligible s, SourceTotal u.path (score u))
    (selected : winner s = some t) : Greatest s.tips s.limits s.current.active t := by
  have best := choose_best (work := score) (rank := Tip.rank) (xs := eligible s) selected
  obtain ⟨mem, allowed⟩ := eligible_iff.mp best.1
  refine ⟨mem, allowed, score t, stored t best.1, ?_⟩
  intro u known policy w total
  have eligible := eligible_iff.mpr ⟨known, policy⟩
  rw [total_unique total (stored u eligible)]
  exact best.2 u eligible

theorem greatest (h : Registry p root s) (selected : winner s = some t) :
    Greatest s.tips s.limits s.current.active t :=
  greatest_of_eligible_work (fun _ mem => stored_total (h.certified (eligible_iff.mp mem).1)) selected

/-- Stronger domain: promote the entire comparison set to source acceptance.
These are independent obligations for rivals, not consequences of the
winning switch, checkpoint equality, or mere receipt association. -/
theorem source_greatest {primitives} (h : Registry p root s) (selected : winner s = some t)
    (source : FullSource primitives root)
    (residual : ∀ u ∈ s.tips, Permitted s.limits s.current.active u.path →
      ∀ e ∈ u.path.records.take (u.path.records.length - root.records.length), SourceResidual primitives e) :
    Greatest s.tips s.limits s.current.active t ∧
    ∀ u ∈ eligible s, FullSource primitives u.path ∧ SourceAcceptedHistory primitives u.path.state := by
  refine ⟨greatest h selected, ?_⟩
  intro u member
  obtain ⟨mem, permitted⟩ := eligible_iff.mp member
  obtain ⟨edges, forward⟩ := h.rooted u mem
  have full := forward.fullSource h.rootHistory source (by
    intro e he
    apply residual u mem permitted e
    simpa [forward.records] using he)
  exact ⟨full, full.accepted⟩

theorem reorder (h : Registry p root s) {other : List Tip} (perm : (eligible s).Perm other) :
    winner s = choose score Tip.rank other :=
  choose_perm perm fun a ha b hb => h.unique a (eligible_iff.mp ha).1 b (eligible_iff.mp hb).1

theorem empty_iff : winner s = none ↔ ∀ u ∈ s.tips, ¬ Permitted s.limits s.current.active u.path := by
  rw [winner, choose_none, List.eq_nil_iff_forall_not_mem]
  simp only [eligible_iff, not_and]

theorem nomination (n : nominate s = .ok t) :
    winner s = some t ∧ Permitted s.limits s.current.active s.current.active := by
  unfold nominate at n
  split at n
  · contradiction
  · rename_i u selected
    split at n
    · rename_i permitted
      cases n
      exact ⟨selected, assess_iff.mp permitted⟩
    · contradiction

/-- A nonempty usable set does not authorize replacing an excluded incumbent. -/
theorem excluded (notAllowed : ¬ Permitted s.limits s.current.active s.current.active)
    (someWinner : winner s = some t) : nominate s = .error .activeExcluded := by
  simp [nominate, someWinner, assess_iff, notAllowed]

def publish (check : Checker Id) (s : Book) (key : Ticket) : Result := publishM check s key

theorem stale (old : plan s ≠ .ok key) : publish check s key = ⟨s, .stale, 0, none⟩ := by
  cases n : nominate s with
  | error e => simp [publish, publishM, n, pure]
  | ok t =>
    have diff : key ≠ ticket s t := by
      intro eq
      exact old (by simp [plan, n, eq, Except.map])
    simp [publish, publishM, n, diff, pure]

theorem stale_owner (old : key.generation ≠ s.current.generation ∨ key.revision ≠ s.revision ∨
    key.limits ≠ s.limits ∨ key.profile ≠ s.current.active.state.profile ∨
    key.active ≠ originals s.current.active) : publish check s key = ⟨s, .stale, 0, none⟩ := by
  apply stale
  intro eq
  cases n : nominate s with
  | error e => simp [plan, n, Except.map] at eq
  | ok t =>
    have same : ticket s t = key := by simpa [plan, n, Except.map] using eq
    subst key
    simp [ticket] at old

theorem attempt_stales_ticket {rank : Nat} {x : Candidate} {c candidate}
    (ready : checkedAt s rank x = .ok (c, candidate)) (u : Tip) (publishCheck : Checker Id) :
    let next := (completeM check s rank x).1
    publish publishCheck next (ticket s u) = ⟨next, .stale, 0, none⟩ := by
  apply stale_owner
  left
  rw [(complete_attempt_advances (check := check) ready).2]
  exact Nat.ne_of_lt (Nat.lt_succ_self _)

theorem bound (live : plan s = .ok key) : ∃ t, nominate s = .ok t ∧ key = ticket s t ∧
    publish check s key = finish s t (switchM check s.current (handles s t) (replacement s t)) := by
  cases n : nominate s with
  | error e => simp [plan, n, Except.map] at live
  | ok t =>
    have same : ticket s t = key := by simpa [plan, n, Except.map] using live
    subst key
    exact ⟨t, rfl, rfl, by simp [publish, publishM, n, pure, bind]⟩

private theorem classify_ne (f : Failure) : classify f ≠ .published := by
  unfold classify
  split <;> first | decide | split <;> decide

private theorem finish_success {o : Outcome} (h : (finish s t o).status = .published) :
    o.failure = none ∧ Matches o.published.active t.path ∧
    (finish s t o).book = { s with current := o.published } := by
  cases fail : o.failure with
  | some e => exact False.elim (classify_ne e (by simpa [finish, fail] using h))
  | none =>
    by_cases same : Matches o.published.active t.path
    · exact ⟨rfl, same, by simp [finish, fail, same]⟩
    · simp [finish, fail, same] at h

/-- Even a successful but inconsistent replay is vetoed. Stale requests issue
no work; all attempted scopes, including a failed final step, are retired. -/
theorem refused (failed : (publish check s key).status ≠ .published) :
    let next := (publish check s key).book
    next.current.active = s.current.active ∧ ConsensusEq next.current.active.state s.current.active.state ∧
    (plan s = .ok key → s.current.generation < next.current.generation) := by
  by_cases live : plan s = .ok key
  · obtain ⟨u, _, _, out⟩ := bound (check := check) live
    have fresh := switch_fresh check s.current (handles s u) (replacement s u)
    rw [out] at failed ⊢
    simp only [finish] at failed ⊢
    split <;> simp_all [ConsensusEq.refl]
    split <;> simp_all [ConsensusEq.refl]
  · rw [stale live]
    exact ⟨rfl, ConsensusEq.refl _, fun h => (live h).elim⟩

/-- The principal consumer. The comparison covers every retained checked
occurrence under the explicit policy. A successful result identifies the
recomputed winner, exact retained cut, original suffix, fresh journal and
complete state, not just its hash. -/
theorem publication (h : Managed p root s) (sound : Refines p check)
    (ok : (publish check s key).status = .published) :
    let next := (publish check s key).book
    ∃ t base old fresh,
      key = ticket s t ∧ Greatest s.tips s.limits s.current.active t ∧
      Permitted s.limits s.current.active s.current.active ∧
      rewind s.current.generation s.current.active (handles s t) = .ok base ∧
      base.records.length = key.ancestor ∧ Extension p base old s.current.active ∧
      Extension p base fresh next.current.active ∧ fresh.map Edge.source = (replacement s t).map Candidate.source ∧
      next.current = (switchM check s.current (handles s t) (replacement s t)).published ∧
      (switchM check s.current (handles s t) (replacement s t)).failure = none ∧
      Matches next.current.active t.path ∧ Certified p next.current.active ∧
      s.current.generation < next.current.generation := by
  have live : plan s = .ok key := by
    apply Classical.byContradiction
    intro miss
    rw [stale miss] at ok
    contradiction
  obtain ⟨u, n, same, out⟩ := bound (check := check) live
  obtain ⟨selected, allowed⟩ := nomination n
  obtain ⟨base, old, rewindOk, discarded, length, _⟩ := common_cut h.history u
  rw [out] at ok ⊢
  obtain ⟨success, agreement, published⟩ := finish_success ok
  rw [published]
  cases built : rebuildM check ⟨base, s.current.generation⟩ 0 (replacement s u) with
  | error e => simp [switchM, rewindOk, built, bind, pure, settle] at success
  | ok result =>
    obtain ⟨fresh, forward, sources, _⟩ := rebuild_history sound (base := base) .here built
    simp only [List.nil_append] at forward
    have installed : (switchM check s.current (handles s u) (replacement s u)).published.active = result.active := by
      simp only [switchM, rewindOk, built, bind, pure, settle]
      split <;> rfl
    refine ⟨u, base, old, fresh, same, greatest h.registry selected, allowed, rewindOk, ?_, discarded,
      ?_, sources, rfl, success, agreement, ?_, switch_fresh ..⟩
    · rw [same]; exact length
    · change Extension p base fresh (switchM check s.current (handles s u) (replacement s u)).published.active
      rw [installed]; exact forward
    · exact (switch_success sound h.history success).1

/-- The independent pure original-buffer replay, when present, ends at exactly
this published state. The staged result above does not assume pure determinism
of a transport or of an arbitrary oracle. -/
theorem replay (h : Managed p root s) (ok : (publish (validate p) s key).status = .published) :
    ∃ t base, key = ticket s t ∧ rewind s.current.generation s.current.active (handles s t) = .ok base ∧
      ∀ target, Replay p base.state (replacement s t) target →
        (publish (validate p) s key).book.current.active.state = target := by
  obtain ⟨u, base, _, _, eq, _, _, cutOk, _, _, _, _, installed, success, _⟩ :=
    publication h (validate_refines p) ok
  refine ⟨u, base, eq, cutOk, ?_⟩
  intro target direct
  rw [installed]
  cases built : rebuildM (m := Id) (validate p) ⟨base, s.current.generation⟩ 0 (replacement s u) with
  | error e => simp [switchM, cutOk, built, bind, pure, settle] at success
  | ok result =>
    have eq := replay_equivalence built direct
    simp only [switchM, cutOk, built, bind, pure, settle]
    split <;> exact eq

/-- Policy changes and publication never erase receipt slots. -/
theorem preserved : (publish check s key).book.tips = s.tips ∧
    (publish check s key).book.notices = s.notices := by
  by_cases live : plan s = .ok key
  · obtain ⟨u, _, _, out⟩ := bound (check := check) live
    rw [out]; unfold finish; split <;> try split
    all_goals exact ⟨rfl, rfl⟩
  · rw [stale live]; exact ⟨rfl,rfl⟩

theorem Managed.afterPublish (h : Managed p root s) (sound : Refines p check) (k : Ticket) :
    Managed p root (publish check s k).book := by
  have same := preserved (check := check) (s := s) (key := k)
  have reg := h.registry.sameTips same.1 same.2
  by_cases ok : (publish check s k).status = .published
  · obtain ⟨u, _, _, _, _, best, _, _, _, _, _, _, _, _, agreement, hist, _⟩ := publication h sound ok
    exact ⟨reg, hist, u, same.1.symm ▸ best.1, agreement⟩
  · have eq := (refused ok).1
    exact ⟨reg, eq.symm ▸ h.history, by rw [same.1, eq]; exact h.represented⟩

/-- Do not infer native truth from association. Require the precise projection
and provider contract only on the fresh replacement, plus the old source. -/
theorem authorized {primitives} (h : Managed p root s) (sound : Refines p check)
    (source : FullSource primitives s.current.active) (ok : (publish check s key).status = .published)
    (residual : ∀ edge ∈ (publish check s key).book.current.active.records.take
        (key.selected.length - key.ancestor), SourceResidual primitives edge) :
    let path := (publish check s key).book.current.active
    FullSource primitives path ∧ SourceAcceptedHistory primitives path.state ∧
      PoolLedger.SourceMonetaryHistory path.state := by
  obtain ⟨u, _, _, _, eq, _, _, _, _, _, _, _, installed, success, _⟩ := publication h sound ok
  have len : key.selected.length - key.ancestor = (replacement s u).length := by
    simp [eq, ticket, replacement, originals]
  rw [installed, len] at residual
  obtain ⟨_, _, _, _, _, _, _, _, _, _, full, accepted, monetary⟩ :=
    switch_fullSource sound h.history source success residual
  rw [installed]
  exact ⟨full, accepted, monetary⟩

theorem provenance (h : Managed p root s) (sound : Refines p check) (k : Ticket) :
    let path := (publish check s k).book.current.active
    UtxoProvenance.CertifiedParent p.sha p.blake ((occurrences path).map UtxoProvenance.recordedBlock) path.state ∧
    CheckedHistory.HistoryOf p.blake (occurrences path) path.state ∧
    SaplingHistory.Inventory (occurrences path) path.state ∧
    (∀ pool, ShieldedHistory.Inventory pool (occurrences path) path.state) ∧
    (SaplingTreeValidation.InitialRootAgreement p.pedersen path.state.profile →
      NoteTreeValidation.InitialRootAgreement p.sinsemilla →
      SaplingTreeAt p.pedersen (occurrences path) path.state ∧
      ∀ pool, CheckedTree p.sinsemilla pool (occurrences path) path.state) := by
  have hist := (h.afterPublish sound k).history
  exact ⟨hist.certifiedParent, hist.ledgerEpoch.2.1, hist.inventories.1, hist.inventories.2, hist.checkedTrees⟩

theorem audit_independent (s : Book) (k : Nat) (check : Checker Id) (ticket : Ticket) :
    winner (audit s k).1 = winner s ∧ publish check (audit s k).1 ticket = publish check s ticket :=
  ⟨rfl,rfl⟩

theorem selected_supply (h : Managed p root s) (sound : Refines p check) (k : Nat)
    (backed : (audit (publish check s key).book k).2.backed = true) :
    let path := (publish check s key).book.current.active
    (∃ g, Seed.Certificate g (Seed.entries path) path.state k) ∧
      trackedLedgerValue path.state + path.state.nsmValueBalance ≤
        scheduledTotal (sourceBlockSubsidy path.state.profile.consensus) path.state.height := by
  have a := Seed.audit_supply (h.afterPublish sound key).history backed
  exact ⟨a.1, a.2.2⟩

end Zcash.Chain.Historical.Selection
