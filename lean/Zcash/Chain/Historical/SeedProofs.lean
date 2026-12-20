module

public import Zcash.Chain.Historical.SeedTraceProofs
public import Zcash.Chain.Historical.SeedExec

@[expose] public section

namespace Zcash.Chain.Historical.Seed

open Zcash.Network.Historical Zcash.Validation.Historical Zcash.Primitives.Historical Branch

variable {g b s : State} {xs ys : List Entry} {k : Nat}

theorem Origin.height (o : Origin g) : g.height = 0 := o.genesis_zero.1

theorem Trace.deployment (t : Trace g xs s) (o : Origin g) : validDeployment s.profile = true := by
  obtain ⟨_, _, h⟩ := o
  rw [t.profile, h.1]
  exact h.2.2.2.2.2.2.1

/-- In particular, predecessor arithmetic below never relies on truncated subtraction. -/
theorem Trace.schedule (t : Trace g xs s) (o : Origin g) {params}
    (selected : s.profile.consensus.nu7 = some params) :
    ∃ a, s.profile.consensus.activations.nu7 = some a ∧ 1 < a ∧ 0 ≤ params.initialNsmValueBalance := by
  have valid := t.deployment o
  simp only [validDeployment, Bool.and_eq_true] at valid
  have ok : validNu7Parameters s.profile.consensus = true := valid.1.2
  cases a : s.profile.consensus.activations.nu7 <;>
    cases blossom : s.profile.consensus.activations.blossom <;>
    simp [validNu7Parameters, selected, a, blossom] at ok ⊢
  omega

theorem Trace.cut (t : Trace g xs s) (o : Origin g) (within : k ≤ xs.length) :
    ∃ middle, Trace g (xs.take k) middle ∧ middle.height = k ∧ Trace middle (xs.drop k) s := by
  have whole : Trace g (xs.take k ++ xs.drop k) s := by simpa using t
  obtain ⟨middle, left, right⟩ := whole.split
  exact ⟨middle, left, by rw [left.length, o.height, List.length_take, Nat.min_eq_left within, Nat.zero_add], right⟩

theorem Certificate.trace (h : Certificate g xs s k) : Trace g xs s := by
  obtain ⟨_, left, _, right⟩ := h.cut
  simpa using left.append right

theorem Certificate.within (h : Certificate g xs s k) : k ≤ xs.length := by
  obtain ⟨_, left, height, _⟩ := h.cut
  rw [left.length, h.origin.height, List.length_take] at height
  omega

/-- Completeness and soundness concern a checked history. A caller cannot
certify a cut merely by supplying a scalar or by truncating an overlong take. -/
theorem Trace.certificate_iff (t : Trace g xs s) (o : Origin g) :
    Certificate g xs s k ↔ k ≤ xs.length ∧ Window s.profile.consensus k ∧
      seed s.profile.consensus ≤ (losses (xs.take k)).sum :=
  ⟨fun h => ⟨h.within, h.window, h.capacity⟩,
    fun ⟨within, window, capacity⟩ => ⟨o, t.cut o within, window, capacity⟩⟩

theorem eligible_iff (c : Consensus) (k : Nat) : eligible c k = true ↔ Window c k := by
  cases p : c.nu7 <;> cases a : c.activations.nu7 <;> simp [eligible, Window, p, a]

theorem inspect_backed {path : Path} (t : Trace g (entries path) path.state) (o : Origin g) :
    (inspect path k).backed = true ↔ Certificate g (entries path) path.state k := by
  rw [t.certificate_iff o]
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, eligible_iff, and_assoc]

theorem inspect_exact {path : Path} (t : Trace g (entries path) path.state) (o : Origin g) :
    (inspect path k).exact = true ↔ Exact g (entries path) path.state k := by
  change ((inspect path k).backed && decide (seed _ = (losses ((entries path).take k)).sum)) = true ↔ _
  rw [Bool.and_eq_true, inspect_backed t o, decide_eq_true_eq]
  rfl

theorem Trace.zero_seed (t : Trace g xs s) (o : Origin g) (within : k ≤ xs.length)
    (window : Window s.profile.consensus k) (zero : seed s.profile.consensus = 0) :
    Certificate g xs s k := by
  obtain ⟨_, left, _, _⟩ := t.cut o within
  exact (t.certificate_iff o).2 ⟨within, window, zero ▸ left.sum_nonnegative⟩

theorem Trace.no_seed (t : Trace g xs s) (o : Origin g) (within : k ≤ xs.length)
    (absent : s.profile.consensus.nu7 = none) : Certificate g xs s k :=
  t.zero_seed o within (.inl absent) (by simp [seed, absent])

theorem shortfall (less : (losses (xs.take k)).sum < seed s.profile.consensus) :
    ¬ Certificate g xs s k := fun h => (Int.not_le.mpr less) h.capacity

theorem Certificate.funded (h : Certificate g xs s k) : seed s.profile.consensus ≤ (losses xs).sum := by
  obtain ⟨_, left, _, right⟩ := h.cut
  exact Int.le_trans h.capacity (by simpa using left.monotone right)

/-- Forward preservation includes crossing activation; it uses the future
budget at the preserved cut, not the pre-event stored inequality. -/
theorem Certificate.extend (h : Certificate g xs b k) (more : Trace b ys s) :
    Certificate g (xs ++ ys) s k := by
  rw [(h.trace.append more).certificate_iff h.origin, more.profile, List.take_append_of_le_length h.within]
  exact ⟨by have := h.within; simp; omega, h.window, h.capacity⟩

theorem Certificate.retain (h : Certificate g (xs ++ ys) s k) (left : Trace g xs b)
    (right : Trace b ys s) (contains : k ≤ xs.length) : Certificate g xs b k := by
  have win := h.window
  have cap := h.capacity
  rw [right.profile] at win cap
  rw [List.take_append_of_le_length contains] at cap
  exact (left.certificate_iff h.origin).2 ⟨contains, win, cap⟩

/-- If the removed portion starts at or after NU6, *all* its checked losses
are zero. A checkpoint in that portion can be moved to the earlier cut. -/
theorem Certificate.relocate (h : Certificate g (xs ++ ys) s k) (left : Trace g xs b)
    (right : Trace b ys s) (earlier : xs.length ≤ k)
    (active : sourceActiveAt b.profile.consensus.activations.nu6 (b.height + 1) = true) :
    Certificate g xs b xs.length := by
  have win := h.window
  have cap := h.funded
  rw [right.profile] at win cap
  rw [left.nu6_constant right active] at cap
  refine (left.certificate_iff h.origin).2 ⟨Nat.le_refl _, ?_, by simpa using cap⟩
  rcases win with none | ⟨a, deployment, before⟩
  · exact .inl none
  · exact .inr ⟨a, deployment, Nat.lt_of_le_of_lt earlier before⟩

/-- The issued plus stored reserve bound before storage does not require,
and in particular does not manufacture, future backing. -/
theorem Trace.before_storage (t : Trace g xs s) (o : Origin g) (window : Window s.profile.consensus s.height) :
    storedNsmSeedCredit s.profile.consensus s.height = 0 ∧
    trackedLedgerValue s + s.nsmValueBalance ≤ scheduledTotal (sourceBlockSubsidy s.profile.consensus) s.height := by
  have zero : storedNsmSeedCredit s.profile.consensus s.height = 0 := by
    rcases window with none | ⟨a, atA, before⟩
    · simp [storedNsmSeedCredit, none]
    · cases p : s.profile.consensus.nu7 <;> simp [storedNsmSeedCredit, atA, p, Nat.not_le.mpr before]
  exact ⟨zero, sourceScheduledSupplyBound s (losses xs) (t.conservation o) (by
    unfold SourceSeedToUnclaim; rw [zero]; exact t.sum_nonnegative)⟩

theorem Certificate.credit (h : Certificate g xs s k) : SourceSeedToUnclaim s (losses xs) := by
  have cap := h.funded
  have nonneg := h.trace.sum_nonnegative
  unfold SourceSeedToUnclaim
  cases p : s.profile.consensus.nu7 <;> cases a : s.profile.consensus.activations.nu7 <;>
    simp [storedNsmSeedCredit, seed, p, a] at cap ⊢ <;> first | assumption | split <;> assumption

theorem Certificate.supply (h : Certificate g xs s k) :
    trackedLedgerValue s + s.nsmValueBalance ≤ scheduledTotal (sourceBlockSubsidy s.profile.consensus) s.height :=
  sourceScheduledSupplyBound s (losses xs) (h.trace.conservation h.origin) h.credit

/-- A justified checkpoint bounds actual tracked supply by the normalized
inclusive schedule, with the same checked loss inventory and genesis opening.
It does not assert backing for an unauthenticated public prefix. -/
theorem Certificate.modeled_inclusive_supply (h : Certificate g xs s k) :
    let opening := scheduledTotal (sourceBlockSubsidy g.profile.consensus) g.height -
      (trackedLedgerValue g + g.nsmValueBalance)
    (opening :: losses xs).length = s.height + 1 ∧
    trackedLedgerValue s + s.nsmValueBalance =
      inclusiveSchedule (modeledIssuance s.profile.consensus) s.height +
        storedNsmSeedCredit s.profile.consensus s.height - (opening :: losses xs).sum ∧
    trackedLedgerValue s + s.nsmValueBalance ≤
      inclusiveSchedule (modeledIssuance s.profile.consensus) s.height := by
  obtain ⟨len, law⟩ := h.trace.modeled_inclusive_conservation h.origin
  exact ⟨len, law, by rw [modeled_inclusive_schedule]; exact h.supply⟩

/-- At the logical predecessor the difference between the two views is
precisely the selected seed, offset only by losses on this history. -/
theorem Trace.predecessor (t : Trace g xs s) (o : Origin g) {p a}
    (params : s.profile.consensus.nu7 = some p) (schedule : s.profile.consensus.activations.nu7 = some a)
    (atPred : s.height = a - 1) :
    1 < a ∧ storedNsmSeedCredit s.profile.consensus s.height = 0 ∧
    s.logicalNsmValueBalance = s.nsmValueBalance + p.initialNsmValueBalance ∧
    (trackedLedgerValue s + s.logicalNsmValueBalance ≤ scheduledTotal (sourceBlockSubsidy s.profile.consensus) s.height ↔
      p.initialNsmValueBalance ≤ (losses xs).sum) := by
  obtain ⟨_, present, pos, _⟩ := t.schedule o params
  rw [schedule] at present
  cases present
  have zero := (t.before_storage o (.inr ⟨a, schedule, by omega⟩)).1
  have view : s.logicalNsmValueBalance = s.nsmValueBalance + p.initialNsmValueBalance := by
    simp [State.logicalNsmValueBalance, params, schedule, Zcash.Accounting.Historical.nsmLogicalReserve, atPred]
  have law := t.conservation o
  exact ⟨pos, zero, view, by omega⟩

theorem Certificate.logical_supply (h : Certificate g xs s k) :
    trackedLedgerValue s + s.logicalNsmValueBalance ≤ scheduledTotal (sourceBlockSubsidy s.profile.consensus) s.height := by
  cases params : s.profile.consensus.nu7 with
  | none => simpa [State.logicalNsmValueBalance, params] using h.supply
  | some p =>
    obtain ⟨a, schedule, _, _⟩ := h.trace.schedule h.origin params
    by_cases pred : s.height = a - 1
    · apply (h.trace.predecessor h.origin params schedule pred).2.2.2.mpr
      simpa [seed, params] using h.funded
    · simpa [State.logicalNsmValueBalance, params, schedule, Zcash.Accounting.Historical.nsmLogicalReserve, pred]
        using h.supply

/-- Exactly the activation step stores the selected seed. The debit and
mandatory removal are the original source recurrence, not new losses. -/
theorem Trace.seed_event (t : Trace g xs b) (o : Origin g) {e : Entry} (parent : e.before = b)
    (step : SourcePreparedStep e.before e.block e.receivedAt e.prepared e.receipts e.after)
    {p a} (params : b.profile.consensus.nu7 = some p) (schedule : b.profile.consensus.activations.nu7 = some a) :
    1 < a ∧ e.after.nsmValueBalance - b.nsmValueBalance =
      sourceNsmFeeContribution b.profile.consensus (b.height + 1) e.prepared.feeTotal -
      sourceAdditionalBlockSubsidy b.profile.consensus (b.height + 1) b.nsmValueBalance +
      (if b.height + 1 = a then p.initialNsmValueBalance else 0) ∧
    (a ≤ e.after.height → e.after.logicalNsmValueBalance = e.after.nsmValueBalance) := by
  obtain ⟨_, present, pos, _⟩ := t.schedule o params
  rw [schedule] at present
  cases present
  have recurrence := step.stored_nsm_delta
  have same := step.nsm_installation.1
  rw [parent] at recurrence same
  refine ⟨pos, ?_, ?_⟩
  · rw [recurrence]
    simp only [storedNsmSeedCredit, params, schedule]
    split <;> split <;> split <;> omega
  · intro after
    have different : e.after.height ≠ a - 1 := by omega
    simp [State.logicalNsmValueBalance, same, params, schedule, Zcash.Accounting.Historical.nsmLogicalReserve, different]

/-- Source consumer: the original genesis, each raw projection, checked step
and exact native meanings belong to this particular occurrence sequence. -/
theorem SourceTrace.supply {primitives} (source : SourceTrace primitives g (xs ++ ys) s)
    (window : Window s.profile.consensus xs.length) (capacity : seed s.profile.consensus ≤ (losses xs).sum) :
    SourceAcceptedHistory primitives s ∧ Certificate g (xs ++ ys) s xs.length ∧
    SourceSeedToUnclaim s (losses (xs ++ ys)) ∧
    trackedLedgerValue s + s.nsmValueBalance ≤ scheduledTotal (sourceBlockSubsidy s.profile.consensus) s.height := by
  obtain ⟨middle, left, right⟩ := source.trace.split
  rw [right.profile] at window capacity
  have checkpoint : Certificate g xs middle xs.length :=
    (left.certificate_iff source.origin).2 ⟨Nat.le_refl _, window, by simpa using capacity⟩
  have result := checkpoint.extend right
  exact ⟨source.accepted, result, result.credit, result.supply⟩

end Zcash.Chain.Historical.Seed
