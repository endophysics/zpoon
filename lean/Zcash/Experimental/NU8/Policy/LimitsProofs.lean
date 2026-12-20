module

public import Zcash.Experimental.NU8.Policy.LimitsExec
public import Zcash.Experimental.NU8.Authorization.Legacy
public import Zcash.Experimental.NU8.Authorization.PQ.Source

@[expose] public section

namespace Zcash.Experimental.NU8.Policy

open Zcash.Upgrades.Historical
open Zcash.Transaction.V7 Zcash.Transaction.Digest.V7

theorem finalCheck_iff (height time : Nat) (t : Tx) :
    finalCheck height time t = true ↔ Final height time t := by
  simp [finalCheck, Final, List.all_eq_true, or_assoc]

theorem timing_iff (height time : Nat) (t : Tx) :
    timing height time t = .ok () ↔ Eligible height time t := by
  unfold timing Eligible
  rw [← finalCheck_iff]
  cases finalCheck height time t <;> simp
  split <;> simp_all
  all_goals try (split <;> simp_all)
  all_goals omega

private theorem fold_counts (initial : Nu7ShieldedCounts) (xs : List Tx) :
    xs.foldl (fun c t => c.add (transactionCounts t)) initial = initial.add (sourceCounts xs) := by
  induction xs generalizing initial with
  | nil => simp [sourceCounts, Nu7ShieldedCounts.zero, Nu7ShieldedCounts.add]
  | cons t ts ih =>
    change ts.foldl (fun c t => c.add (transactionCounts t))
      (initial.add (transactionCounts t)) = initial.add (sourceCounts (t :: ts))
    rw [ih]
    simp [sourceCounts, Nu7ShieldedCounts.add, Nat.add_assoc]

theorem counts_eq_source (xs : List Tx) : counts xs = sourceCounts xs := by
  simpa [counts, Nu7ShieldedCounts.zero, Nu7ShieldedCounts.add] using fold_counts .zero xs

theorem checkLimits_iff (xs : List Tx) : checkLimits xs = .ok () ↔ WithinLimits xs := by
  unfold WithinLimits
  rw [← counts_eq_source xs]
  unfold checkLimits
  split <;> simp_all
  all_goals try (split <;> simp_all)
  all_goals try (split <;> simp_all)
  all_goals try (split <;> simp_all)
  all_goals try (split <;> simp_all)
  all_goals try (split <;> simp_all)
  all_goals try omega
  all_goals
    intro all
    rename_i h
    obtain ⟨x, mem, bad⟩ := h
    exact False.elim (bad (all x mem))

theorem v5_exact_no_joinsplits (cursor : Zcash.Encoding.Fields.Cursor)
    (b : Zcash.Validation.Historical.V5Projection.Body)
    (h : Zcash.Validation.Historical.V5Projection.ExactSource cursor b) : b.sprout = [] := by
  obtain ⟨view, _, rfl⟩ := h
  rfl

theorem counts_no_joinsplits (xs : List Tx)
    (h : ∀ b, Tx.old (.v5 b) ∈ xs → b.sprout = []) :
    (counts xs).joinSplits = 0 := by
  rw [counts_eq_source]
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    have tail : ∀ b, Tx.old (.v5 b) ∈ ts → b.sprout = [] := by
      intro b mem
      exact h b (by simp [mem])
    have rest := ih tail
    cases t with
    | old b =>
      cases b with
      | v5 b =>
        have empty := h b (by simp)
        simp [sourceCounts, Nu7ShieldedCounts.add, transactionCounts, empty, rest]
      | v6 b => simp [sourceCounts, Nu7ShieldedCounts.add, transactionCounts, rest]
    | v7 v => simp [sourceCounts, Nu7ShieldedCounts.add, transactionCounts, rest]

private theorem zip_left_mem {α β : Type} {a : α} {b : β}
    {as : List α} {bs : List β} (h : (a, b) ∈ as.zip bs) : a ∈ as := by
  induction as generalizing bs with
  | nil => simp at h
  | cons x xs ih =>
    cases bs with
    | nil => simp at h
    | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · cases h; simp
      · exact List.mem_cons_of_mem _ (ih h)

theorem transparent_site_input (t : Transparent.Owned) (kind : Transparent.Kind)
    (site : Transparent.Site) (h : site ∈ Transparent.sites t kind) :
    site.owner = t.owner ∧ site.kind = kind ∧
      site.input ∈ (match kind with
        | .legacy => t.body.effects.inputs
        | .pq => t.body.effects.pqInputs) := by
  unfold Transparent.sites at h
  obtain ⟨⟨⟨input, record⟩, index⟩, member, rfl⟩ := List.mem_map.mp h
  have indexed := List.mem_zipIdx member
  have hi := indexed.2.1
  simp only [Nat.zero_add] at hi
  have pairmem : (input, record) ∈
      (match kind with
       | .legacy => t.body.effects.inputs
       | .pq => t.body.effects.pqInputs).zip
      (match t.body.auth with
       | none => []
       | some a => match kind with | .legacy => a.legacy | .pq => a.pq) := by
    have eq := indexed.2.2
    simp only [Nat.sub_zero] at eq
    rw [eq]
    exact List.getElem_mem hi
  exact ⟨rfl, rfl, zip_left_mem pairmem⟩

theorem transparent_site_index (t : Transparent.Owned) (kind : Transparent.Kind)
    (site : Transparent.Site) (h : site ∈ Transparent.sites t kind) :
    (match kind with
      | .legacy => t.body.effects.inputs
      | .pq => t.body.effects.pqInputs)[site.index]? = some site.input := by
  unfold Transparent.sites at h
  obtain ⟨⟨⟨input, record⟩, index⟩, member, rfl⟩ := List.mem_map.mp h
  have indexed := List.mem_zipIdx member
  have hi := indexed.2.1
  simp only [Nat.zero_add, List.length_zip] at hi
  have hi' : index < (match kind with
      | .legacy => t.body.effects.inputs
      | .pq => t.body.effects.pqInputs).length := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have eq := indexed.2.2
  simp only [Nat.sub_zero, List.getElem_zip, Prod.mk.injEq] at eq
  cases kind <;> simp_all

theorem legacy_jobsFor_site (r : Coins.Resolved) (signed : Computed)
    (v : Joined) (roots : Result) (t : Transparent.Owned)
    (body : r.frame.body = .modern v roots) (transparent : v.transparent = some t)
    (job : Authorization.Legacy.Job)
    (member : job ∈ Authorization.Legacy.jobsFor r (some signed)) :
    ∃ site coin message, site ∈ Transparent.sites t .legacy ∧
      job = Authorization.Legacy.job r.frame.request.ordinal t site coin message := by
  simp only [Authorization.Legacy.jobsFor, body, transparent] at member
  obtain ⟨⟨site, coin, message⟩, paired, eq⟩ := List.mem_map.mp member
  exact ⟨site, coin, message, zip_left_mem paired, eq.symm⟩

theorem pq_jobsFor_site (r : Coins.Resolved) (signed : Computed)
    (v : Joined) (roots : Result) (t : Transparent.Owned)
    (body : r.frame.body = .modern v roots) (transparent : v.transparent = some t)
    (job : Authorization.PQ.Job)
    (member : job ∈ Authorization.PQ.jobsFor r (some signed)) :
    ∃ site coin message, site ∈ Transparent.sites t .pq ∧
      job = Authorization.PQ.job r.frame.request.ordinal t site coin message := by
  simp only [Authorization.PQ.jobsFor, body, transparent] at member
  obtain ⟨⟨site, coin, message⟩, paired, eq⟩ := List.mem_map.mp member
  exact ⟨site, coin, message, zip_left_mem paired, eq.symm⟩

theorem legacy_job_transaction_lock (v : Joined) (t : Transparent.Owned)
    (h : v.transparent = some t) (occurrence : Nat) (site : Transparent.Site)
    (coin : LegacySpentCoin) (message : Zcash.Primitives.Blake2b256.Digest) :
    (Authorization.Legacy.job occurrence t site coin message).context.lockTime = txLockTime (.v7 v) := by
  simp [Authorization.Legacy.job, txLockTime, h]

theorem pq_job_transaction_lock (v : Joined) (t : Transparent.Owned)
    (h : v.transparent = some t) (occurrence : Nat) (site : Transparent.Site)
    (coin : Coins.Coin) (message : Zcash.Primitives.Blake2b256.Digest) :
    (Authorization.PQ.job occurrence t site coin message).lockTime = txLockTime (.v7 v) := by
  simp [Authorization.PQ.job, txLockTime, h]

theorem shared_implies_orchard (xs : List Tx)
    (h : (sourceCounts xs).sharedActions ≤ 330) : (sourceCounts xs).orchardActions ≤ 330 :=
  nu7SharedBudget_implies_orchardBound _ h

theorem shared_implies_ironwood (xs : List Tx)
    (h : (sourceCounts xs).sharedActions ≤ 330) : (sourceCounts xs).ironwoodActions ≤ 330 :=
  nu7SharedBudget_implies_ironwoodBound _ h

/-- The selected site itself supplies both input index and input sequence. -/
theorem legacy_job_context (occurrence : Nat) (t : Transparent.Owned)
    (site : Transparent.Site) (coin : LegacySpentCoin) (message : Zcash.Primitives.Blake2b256.Digest)
    (member : site ∈ Transparent.sites t .legacy) :
    site ∈ Transparent.sites t .legacy ∧
    (Authorization.Legacy.job occurrence t site coin message).context.inputIndex = site.index ∧
    (Authorization.Legacy.job occurrence t site coin message).context.lockTime =
      (t.body.effects.lockTime.getD 0).toNat ∧
    (Authorization.Legacy.job occurrence t site coin message).context.sequence = site.input.data.sequence.toNat := by
  exact ⟨member, rfl, rfl, rfl⟩

theorem pq_job_context (occurrence : Nat) (t : Transparent.Owned)
    (site : Transparent.Site) (coin : Coins.Coin) (message : Zcash.Primitives.Blake2b256.Digest)
    (member : site ∈ Transparent.sites t .pq) :
    site ∈ Transparent.sites t .pq ∧
    (Authorization.PQ.job occurrence t site coin message).index = site.index ∧
    (Authorization.PQ.job occurrence t site coin message).lockTime =
      (t.body.effects.lockTime.getD 0).toNat ∧
    (Authorization.PQ.job occurrence t site coin message).sequence = site.input.data.sequence.toNat := by
  exact ⟨member, rfl, rfl, rfl⟩

end Zcash.Experimental.NU8.Policy
