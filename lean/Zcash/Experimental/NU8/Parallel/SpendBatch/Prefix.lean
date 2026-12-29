module

public import Zcash.Experimental.NU8.Parallel.SpendBatch

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

open Acceptance Authorization.Shielded

/-- The selected group's chunk plan has ceil(n / width) slots, including a
possible short last chunk. -/
theorem partition_length (width : Width) (xs : List α) :
    (partition width xs).length = (xs.length + (width.val - 1)) / width.val := by
  have hw := width.property.1
  cases xs with
  | nil =>
    rw [partition.eq_def]
    exact (Nat.div_eq_of_lt (by simp; omega)).symm
  | cons x rest =>
    rw [partition.eq_def]
    simp only [List.splitAt_eq, List.length_cons]
    by_cases h : width.val ≤ (x :: rest).length
    · have eq : rest.length + 1 + (width.val - 1) =
          ((x :: rest).drop width.val).length + (width.val - 1) + width.val * 1 := by
        simp only [List.length_drop, List.length_cons] at h ⊢
        omega
      rw [eq, Nat.add_mul_div_left _ _ hw, partition_length]
    · have empty : (x :: rest).drop width.val = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_drop, List.length_cons] at h ⊢
        omega
      rw [empty, partition.eq_def]
      have eq : rest.length + 1 + (width.val - 1) = rest.length + width.val * 1 := by omega
      have shorter : rest.length < width.val := by simp at h; omega
      rw [eq, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt shorter]
      rfl
termination_by xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  have := width.property.1
  omega

/-- The stop chunk is included: an unavailable exchange is charged one slot,
not asserted to have invoked the native worker. -/
def Run.attemptedChunks (r : Run g width mode i quota chunks) : List (List Member) :=
  chunks.take r.aggregateAttempts

def Run.attemptedMembers (r : Run g width mode i quota chunks) : List Member :=
  r.attemptedChunks.flatten

theorem Run.attemptedChunks_length (r : Run g width mode i quota chunks) :
    r.attemptedChunks.length = r.aggregateAttempts := by
  simp [Run.attemptedChunks, Nat.min_eq_left r.call_bounds.1]

theorem Run.attemptedMembers_prefix (r : Run g width mode i quota chunks) :
    r.attemptedMembers <+: chunks.flatten := by
  obtain ⟨post, eq⟩ := List.take_prefix r.aggregateAttempts chunks
  refine ⟨post.flatten, ?_⟩
  simpa [Run.attemptedMembers, Run.attemptedChunks, List.flatten_append] using
    congrArg List.flatten eq

theorem Execution.attemptedMembers_take (r : Execution g width mode quota) :
    r.attemptedMembers = g.members.take r.attemptedMembers.length := by
  have pref : r.attemptedMembers <+: g.members := by
    simpa only [Group.chunks, partition_exact] using r.attemptedMembers_prefix
  obtain ⟨post, eq⟩ := pref
  rw [← eq]
  simp

theorem Execution.attempted_indices (r : Execution g width mode quota) :
    r.attemptedMembers.map Member.index = List.range r.attemptedMembers.length := by
  have within : r.attemptedMembers.length ≤ g.bundle.actions.length := by
    have bound := r.attemptedMembers_prefix.length_le
    simpa [Group.chunks, partition_exact, Group.members] using bound
  calc
    r.attemptedMembers.map Member.index = (g.members.take r.attemptedMembers.length).map Member.index :=
      congrArg (List.map Member.index) r.attemptedMembers_take
    _ = _ := by rw [List.map_take, g.member_indices, List.take_range, Nat.min_eq_left within]

theorem Execution.attempted_member (r : Execution g width mode quota) (j : Nat) :
    r.attemptedMembers[j]? =
      if j < r.attemptedMembers.length then g.bundle.actions[j]?.map (Member.ofAction j) else none := by
  calc
    r.attemptedMembers[j]? = (g.members.take r.attemptedMembers.length)[j]? :=
      congrArg (fun members => members[j]?) r.attemptedMembers_take
    _ = _ := by rw [List.getElem?_take, g.member_at]

/-- `encodingValid` is the canonical signature check on already prepared
members; a member failing it uses no coefficient and stops this chunk's
parse, not necessarily the group (audit/fallback can still proceed). -/
def parsedMembers (encodingValid : Member → Bool) (xs : List Member) : List Member :=
  xs.takeWhile encodingValid

def parsedCoefficientCount (encodingValid : Member → Bool) (xs : List Member) : Nat :=
  (parsedMembers encodingValid xs).length

theorem parsedMembers_prefix (encodingValid : Member → Bool) (xs : List Member) :
    parsedMembers encodingValid xs <+: xs := List.takeWhile_prefix encodingValid

theorem parsedCoefficientCount_le (encodingValid : Member → Bool) (xs : List Member) :
    parsedCoefficientCount encodingValid xs ≤ xs.length :=
  (parsedMembers_prefix encodingValid xs).length_le

/-- Correspondence for a completed exchange after worker key preparation.
`randomBytes` is the logical buffer size, not actual bytes read from the OS.
A decoding failure rejects without a draw for the malformed member. -/
structure Aggregate.Accounted (a : Aggregate g width i xs) (encodingValid : Member → Bool) : Prop where
  logicalBytes : a.randomBytes = 16 * parsedCoefficientCount encodingValid xs
  parsedOnPositive : a.accepted = true → parsedCoefficientCount encodingValid xs = xs.length

theorem Aggregate.Accounted.malformed_negative {a : Aggregate g width i xs}
    (accounted : a.Accounted encodingValid) (short : parsedCoefficientCount encodingValid xs < xs.length) :
    a.accepted = false := by
  cases h : a.accepted with
  | false => rfl
  | true => exact False.elim (Nat.ne_of_lt short (accounted.parsedOnPositive h))

/-- Source members that can use a coefficient, in per-chunk source order.
This may skip a malformed member and its chunk suffix before including
members of the next chunk. -/
def Run.parsedMembersBound (r : Run g width mode i quota chunks) (encodingValid : Member → Bool) :
    List Member := r.attemptedChunks.flatMap (parsedMembers encodingValid)

def Run.parsedCoefficientBound (r : Run g width mode i quota chunks) (encodingValid : Member → Bool) :
    Nat := (r.parsedMembersBound encodingValid).length

def Run.logicalCoefficientBytesBound (r : Run g width mode i quota chunks)
    (encodingValid : Member → Bool) : Nat := 16 * r.parsedCoefficientBound encodingValid

private theorem parsed_flatMap_sublist (encodingValid : Member → Bool) (xs : List (List Member)) :
    (xs.flatMap (parsedMembers encodingValid)).Sublist xs.flatten := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons head tail ih =>
    exact (parsedMembers_prefix encodingValid head).sublist.append ih

theorem Run.parsedMembersBound_sublist (r : Run g width mode i quota chunks)
    (encodingValid : Member → Bool) : (r.parsedMembersBound encodingValid).Sublist r.attemptedMembers :=
  parsed_flatMap_sublist encodingValid r.attemptedChunks

theorem Run.individualBound_le_attemptedMembers (r : Run g width mode i quota chunks) :
    r.individualBound ≤ r.attemptedMembers.length := by
  induction r with
  | done | aggregateUnavailable | quotaRefusal | individualUnavailable =>
    simp [Run.individualBound, Run.attemptedMembers, Run.attemptedChunks, Run.aggregateAttempts]
  | individual _ _ _ _ tail ih | certified _ _ tail ih =>
    simp only [Run.individualBound, Run.attemptedMembers, Run.attemptedChunks, Run.aggregateAttempts,
      List.take_succ_cons, List.flatten_cons, List.length_append] at ih ⊢
    omega

theorem Run.prefix_call_bounds (r : Run g width mode i quota chunks)
    (encodingValid : Member → Bool) :
    r.aggregateAttempts ≤ chunks.length ∧
      r.individualBound ≤ min quota r.attemptedMembers.length ∧
      r.parsedCoefficientBound encodingValid ≤ r.attemptedMembers.length ∧
      r.logicalCoefficientBytesBound encodingValid ≤ 16 * r.attemptedMembers.length := by
  have parse := (r.parsedMembersBound_sublist encodingValid).length_le
  exact ⟨r.call_bounds.1, Nat.le_min.mpr ⟨r.call_bounds.2.1, r.individualBound_le_attemptedMembers⟩,
    parse, Nat.mul_le_mul_left 16 parse⟩

theorem Execution.prefix_call_bounds (r : Execution g width mode quota)
    (encodingValid : Member → Bool) :
    r.aggregateAttempts ≤ (g.members.length + (width.val - 1)) / width.val ∧
      r.individualBound ≤ min quota.val r.attemptedMembers.length ∧
      r.parsedCoefficientBound encodingValid ≤ r.attemptedMembers.length ∧
      r.logicalCoefficientBytesBound encodingValid ≤ 16 * r.attemptedMembers.length := by
  simpa only [Group.chunks, partition_length] using Run.prefix_call_bounds r encodingValid

/-- The terminal operational outcome is independent of any earlier semantic
rejection in this worker row. The individual receipts remain available for
diagnostics; this is not the candidate publication/commit barrier. -/
def Run.stopReason : Run g width mode i quota chunks → Option Refusal
  | .done => none
  | .aggregateUnavailable cause => some (.aggregate i cause)
  | .quotaRefusal (xs := xs) _ _ _ => some (.quota i xs.length quota)
  | .individualUnavailable _ _ _ cause => some (.individuals i cause)
  | .individual _ _ _ _ tail | .certified _ _ tail => tail.stopReason

theorem Run.verdict_eq_stop_or_firstRejected (r : Run g width mode i quota chunks) :
    r.verdict = match r.stopReason with
      | some err => .error err
      | none => .ok (firstRejected r.observedIndividuals) := by
  induction r with
  | done | aggregateUnavailable | quotaRefusal | individualUnavailable => rfl
  | certified _ _ tail ih => exact ih
  | individual _ _ _ answers tail ih =>
    simp only [Run.verdict, Run.stopReason, Run.observedIndividuals, ih]
    cases tail.stopReason <;> simp [Except.map, firstRejected, List.findSome?_append]

def Refusal.ordinal : Refusal → Nat
  | .quota j _ _ | .aggregate j _ | .individuals j _ => j

/-- An operational refusal points to the last entered slot, never to an
earlier rejection or an untouched suffix chunk. -/
theorem Run.stopReason_ordinal (r : Run g width mode i quota chunks)
    (stops : r.stopReason = some reason) : reason.ordinal + 1 = i + r.aggregateAttempts := by
  induction r with
  | done => simp [Run.stopReason] at stops
  | aggregateUnavailable | quotaRefusal | individualUnavailable =>
    simp [Run.stopReason] at stops
    cases stops
    rfl
  | individual _ _ _ _ tail ih | certified _ _ tail ih =>
    have last := ih stops
    simp only [Run.aggregateAttempts]
    omega

theorem Run.aggregateAttempts_of_complete (r : Run g width mode i quota chunks)
    (complete : ∃ v, r.verdict = .ok v) : r.aggregateAttempts = chunks.length := by
  induction r with
  | done => rfl
  | aggregateUnavailable | quotaRefusal | individualUnavailable => simp [Run.verdict] at complete
  | certified _ _ tail ih => simp [Run.aggregateAttempts, ih complete]
  | individual _ _ _ _ tail ih =>
    obtain ⟨v, completed⟩ := complete
    cases t : tail.verdict with
    | error err => simp [Run.verdict, t, Except.map] at completed
    | ok v' => simp [Run.aggregateAttempts, ih ⟨v', t⟩]

theorem Execution.aggregateAttempts_of_complete (r : Execution g width mode quota)
    (complete : ∃ v, r.verdict = .ok v) :
    r.aggregateAttempts = (g.members.length + (width.val - 1)) / width.val := by
  simpa only [Group.chunks, partition_length] using Run.aggregateAttempts_of_complete r complete

/-- Funding the entire roster rules out a quota stop. The native audit worker
preflights this before entering the chunk loop; preflight refusal is not an
attempted chunk of `Run`. -/
theorem Run.no_quota_stop (r : Run g width mode i quota chunks) (funded : chunks.flatten.length ≤ quota)
    (j needed remaining : Nat) : r.stopReason ≠ some (.quota j needed remaining) := by
  induction r with
  | done | aggregateUnavailable | individualUnavailable => simp [Run.stopReason]
  | quotaRefusal _ _ over =>
    simp only [List.flatten_cons, List.length_append] at funded
    omega
  | individual _ _ _ _ tail ih | certified _ _ tail ih =>
    simp only [List.flatten_cons, List.length_append] at funded
    exact ih (by omega)

/-- A negative conditional head issues exactly one ordered vector or stops
before producing one, even if a later chunk will fail operationally. -/
theorem Run.conditional_negative_head (r : Run g width .conditional i quota (xs :: rest))
    (negative : r.headAggregate = some false) (room : xs.length ≤ quota) :
    (∃ rs, r.headIndividualReceipts = some rs ∧ rs.map Receipt.call =
      xs.map Member.call) ∨
    (∃ cause, r.verdict = .error (.individuals i cause) ∧ r.aggregateAttempts = 1 ∧
      r.headIndividualReceipts = none ∧ r.individualBound = xs.length) := by
  cases r with
  | aggregateUnavailable => simp [Run.headAggregate] at negative
  | certified _ cert _ => simp [Run.headAggregate, cert.positive] at negative
  | quotaRefusal _ _ over => omega
  | individualUnavailable _ _ _ cause => exact .inr ⟨cause, rfl, rfl, rfl, rfl⟩
  | individual _ _ _ answers _ => exact .inl ⟨_, rfl, answers.exactCalls⟩

/-- A completed strict run never suppresses a call based on the aggregate
bit. This counts each member exactly once; there is no separate fallback
charge on top of audit. `Run.strict_equivalent` gives its serial verdict. -/
theorem Run.strict_complete_individual_cost (r : Run g width .strict i quota chunks)
    (complete : ∃ v, r.verdict = .ok v) :
    r.observedIndividuals.length = chunks.flatten.length ∧
      r.individualBound = chunks.flatten.length := by
  induction r with
  | done => exact ⟨rfl, rfl⟩
  | aggregateUnavailable | quotaRefusal | individualUnavailable => simp [Run.verdict] at complete
  | certified mode => contradiction
  | individual _ _ _ answers tail ih =>
    obtain ⟨v, completed⟩ := complete
    cases t : tail.verdict with
    | error err => simp [Run.verdict, t, Except.map] at completed
    | ok v' =>
      obtain ⟨seen, cost⟩ := ih ⟨v', t⟩
      have calls := congrArg List.length answers.exactCalls
      simp only [List.length_map] at calls
      simp [Run.observedIndividuals, Run.individualBound, seen, cost, calls]

theorem Execution.strict_complete_individual_cost (r : Execution g width .strict quota)
    (complete : ∃ v, r.verdict = .ok v) :
    r.observedIndividuals.length = g.members.length ∧ r.individualBound = g.members.length := by
  simpa only [Group.chunks, partition_exact] using Run.strict_complete_individual_cost r complete

/-- Unlike a refusal in the chunk loop, a group quota refusal has no chunk
ordinal. `needed` and `available` describe the whole frozen roster. -/
inductive EvaluationRefusal where
  | preflightQuota (needed available : Nat)
  | entered (reason : Refusal)
  deriving DecidableEq, Repr

/-- An admitted batch request either stops at strict quota preflight or
enters the unchanged chunk grammar. Conditional mode never takes this
preflight exit. Admission and transport are separate from this quota test. -/
inductive Evaluation (g : Group p) (width : Width) (mode : Mode) (quota : Quota) where
  | quotaRefused (audit : mode = .strict) (short : quota.val < g.members.length)
  | entered (funded : mode = .strict → g.members.length ≤ quota.val)
      (run : Execution g width mode quota)

theorem Evaluation.eq_quotaRefused (e : Evaluation g width mode quota)
    (audit : mode = .strict) (short : quota.val < g.members.length) :
    e = .quotaRefused audit short := by
  cases e with
  | quotaRefused => rfl
  | entered funded _ => exact False.elim (Nat.not_le_of_lt short (funded audit))

def Evaluation.verdict : Evaluation g width mode quota → Except EvaluationRefusal (Option Nat)
  | .quotaRefused _ _ => .error (.preflightQuota g.members.length quota.val)
  | .entered _ r => r.verdict.mapError .entered

/-- Only a completed rejection is attributed to an invalid Action. An
operational outcome may still carry earlier diagnostic receipts. -/
def Evaluation.invalidAction (e : Evaluation g width mode quota) : Option Nat :=
  match e.verdict with
  | .ok j => j
  | .error _ => none

def Evaluation.attemptedChunks : Evaluation g width mode quota → List (List Member)
  | .quotaRefused _ _ => []
  | .entered _ r => r.attemptedChunks

def Evaluation.observedIndividuals : Evaluation g width mode quota → List Receipt
  | .quotaRefused _ _ => []
  | .entered _ r => r.observedIndividuals

/-- Diagnostic `(start, count)` ranges with a positive chunk result. These
are neither receipts for certified chunks nor a partial group acceptance. -/
def Evaluation.acceptedRanges : Evaluation g width mode quota → List (Nat × Nat)
  | .quotaRefused _ _ => []
  | .entered _ r => positiveRanges r
where
  positiveRanges : {i remaining : Nat} → {chunks : List (List Member)} →
      Run g width mode i remaining chunks → List (Nat × Nat)
    | i, _, _, .individual (xs := xs) _ _ _ answers tail =>
      if answers.receipts.all Receipt.accepted then (i * width.val, xs.length) :: positiveRanges tail
      else positiveRanges tail
    | i, _, _, .certified (xs := xs) _ _ tail => (i * width.val, xs.length) :: positiveRanges tail
    | _, _, _, _ => []

end Zcash.Experimental.NU8.Parallel.SpendBatch
