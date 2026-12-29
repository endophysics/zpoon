module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.Prefix

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

open Acceptance

/-- Work on one exact chunk, including a failed or lost exchange. An admitted
vector may be fully consumed even when its reply is lost. A short read here
counts words delivered to the verifier, not partial reads by the OS. -/
inductive AggregateWork (parsed : Nat) where
  | notInvoked
  | beforeAllocation
  | fillFailed (nonempty : 0 < parsed)
  | drawRefused (nonempty : 0 < parsed)
  | admitted (wordReads : Fin (2 * parsed + 1))

namespace AggregateWork

/-- Successful completion consumes both words for every allocated coefficient. -/
def completed (parsed : Nat) : AggregateWork parsed :=
  .admitted ⟨2 * parsed, Nat.lt_succ_self _⟩

/-- The worker's aggregate method (preparation rejection is not an invocation). -/
def calls : AggregateWork parsed → Nat
  | .notInvoked => 0
  | _ => 1

/-- Full logical capacity requested, even if a fill fails. -/
def requested : AggregateWork parsed → Nat
  | .notInvoked | .beforeAllocation => 0
  | _ => parsed

/-- Coefficient slots whose fill completed, before zero/duplicate checks. -/
def filled : AggregateWork parsed → Nat
  | .drawRefused _ | .admitted _ => parsed
  | _ => 0

/-- Complete pairs of little-endian `u64` words delivered to the verifier. -/
def drawn : AggregateWork parsed → Nat
  | .admitted words => words.val / 2
  | _ => 0

/-- The worker's outward entropy error covers failed fill and disallowed
draws, not an interrupted verifier or a lost transport reply. -/
def EntropyRefusal : AggregateWork parsed → Prop
  | .fillFailed _ | .drawRefused _ => True
  | _ => False

private theorem calls_le (work : AggregateWork parsed) : work.calls ≤ 1 := by
  cases work <;> simp [calls]

private theorem requested_le (work : AggregateWork parsed) : work.requested ≤ parsed := by
  cases work <;> simp [requested]

private theorem filled_le (work : AggregateWork parsed) : work.filled ≤ work.requested := by
  cases work <;> simp [filled, requested]

private theorem drawn_le (work : AggregateWork parsed) : work.drawn ≤ work.filled := by
  cases work with
  | admitted words =>
    have within := words.isLt
    simp only [drawn, filled]
    omega
  | _ => simp [drawn]

end AggregateWork

variable {p : Parallel.Plan} {g : Group p} {width : Width} {mode : Mode}

/-- Per-row accounting evidence indexed by the existing `Run`, not another
execution grammar. A terminal failed exchange need not reveal its native
work. Supplying this evidence requires the appropriate worker observation or
correspondence; the unconditional ceilings are in `Run.prefix_call_bounds`.
A failed individual exchange can have launched a prefix of one ordered pass,
but returns no individual vector to the collector. -/
inductive Run.Accounting (encodingValid : Member → Bool) :
    {i quota : Nat} → {chunks : List (List Member)} → Run g width mode i quota chunks → Type where
  | done : Accounting encodingValid (.done (i := i) (quota := quota))
  | aggregateUnavailable {cause : ProviderFailure}
      (work : AggregateWork (parsedCoefficientCount encodingValid xs))
      (entropy : cause = .entropy → work.EntropyRefusal) :
      Accounting encodingValid
        (.aggregateUnavailable (i := i) (quota := quota) (xs := xs) (rest := rest) cause)
  | quotaRefusal {a : Aggregate g width i xs} {need : mode.needsIndividuals a.accepted}
      {over : quota < xs.length} (accounted : a.Accounted encodingValid) :
      Accounting encodingValid (.quotaRefusal (rest := rest) a need over)
  | individualUnavailable {a : Aggregate g width i xs} {need : mode.needsIndividuals a.accepted}
      {room : xs.length ≤ quota} {cause : ProviderFailure} (accounted : a.Accounted encodingValid)
      (launched : Fin (xs.length + 1)) :
      Accounting encodingValid (.individualUnavailable (rest := rest) a need room cause)
  | individual {a : Aggregate g width i xs} {need : mode.needsIndividuals a.accepted}
      {room : xs.length ≤ quota} {answers : Individuals xs}
      {later : Run g width mode (i+1) (quota-xs.length) rest}
      (accounted : a.Accounted encodingValid) (tail : Accounting encodingValid later) :
      Accounting encodingValid (.individual a need room answers later)
  | certified {conditional : mode = .conditional} {cert : Certificate g width i xs}
      {later : Run g width mode (i+1) quota rest}
      (accounted : cert.report.Accounted encodingValid) (tail : Accounting encodingValid later) :
      Accounting encodingValid (.certified conditional cert later)

/-- One slot in the observed/bounded prefix; no regrouping or replay. -/
structure ChunkWork (encodingValid : Member → Bool) where
  members : List Member
  aggregate : AggregateWork (parsedCoefficientCount encodingValid members)
  individualCount : Nat

namespace Run.Accounting

def charges : {r : Run g width mode i quota chunks} →
    Run.Accounting encodingValid r → List (ChunkWork encodingValid)
  | _, .done => []
  | _, .aggregateUnavailable (xs := xs) work _ => [⟨xs, work, 0⟩]
  | _, .quotaRefusal (xs := xs) _ =>
    [⟨xs, .completed (parsedCoefficientCount encodingValid xs), 0⟩]
  | _, .individualUnavailable (xs := xs) _ launched =>
    [⟨xs, .completed (parsedCoefficientCount encodingValid xs), launched.val⟩]
  | _, .individual (xs := xs) _ later =>
    ⟨xs, .completed (parsedCoefficientCount encodingValid xs), xs.length⟩ :: later.charges
  | _, .certified (xs := xs) _ later =>
    ⟨xs, .completed (parsedCoefficientCount encodingValid xs), 0⟩ :: later.charges

/-- Even the charge for an unavailable exchange is tied to its source chunk,
regardless of whether it performed any work. -/
theorem charges_members {r : Run g width mode i quota chunks} (a : Run.Accounting encodingValid r) :
    a.charges.map ChunkWork.members = r.attemptedChunks := by
  induction a <;> simp [charges, Run.attemptedChunks, Run.aggregateAttempts, *]

def aggregateCalls (a : Run.Accounting encodingValid r) : Nat :=
  (a.charges.map fun c => c.aggregate.calls).sum

def requestedCoefficients (a : Run.Accounting encodingValid r) : Nat :=
  (a.charges.map fun c => c.aggregate.requested).sum

def logicalCoefficientBytes (a : Run.Accounting encodingValid r) : Nat :=
  16 * a.requestedCoefficients

def filledCoefficients (a : Run.Accounting encodingValid r) : Nat :=
  (a.charges.map fun c => c.aggregate.filled).sum

def drawnCoefficients (a : Run.Accounting encodingValid r) : Nat :=
  (a.charges.map fun c => c.aggregate.drawn).sum

def individualMembers (a : Run.Accounting encodingValid r) : List Member :=
  a.charges.flatMap fun c => c.members.take c.individualCount

private theorem take_flatMap_sublist (xs : List (ChunkWork encodingValid)) :
    (xs.flatMap fun c => c.members.take c.individualCount).Sublist
      (xs.map ChunkWork.members).flatten := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons head tail ih => exact (List.take_sublist _ _).append ih

theorem individualMembers_sublist (a : Run.Accounting encodingValid r) :
    a.individualMembers.Sublist r.attemptedMembers := by
  simpa only [individualMembers, Run.attemptedMembers, a.charges_members] using
    take_flatMap_sublist a.charges

/-- A source-call subsequence, not just a set of keys or signatures. The
original Action index is retained even when all other bytes are repeated. -/
theorem source_individual_calls {r : Execution g width mode quota} (a : Run.Accounting encodingValid r) :
    (a.individualMembers.map Member.call).Sublist (g.members.map Member.call) := by
  have sub := a.individualMembers_sublist.trans r.attemptedMembers_prefix.sublist
  simpa only [Group.chunks, partition_exact] using sub.map Member.call

theorem individual_cost (a : Run.Accounting encodingValid r) :
    r.observedIndividuals.length ≤ a.individualMembers.length ∧
      a.individualMembers.length ≤ r.individualBound := by
  induction a with
  | done | aggregateUnavailable | quotaRefusal => simp [charges, individualMembers, Run.observedIndividuals,
      Run.individualBound]
  | individualUnavailable _ launched =>
    simp [charges, individualMembers, Run.observedIndividuals, Run.individualBound, Nat.min_le_right]
  | individual accounted tail ih =>
    rename_i answers later
    have count := congrArg List.length answers.exactCalls
    simp only [List.length_map] at count
    simp only [charges, individualMembers, List.flatMap_cons, List.take_length, List.length_append,
      Run.observedIndividuals, Run.individualBound] at ih ⊢
    omega
  | certified _ tail ih =>
    simpa [charges, individualMembers, Run.observedIndividuals, Run.individualBound] using ih

private theorem sum_map_le {f h : α → Nat} (xs : List α) (le : ∀ x, f x ≤ h x) :
    (xs.map f).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih => exact Nat.add_le_add (le x) ih

private theorem sum_parsed (xs : List (ChunkWork encodingValid)) :
    (xs.map fun c => parsedCoefficientCount encodingValid c.members).sum =
      ((xs.map ChunkWork.members).flatMap (parsedMembers encodingValid)).length := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ← ih]
    rfl

theorem aggregate_cost (a : Run.Accounting encodingValid r) :
    a.aggregateCalls ≤ r.aggregateAttempts ∧
      a.drawnCoefficients ≤ a.filledCoefficients ∧
      a.filledCoefficients ≤ a.requestedCoefficients ∧
      a.requestedCoefficients ≤ r.parsedCoefficientBound encodingValid := by
  have parsed := sum_map_le a.charges (fun c => c.aggregate.requested_le)
  rw [sum_parsed, a.charges_members] at parsed
  refine ⟨?_, sum_map_le _ (fun c => c.aggregate.drawn_le),
    sum_map_le _ (fun c => c.aggregate.filled_le), parsed⟩
  have slots := sum_map_le a.charges (h := fun _ => 1) (fun c => c.aggregate.calls_le)
  have count := congrArg List.length a.charges_members
  simp only [List.length_map, r.attemptedChunks_length] at count
  have sumOnes (ys : List (ChunkWork encodingValid)) :
      (ys.map fun _ => (1 : Nat)).sum = ys.length := by
    induction ys <;> simp [*, Nat.add_comm]
  rw [sumOnes, count] at slots
  exact slots

/-- Actual charged work, relative to the entered source prefix. The failed
chunk may be short and never increases the work past the original roster.
Audit and fallback use the same individual-call budget. -/
theorem prefix_cost {r : Execution g width mode quota} (a : Run.Accounting encodingValid r) :
    a.aggregateCalls ≤ (g.members.length + (width.val - 1)) / width.val ∧
      a.individualMembers.length ≤ min quota.val r.attemptedMembers.length ∧
      a.logicalCoefficientBytes ≤ 16 * r.attemptedMembers.length ∧
      r.attemptedMembers.length ≤ g.members.length := by
  obtain ⟨aggregate, individual, parsed, _⟩ := Execution.prefix_call_bounds r encodingValid
  refine ⟨Nat.le_trans a.aggregate_cost.1 aggregate, Nat.le_trans a.individual_cost.2 individual,
    Nat.mul_le_mul_left 16 (Nat.le_trans a.aggregate_cost.2.2.2 parsed), ?_⟩
  simpa only [Group.chunks, partition_exact] using r.attemptedMembers_prefix.length_le

end Run.Accounting

/-- Preflight creates no work evidence. Once entered, all accounting
evidence is that of the original source-indexed execution. -/
def Evaluation.Accounting (encodingValid : Member → Bool) : Evaluation g width mode quota → Type
  | .quotaRefused _ _ => Unit
  | .entered _ r => Run.Accounting encodingValid r

structure Evaluation.Work where
  aggregateCalls : Nat
  individualMembers : List Member
  requestedCoefficients : Nat
  filledCoefficients : Nat
  drawnCoefficients : Nat

def Evaluation.Work.logicalCoefficientBytes (work : Evaluation.Work) : Nat :=
  16 * work.requestedCoefficients

def Evaluation.work (e : Evaluation g width mode quota) (a : e.Accounting encodingValid) :
    Evaluation.Work :=
  match e with
  | .quotaRefused _ _ => ⟨0, [], 0, 0, 0⟩
  | .entered _ _ => ⟨a.aggregateCalls, a.individualMembers, a.requestedCoefficients,
      a.filledCoefficients, a.drawnCoefficients⟩

/-- The ceiling applies to all admitted requests, including preflight
refusal. The entered case uses the existing prefix accounting unchanged. -/
theorem Evaluation.prefix_cost (e : Evaluation g width mode quota)
    (a : e.Accounting encodingValid) :
    let work := e.work a
    let attempted := e.attemptedChunks.flatten.length
    work.aggregateCalls ≤ (g.members.length + (width.val - 1)) / width.val ∧
      work.individualMembers.length ≤ min quota.val attempted ∧
      work.logicalCoefficientBytes ≤ 16 * attempted ∧ attempted ≤ g.members.length := by
  cases e with
  | quotaRefused => simp [Evaluation.work, Evaluation.Work.logicalCoefficientBytes,
      Evaluation.attemptedChunks]
  | entered _ r => exact Run.Accounting.prefix_cost (r := r) a

end Zcash.Experimental.NU8.Parallel.SpendBatch
