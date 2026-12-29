module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.Quantified

public section

namespace Downstream.NU8QuantifiedBatch

open Zcash.Experimental.NU8.Parallel
open Zcash.Experimental.NU8.Parallel.SpendBatch hiding Group
open Zcash.Experimental.NU8.Authorization.Shielded (Action)
open Zcash.Primitives

/-- The probability and deterministic conclusions apply to the same original
    Action selected by its index, not to an independently supplied message. -/
theorem selectedAction {p sha q} {g : SpendBatch.Group p} {width : Width} {quota : Quota}
    {a : Action} {i B : Nat} {δ μ : ℚ} (session : Session B) (source : p.Coverage sha q)
    (selected : g.bundle.actions[i]? = some a) (δnonneg : 0 ≤ δ) (μnonneg : 0 ≤ μ)
    (realizes : session.Realizes δ μ) :
    session.probability (ActionError g width quota a) ≤
        (B : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μ) ∧
      ∀ (r : Execution g width .conditional quota) observations,
        r.Observed observations → ¬ TranscriptBad observations → r.verdict = .ok none →
        r.IndividualsMatch Member.individual →
        ∃ tx, p.owner.candidate.prepared.block.view.transactions[g.occurrence]? = some (.v7 tx) ∧
          RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature := by
  refine ⟨session.original_action_error_le source selected δnonneg μnonneg realizes, ?_⟩
  intro run obs seen outside accepted individuals
  exact run.accepted_original_action source seen outside accepted individuals selected

/-- The worker's two-member width-one audit with quota one refuses the
whole roster before the individually affordable first chunk can start. -/
theorem twoMemberAuditQuotaOne {p sha q} {g : SpendBatch.Group p} (source : p.Coverage sha q)
    (admitted : g.WorkerAdmitted) (two : g.members.length = 2) :
    ∃ e : Evaluation g ⟨1, by decide⟩ .strict ⟨1, by decide⟩,
      e.Observed [] ∧ e.verdict = .error (.preflightQuota 2 1) ∧
      e.acceptedRanges = [] ∧ e.invalidAction = none ∧ e.attemptedChunks = [] ∧
      ∃ a : e.Accounting Member.canDecode,
        (e.work a).aggregateCalls = 0 ∧ (e.work a).individualMembers = [] ∧
        (e.work a).logicalCoefficientBytes = 0 := by
  have short : (1 : Nat) < g.members.length := by rw [two]; decide
  obtain ⟨_, e, _, seen, verdict, invalid, ranges, attempts, _, a, work, bytes⟩ :=
    Evaluation.strict_quota_refusal (width := ⟨1, by decide⟩) (quota := ⟨1, by decide⟩)
      source admitted short
  exact ⟨e, seen, by simpa only [two] using verdict, ranges, invalid, attempts, a,
    congrArg Evaluation.Work.aggregateCalls work, congrArg Evaluation.Work.individualMembers work, bytes⟩

end Downstream.NU8QuantifiedBatch
