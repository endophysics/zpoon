module

public import Zcash.Experimental.NU8.Zip219.RuleExec

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219
open Zcash.Network.Historical Zcash.Upgrades.Historical

theorem validProfile_iff (p : Profile) : validProfile p = true ↔ Deployment p := by
  have atHeight (a : Option Nat) : a.all (· < 2^32) = true ↔
      ∀ h, a = some h → h < 2^32 := by cases a <;> simp
  simp only [validProfile, Bool.and_eq_true, List.all_eq_true, atHeight, decide_eq_true_eq,
    Deployment, and_assoc]

theorem resolve_iff (p : Profile) (cut : CandidateContext) (active : Bool) :
    resolve p cut = .ok active ↔ Context p cut active := by
  have selected : activeAt p.consensus.activations.nu8 (cut.parent.height + 1) = true ↔
      Applies p cut := by
    cases e : p.consensus.activations.nu8 <;> simp [Applies, activeAt, e]
  simp only [Context, ← validProfile_iff, ← selected, Successor]
  unfold resolve
  split
  · rename_i h; simp at h; simp [h]
  split
  · rename_i h; simp at h; simp; omega
  · rename_i valid next
    simp at valid next
    simp only [valid, next.1, true_and, Except.ok.injEq]
    cases active <;> cases activeAt p.consensus.activations.nu8 (cut.parent.height + 1) <;> simp <;> omega

theorem resolve_scheduled (p : Profile) (valid : Deployment p) (cut : CandidateContext)
    (next : Successor cut) {a : Nat} (scheduled : p.consensus.activations.nu8 = some a) :
    resolve p cut = .ok (decide (a ≤ cut.height)) := by
  apply (resolve_iff ..).2
  exact ⟨valid, next, by simp [Applies, scheduled, next.1]⟩

/-- A-1, A, and A+1 are successors of three different supplied parents. -/
theorem boundary (p : Profile) (valid : Deployment p) {a : Nat}
    (scheduled : p.consensus.activations.nu8 = some a) (lo : 2 ≤ a) (hi : a + 1 < 2^32) :
    resolve p ⟨⟨a-2⟩,a-1⟩ = .ok false ∧ resolve p ⟨⟨a-1⟩,a⟩ = .ok true ∧
    resolve p ⟨⟨a⟩,a+1⟩ = .ok true := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [resolve_scheduled p valid _ _ scheduled] <;>
    simp [Successor] <;> omega

theorem unscheduled (p : Profile) (valid : Deployment p) (cut : CandidateContext)
    (next : Successor cut) (noneScheduled : p.consensus.activations.nu8 = none) :
    resolve p cut = .ok false :=
  (resolve_iff ..).2 ⟨valid, next, by simp [Applies, noneScheduled]⟩

theorem inactive (f : Facts) : decidePolicy false f = .inactive := rfl

theorem decidePolicy_iff (active : Bool) (f : Facts) :
    (decidePolicy active f).passes = true ↔ Permitted active f := by
  cases active <;> cases cb : f.coinbase <;> by_cases neg : f.balance < 0 <;>
    by_cases count : f.outputs = 0 <;>
    simp [Permitted, decidePolicy, cb, neg, count, Decision.passes] <;> omega

theorem Permitted.effect {f : Facts} (rule : Permitted true f) :
    f.flow.delta = -f.balance ∧ f.flow.delta ≤ 0 ∧ (f.coinbase = true → f.outputs = 0) := by
  have h := rule rfl
  rw [Facts.flow, Zcash.Accounting.PoolEffects.Flow.ofBalance_delta]
  exact ⟨rfl, by omega, h.2⟩

/-- The same active cut still cannot select a complete validation policy. -/
theorem Context.unsupported {p : Profile} {cut : CandidateContext} (ctx : Context p cut true) :
    selectAt p.consensus cut = .unsupportedNu8 := by
  obtain ⟨⟨deployment, _⟩, ⟨next,_⟩, on⟩ := ctx
  obtain ⟨first, scheduled, lower⟩ := on.mp rfl
  have valid : validActivations p.consensus.activations = true := by
    simp only [validDeployment, Bool.and_eq_true] at deployment
    grind
  rcases cut with ⟨⟨parent⟩,height⟩
  change height = parent + 1 at next
  subst height
  exact selectAt_nu8_unsupported _ _ valid (by simpa [activeAt, scheduled] using lower)

end Zcash.Experimental.NU8.Zip219
