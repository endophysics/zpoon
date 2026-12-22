module

public import Tests.NU8Witness.Originals
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Fold
import all Init.Data.Nat.Power2.Basic
import all Zcash.Transaction.Digest.V5.EffectsExec
import all Zcash.Transaction.Digest.V5.StagedSpec
import all Zcash.Transaction.Historical

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Types Zcash.Transaction Zcash.Encoding.Fields Zcash.Primitives
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical hiding State
open Zcash.Chain.Historical Zcash.Network.Historical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem v5fit (v : V5.View) (a : V5Projection.DTOAdmission (V5Projection.fields v))
    (h : Block.oldFits (.v5 v a) = true) : ItemFits 2000000 (.old (.v5 v a)) := by
  change _ ∧ _
  simp only [Block.oldFits, Bool.and_eq_true] at h
  exact ⟨(MixedBlockCommitments.Staged.v5Fits_iff _).1 h.1,
    (MixedBlockCommitments.Staged.v5Fits_iff _).1 h.2⟩

theorem fits (b : Bool) : ∀ item ∈ (flight b).plan.items, ItemFits 2000000 item := by
  cases b <;> simp only [flight, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  all_goals first | apply v5fit | (constructor <;> apply v5fit)
  all_goals decide +kernel

private theorem wire (b : Bool) :
    Block.Wire.ViewWireSpec (cursor b) (view b)
      { cursor b with position := (cursor b).limit } := by
  apply (Block.Wire.decodeExact_view_iff _ _).1
  cases b <;> rfl

theorem framingOriginal (b : Bool) (valid : Zip219.Deployment profile) :
    Framing (deployment b) ⟨cursor b, gen b, 2000000, 2000000⟩ (flight b) := by
  cases b <;> constructor
  all_goals try (decide +kernel)
  all_goals try (constructor <;> try (decide +kernel))
  all_goals try (apply FramedItem.v5 <;> decide +kernel)
  all_goals try (apply FramedItems.nil)
  all_goals try (apply FramedItems.cons <;> first | apply FramedItems.nil | (apply FramedItem.v5; decide +kernel))
  all_goals try (apply wire)
  all_goals try (apply (Policy.select_iff _ _ _ _).1; apply Policy.select_interval (start := 499) (root := _) <;> try exact valid <;> decide +kernel)
  all_goals try rfl
  all_goals try trivial
  all_goals try (simp only [flight, view, Bool.false_eq_true, ↓reduceIte,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq])
  all_goals try (unfold Policy.Format; decide +kernel)
  all_goals try (constructor <;> unfold Policy.Format <;> decide +kernel)
  all_goals try (change 1 ≤ 262143; decide)
  all_goals try (change 2 ≤ 262143; decide)
  all_goals try (decide +kernel)
  all_goals (intro i t hit; cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hit; subst t
              constructor
              · unfold Policy.Admitted
                decide +kernel
              · apply (Policy.timing_iff _ _ _).1
                rfl
    | succ i => cases i with
      | zero => simp only [List.getElem?_cons_succ,
          List.getElem?_cons_zero, List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hit
                all_goals subst t
                all_goals constructor
                all_goals first | (apply (Policy.admit_iff _ _ _).1; rfl) | (apply (Policy.timing_iff _ _ _).1; rfl)
      | succ i => simp at hit)

end Tests.NU8Witness
