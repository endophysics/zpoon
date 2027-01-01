module

public import Zcash.Validation.Historical.MixedBlockCommitmentsStagedProofs
public import Zcash.Validation.Historical.MixedBlockProjectionProofs
import Zcash.Primitives.Blake2b256.Exec
import Zcash.Transaction.Digest.V5.EffectsProofs

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockCommitments.Staged

open Zcash.Encoding.Fields (Cursor)
open MixedBlockProjection (PlannedTransaction)

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

private theorem checkedPlans {first last : Cursor} {view : Zcash.Block.Supported.View}
    (wire : Zcash.Block.Supported.ViewWireSpec first view last)
    {rows : List PlannedTransaction} {index : Nat}
    (fromBlock : ∀ row ∈ rows, row.view ∈ view.transactions)
    (checked : checkPlanResources index rows = .ok ()) : PlanWithinLimit rows := by
  induction rows generalizing index with
  | nil => exact True.intro
  | cons row rest ih =>
    have later (hit : checkPlanResources (index + 1) rest = .ok ()) : PlanWithinLimit rest :=
      ih (fun row mem => fromBlock row (List.mem_cons_of_mem _ mem)) hit
    have member := fromBlock row (List.mem_cons_self ..)
    cases row with
    | preV5 => exact later checked
    | v5 modern _ =>
      obtain ⟨ordinal, listed⟩ := List.getElem?_of_mem member
      obtain ⟨framed, _, _, _⟩ := wire.v5_transaction_at listed
      by_cases identity : v5Fits (Zcash.Transaction.Identity.V5.tree modern) = true <;>
        by_cases authorization : v5Fits (Zcash.Transaction.AuthorizationCommitment.V5.tree modern) = true <;>
        simp [checkPlanResources, checkV5Resources, identity, authorization] at checked
      obtain ⟨node, source, _⟩ := Zcash.Transaction.Identity.V5.digest_refines_exact_source
        (hash := Zcash.Primitives.Blake2b256.hash) framed
      exact ⟨⟨⟨node, source, source.canonical.symm ▸ (v5Fits_iff _).1 identity⟩,
        ⟨_, Zcash.Transaction.AuthorizationCommitment.V5.tree_refines framed, (v5Fits_iff _).1 authorization⟩⟩,
        later checked⟩
    | v6 modern _ =>
      obtain ⟨ordinal, listed⟩ := List.getElem?_of_mem member
      obtain ⟨framed, _, _, _⟩ := wire.v6_transaction_at listed
      by_cases identity : v5Fits (Zcash.Transaction.Identity.V6.tree modern) = true <;>
        by_cases authorization : v5Fits (Zcash.Transaction.AuthorizationCommitment.V6.tree modern) = true <;>
        simp [checkPlanResources, checkV6Resources, identity, authorization] at checked
      obtain ⟨node, source, _⟩ := Zcash.Transaction.Identity.V6.digest_spec
        (hash := Zcash.Primitives.Blake2b256.hash) framed
      exact ⟨⟨⟨node, source, source.canonical.symm ▸ (v5Fits_iff _).1 identity⟩,
        ⟨_, Zcash.Transaction.AuthorizationCommitment.V6.tree_spec framed, (v5Fits_iff _).1 authorization⟩⟩,
        later checked⟩

/-- Read the actual resource checks from preflight, including the modern
digest trees of the original transaction occurrences. No native envelope,
coordinate bound, or independent capacity witness is used. -/
theorem preflight_resources {cursor : Cursor} {plan : MixedBlockProjection.Plan}
    (ran : preflight cursor = .ok plan) : ResourceBound plan := by
  cases planned : MixedBlockProjection.planExact cursor with
  | error e => simp [preflight, planned] at ran
  | ok selected =>
    cases count : MixedBlockCommitments.checkCount selected.view.transactions.length with
    | error e => simp [preflight, planned, count] at ran
    | ok _ =>
      cases bounds : checkResources selected with
      | error e => simp [preflight, planned, count, bounds] at ran
      | ok checked =>
        cases checked
        have same : selected = plan := by simpa [preflight, planned, count, bounds] using ran
        subst selected
        obtain ⟨wire, framed⟩ := MixedBlockProjection.planExact_sound planned
        by_cases raw : (rawBytes plan).size ≤ maxRawBytes <;>
          by_cases header : (headerBytes plan).size ≤ Zcash.Primitives.Sha256.Batch.maxInputBytes <;>
          by_cases legacy : (legacyInputs 0 plan.transactions).all
            (fun r => decide (r.2.size ≤ Zcash.Primitives.Sha256.Batch.maxInputBytes)) = true <;>
          simp [checkResources, raw, header, legacy, throw, throwThe] at bounds
        refine ⟨raw, header, ?_, checkedPlans wire (fun row listed => ?_) bounds⟩
        · simpa [LegacyWithinLimit, Zcash.Primitives.Sha256.Batch.IndexedWithinLimit, List.all_eq_true]
            using legacy
        · rw [← framed]
          exact List.mem_map_of_mem listed

end Zcash.Validation.Historical.MixedBlockCommitments.Staged
