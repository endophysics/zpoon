module

public import Zcash.Experimental.NU8.Policy.PreflightProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance

open Zcash.Experimental.NU8
open Zcash.Transaction Zcash.Validation.Historical Zcash.Transaction.V7.Shielded.Laws

/-- An item is determined by the original occurrence and its intrinsic
admission and resource bounds.  The V7 source binds all normalized payloads
to the restricted original occurrence. -/
inductive FramedItem (budget : Nat) : Block.Wire.Tx → Block.Item → Policy.Tx → Prop where
  | v5 (v : V5.View) (a : V5Projection.DTOAdmission (V5Projection.fields v))
      (fits : Block.oldFits (.v5 v a) = true) :
      FramedItem budget (.old (.v5 v)) (.old (.v5 v a)) (.old (.v5 (V5Projection.fields v)))
  | v6 (v : V6.View) (a : V6Projection.DTOAdmission (V6Projection.fields v))
      (fits : Block.oldFits (.v6 v a) = true) :
      FramedItem budget (.old (.v6 v)) (.old (.v6 v a)) (.old (.v6 (V6Projection.fields v)))
  | v7 (v : V7.Envelope.View) (joined : Digest.V7.Joined)
      (source : Digest.V7.Source (Block.Wire.Tx.v7 v).source joined)
      (allowed : Digest.V7.Allowed budget joined)
      (fits : Digest.V7.Fits (Digest.V7.Build.plan (Digest.V7.fields joined) none) budget) :
      FramedItem budget (.v7 v)
        (.v7 v joined (Digest.V7.Build.plan (Digest.V7.fields joined) none)) (.v7 joined)

/-- Ordered, position-preserving correspondence; there is no independently
chosen manifest or successful parser premise. -/
inductive FramedItems (budget : Nat) : List Block.Wire.Tx → List Block.Item → List Policy.Tx → Prop where
  | nil : FramedItems budget [] [] []
  | cons {raw item tx raws items txs} : FramedItem budget raw item tx →
      FramedItems budget raws items txs →
      FramedItems budget (raw :: raws) (item :: items) (tx :: txs)

theorem FramedItem.prepare {budget raw item tx} (h : FramedItem budget raw item tx) (i : Nat) :
    Block.prepare budget (raw, i) = .ok item ∧ Policy.project item = .ok tx := by
  cases h with
  | v5 v a fits =>
    have plan := MixedBlockProjection.planTransaction_complete i (.v5 v) (.v5 v a) rfl
    simp [Block.prepare, plan, fits, Policy.project, Except.mapError, bind, Except.bind, pure, Except.pure]
  | v6 v a fits =>
    have plan := MixedBlockProjection.planTransaction_complete i (.v6 v) (.v6 v a) rfl
    simp [Block.prepare, plan, fits, Policy.project, Except.mapError, bind, Except.bind, pure, Except.pure]
  | v7 v joined source allowed fits =>
    have decoded := (Digest.V7.decode_iff budget (Block.Wire.Tx.v7 v).source joined).2 ⟨source, allowed⟩
    simp [Block.prepare, decoded, fits, Policy.project, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem FramedItems.prepare {budget raws items txs} (h : FramedItems budget raws items txs)
    (start : Nat) :
    (raws.zipIdx start).mapM (Block.prepare budget) = .ok items ∧
      items.mapM Policy.project = .ok txs := by
  induction h generalizing start with
  | nil => simp [pure, Except.pure]
  | cons first rest ih =>
    obtain ⟨a, b⟩ := first.prepare start
    obtain ⟨c, d⟩ := ih (start + 1)
    simp [List.zipIdx, a, b, c, d, bind, Except.bind, pure, Except.pure]

/-- Independent source framing and policy conditions with explicit operational
bounds. The flight is constrained occurrence-by-occurrence by original wire
and intrinsic admission, rather than by a successful preparation result. -/
structure Framing (d : Policy.Deployment) (q : Block.Input) (f : Policy.Flight) : Prop where
  policy : Policy.Conditions d q.cursor f.plan.view f.context f.transactions
  count : f.plan.view.transactions.length ≤ q.countBudget
  padding : f.plan.view.transactions.length.nextPowerOfTwo ≤ MixedBlockCommitments.maxPaddedLeaves
  items : FramedItems q.budget f.plan.view.transactions f.plan.items f.transactions
  legacy : f.legacy = Policy.staticLegacy f.transactions
  sigops : f.legacy ≤ f.context.maxSigops

theorem Framing.complete {d q f} (h : Framing d q f) : Policy.preflight d q = .ok f := by
  apply (Policy.preflight_iff d q f).2
  obtain ⟨prepared, projected⟩ := h.items.prepare 0
  have wire := (Block.Wire.decodeExactWithBudget_iff q.countBudget q.cursor f.plan.view).2
    ⟨h.policy.wire, h.count⟩
  have planned : Block.preflight q = .ok f.plan := by
    cases hp : f.plan with
    | mk view items =>
      simp only [hp] at wire prepared ⊢
      have nonempty : view.transactions ≠ [] := by simpa only [hp] using h.policy.nonempty
      have padding : view.transactions.length.nextPowerOfTwo ≤ MixedBlockCommitments.maxPaddedLeaves := by
        simpa only [hp] using h.padding
      simp only [Block.preflight, Policy.thrown, Policy.reject_iff, bind_ok, map_ok, pure_ok,
        Nat.not_lt]
      exact ⟨h.policy.bytes, view, wire, by simpa using nonempty, padding, items, prepared, rfl⟩
  exact ⟨planned, projected, h.legacy, h.sigops, h.policy⟩

theorem Framing.ready {d q f} (h : Framing d q f) : Policy.Ready d q f :=
  (Policy.preflight_iff d q f).1 h.complete

theorem Framing.partition {d q f} (h : Framing d q f) :
    Zcash.Block.Framing.Covers q.cursor.position
      (f.plan.view.header.span :: f.plan.view.countSpan ::
        f.plan.view.transactions.map Block.Wire.Tx.span) q.cursor.limit :=
  h.ready.partition

theorem Framing.original {d q f} (h : Framing d q f) {i : Nat} {raw}
    (hit : f.plan.view.transactions[i]? = some raw) :
    Policy.Format f.context raw ∧
    raw.source = ⟨q.cursor.bytes, raw.span.start, raw.span.stop⟩ ∧
    raw.span.length ≤ q.cursor.remaining ∧ q.cursor.remaining ≤ 2_000_000 ∧
    ∃ t, f.transactions[i]? = some t ∧ Policy.Origin raw t ∧
      Policy.Admitted f.context i t ∧ Policy.Eligible f.context.height f.context.time t :=
  h.ready.original hit

theorem Framing.coinbase {d q f} (h : Framing d q f) :
    (∃ head, f.transactions[0]? = some head ∧ head.coinbase = true) ∧
    ∀ (i : Nat) t, f.transactions[i]? = some t → (t.coinbase = true ↔ i = 0) :=
  h.ready.coinbase

end Zcash.Experimental.NU8.Acceptance
