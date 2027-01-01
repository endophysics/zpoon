module

import all Zcash.Validation.Historical.JoinSplitPlan.BytesProofs
public import Zcash.Transaction.SignatureDigest.Sprout.Capacity
public import Zcash.Transaction.SignatureDigest.V3.Capacity
public import Zcash.Transaction.SignatureDigest.V4.Capacity
public import Zcash.Validation.Historical.BlockProjectionProofs
public import Zcash.Validation.Historical.JoinSplitPlan.BytesProofs

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Encoding.Fields (Span)
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest
open Zcash.Upgrades.Historical (Era)

attribute [local simp] Except.map Except.mapError

/-- Bounds the pure JoinSplit signature schedule on each selected transaction:
SHA256d preimages, and both component and final personalized BLAKE messages. -/
def SigningBudget (blake : Blake) (era : Era) (target : Target) : Prop :=
  (∀ bytes, signingSchedule era target = .ok (.sha256d bytes) →
    bytes.size ≤ Zcash.Primitives.Sha256.Batch.maxInputBytes) ∧
  (∀ schedule, signingSchedule era target = .ok (.personalized schedule) →
    Staged.WithinLimit blake schedule)

/-- Capacity checks concern source preimages only, never a proof verdict or a
staged success. The hSig messages use just the selected descriptions. -/
def Budget (blake : Blake) (prepared : Prepared) (projection : MixedBlockProjection.Projection) : Prop :=
  ∀ sites target, targets projection = .ok sites → target ∈ sites →
    SigningBudget blake prepared.era target ∧
      ∀ description ∈ target.view.descriptions,
        (messageFor (target.authorization.materialize target.view.bytes).publicKey description).size ≤
          Batch.maxInputBytes

/-- A framed historical occurrence needs only its wire extent. No parent
script or script-expanded preimage is used by this signing context. -/
theorem signingBudget_of_wire (blake : Blake) (era : Era) {target : Target}
    (wire : Zcash.Transaction.Supported.ViewWireSpec target.view.supported.cursor
      target.view.supported target.view.supported.next)
    (width : target.view.supported.span.length ≤ Zcash.Types.maxBlockBytes) :
    SigningBudget blake era target := by
  cases target with
  | mk index view auth =>
    cases view with
    | effectiveV2 v =>
      constructor
      · intro bytes chosen
        cases encoded : Sprout.preimage (.effectiveV2 v) (signingContext era) with
        | error e => simp [signingSchedule, encoded] at chosen
        | ok raw =>
          have same : raw = bytes := by simpa [signingSchedule, encoded] using chosen
          subst bytes
          exact Nat.le_trans (Sprout.preimage_noInputAll_size wire encoded)
            (Nat.le_trans (Nat.add_le_add_right width 4)
              (by decide : Zcash.Types.maxBlockBytes + 4 ≤ Zcash.Primitives.Sha256.Batch.maxInputBytes))
      · intro schedule chosen
        cases encoded : Sprout.preimage (.effectiveV2 v) (signingContext era) <;>
          simp [signingSchedule, encoded] at chosen
    | v3 v =>
      constructor
      · intro bytes chosen
        cases planned : V3.plan v (signingContext era) <;> simp [signingSchedule, planned] at chosen
      · intro schedule chosen
        cases planned : V3.plan v (signingContext era) with
        | error e => simp [signingSchedule, planned] at chosen
        | ok actual =>
          have same : actual = schedule := by simpa [signingSchedule, planned] using chosen
          subst schedule
          exact V3.plan_noInputAll_within blake wire width planned
    | v4 v =>
      constructor
      · intro bytes chosen
        cases planned : V4.plan v (signingContext era) <;> simp [signingSchedule, planned] at chosen
      · intro schedule chosen
        cases planned : V4.plan v (signingContext era) with
        | error e => simp [signingSchedule, planned] at chosen
        | ok actual =>
          have same : actual = schedule := by simpa [signingSchedule, planned] using chosen
          subst schedule
          exact V4.plan_noInputAll_within blake wire width planned

private theorem original_size {sha blake cursor projection}
    (original : MixedBlockProjection.Source sha blake cursor projection) :
    projection.block.rawSize = projection.view.span.length := by
  obtain ⟨plan, transactions, wire, _, _, rfl⟩ := original
  change (BlockProjection.originalBlockBytes plan.view).size = plan.view.span.length
  rw [BlockProjection.originalBlockBytes_eq wire, ByteArray.size_extract, Span.length, wire.2.1, wire.2.2.1]
  change min cursor.limit cursor.bytes.size - cursor.position = cursor.limit - cursor.position
  rw [Nat.min_eq_left wire.advances.1.2]

/-- Derive the guarded historical JoinSplit demands from the original mixed
block grammar and the independently admitted block size. Indexed selection
supplies the actual enclosing wire interval and the single 32-byte key used
in each 128-byte hSig message. -/
theorem budget_of_source (blake : Blake) {sha cursor prepared projection}
    (original : MixedBlockProjection.Source sha blake cursor projection)
    (blockLimit : projection.block.rawSize ≤ Zcash.Types.maxBlockBytes) :
    Budget blake prepared projection := by
  intro sites target chosen member
  obtain ⟨index, _, atView, _, present⟩ := (targetsFrom_members chosen target).mp member
  obtain ⟨wire, _, _, within⟩ := (SproutSource.mixed_wire original).transaction_at atView
  have localWidth : target.view.supported.span.length ≤ projection.block.rawSize := by
    rw [original_size original]
    obtain ⟨first, last⟩ := within
    unfold Span.length
    omega
  refine ⟨signingBudget_of_wire blake prepared.era wire (Nat.le_trans localWidth blockLimit), ?_⟩
  intro description _
  have keySize : (target.authorization.materialize target.view.bytes).publicKey.size = 32 :=
    (viewAuthWidths wire present).1
  rw [messageFor, hSigMessage_size _ _ _ _ keySize]
  decide

end Zcash.Validation.Historical.JoinSplitPlan
