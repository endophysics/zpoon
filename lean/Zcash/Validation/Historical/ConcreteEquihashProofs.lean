module

public import Zcash.Header.EquihashProofs
public import Zcash.Validation.Historical.ConcreteEquihash
public import Zcash.Validation.Historical.MixedBlockValidationProofs
public import Zcash.Validation.Historical.Contracts

@[expose] public section

namespace Zcash.Validation.Historical.ConcreteEquihash

open Zcash.Encoding.Fields Zcash.Primitives.Historical
open Zcash.Primitives.Equihash (Profile)
open Zcash.Header.Equihash (verifyView_iff)

/-- Independent relation on an original full block and the parameters from its selected context. -/
def Solution (context : NativeBlockContext) : Prop :=
  ∃ (p : Profile) (view : Zcash.Header.Wire.View) (next : Cursor),
    selected context.profile = some p ∧
      Zcash.Header.Equihash.Source p ⟨context.raw, 0, context.raw.size⟩ view next

/-- Only the Equihash field is replaced. All other provider meanings are retained verbatim. -/
def realized (primitives : HistoricalPrimitives) : HistoricalPrimitives :=
  { primitives with equihash := Solution }

/-- No Equihash truth premise. The native header receipt still claims target, Merkle and sigops. -/
def HeaderResidual (primitives : HistoricalPrimitives) (context : NativeBlockContext)
    (receipt : Receipt) : Prop :=
  (∃ target, Zcash.Header.Compact.decodeCompact context.block.nBits = some target ∧ 0 < target ∧
      target ≤ context.profile.consensus.pow.powLimit ∧ context.block.hash.value ≤ target) ∧
    primitives.merkle context.raw = (context.block.merkleRoot, false) ∧
    receipt.merkleRoot = some context.block.merkleRoot ∧ receipt.mutated = false ∧
    receipt.sigops = primitives.legacySigops context.raw

/-- The non-header jobs retain their precise version-specific source interpretation. The guard
    explicitly removes the header branch before any provider premise of Equihash is introduced. -/
def JobResidual (primitives : HistoricalPrimitives) (context : NativeBlockContext)
    (job : Job) (receipt : Receipt) : Prop :=
  if job.kind = .header then SourceNativeJobBinding context job ∧ HeaderResidual primitives context receipt
  else SourceNativeJob primitives context job receipt

def ProviderResidual (primitives : HistoricalPrimitives) (raw : ByteArray)
    (before : State) (block : Block) (prepared : Prepared) (receipts : List Receipt) : Prop :=
  CryptoProvider (JobResidual primitives (nextNativeContext raw before block prepared.era)) prepared receipts

theorem JobResidual.realize {primitives context job receipt} (proof : JobResidual primitives context job receipt)
    (solution : Solution context) : SourceNativeJob (realized primitives) context job receipt := by
  cases h : job.kind <;> simp only [JobResidual, SourceNativeJob, h] at proof ⊢ <;>
    first | exact proof | exact ⟨proof.1, solution, proof.2⟩

theorem matching_projection {primitives : HistoricalPrimitives} {raw block}
    (projection : FaithfulBlockProjection primitives raw block) :
    FaithfulBlockProjection (realized primitives) raw block := projection

private theorem checkView_success {profile view p} (ok : checkView profile view = .ok p) :
    selected profile = some p ∧ Zcash.Header.Equihash.verifyView p p.count view = .ok true := by
  unfold checkView at ok
  cases s : selected profile with
  | none => simp [s, throw] at ok
  | some chosen =>
    cases v : Zcash.Header.Equihash.verifyView chosen chosen.count view <;>
      simp [s, v, Except.mapError, bind, pure, Except.bind, Except.pure, throw] at ok
    case some.ok value =>
      cases value <;> simp_all [throw]

/-- The candidate preflight has really checked this scope's original header. This contracts only
    the check's success, not the contents of any native receipt. -/
theorem checkCandidate_view {scope receipts} (ok : checkCandidate scope receipts = .ok ()) :
    ∃ p, selected scope.prepared.before.profile = some p ∧
      Zcash.Header.Equihash.verifyView p p.count scope.commitments.projection.view.header = .ok true := by
  unfold checkCandidate at ok
  cases js : scope.prepared.jobs with
  | nil => simp [js, throw] at ok
  | cons j jobs =>
    cases receipts with
    | nil => simp [js, throw] at ok
    | cons r rs =>
      by_cases association : j.kind = .header ∧ r.job = j
      · cases view : checkView scope.prepared.before.profile scope.commitments.projection.view.header with
        | error e => simp [js, association, view, bind, Except.bind] at ok
        | ok p => exact ⟨p, checkView_success view⟩
      · simp [js, association, throw, bind, pure, Except.bind, Except.pure] at ok

/-- The source projection supplies the original, non-reconstructed header extent. The deployment
    comes from the same parent prepared by the route, not from the length of the solution. -/
theorem checkCandidate_source {sha blake state raw time scope receipts}
    (source : MixedBlockValidation.PreparedSource sha blake state ⟨raw, 0, raw.size⟩ time scope)
    (checked : checkCandidate scope receipts = .ok ()) :
    Solution (nextNativeContext raw state scope.commitments.projection.block scope.prepared.era) := by
  obtain ⟨p, profile, verify⟩ := checkCandidate_view checked
  obtain ⟨plan, txs, frame, _, _, projected⟩ := source.commitments.projection
  obtain ⟨next, header, _, _⟩ := frame.2.2.2
  have same : scope.commitments.projection.view = plan.view := congrArg MixedBlockProjection.Projection.view projected
  rw [same] at verify
  exact ⟨p, plan.view.header, next, source.binding.1 ▸ profile,
    (verifyView_iff (Nat.le_refl _) header).mp verify⟩

theorem initializeRaw_success {profile raw block receipt state}
    (ok : initializeRaw profile raw block receipt = .ok state) :
    initializeGenesis profile block receipt = .ok state ∧
      Solution (genesisNativeContext raw profile block) ∧
      ∃ (view : Zcash.Header.Wire.View) (next : Cursor),
        Zcash.Header.Wire.RawHeaderWireSpec ⟨raw, 0, raw.size⟩ view next ∧ genesisBinding raw view block := by
  unfold initializeRaw at ok
  cases init : initializeGenesis profile block receipt with
  | error e => simp [init, Except.mapError, bind, Except.bind] at ok
  | ok initial =>
    cases framed : Zcash.Header.Wire.decodePrefix ⟨raw, 0, raw.size⟩ with
    | error e => simp [init, framed, Except.mapError, bind, Except.bind] at ok
    | ok record =>
      obtain ⟨view, next⟩ := record
      have wire := (Zcash.Header.Wire.decodePrefix_view_iff _ _ _).mp framed
      by_cases bound : genesisBinding raw view block
      · cases checked : checkView profile view with
        | error e => simp [init, framed, bound, checked, Except.mapError, bind, Except.bind, pure, Except.pure] at ok
        | ok p =>
          have h := checkView_success checked
          have eq : initial = state := by
            simpa [init, framed, bound, checked, Except.mapError, bind, Except.bind, pure, Except.pure] using ok
          exact ⟨congrArg Except.ok eq, ⟨p, view, next, h.1, (verifyView_iff (Nat.le_refl _) wire).mp h.2⟩,
            ⟨view, next, wire, bound⟩⟩
      · simp [init, framed, bound, Except.mapError, bind, Except.bind, throw] at ok

end Zcash.Validation.Historical.ConcreteEquihash
