import Zcash.Proofs

namespace Downstream.CrossPoolComposition

open Zcash.Types Zcash.Primitives
open Zcash.Network.Historical
open Zcash.Primitives.Historical (Receipt)
open Zcash.Accounting.PoolEffects
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Validation.Historical

private def bundle (value : Int) (nullifier commitment : Hash32) : Zcash.Pools.Orchard.Historical.Bundle :=
  { enableSpends := value > 0, enableOutputs := value < 0, valueBalance := value,
    anchor := Hash32.zero, actions := [⟨nullifier, commitment⟩], proofLength := 0 }

/-! This is an arithmetic domain witness only. It fixes the same checked
money range used below; it does not assert byte, authorization, or admission
validity for `transfer`. -/
private def suppliedConsensus : Consensus :=
  ⟨⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩,
   ⟨some 1, some 2, some 3, some 4, some 5, some 6,
    some 7, some 8, some 9, some 10, none⟩,
   ⟨200, 9, 1, 17, 16, 32, 150, 75, true, none⟩,
   ⟨100, 100, 0, 100, 200, 100, false, #[], 1, #[], #[]⟩,
   ⟨0, none, 0, false, none⟩, none, none⟩

/-- Supplied public fields only: no authorized bytes, proof, or validation
premise is needed to read the separate transaction-pool flows. -/
private def transfer : Transaction :=
  { hash := Hash32.zero, version := 6, overwintered := true, versionGroupId := 0xd884b698,
    expiryHeight := 17, rawSize := 0, lockTime := 0, inputs := [], outputs := [],
    outputsBounded := by decide, joinSplits := [], saplingBalance := 0, saplingSpends := [],
    saplingCommitments := [], orchard := some (bundle 7 11 12), ironwood := some (bundle (-6) 21 22) }

/-- Seven units leave Orchard, six enter Ironwood, and their net public
contribution is minus one. The two coordinates cannot be interchanged. -/
theorem orchard_to_ironwood :
    let flows := PoolEffects.sourceContributions transfer []
    PoolEffects.SourceTransactionContributions transfer [] flows ∧
      flows.orchard.release = 7 ∧ flows.orchard.deposit = 0 ∧ flows.deltas.orchard = -7 ∧
      flows.ironwood.release = 0 ∧ flows.ironwood.deposit = 6 ∧ flows.deltas.ironwood = 6 ∧
      flows.deltas.total = -1 := by
  dsimp only
  exact ⟨PoolEffects.sourceContributions_sound, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- The public transfer's checked source schedule uses no transparent inputs:
seven shielded units enter, six leave, and the bounded fee is one. The
negative-fee equality is the public checked-composition theorem, not a second
readback calculation. -/
private theorem transfer_checked_schedule :
    PoolEffects.SourceCheckedSchedule suppliedConsensus 0 transfer 1 := by
  refine ⟨7, 7, 6, by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact ⟨by decide, by decide⟩

theorem orchard_to_ironwood_checked_composition :
    let flows := PoolEffects.sourceContributions transfer []
    PoolEffects.SourceCheckedSchedule suppliedConsensus 0 transfer 1 ∧
      PoolEffects.SourceTransactionContributions transfer [] flows ∧
        flows.deltas.total = -1 := by
  dsimp only
  exact ⟨transfer_checked_schedule, PoolEffects.sourceContributions_sound,
    PoolEffects.sourceContributions_cancel_fee PoolEffects.sourceContributions_sound
      transfer_checked_schedule rfl⟩

/-- Ironwood's output-only bundle still has its serialized nullifier. The
Orchard and Ironwood commitment lists, and the occurrence number, are distinct. -/
theorem transfer_events :
    PoolStateEffects.sourcePoolOccurrences 1 [transfer] =
      [⟨1, [], [], [], [], [11], [12], [21], [22]⟩] := rfl

/-- An accepted original block supplies its two actual installed pool effects,
not caller-supplied append summaries. This theorem checks ownership and value
installation, not the native tree algorithms or hidden-note values. -/
theorem exact_block_pool_installation
    (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation) (before : State)
    (raw : ByteArray) (receivedAt : Nat) (receipts : Prepared → List Receipt)
    (result : MixedBlockValidation.Accepted) (parent : AcceptedHistory before)
    (accepted : MixedBlockValidation.validateExact sha hash before ⟨raw, 0, raw.size⟩ receivedAt receipts = .ok result) :
    PoolStateEffects.SourceInstalledPoolEffects result.prepared result.receipts result.after ∧
    result.after.orchard.valueBalance = before.orchard.valueBalance + result.prepared.orchardDelta ∧
    result.after.ironwood.valueBalance = before.ironwood.valueBalance + result.prepared.ironwoodDelta ∧
    result.after.deferredValueBalance = before.deferredValueBalance + result.prepared.deferredNetChange ∧
    result.after.nsmValueBalance = result.prepared.nextNsmValueBalance ∧
    (SourceZebraPoolScope before.profile (before.height + 1) →
      SourceIssuedBounds before.profile.consensus (balances result.after).issued) ∧
    SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after := by
  obtain ⟨source, ledger⟩ := MixedBlockValidation.validateExact_success_poolComposition parent accepted
  have installed := source.composition.installed
  exact ⟨source.composition.effects, installed.orchard, installed.ironwood, installed.deferred,
    installed.reserve, installed.issuedBounds, ledger⟩

/-- An exact accepted route supplies `source.accepted`, whose installed-slice
premise yields the active-empty Orchard frame for the actual prepared block. -/
theorem exact_block_orchard_active_empty_frame
    (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation) (before : State)
    (raw : ByteArray) (receivedAt : Nat) (receipts : Prepared → List Receipt)
    (result : MixedBlockValidation.Accepted) (parent : AcceptedHistory before)
    (accepted : MixedBlockValidation.validateExact sha hash before ⟨raw, 0, raw.size⟩ receivedAt receipts = .ok result)
    (active : result.prepared.era.hasOrchard = true)
    (absent : ∀ transaction ∈ result.commitments.projection.block.transactions, transaction.orchard = none) :
    result.after.orchard.active = true ∧
      result.after.orchard.current = before.orchard.current ∧
        result.after.orchard.anchors =
          before.orchard.anchors.insert before.orchard.current.root before.orchard.current.root ∧
          result.after.orchard.nullifiers = before.orchard.nullifiers ∧
            result.after.orchard.valueBalance = before.orchard.valueBalance := by
  obtain ⟨source, _⟩ :=
    MixedBlockValidation.validateExact_success_poolComposition parent accepted
  exact source.accepted.orchard_empty active absent

end Downstream.CrossPoolComposition
