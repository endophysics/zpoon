import Zcash.Proofs

namespace Downstream.CrossPoolComposition

open Zcash.Types Zcash.Primitives
open Zcash.Primitives.Historical (Receipt)
open Zcash.Accounting.PoolEffects
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Validation.Historical

private def bundle (value : Int) (nullifier commitment : Hash32) : Zcash.Pools.Orchard.Historical.Bundle :=
  { enableSpends := value > 0, enableOutputs := value < 0, valueBalance := value,
    anchor := Hash32.zero, actions := [⟨nullifier, commitment⟩], proofLength := 0 }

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

end Downstream.CrossPoolComposition
