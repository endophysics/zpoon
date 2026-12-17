module

public import Zcash.Spec

public section

namespace Consumer

open Zcash.Validation.Historical Zcash.Chain.Historical Zcash.Primitives.Historical

/-- The independent relation authenticates the original bytes and binds the
installed tip and height to the candidate and its parent. -/
theorem historicalStepInstallsCandidate (primitives : HistoricalPrimitives) (raw : ByteArray)
    (before : State) (block : Block) (receivedAt : Nat) (receipts : List Receipt) (after : State)
    (step : SourceRawBlockTransition primitives raw before block receivedAt receipts after) :
    FaithfulBlockProjection primitives raw block ∧ after.height = before.height + 1 ∧ after.tip = block.hash := by
  obtain ⟨projection, prepared, relation, _⟩ := step
  obtain ⟨completion, _, rules⟩ := relation.completion
  rcases rules with ⟨_, _, _, _, _, _, _, _, _, effects, _, _, _, _⟩
  rcases relation.binding with ⟨rfl, rfl, _⟩
  exact ⟨projection, effects.2.1, effects.2.2.1⟩

/-- A downstream consumer can recover the height-selected serialized-proof
property from a source transition without receiving a separate proof-length
claim from the provider. -/
theorem historicalStepRetainsOrchardProofLengths (primitives : HistoricalPrimitives) (raw : ByteArray)
    (before : State) (block : Block) (receivedAt : Nat) (receipts : List Receipt) (after : State)
    (step : SourceRawBlockTransition primitives raw before block receivedAt receipts after) :
    ∀ transaction ∈ block.transactions,
      SourceTransactionContext before.profile.consensus (before.height + 1) transaction := by
  obtain ⟨_, _, relation, _⟩ := step
  exact relation.admission.transactionContexts

open Zcash.Network.Historical (Consensus)
open Zcash.Header.Historical (DifficultyContext SourceDifficulty)

/-- A caller supplies the chronology and its intended extent. Sizing alone
does not authenticate that history or admit the candidate's deployment. -/
def SuppliedDifficulty (consensus : Consensus) (context : DifficultyContext) (bits : Nat) : Prop :=
  context.WellSized ∧ SourceDifficulty consensus context (some bits)

theorem fixedDifficulty (consensus : Consensus) (context : DifficultyContext)
    (fixed : consensus.pow.noRetargeting = true) :
    SourceDifficulty consensus context (Zcash.Header.Compact.encodeCompact consensus.pow.powLimit) :=
  .limit (Or.inl fixed)

end Consumer
