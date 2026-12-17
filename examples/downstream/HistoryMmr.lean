module

public import Zcash

public section

namespace HistoryMmrExample

open Zcash.Types Zcash.Commitments.History
open Zcash.Validation.Historical
open Zcash.Validation.Historical.CheckedHistory (HistoryOf finalize)
open Zcash.Primitives.Blake2b256 (Interpretation)

/-- The caller supplies only the primitive interpretation and the two leaf
inputs. Both leaves, their carry, and the final root node hash are constructed. -/
def buildPair (hash : Interpretation) (epoch : Epoch) (older newer : LeafInput) :
    Except Error (Frontier × Hash32) := do
  let left ← (makeLeaf epoch.format older).mapError Error.node
  let right ← (makeLeaf epoch.format newer).mapError Error.node
  let first ← Plan.eval hash (appendPlan epoch Frontier.empty left)
  let pair ← Plan.eval hash (appendPlan epoch first right)
  let root ← Plan.eval hash (rootPlan epoch pair)
  pure (pair, root)

private theorem bind_ok {ε α β : Type} (action : Except ε α) (next : α → Except ε β) (value : β) :
    (action >>= next) = .ok value ↔ ∃ result, action = .ok result ∧ next result = .ok value := by
  cases action <;> simp [bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {action : Except ε α} {f : ε → δ} {value : α} :
    action.mapError f = .ok value ↔ action = .ok value := by
  cases action <;> simp [Except.mapError]

theorem buildPair_source {hash : Interpretation} {epoch : Epoch} {older newer : LeafInput}
    {frontier : Frontier} {root : Hash32} (built : buildPair hash epoch older newer = .ok (frontier, root)) :
    ∃ left right, SourceLeaf epoch.format older left ∧ SourceLeaf epoch.format newer right ∧
      SourceFrontier hash epoch [left, right] frontier ∧ SourceRoot hash epoch frontier root := by
  simp only [buildPair, bind_ok, mapError_ok, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at built
  obtain ⟨left, leftLeaf, right, rightLeaf, first, appendedFirst, pair, appendedPair, digest, rooted, rfl, rfl⟩ := built
  exact ⟨left, right, makeLeaf_eq_ok_iff.mp leftLeaf, makeLeaf_eq_ok_iff.mp rightLeaf,
    appendPlan_sound (appendPlan_sound (SourceFrontier.empty hash epoch) appendedFirst) appendedPair,
    rootPlan_sound rooted⟩

/-- At Canopy, the actual checked step commits to the old V1 branch before
starting its new V1 epoch. Interpreting a snapshot requires the explicit
prior block sequence; `executionHistory_sound` discharges it from genesis. -/
theorem canopyHandoff {hash : Interpretation} {prepared : Prepared}
    {receipts : List Zcash.Primitives.Historical.Receipt} {after : State}
    {blocks : List CheckedHistory.AcceptedOccurrence} (raw : ByteArray)
    (prior : HistoryOf hash blocks prepared.before)
    (accepted : finalize hash prepared receipts = .ok after)
    (era : prepared.era = .canopy)
    (required : Zcash.Upgrades.Historical.historyRequired prepared.before.profile.consensus
      (prepared.before.height + 1) = true)
    (activation : prepared.before.profile.consensus.activations.canopy = some (prepared.before.height + 1)) :
    (∃ retained, prepared.before.history = some retained ∧ prepared.block.commitment = retained.root) ∧
    (∃ next, after.history = some next ∧
      next.branchId = Zcash.Upgrades.Historical.branchId .canopy ∧ next.leafCount = 1) ∧
    HistoryOf hash (blocks ++ [⟨raw, prepared.block, prepared.before.height + 1,
      CheckedHistory.PoolRoots.ofState after⟩]) after := by
  obtain ⟨_, _, header, _, _, _⟩ := CheckedHistory.finalize_success_installation accepted
  have reset : Zcash.Upgrades.Historical.historyResets prepared.before.profile.consensus
      (prepared.before.height + 1) = true := by
    simp [Zcash.Upgrades.Historical.historyResets, activation]
  exact ⟨by simpa [SourceHeaderCommitment, era] using header,
    finalizePrepared_canopy_resets_history _ _ _ required reset era (CheckedHistory.finalize_refines accepted),
    CheckedHistory.finalize_epoch_step raw prior accepted⟩

end HistoryMmrExample
