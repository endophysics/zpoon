module

public import Zcash.Validation.Historical.SaplingGroth16.LocalFinishProofs
public import Zcash.Chain.Historical.SaplingLifecycle.Origin

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sapling.NoteTree (Pedersen combine)
open Zcash.Pools.Orchard.NoteTree (Plan)
open Zcash.Pools.Sapling.Statement (encodeBase decodeBase)
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Chain.Historical SaplingHistory
open UtxoProvenance
open CheckedHistory (AcceptedOccurrence PoolRoots)
open SaplingTreeValidation (InitialRootAgreement TreeRepresents)

/-- The locally checked result and the tree installed by that very invocation.
All contextual fields, residual receipts and admission checks are carried by
`LocalSource`; the Sapling tree computation is independent of authorization. -/
structure LocalStep (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (p : Pedersen) (before : State) (raw : ByteArray) (time : Nat) (accepted : LocalAccepted keys) : Prop where
  source : LocalSource sha hash before ⟨raw, 0, raw.size⟩ time accepted
  tree : Plan.eval (combine p) (SaplingTreeValidation.plan accepted.result.prepared
    accepted.result.commitments.projection) = .ok accepted.result.after.sapling.current

namespace LocalStep

variable {sha hash p before raw time keys} {accepted : LocalAccepted keys}

theorem fold (step : LocalStep sha hash p before raw time accepted) (invariant : StateInvariant before) :
    SourcePreparedFold before accepted.result.commitments.projection.block accepted.result.prepared :=
  (prepareBlock_success_foldInvariant _ _ _ _ invariant step.source.prepareBlock).1

theorem invariant (step : LocalStep sha hash p before raw time accepted) (prior : StateInvariant before) :
    StateInvariant accepted.result.after :=
  acceptPrepared_preserves_stateInvariant _ _ _ _ _ _ prior step.source.prepareBlock step.source.installation

theorem coordinates (step : LocalStep sha hash p before raw time accepted) :
    accepted.result.after.profile = before.profile ∧ accepted.result.after.height = before.height + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := step.source.transition
  exact ⟨effects.1.trans (congrArg State.profile step.source.preparation.binding.1),
    effects.2.1.trans (congrArg (fun s => s.height + 1) step.source.preparation.binding.1)⟩

theorem extendsTree (step : LocalStep sha hash p before raw time accepted) {earlier}
    (parent : TreeRepresents p earlier before.sapling.current) :
    MixedBlockValidation.SourceSaplingExtension p earlier before.sapling.current
      accepted.result.commitments.projection accepted.result.after.sapling.current :=
  MixedBlockValidation.computedSapling_extendsTree step.source.preparation.binding.1 step.tree parent

end LocalStep

/-- A reconstructed branch keeps its checked common prefix, then extends it
only by locally accepted edges. Neither a rejected private edge nor an edge
retained on another fork can provide a cut in this history. -/
inductive LocalHistory (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (p : Pedersen) (keys : Keys) : List AcceptedOccurrence → State → Prop where
  | common : FixedSaplingHistory sha hash p blocks state → LocalHistory sha hash p keys blocks state
  | step {blocks before raw time} {accepted : LocalAccepted keys} :
      LocalHistory sha hash p keys blocks before → LocalStep sha hash p before raw time accepted →
      LocalHistory sha hash p keys (blocks ++ [saplingRecord before raw accepted.result]) accepted.result.after

namespace LocalHistory

variable {sha hash p keys blocks state}

theorem invariant (history : LocalHistory sha hash p keys blocks state) : StateInvariant state := by
  induction history with
  | common old => exact acceptedHistory_stateInvariant _ old.mixed.poolHistory.1
  | step _ edge ih => exact edge.invariant ih

theorem mapInventory (history : LocalHistory sha hash p keys blocks state) : MapInventory blocks state := by
  induction history with
  | common old => exact map_inventory old.mixed.sourceShieldedHistory
  | step prior edge ih =>
    have prepared := edge.source.preparation
    exact ih.extend prepared.binding prepared.admission (edge.fold prior.invariant) edge.source.transition

theorem height (history : LocalHistory sha hash p keys blocks state) : blocks.length = state.height := by
  induction history with
  | common old => exact old.mixed.sourceShieldedHistory.chronological.1
  | step _ edge ih => simp [edge.coordinates.2, ← ih]

theorem treeAt (history : LocalHistory sha hash p keys blocks state)
    (initial : InitialRootAgreement p state.profile) : SaplingTreeAt p blocks state := by
  induction history with
  | common old => exact old.tree initial
  | @step blocks before raw time accepted prior edge ih =>
    obtain ⟨earlier, encoded, parent⟩ := ih (edge.coordinates.1 ▸ initial)
    obtain ⟨appended, values, represented, _⟩ := edge.extendsTree parent
    rw [← SaplingTreeOccurrences.fromOriginal_ordered,
      SaplingTreeOccurrences.fromOriginal_commitments (projection := accepted.result.commitments.projection)
        _ edge.source.preparation.commitments.projection] at values
    refine ⟨earlier ++ appended, ?_, represented⟩
    simp only [List.map_append, encoded, values, commitments, List.flatMap_append, List.flatMap_singleton,
      saplingRecord, MixedBlockValidation.Accepted.commitments]

theorem inventory (history : LocalHistory sha hash p keys blocks state)
    (initial : InitialRootAgreement p state.profile) : SaplingHistory.Inventory blocks state := by
  obtain ⟨encoded, hn, _, _, count, _⟩ := history.treeAt initial
  have maps := history.mapInventory
  exact ⟨maps.nullifiers, maps.unique, count.trans (by simpa using congrArg List.length hn), maps.anchors⟩

theorem originalAt (history : LocalHistory sha hash p keys blocks state)
    {index : Nat} {block : AcceptedOccurrence} (found : blocks[index]? = some block) :
    ∃ projection, projection.block = block.block ∧
      MixedBlockProjection.Source sha hash ⟨block.raw, 0, block.raw.size⟩ projection := by
  induction history with
  | common old => exact old.mixed.sourceShieldedHistory.originalAt found
  | @step blocks before raw time accepted _ edge ih =>
    by_cases earlier : index < blocks.length
    · rw [List.getElem?_append_left earlier] at found
      exact ih found
    · rw [List.getElem?_append_right (Nat.le_of_not_gt earlier), List.getElem?_singleton] at found
      split at found
      · cases found
        exact ⟨_, rfl, edge.source.preparation.commitments.projection⟩
      · contradiction

/-- Equal root encodings may designate different cuts. This preserves the
chosen registration ordinal, even across a reused nonempty common prefix. -/
theorem recordedTree (history : LocalHistory sha hash p keys blocks state)
    (initial : InitialRootAgreement p state.profile) {n : Nat} {root : Hash32}
    (registered : (anchorValues state.profile blocks)[n]? = some root) :
    ∃ cut, LocalHistory sha hash p keys (blocks.take n) cut ∧ cut.profile = state.profile ∧
      cut.height = n ∧ cut.sapling.current.root = root ∧ SaplingHistory.Inventory (blocks.take n) cut ∧
      SaplingTreeAt p (blocks.take n) cut := by
  induction history with
  | common old =>
    obtain ⟨cut, h, facts⟩ := old.recordedTree initial registered
    exact ⟨cut, .common h, facts⟩
  | @step blocks before raw time accepted prior edge ih =>
    let next := saplingRecord before raw accepted.result
    have regs : anchorValues accepted.result.after.profile (blocks ++ [next]) =
        anchorValues before.profile blocks ++ [accepted.result.after.sapling.current.root] := by
      simp [anchorValues, edge.coordinates.1, next, saplingRecord, PoolRoots.ofState]
    rw [regs] at registered
    have size : (anchorValues before.profile blocks).length = blocks.length + 1 := by simp [anchorValues]
    by_cases earlier : n ≤ blocks.length
    · rw [List.getElem?_append_left (by omega)] at registered
      obtain ⟨cut, h, prof, atHeight, rt, inv, atTree⟩ := ih (edge.coordinates.1 ▸ initial) registered
      rw [List.take_append_of_le_length earlier]
      exact ⟨cut, h, prof.trans edge.coordinates.1.symm, atHeight, rt, inv, atTree⟩
    · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at registered
      split at registered
      · have last : n = (blocks ++ [next]).length := by simp; omega
        rw [List.take_of_length_le (Nat.le_of_eq last.symm)]
        have full := prior.step edge
        exact ⟨accepted.result.after, full, rfl, full.height.symm.trans last.symm,
          Option.some.inj registered, full.inventory initial, full.treeAt initial⟩
      · contradiction

end LocalHistory

end Zcash.Validation.Historical.SaplingGroth16
