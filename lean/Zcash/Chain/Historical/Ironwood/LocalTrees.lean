module

public import Zcash.Chain.Historical.Ironwood.LocalRetained
import all Zcash.Chain.Historical.ShieldedCheckedTreeProofs
import all Zcash.Chain.Historical.ShieldedHistoryProofs

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood Zcash.Validation.Historical.UtxoProvenance
open Zcash.Validation.Historical.ShieldedEvents Zcash.Validation.Historical.ShieldedInventory
open Zcash.Validation.Historical.ActionAuthorization (Pool)
open Zcash.Pools.Orchard.NoteTree
open Zcash.Pools.Orchard.Statement (encodeBase)
open ShieldedHistory

private theorem noEvents {pool : Pool} {era} {before : State} {block : Block}
    (inactive : supported pool era = false) (live : era ≠ .unsupportedNu7)
    (txs : ∀ tx ∈ block.transactions,
      SourceTransaction before.profile.consensus era (before.height + 1) block.time tx) :
    blockEvents pool (before.height + 1) block = [] := by
  have empty : (blockEvents pool (before.height + 1) block).map (·.action.commitment) = [] := by
    rw [blockEvents, map_blockEventsFrom, List.flatMap_eq_nil_iff]
    intro tx mem
    simp [no_pool_when_unsupported inactive live (txs tx mem)]
  exact List.map_eq_nil_iff.mp empty

private theorem extendsModern {hash sinsemilla pedersen result} (pool : Pool)
    (checks : MixedBlockValidation.InstalledChecks hash sinsemilla pedersen result)
    (rules : SourceCompletionRules result.prepared result.completion result.after)
    (active : supported pool result.prepared.era = true)
    (parent : NoteTreeValidation.TreeRepresents sinsemilla earlier (poolState pool result.prepared.before).current) :
    ∃ appended : List Node,
      appended.map encodeBase = (NoteTreeOccurrences.fromOriginal pool.notePool
        (poolState pool result.prepared.before).current.leafCount result.commitments.projection).map
          NoteTreeOccurrences.Occurrence.value ∧
      NoteTreeValidation.TreeRepresents sinsemilla (earlier ++ appended) (poolState pool result.after).current := by
  obtain ⟨inputs, built, prepared, computed, orchard, ironwood⟩ := checks.modern
  obtain ⟨aPrepared, iPrepared⟩ := NoteTreeValidation.prepare_pools prepared
  obtain ⟨_, aBuilt, iBuilt⟩ := NoteTreeValidation.plan_success computed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, aEffects, _, _, _, _, _, iEffects, _, _, _⟩ := rules
  have derives (candidate : Option NoteTreeValidation.Input) (tree : TreeState)
      (ready : NoteTreeValidation.preparePool pool.notePool result.prepared result.commitments.projection = .ok candidate)
      (computed : ∀ input, candidate = some input →
        Plan.eval (combine sinsemilla)
          (NoteTreeValidation.buildPool (Plan.eval (combine sinsemilla) NoteTreeValidation.emptyRoots) input) = .ok tree) :
      ∃ appended : List Node,
        appended.map encodeBase = (NoteTreeOccurrences.fromOriginal pool.notePool
          (poolState pool result.prepared.before).current.leafCount result.commitments.projection).map
            NoteTreeOccurrences.Occurrence.value ∧
        NoteTreeValidation.TreeRepresents sinsemilla (earlier ++ appended) tree := by
    have on : NoteTreeValidation.Pool.active pool.notePool result.prepared = true := by cases pool <;> exact active
    obtain ⟨input, hit, physical⟩ := NoteTreeValidation.preparePool_active ready on
    have prior : input.parent = (poolState pool result.prepared.before).current := by
      cases pool <;> exact physical.parent
    refine ⟨input.leaves, ?_, NoteTreeValidation.buildPool_represents (prior.symm ▸ parent)
      (Codec.decode_iff.mpr physical.format) (computed input hit)⟩
    simpa only [prior, NoteTreeOccurrences.fromOriginal_ordered] using physical.commitments
  cases pool with
  | orchard =>
    have installed := aEffects.2.2
    rw [ite_eq_left (show result.prepared.era.hasOrchard = true from active)] at installed
    have frame := installed.2.1
    exact (by simpa only [poolState, frame, orchard] using derives inputs.orchard built.orchard aPrepared aBuilt)
  | ironwood =>
    have installed := iEffects.2.2
    rw [ite_eq_left (show result.prepared.era.hasIronwood = true from active)] at installed
    have frame := installed.2.1
    exact (by simpa only [poolState, frame, ironwood] using derives inputs.ironwood built.ironwood iPrepared iBuilt)

open CheckedHistory (AcceptedOccurrence)

private theorem extendModernHistory {check mode keys sha hash sinsemilla pedersen before raw time}
    {out : Finished check} (step : out.Completed mode keys sha hash sinsemilla pedersen before ⟨raw, 0, raw.size⟩ time)
    (valid : StateInvariant before) (pool : Pool) {blocks : List AcceptedOccurrence}
    (tree : CheckedTree sinsemilla pool blocks before) (inv : Inventory pool blocks before) :
    let next := saplingRecord before raw out.result
    CheckedTree sinsemilla pool (blocks ++ [next]) out.result.after ∧
      Inventory pool (blocks ++ [next]) out.result.after := by
  intro next
  have source := step.source
  have fold := source.fold valid
  have binding := source.preparation.binding
  have prior : out.result.prepared.before = before := binding.1
  have projected : out.result.prepared.block = next.block := binding.2.1
  have folded : SourcePreparedFold out.result.prepared.before out.result.prepared.block out.result.prepared :=
    prior.symm ▸ projected.symm ▸ fold
  have original : MixedBlockProjection.Source sha hash ⟨raw, 0, raw.size⟩ out.result.commitments.projection :=
    source.preparation.commitments.projection
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, orchard, _, _, _, _, _, ironwood, _, _, _⟩ := source.transition
  have sameProfile : out.result.after.profile = before.profile := effects.1.trans (congrArg State.profile prior)
  let stream := blockEvents pool next.height next.block
  have atNewest : registration pool before.profile.consensus next =
      if supported pool out.result.prepared.era then some (poolState pool out.result.after).current.root else none := by
    have root : poolRoot pool next.roots = (poolState pool out.result.after).current.root := by cases pool <;> rfl
    simp only [registration, show next.height = before.height + 1 from rfl,
      source.preparation.admission.eraSelected, root, MixedBlockValidation.Accepted.prepared]
    rfl
  obtain ⟨leaves, encoded, parent⟩ := tree
  have installed : ∃ newLeaves : List Node,
      newLeaves.map encodeBase = commitments pool (blocks ++ [next]) ∧
      NoteTreeValidation.TreeRepresents sinsemilla newLeaves (poolState pool out.result.after).current ∧
      SourceFreshEntries (poolState pool before).nullifiers (stream.map (·.action.nullifier))
        (poolState pool out.result.after).nullifiers ∧
      (poolState pool out.result.after).anchors = if supported pool out.result.prepared.era then
        (poolState pool before).anchors.insert (poolState pool out.result.after).current.root
          (poolState pool out.result.after).current.root else (poolState pool before).anchors := by
    cases active : supported pool out.result.prepared.era with
    | false =>
      have empty : blockEvents pool next.height next.block = [] :=
        noEvents (pool := pool) (before := before) (block := next.block)
        active source.preparation.admission.supportedNext.1
        (fun tx member => prepareBlock_success_transactions _ _ _ _ source.prepareBlock tx (projected.symm ▸ member))
      have frame : poolState pool out.result.after = poolState pool before := by
        cases pool with
        | orchard =>
          change out.result.prepared.era.hasOrchard = false at active
          simpa only [poolState, active, Bool.false_eq_true, ite_false, prior] using orchard.2.2
        | ironwood =>
          change out.result.prepared.era.hasIronwood = false at active
          simpa only [poolState, active, Bool.false_eq_true, ite_false, prior] using ironwood.2.2
      refine ⟨leaves, ?_, frame.symm ▸ parent, ?_, congrArg NotePoolState.anchors frame⟩
      · simpa only [commitments, events, List.flatMap_append, List.flatMap_singleton,
          empty, List.append_nil] using encoded
      · simpa only [stream, empty, List.map_nil, frame] using
          (SourceFreshEntries.empty (poolState pool before).nullifiers)
    | true =>
      obtain ⟨appended, added, represented⟩ := extendsModern pool step.checks source.transition active (prior.symm ▸ parent)
      rw [original_commitments original pool next.height _] at added
      refine ⟨leaves ++ appended, ?_, represented, ?_⟩
      · simp only [List.map_append, encoded, added, commitments, events, List.flatMap_append, List.flatMap_singleton]
        rfl
      · have keys := blockEvents_nullifiers pool next.height next.block
        cases pool with
        | orchard =>
          change out.result.prepared.era.hasOrchard = true at active
          have live := orchard.2.2
          rw [ite_eq_left active] at live
          have fresh := PoolStateEffects.SourcePreparedFold.orchardFresh folded
          rw [prior, projected] at fresh
          exact ⟨by simpa only [stream, keys, Pool.projected, poolState, live.2.2.2.1] using fresh,
            by simpa only [poolState, live.2.1, prior, ite_true] using live.2.2.1⟩
        | ironwood =>
          change out.result.prepared.era.hasIronwood = true at active
          have live := ironwood.2.2
          rw [ite_eq_left active] at live
          have fresh := PoolStateEffects.SourcePreparedFold.ironwoodFresh folded
          rw [prior, projected] at fresh
          exact ⟨by simpa only [stream, keys, Pool.projected, poolState, live.2.2.2.1] using fresh,
            by simpa only [poolState, live.2.1, prior, ite_true] using live.2.2.1⟩
  obtain ⟨newLeaves, added, rep, fresh, anchors⟩ := installed
  obtain ⟨exact, unique⟩ := fresh_exact_nodup fresh inv.nullifiers inv.unique
  have count : (poolState pool out.result.after).current.leafCount = newLeaves.length := by
    obtain ⟨_, _, count, _, _⟩ := rep
    exact count
  refine ⟨⟨newLeaves, added, rep⟩, ?_, ?_, count.trans (by simp only [← added, List.length_map]), ?_⟩
  · simpa only [events, List.flatMap_append, List.flatMap_singleton, List.map_append, stream] using exact
  · simpa only [events, List.flatMap_append, List.flatMap_singleton, List.map_append, stream] using unique
  · intro key value
    rw [sameProfile]
    cases active : supported pool out.result.prepared.era with
    | false => simpa [anchors, active, anchorValues, atNewest] using inv.anchors key value
    | true =>
      have inserted := inv.anchors.insert (poolState pool out.result.after).current.root
      simpa [anchors, active, anchorValues, atNewest, or_assoc, or_left_comm, or_comm] using inserted key value

/-- The selected history extends the checked modern trees and both installed
inventories. Only the common certified prefix uses native mode. -/
theorem RetainedProofs.modernTrees {p check mode keys path} (retained : RetainedProofs p check mode keys path)
    (initial : NoteTreeValidation.InitialRootAgreement p.sinsemilla) :
    ∀ pool, CheckedTree p.sinsemilla pool (occurrences path) path.state ∧ Inventory pool (occurrences path) path.state := by
  induction retained with
  | common prefixHistory => exact fun pool => ⟨prefixHistory.note.checkedTrees initial pool, prefixHistory.inventories.2 pool⟩
  | @step parent issued input result retained observed ih =>
    obtain ⟨out, same, step⟩ := observed
    cases same
    intro pool
    simpa only [occurrences, occurrence, saplingRecord, Edge.after, List.reverse_cons, List.map_append,
      List.map_singleton] using extendModernHistory step retained.invariant pool (ih pool).1 (ih pool).2

/-- Pedersen interpretation also stays fixed across the actual selected
completions; no native Sapling authorization is required of local steps. -/
theorem RetainedProofs.saplingTree {p check mode keys path} (retained : RetainedProofs p check mode keys path)
    (initial : SaplingTreeValidation.InitialRootAgreement p.pedersen path.state.profile) :
    SaplingTreeAt p.pedersen (occurrences path) path.state := by
  induction retained with
  | common prefixHistory => exact prefixHistory.sapling.tree initial
  | @step parent issued input result _ observed ih =>
    obtain ⟨out, same, step⟩ := observed
    cases same
    obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := step.source.transition
    have profile := effects.1.trans (congrArg State.profile step.source.preparation.binding.1)
    change SaplingTreeValidation.InitialRootAgreement p.pedersen out.result.after.profile at initial
    rw [profile] at initial
    obtain ⟨earlier, encoded, represented⟩ := ih initial
    obtain ⟨appended, values, computed, _⟩ := MixedBlockValidation.computedSapling_extendsTree
      step.source.preparation.binding.1 step.checks.sapling represented
    rw [← SaplingTreeOccurrences.fromOriginal_ordered,
      SaplingTreeOccurrences.fromOriginal_commitments (projection := out.result.commitments.projection)
        _ step.source.preparation.commitments.projection] at values
    refine ⟨earlier ++ appended, ?_, computed⟩
    simp [occurrences, occurrence, Edge.after, List.reverse_cons, List.map_append,
      SaplingHistory.commitments, List.flatMap_append, encoded, values]

end Zcash.Chain.Historical.Branch
