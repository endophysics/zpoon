module

public import Zcash.Chain.Historical.Monetary.CreatorInventory

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open CheckedHistory (AcceptedOccurrence)
open UtxoProvenance ShieldedInventory ShieldedEvents
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Pools.Sapling.Statement (SpendInputs SpendWitness)
open Zcash.Pools.Orchard.Statement (Primitives AuxiliaryInputs PublicInputs encodeBase decodeBase)
open Zcash.Pools.Orchard.NoteTree (Node capacity depth uncommitted referenceMerge interval)
open ActionAuthorization (Pool)

/-- The neutral ancestry's registered trees and original bytes. These
certify the geometry of each eligible cut, not any private path position. -/
structure RegisteredTrees (h : Branch.Interpreters) (parent : Branch.Path) : Prop where
  saplingAnchors : Exact parent.state.sapling.anchors
    (SaplingHistory.anchorValues parent.state.profile (Branch.occurrences parent))
  actionAnchors : ∀ pool, Exact (ShieldedHistory.poolState pool parent.state).anchors
    (ShieldedHistory.anchorValues pool parent.state.profile.consensus (Branch.occurrences parent))
  sapling : ∀ {k anchor}, (SaplingHistory.anchorValues parent.state.profile (Branch.occurrences parent))[k]? = some anchor →
    ∃ cut, cut.sapling.current.root = anchor ∧ SaplingTreeAt tree ((Branch.occurrences parent).take k) cut
  action : ∀ {pool k anchor}, Lifecycle.AnchorPolicy parent pool anchor k →
    ∃ leaves : List Node, leaves.map encodeBase = ShieldedHistory.commitments pool ((Branch.occurrences parent).take k) ∧
      leaves.length ≤ capacity depth ∧ encodeBase (interval (referenceMerge h.sinsemilla) uncommitted depth leaves) = anchor
  original : ∀ {idx : Nat} {block : AcceptedOccurrence}, (Branch.occurrences parent)[idx]? = some block →
    ∃ projection, projection.block = block.block ∧
      MixedBlockProjection.Source h.sha h.blake ⟨block.raw, 0, block.raw.size⟩ projection
  actionUnique : ∀ pool, ((ShieldedHistory.events pool (Branch.occurrences parent)).map (fun event => event.action.nullifier)).Nodup
  parentKeys : ParentNullifiers parent.state

private theorem Exact.member_of_isSome {table : HashSet} {keys : List Hash32} (known : Exact table keys)
    {key : Hash32} (present : (table[key]?).isSome = true) : key ∈ keys := by
  cases hit : table[key]? with
  | none => simp [hit] at present
  | some value => exact (known key value |>.mp hit).2

theorem SaplingSpendSource.registeredOrigin {h : Branch.Interpreters} {parent : Branch.Path} {e : Branch.Edge}
    {family : SaplingFamily e} {s : Spend} {i : SpendInputs} {w : SpendWitness}
    (selected : SaplingSpendSource family s i w) (trees : RegisteredTrees h parent) (sameParent : parent.state = e.before)
    (installed : Installation e) (positive : w.value ≠ 0)
    (noCollision : ∀ {k anchor}, (SaplingHistory.anchorValues parent.state.profile (Branch.occurrences parent))[k]? = some anchor →
      Zcash.Pools.Sapling.Statement.decodeBase anchor = some i.anchor →
      ¬ SaplingPathCollision ((Branch.occurrences parent).take k) w) :
    ∃ k anchor site, (SaplingHistory.anchorValues parent.state.profile (Branch.occurrences parent))[k]? = some anchor ∧
      Zcash.Pools.Sapling.Statement.decodeBase anchor = some i.anchor ∧
      SaplingOutputAt h.sha h.blake ((Branch.occurrences parent).take k) w.path.position.toNat w.oldCommitment.u site := by
  obtain ⟨_, _, tx, spend, _, atTx, atSpend, _, _, _, decode, _, _⟩ := selected.selected
  have known := (SaplingHistory.transitionEntries installed.admission installed.fold installed.completed).2
    tx (List.mem_of_getElem? atTx) spend (List.mem_of_getElem? atSpend)
  have eligible := Exact.member_of_isSome trees.saplingAnchors (sameParent.symm ▸ known)
  obtain ⟨k, hit⟩ := List.getElem?_of_mem eligible
  obtain ⟨cut, root, represented⟩ := trees.sapling hit
  have body : ∀ {index : Nat} {block : AcceptedOccurrence}, ((Branch.occurrences parent).take k)[index]? = some block →
      ∃ projection, projection.block = block.block ∧
        MixedBlockProjection.Source h.sha h.blake ⟨block.raw, 0, block.raw.size⟩ projection := by
    intro j b found
    have bound : j < k := by
      have lt := (List.getElem?_eq_some_iff.mp found).1
      rw [List.length_take] at lt
      omega
    exact trees.original (by simpa only [List.getElem?_take_of_lt bound] using found)
  obtain ⟨site, origin⟩ := selected.origin (by simpa only [root] using hit) (root.symm ▸ decode)
    represented body positive (noCollision hit decode)
  exact ⟨k, spend.anchor, site, hit, decode, origin⟩

private theorem RegisteredTrees.eligible {h : Branch.Interpreters} {parent : Branch.Path}
    (trees : RegisteredTrees h parent) {pool : Pool} {anchor : Hash32}
    (known : ((ShieldedHistory.poolState pool parent.state).anchors[anchor]?).isSome = true) :
    ∃ k, Lifecycle.AnchorPolicy parent pool anchor k := by
  have member := Exact.member_of_isSome (trees.actionAnchors pool) known
  rcases List.mem_cons.mp member with initial | found
  · exact ⟨0, .inl ⟨rfl, initial⟩⟩
  · obtain ⟨block, member, registered⟩ := List.mem_filterMap.mp found
    obtain ⟨i, hit⟩ := List.getElem?_of_mem member
    exact ⟨i + 1, .inr ⟨i, block, rfl, by simpa only [List.getElem?_take_of_lt (Nat.lt_succ_self _)] using hit, registered⟩⟩

theorem ActionSpendSource.registeredOrigin {h : Branch.Interpreters} {p : Primitives} {parent : Branch.Path}
    {e : Branch.Edge} {family : ActionFamily e Pallas.group p h.blake} {pool s r i w}
    (selected : ActionSpendSource family pool s r i w) (trees : RegisteredTrees h parent) (sameParent : parent.state = e.before)
    (installed : Installation e) (agreement : Lifecycle.CompressionAgreement h.sinsemilla p) (positive : w.oldValue ≠ 0)
    (noFailure : ∀ {k anchor}, Lifecycle.AnchorPolicy parent pool anchor k → decodeBase anchor = some i.anchor →
      ¬ Lifecycle.OriginFailure h p parent pool k w) :
    ∃ k anchor creator, Lifecycle.AnchorPolicy parent pool anchor k ∧ decodeBase anchor = some i.anchor ∧
      Lifecycle.Located h parent pool k w creator := by
  obtain ⟨_, _, tx, bundle, _, _, _, _, _, atTx, present, _, _, _, _, _, _, _, decode, _, _⟩ := selected.selected
  have prepared : SourcePreparedFold e.result.prepared.before e.result.prepared.block e.result.prepared :=
    installed.binding.1.symm ▸ installed.binding.2.1.symm ▸ installed.fold
  have member : tx ∈ e.result.prepared.block.transactions := installed.binding.2.1.symm ▸ List.mem_of_getElem? atTx
  have known : ((ShieldedHistory.poolState pool parent.state).anchors[bundle.anchor]?).isSome = true := by
    cases pool with
    | orchard =>
      have accepted := PoolStateEffects.SourcePreparedFold.orchardParentAnchors prepared tx member
      change SourceOrchardBundleAnchor _ (Pool.orchard.projected tx) at accepted
      rw [present] at accepted
      change e.result.prepared.before.orchard.anchors.contains bundle.anchor = true at accepted
      rw [installed.binding.1, ← sameParent, Std.TreeMap.contains_eq_isSome_getElem?] at accepted
      exact accepted
    | ironwood =>
      have accepted := PoolStateEffects.SourcePreparedFold.ironwoodParentAnchors prepared tx member
      change SourceIronwoodBundleAnchor _ (Pool.ironwood.projected tx) at accepted
      rw [present] at accepted
      change e.result.prepared.before.ironwood.anchors.contains bundle.anchor = true at accepted
      rw [installed.binding.1, ← sameParent, Std.TreeMap.contains_eq_isSome_getElem?] at accepted
      exact accepted
  obtain ⟨k, policy⟩ := trees.eligible known
  obtain ⟨creator, found⟩ := selected.origin policy (trees.action policy) decode agreement positive (noFailure policy decode)
  exact ⟨k, bundle.anchor, creator, policy, decode, found⟩

theorem take_index {xs : List α} {i k : Nat} {x : α} (atItem : (xs.take k)[i]? = some x) :
    i < k ∧ xs[i]? = some x := by
  have bound : i < k := by
    have size := (List.getElem?_eq_some_iff.mp atItem).1
    rw [List.length_take] at size
    omega
  exact ⟨bound, by simpa only [List.getElem?_take_of_lt bound] using atItem⟩

theorem occurrence_edge {parent : Branch.Path} {j : Nat} {block : AcceptedOccurrence}
    (found : (Branch.occurrences parent)[j]? = some block) :
    ∃ edge, parent.records.reverse[j]? = some edge ∧ Branch.occurrence edge = block := by
  rw [Branch.occurrences, List.getElem?_map] at found
  exact Option.map_eq_some_iff.mp found

/-- The Action event is selected from the anchored prefix, then compared to
its physical site's exact event index in the same actual parent stream.
Only registered nullifier uniqueness, not commitment uniqueness, is used. -/
theorem locatedCreationAt {h : Branch.Interpreters} {parent : Branch.Path} {pool : Pool}
    {k : Nat} {w : AuxiliaryInputs} {creator : Lifecycle.Creator pool}
    (location : Lifecycle.Located h parent pool k w creator) (trees : RegisteredTrees h parent) (value : Nat) :
    let pre := (Branch.occurrences parent).take creator.blockIndex
    let block := Branch.occurrence creator.edge
    let off := ((block.block.transactions.take creator.site.txIndex).flatMap (PoolOutputKeys (actionPool pool))).length + creator.site.index
    w.path.position.toNat = ((actionPool pool).commitments pre).length + off ∧
    CreationAt ((Branch.occurrences parent).take k) ⟨⟨actionPool pool, block.block.hash, w.path.position.toNat⟩,
      creator.site.action.commitment, value⟩ := by
  let xs := Branch.occurrences parent
  let pre := xs.take creator.blockIndex
  let block := Branch.occurrence creator.edge
  let off := (blockEventsFrom pool block.height 0 (block.block.transactions.take creator.site.txIndex)).length + creator.site.index
  have atBlock : xs[creator.blockIndex]? = some block := by
    simp only [xs, Branch.occurrences, List.getElem?_map, location.owned, Option.map_some, block]
  have inCut : (xs.take k)[creator.blockIndex]? = some block := by rwa [List.getElem?_take_of_lt location.beforeCut]
  obtain ⟨bound, same⟩ := List.getElem?_eq_some_iff.mp inCut
  let after := (xs.take k).drop (creator.blockIndex + 1)
  have split : xs.take k = pre ++ block :: after := by
    change xs.take k = xs.take creator.blockIndex ++ block :: (xs.take k).drop (creator.blockIndex + 1)
    have front : (xs.take k).take creator.blockIndex = xs.take creator.blockIndex := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt location.beforeCut)]
    rw [← front, ← same, ← List.drop_eq_getElem_cons bound]
    exact (List.take_append_drop creator.blockIndex (xs.take k)).symm
  have localEvent : (blockEvents pool block.height block.block)[off]? = some creator.site.event :=
    blockEvents_at pool block.height block.block creator.site.atTx creator.site.selected creator.site.atAction
  have evSplit : ShieldedHistory.events pool (xs.take k) = ShieldedHistory.events pool pre ++
      (blockEvents pool block.height block.block ++ ShieldedHistory.events pool after) := by
    simpa [ShieldedHistory.events, List.flatMap_append] using congrArg (ShieldedHistory.events pool) split
  have eventAt : (ShieldedHistory.events pool (xs.take k))[(ShieldedHistory.events pool pre).length + off]? =
      some creator.site.event := by
    rw [evSplit, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp localEvent).1]
    exact localEvent
  have unique : ((ShieldedHistory.events pool (xs.take k)).map (fun event => event.action.nullifier)).Nodup := by
    have hs := trees.actionUnique pool
    have acc := congrArg (ShieldedHistory.events pool) (List.take_append_drop k xs)
    simp only [ShieldedHistory.events, List.flatMap_append] at acc hs ⊢
    rw [← acc, List.map_append] at hs
    exact (List.nodup_append.mp hs).1
  have left : ((ShieldedHistory.events pool (xs.take k)).map (fun event => event.action.nullifier))[w.path.position.toNat]? =
      some creator.site.action.nullifier := by
    rw [List.getElem?_map]
    change ((ShieldedHistory.events pool ((Branch.occurrences parent).take k))[w.path.position.toNat]?).map _ = _
    rw [location.located]
    rfl
  have right : ((ShieldedHistory.events pool (xs.take k)).map (fun event => event.action.nullifier))[
      (ShieldedHistory.events pool pre).length + off]? = some creator.site.action.nullifier := by
    simp [eventAt, Lifecycle.Site.event]
  have exactPosition := (unique.getElem?_inj (List.getElem?_eq_some_iff.mp left).1).mp (left.trans right.symm)
  have streams (ys : List Transaction) :
      (blockEventsFrom pool block.height 0 ys).map (fun event => event.action.commitment) = ys.flatMap (PoolOutputKeys (actionPool pool)) := by
    rw [map_blockEventsFrom]
    cases pool <;> rfl
  have localSize : off = ((block.block.transactions.take creator.site.txIndex).flatMap (PoolOutputKeys (actionPool pool))).length + creator.site.index := by
    simp only [off, ← streams, List.length_map]
  have stream : (actionPool pool).commitments pre = ShieldedHistory.commitments pool pre := by cases pool <;> rfl
  have one : (actionPool pool).commitments [block] = (blockEvents pool block.height block.block).map (fun event => event.action.commitment) := by
    cases pool <;> simp [actionPool, ShieldedPool.commitments, ShieldedHistory.commitments, ShieldedHistory.events]
  refine ⟨?_, pre, block, after, off, split, rfl, ?_, ?_⟩
  · change w.path.position.toNat = ((actionPool pool).commitments pre).length +
      (((block.block.transactions.take creator.site.txIndex).flatMap (PoolOutputKeys (actionPool pool))).length + creator.site.index)
    simpa only [stream, ShieldedHistory.commitments, List.length_map, localSize] using exactPosition
  · simpa only [stream, ShieldedHistory.commitments, List.length_map] using exactPosition
  · simp [one, localEvent, Lifecycle.Site.event]

end Zcash.Chain.Historical.Monetary
