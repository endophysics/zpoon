module

public import Zcash.Chain.Historical.Monetary.Openings

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives.Historical Zcash.Validation.Historical
open ShieldedInventory

/-- The accounting inventory tracks only named post-cut spends. Its spent
keys must be installed, but need not enumerate the pre-cut nullifier table.
Previously opened creations must be at earlier allocated positions. -/
structure InventoryTracked (s : State) (before : Inventory) : Prop where
  creations : ∀ n ∈ before.creations, n.occurrence.position < n.occurrence.pool.leafCount s
  spends : ∀ row ∈ before.spends, (row.pool.nullifiers s)[row.nullifier]? = some row.nullifier

/-- The initial arbitrary nonzero inventory is tied to actual allocated
positions, not initialized as a ghost sequence unrelated to chain state. -/
theorem InitialCut.tracked {p pedersen sinsemilla blocks state notes witnesses}
    (cut : InitialCut p pedersen sinsemilla blocks state notes witnesses) :
    InventoryTracked state (Inventory.initial notes) := by
  refine ⟨?_, by simp [Inventory.initial]⟩
  intro n member
  have atRow := (cut.created n member).atCommitment
  have h := (List.getElem?_eq_some_iff.mp atRow).1
  cases pool : n.occurrence.pool with
  | sapling => simpa [pool, ShieldedPool.leafCount, ShieldedPool.commitments, cut.sapling.leafCount] using h
  | orchard =>
    change n.occurrence.position < (ShieldedHistory.poolState .orchard state).current.leafCount
    rw [cut.orchard.leafCount]
    simpa [pool, ShieldedPool.commitments, ShieldedHistory.commitments] using h
  | ironwood =>
    change n.occurrence.position < (ShieldedHistory.poolState .ironwood state).current.leafCount
    rw [cut.ironwood.leafCount]
    simpa [pool, ShieldedPool.commitments, ShieldedHistory.commitments] using h

/-- An exact nullifier stream for the accepted parent. Unknown pre-cut note
values do not affect its public nullifier-key coverage. -/
def ParentNullifiers (s : State) : Prop :=
  ∀ pool : ShieldedPool, ∃ keys, Exact (pool.nullifiers s) keys ∧ keys.Nodup

theorem InitialCut.parentNullifiers {p pedersen sinsemilla blocks state notes witnesses}
    (cut : InitialCut p pedersen sinsemilla blocks state notes witnesses) : ParentNullifiers state := by
  intro pool
  cases pool
  · exact ⟨_, cut.sapling.nullifiers, cut.sapling.unique⟩
  · exact ⟨_, cut.orchard.nullifiers, cut.orchard.unique⟩
  · exact ⟨_, cut.ironwood.nullifiers, cut.ironwood.unique⟩

private theorem newKeys {s : State} {pool : ShieldedPool} {rows : List Hash32} {next}
    (prior : ParentNullifiers s) (fresh : SourceFreshEntries (pool.nullifiers s) rows next) :
    rows.Nodup ∧ ∀ key ∈ rows, (pool.nullifiers s)[key]? = none := by
  obtain ⟨keys, exact, unique⟩ := prior pool
  obtain ⟨_, all⟩ := fresh_exact_nodup fresh exact unique
  obtain ⟨_, noRepeat, apart⟩ := List.nodup_append.mp all
  exact ⟨noRepeat, fun k current => (exact.absent_iff k).mpr (fun old => apart _ old _ current rfl)⟩

theorem installedFreshEntries {e : Branch.Edge} (era : ActionEra e.result.prepared)
    (bound : PreparationBinding e.before e.result.commitments.projection.block e.result.prepared)
    (admission : SourceBlockAdmission e.before e.result.commitments.projection.block e.source.receivedAt
      e.result.prepared.era e.result.prepared.feeTotal e.result.prepared.deferredNetChange e.result.prepared.totalSubsidy
      e.result.prepared.nextNsmValueBalance)
    (fold : SourcePreparedFold e.before e.result.commitments.projection.block e.result.prepared)
    (installed : SourceCompletionRules e.result.prepared e.result.completion e.after) (pool : ShieldedPool) :
    SourceFreshEntries (pool.nullifiers e.before)
      (e.result.commitments.projection.block.transactions.flatMap (PoolInputKeys pool)) (pool.nullifiers e.after) := by
  have preparedFold : SourcePreparedFold e.result.prepared.before e.result.prepared.block e.result.prepared :=
    bound.1.symm ▸ bound.2.1.symm ▸ fold
  have rules := installed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, orchard, _, _, _, _, _, ironwood, _, _, _⟩ := rules
  cases pool with
  | sapling => exact (SaplingHistory.transitionEntries admission fold installed).1
  | orchard =>
    have keys (tx : Transaction) : PoolInputKeys .orchard tx = SourceOrchardNullifiers tx.orchard := by
      cases h : tx.orchard <;> simp [PoolInputKeys, actionKeys, ActionAuthorization.Pool.projected, SourceOrchardNullifiers, h]
    have active : e.result.prepared.era.hasOrchard = true := by
      rcases era with h | h <;> simp [h, Zcash.Upgrades.Historical.Era.hasOrchard]
    simp only [SourceOrchardEffects, active, ite_true] at orchard
    rw [funext keys]
    simpa [ShieldedPool.nullifiers, bound.1, bound.2.1, orchard.2.2.2.2.2.1] using
      PoolStateEffects.SourcePreparedFold.orchardFresh preparedFold
  | ironwood =>
    have keys (tx : Transaction) : PoolInputKeys .ironwood tx = SourceOrchardNullifiers tx.ironwood := by
      cases h : tx.ironwood <;> simp [PoolInputKeys, actionKeys, ActionAuthorization.Pool.projected, SourceOrchardNullifiers, h]
    have active : e.result.prepared.era.hasIronwood = true := by
      rcases era with h | h <;> simp [h, Zcash.Upgrades.Historical.Era.hasIronwood]
    simp only [SourceIronwoodEffects, active, ite_true] at ironwood
    rw [funext keys]
    simpa [ShieldedPool.nullifiers, bound.1, bound.2.1, ironwood.2.2.2.2.2.1] using
      PoolStateEffects.SourcePreparedFold.ironwoodFresh preparedFold

private theorem new_position {v : PoolValues} {pool : ShieldedPool} {creator : Hash32} {start : Nat}
    {origin : Hash32 → Option Occurrence} {n : Note}
    (member : n ∈ (v.batch pool creator start origin).creations) :
    ∃ i item, v.outputs[i]? = some item ∧ n = ⟨⟨pool, creator, start + i⟩, item.1, item.2⟩ := by
  obtain ⟨i, hit⟩ := List.getElem?_of_mem member
  rw [PoolValues.batch, List.getElem?_mapIdx] at hit
  obtain ⟨item, atItem, eq⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨i, item, atItem, eq.symm⟩

private theorem unique_positions (v : PoolValues) (pool : ShieldedPool) (creator : Hash32) (start : Nat) (origin) :
    ((v.batch pool creator start origin).creations.map Note.occurrence).Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j ij bound eq
  change j < ((v.outputs.mapIdx _).map Note.occurrence).length at bound
  simp only [List.length_map, List.length_mapIdx] at bound
  simp only [PoolValues.batch, List.getElem?_map, List.getElem?_mapIdx,
    List.getElem?_eq_getElem (Nat.lt_trans ij bound), List.getElem?_eq_getElem bound, Option.map_some,
    Option.some.injEq] at eq
  have h := congrArg Occurrence.position eq
  dsimp only at h
  omega

private theorem new_creation_keys {e : Branch.Edge} {rows : ShieldedPool → PoolValues} {origins}
    {n : Note} (member : n ∈ (openedBatch e rows origins).creations) :
    n.occurrence.position ≥ n.occurrence.pool.leafCount e.before := by
  have one {pool : ShieldedPool}
      (inPool : n ∈ ((rows pool).batch pool e.result.commitments.projection.block.hash
        (pool.leafCount e.before) (origins pool)).creations) :
      n.occurrence.position ≥ n.occurrence.pool.leafCount e.before := by
    obtain ⟨i, item, _, rfl⟩ := new_position inPool
    exact Nat.le_add_right _ _
  simp only [openedBatch, Batch.append, List.mem_append] at member
  exact member.elim one (fun tail => tail.elim one one)

private theorem fresh_creations {e : Branch.Edge} {rows : ShieldedPool → PoolValues} {origins before}
    (prior : before.Valid) (tracked : InventoryTracked e.before before) :
    ((before.creations ++ (openedBatch e rows origins).creations).map Note.occurrence).Nodup := by
  let part := fun pool : ShieldedPool => (rows pool).batch pool e.result.commitments.projection.block.hash
    (pool.leafCount e.before) (origins pool)
  have disjoint {p q : ShieldedPool} (unequal : p ≠ q) :
      ∀ a ∈ (part p).creations.map Note.occurrence, ∀ b ∈ (part q).creations.map Note.occurrence, a ≠ b := by
    intro a atA b atB eq
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp atA
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp atB
    obtain ⟨i, x, _, rfl⟩ := new_position hn
    obtain ⟨j, y, _, rfl⟩ := new_position hm
    exact unequal (congrArg Occurrence.pool eq)
  have one (p : ShieldedPool) : ((part p).creations.map Note.occurrence).Nodup := unique_positions _ _ _ _ _
  have two : (((part .orchard).creations ++ (part .ironwood).creations).map Note.occurrence).Nodup := by
    rw [List.map_append]
    exact List.nodup_append.mpr ⟨one _, one _, disjoint (by decide)⟩
  have new : ((openedBatch e rows origins).creations.map Note.occurrence).Nodup := by
    change (((part .sapling).creations ++ ((part .orchard).creations ++ (part .ironwood).creations)).map
      Note.occurrence).Nodup
    rw [List.map_append]
    apply List.nodup_append.mpr ⟨one _, two, ?_⟩
    intro a ha b hb
    rw [List.map_append] at hb
    exact (List.mem_append.mp hb).elim (fun h => disjoint (by decide) a ha b h)
      (fun h => disjoint (by decide) a ha b h)
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨prior.creations, new, ?_⟩
  intro a ha b hb eq
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hb
  exact Nat.not_lt_of_ge (eq ▸ new_creation_keys hm) (tracked.creations n hn)

private theorem fresh_spends {e : Branch.Edge} {rows : ShieldedPool → PoolValues} {origins before}
    (prior : before.Valid) (tracked : InventoryTracked e.before before)
    (wire : ∀ pool, ((rows pool).spends.map Prod.fst).Nodup)
    (absent : ∀ pool key, key ∈ (rows pool).spends.map Prod.fst → (pool.nullifiers e.before)[key]? = none) :
    ((before.spends ++ (openedBatch e rows origins).spends).map Spend.key).Nodup := by
  let part := fun pool : ShieldedPool => (rows pool).batch pool e.result.commitments.projection.block.hash
    (pool.leafCount e.before) (origins pool)
  have one (pool : ShieldedPool) : (part pool).spends.map Spend.key =
      ((rows pool).spends.map Prod.fst).map (fun key => (pool, key)) := by
    simp [part, PoolValues.batch, Spend.key, List.map_map, Function.comp_def]
  have unique (pool : ShieldedPool) : ((part pool).spends.map Spend.key).Nodup := by
    rw [one]
    exact (wire pool).map (fun _ _ h => congrArg Prod.snd h)
  have disjoint {p q : ShieldedPool} (unequal : p ≠ q) :
      ∀ a ∈ (part p).spends.map Spend.key, ∀ b ∈ (part q).spends.map Spend.key, a ≠ b := by
    intro a ha b hb eq
    rw [one] at ha hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    exact unequal (congrArg Prod.fst eq)
  have new : ((openedBatch e rows origins).spends.map Spend.key).Nodup := by
    change (((part .sapling).spends ++ ((part .orchard).spends ++ (part .ironwood).spends)).map Spend.key).Nodup
    simp only [List.map_append]
    refine List.nodup_append.mpr ⟨unique _, List.nodup_append.mpr ⟨unique _, unique _, disjoint (by decide)⟩, ?_⟩
    intro a ha b hb
    exact (List.mem_append.mp hb).elim (fun h => disjoint (by decide) a ha b h)
      (fun h => disjoint (by decide) a ha b h)
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨prior.fresh, new, ?_⟩
  intro a ha b hb eq
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
  have contradictionAt (pool : ShieldedPool) (hit : b ∈ (part pool).spends.map Spend.key) : False := by
    rw [one] at hit
    obtain ⟨key, atKey, rfl⟩ := List.mem_map.mp hit
    have installed := tracked.spends s hs
    have poolEq : s.pool = pool := congrArg Prod.fst eq
    have keyEq : s.nullifier = key := congrArg Prod.snd eq
    rw [poolEq, keyEq, absent pool key atKey] at installed
    contradiction
  change b ∈ (((part .sapling).spends ++ ((part .orchard).spends ++ (part .ironwood).spends)).map Spend.key) at hb
  simp only [List.map_append, List.mem_append] at hb
  exact hb.elim (contradictionAt .sapling) (fun h => h.elim (contradictionAt .orchard) (contradictionAt .ironwood))

/-- Constructor for the two monetary premises on the same installed batch.
The only spend premise is a scoped opening of a positive original witness
against an earlier occurrence and its single authority family; the earlier
occurrence is not assumed to be live. Freshness and exact public delta are
computed from the original transaction fold and completion. -/
theorem acceptedBatch {e : Branch.Edge} {rows : ShieldedPool → PoolValues} {origins before keys}
    (era : ActionEra e.result.prepared)
    (bound : PreparationBinding e.before e.result.commitments.projection.block e.result.prepared)
    (admission : SourceBlockAdmission e.before e.result.commitments.projection.block e.source.receivedAt
      e.result.prepared.era e.result.prepared.feeTotal e.result.prepared.deferredNetChange e.result.prepared.totalSubsidy
      e.result.prepared.nextNsmValueBalance)
    (fold : SourcePreparedFold e.before e.result.commitments.projection.block e.result.prepared)
    (completed : SourceCompletionRules e.result.prepared e.result.completion e.after)
    (weights : ∀ pool, (rows pool).Readback
      (e.result.commitments.projection.block.transactions.flatMap (PoolInputKeys pool))
      (e.result.commitments.projection.block.transactions.flatMap (PoolOutputKeys pool))
      (e.result.commitments.projection.block.transactions.map (PoolNetValue pool)).sum)
    (prior : before.Valid) (tracked : InventoryTracked e.before before) (parent : ParentNullifiers e.before)
    (opened : ∀ s ∈ before.spends ++ (openedBatch e rows origins).spends, 0 < s.value →
      ∃ n ∈ before.creations, OpenedConsumption keys s n) :
    before.Step (openedBatch e rows origins) ∧ ShieldedReadback e (openedBatch e rows origins) := by
  have sourceFresh (pool : ShieldedPool) : ((rows pool).spends.map Prod.fst).Nodup ∧
      ∀ key ∈ (rows pool).spends.map Prod.fst, (pool.nullifiers e.before)[key]? = none := by
    rw [(weights pool).nullifiers_eq]
    exact newKeys parent (installedFreshEntries era bound admission fold completed pool)
  refine ⟨⟨fresh_creations prior tracked, fresh_spends prior tracked (fun p => (sourceFresh p).1)
    (fun p => (sourceFresh p).2), ?_, ?_⟩, installedShieldedReadback era bound.1 fold completed weights⟩
  · intro s member positive
    obtain ⟨n, hn, evidence⟩ := opened s (List.mem_append_right _ member) positive
    exact ⟨n, hn, evidence.matched⟩
  · intro a ha b hb id left right
    have positive {s : Spend} (h : s.consumed = some id) : 0 < s.value := by
      by_contra neg
      have zero : s.value = 0 := by omega
      simp [Spend.consumed, zero] at h
    obtain ⟨_, _, first⟩ := opened a (List.mem_append_right _ ha) (positive left)
    obtain ⟨_, _, second⟩ := opened b hb (positive right)
    exact first.sameKey second left right

/-- Source geometric leaf counts advance independently of hidden amounts.
With the original inserted keys they carry the cut's tracking conditions
forward, without a new initial-cut certificate at each accepted block. -/
theorem InventoryTracked.advance {e : Branch.Edge} {rows : ShieldedPool → PoolValues} {origins before}
    (prior : InventoryTracked e.before before) (parent : ParentNullifiers e.before)
    (fresh : ∀ pool, SourceFreshEntries (pool.nullifiers e.before)
      (e.result.commitments.projection.block.transactions.flatMap (PoolInputKeys pool)) (pool.nullifiers e.after))
    (weights : ∀ pool, (rows pool).Readback
      (e.result.commitments.projection.block.transactions.flatMap (PoolInputKeys pool))
      (e.result.commitments.projection.block.transactions.flatMap (PoolOutputKeys pool))
      (e.result.commitments.projection.block.transactions.map (PoolNetValue pool)).sum)
    (leaves : ∀ pool, pool.leafCount e.after = pool.leafCount e.before +
      (e.result.commitments.projection.block.transactions.flatMap (PoolOutputKeys pool)).length) :
    InventoryTracked e.after (before.advance (openedBatch e rows origins)) ∧ ParentNullifiers e.after := by
  have keysAfter (pool : ShieldedPool) : ∃ old,
      Exact (pool.nullifiers e.before) old ∧
      Exact (pool.nullifiers e.after) (old ++ (rows pool).spends.map Prod.fst) ∧
      (old ++ (rows pool).spends.map Prod.fst).Nodup := by
    obtain ⟨old, exact, unique⟩ := parent pool
    rw [(weights pool).nullifiers_eq]
    exact ⟨old, exact, fresh_exact_nodup (fresh pool) exact unique⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n member
    rcases List.mem_append.mp member with earlier | current
    · have h := prior.creations n earlier
      rw [leaves]
      omega
    · have one {pool : ShieldedPool} (found : n ∈ ((rows pool).batch pool e.result.commitments.projection.block.hash
          (pool.leafCount e.before) (origins pool)).creations) :
          n.occurrence.position < n.occurrence.pool.leafCount e.after := by
        obtain ⟨i, x, atX, rfl⟩ := new_position found
        have len := congrArg List.length (weights pool).commitments_eq
        simp only [List.length_map] at len
        have h := (List.getElem?_eq_some_iff.mp atX).1
        change pool.leafCount e.before + i < pool.leafCount e.after
        rw [leaves]
        omega
      simp only [openedBatch, Batch.append, List.mem_append] at current
      exact current.elim one (fun tail => tail.elim one one)
  · intro s member
    rcases List.mem_append.mp member with earlier | current
    · obtain ⟨old, exact, next, _⟩ := keysAfter s.pool
      exact (next.contains_iff _).mpr (List.mem_append_left _ ((exact.contains_iff _).mp (prior.spends s earlier)))
    · have one {pool : ShieldedPool} (found : s ∈ ((rows pool).batch pool e.result.commitments.projection.block.hash
          (pool.leafCount e.before) (origins pool)).spends) :
          (s.pool.nullifiers e.after)[s.nullifier]? = some s.nullifier := by
        obtain ⟨x, hit, rfl⟩ := List.mem_map.mp found
        obtain ⟨_, _, next, _⟩ := keysAfter pool
        exact (next.contains_iff _).mpr (List.mem_append_right _ (List.mem_map_of_mem hit))
      simp only [openedBatch, Batch.append, List.mem_append] at current
      exact current.elim one (fun tail => tail.elim one one)
  · intro pool
    obtain ⟨_, _, exact, unique⟩ := keysAfter pool
    exact ⟨_, exact, unique⟩

end Zcash.Chain.Historical.Monetary
