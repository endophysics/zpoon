module

public import Zcash.Experimental.NU8.Monetary.Events
public import Zcash.Chain.Historical.Monetary.OpeningStep

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Types Zcash.Chain.Historical.Monetary
open Zcash.Validation.Historical (HashSet SourceFreshEntries)
open Acceptance (State Transition Fidelity)
open Zcash.Validation.Historical.ShieldedInventory (Exact)

/-- The accounting inventory tracks a subset of the installed nullifiers:
initial-cut nullifiers need not have an accounting opening. -/
structure Tracked (s : State) (live : Inventory) : Prop where
  creations : ∀ n ∈ live.creations, n.occurrence.position < leafCount n.occurrence.pool s
  spends : ∀ x ∈ live.spends, (nullifiers x.pool s)[x.nullifier]? = some x.nullifier
  exact : ∀ p, ∃ ks, Exact (nullifiers p s) ks ∧ ks.Nodup

theorem Tracked.embed {s : Zcash.Validation.Historical.State} {live}
    (tracked : InventoryTracked s live) (exact : ParentNullifiers s) : Tracked (Acceptance.embed s) live := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have bound := tracked.creations n hn
    cases h : n.occurrence.pool <;> rw [h] at bound <;> exact bound
  · intro x hx
    have installed := tracked.spends x hx
    cases h : x.pool <;> rw [h] at installed <;> exact installed
  · intro p
    have keys := exact p
    cases p <;> exact keys

theorem installed_fresh {m q after build c w r a trees mmr}
    (step : Transition m q after build c w r a trees mmr) (p : ShieldedPool) :
    ∃ tbl, SourceFreshEntries (nullifiers p q.before)
      (ShieldedState.Inventory.keys (statePool p) w.effects.rows) tbl ∧
      ∀ (k v : Hash32), (nullifiers p after)[k]? = some v ↔ tbl[k]? = some v := by
  have inv := step.contextual.inventory
  have fresh : SourceFreshEntries (nullifiers p q.before)
      (ShieldedState.Inventory.keys (statePool p) w.effects.rows) (w.effects.fresh.get (statePool p)) := by
    cases p
    · exact inv.2.2.2.1
    · exact inv.2.2.2.2.1
    · exact inv.2.2.2.2.2
  refine ⟨_, fresh, fun k v => ?_⟩
  have installed := step.writes.pools.nullifiers (statePool p) k v
  have inserted := ShieldedState.Inventory.fresh_lookup fresh k v
  cases p <;> exact installed.trans inserted.symm

theorem installed_counts {m q after build c w r a trees mmr}
    (step : Transition m q after build c w r a trees mmr) (prior : Fidelity m q.before)
    (p : ShieldedPool) : leafCount p after = leafCount p q.before +
      (ShieldedState.commitments (statePool p) w.effects.rows).length := by
  obtain ⟨l, rep⟩ := prior
  have next := step.extendsTrees l rep
  cases p
  · have old := rep.sapling.choose_spec.2.1
    have new := next.sapling.choose_spec.2.1
    have len := congrArg List.length step.contextual.sapling
    simp only [List.length_map] at len
    change after.sapling.current.leafCount = _ at new
    change q.before.sapling.current.leafCount = _ at old
    change after.sapling.current.leafCount = q.before.sapling.current.leafCount + _
    simpa only [Acceptance.Leaves.extend, List.length_append, ← old, len, statePool] using new
  · have old := rep.orchard.choose_spec.2.1
    have new := next.orchard.choose_spec.2.1
    have len := congrArg List.length step.contextual.orchardLeaves
    simp only [List.length_map] at len
    change after.orchard.current.leafCount = _ at new
    change q.before.orchard.current.leafCount = _ at old
    change after.orchard.current.leafCount = q.before.orchard.current.leafCount + _
    simpa only [Acceptance.Leaves.extend, List.length_append, ← old, len, statePool] using new
  · have old := rep.ironwood.choose_spec.2.1
    have new := next.ironwood.choose_spec.2.1
    have len := congrArg List.length step.contextual.ironwood
    simp only [List.length_map] at len
    change after.ironwood.current.leafCount = _ at new
    change q.before.ironwood.current.leafCount = _ at old
    change after.ironwood.current.leafCount = q.before.ironwood.current.leafCount + _
    simpa only [Acceptance.Leaves.extend, List.length_append, ← old, len, statePool] using new

theorem batch_creation {s creator rows origins n} (member : n ∈ (batch s creator rows origins).creations) :
    ∃ p i x, (rows p).outputs[i]? = some x ∧ n = ⟨⟨p, creator, leafCount p s + i⟩, x.1, x.2⟩ := by
  have one {p : ShieldedPool} (atP : n ∈ ((rows p).batch p creator (leafCount p s) (origins p)).creations) :
      ∃ p i x, (rows p).outputs[i]? = some x ∧ n = ⟨⟨p, creator, leafCount p s + i⟩, x.1, x.2⟩ := by
    obtain ⟨i, hit⟩ := List.getElem?_of_mem atP
    rw [PoolValues.batch, List.getElem?_mapIdx] at hit
    obtain ⟨x, selected, eq⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨p, i, x, selected, eq.symm⟩
  simp only [batch, Batch.append, List.mem_append] at member
  exact member.elim one (fun tail => tail.elim one one)

theorem batch_spend {s creator rows origins x} (member : x ∈ (batch s creator rows origins).spends) :
    ∃ p pair, pair ∈ (rows p).spends ∧ x = ⟨p, pair.1, pair.2, if pair.2 = 0 then none else origins p pair.1⟩ := by
  have one {p : ShieldedPool} (atP : x ∈ ((rows p).batch p creator (leafCount p s) (origins p)).spends) :
      ∃ p pair, pair ∈ (rows p).spends ∧ x = ⟨p, pair.1, pair.2, if pair.2 = 0 then none else origins p pair.1⟩ := by
    obtain ⟨pair, atPair, eq⟩ := List.mem_map.mp atP
    exact ⟨p, pair, atPair, eq.symm⟩
  simp only [batch, Batch.append, List.mem_append] at member
  exact member.elim one (fun tail => tail.elim one one)

private theorem three_nodup {α} (xs : ShieldedPool → List α) (one : ∀ p, (xs p).Nodup)
    (apart : ∀ {p k}, p ≠ k → ∀ x ∈ xs p, ∀ y ∈ xs k, x ≠ y) :
    (xs .sapling ++ (xs .orchard ++ xs .ironwood)).Nodup := by
  refine List.nodup_append.mpr ⟨one _, List.nodup_append.mpr ⟨one _, one _, apart (by decide)⟩, ?_⟩
  intro x hx y hy
  exact (List.mem_append.mp hy).elim (fun h => apart (by decide) x hx y h) (fun h => apart (by decide) x hx y h)

theorem batch_creations_fresh {before : Inventory} {s creator rows origins}
    (prior : before.Valid) (tracked : Tracked s before) :
    ((before.creations ++ (batch s creator rows origins).creations).map Note.occurrence).Nodup := by
  let part := fun p : ShieldedPool => (rows p).batch p creator (leafCount p s) (origins p)
  let ids := fun p => (part p).creations.map Note.occurrence
  have one (p : ShieldedPool) : (ids p).Nodup := by
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j ij bound eq
    change j < (((rows p).outputs.mapIdx _).map Note.occurrence).length at bound
    simp only [List.length_map, List.length_mapIdx] at bound
    simp only [ids, part, PoolValues.batch, List.getElem?_map, List.getElem?_mapIdx,
      List.getElem?_eq_getElem (Nat.lt_trans ij bound), List.getElem?_eq_getElem bound, Option.map_some,
      Option.some.injEq] at eq
    have h := congrArg Occurrence.position eq
    dsimp only at h
    omega
  have domain {p id} (mem : id ∈ ids p) : id.pool = p := by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp mem
    obtain ⟨x, _, rfl⟩ := List.mem_mapIdx.mp hn
    rfl
  have all := three_nodup ids one (fun neq x hx y hy eq => neq ((domain hx).symm.trans (eq ▸ domain hy)))
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨prior.creations, ?_, ?_⟩
  · simpa only [batch, Batch.append, List.map_append] using all
  · intro x hx y hy eq
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    obtain ⟨new, selected, rfl⟩ := List.mem_map.mp hy
    obtain ⟨p, i, pair, _, rfl⟩ := batch_creation selected
    have old := tracked.creations n hn
    rw [eq] at old
    change leafCount p s + i < leafCount p s at old
    omega

theorem batch_keys_fresh {before : Inventory} {s creator rows origins}
    (prior : before.Valid) (tracked : Tracked s before)
    (fresh : ∀ p, ((rows p).spends.map Prod.fst).Nodup ∧
      ∀ k ∈ (rows p).spends.map Prod.fst, (nullifiers p s)[k]? = none) :
    ((before.spends ++ (batch s creator rows origins).spends).map Spend.key).Nodup := by
  let keys := fun p => ((rows p).spends.map Prod.fst).map (fun k => (p,k))
  have all := three_nodup keys (fun p => (fresh p).1.map (fun _ _ h => congrArg Prod.snd h)) (by
    intro p k neq x hx y hy eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact neq (congrArg Prod.fst eq))
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨prior.fresh, ?_, ?_⟩
  · simpa [keys, batch, Batch.append, PoolValues.batch, Spend.key, List.map_map, Function.comp_def] using all
  · intro k hk j hj same
    obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hk
    obtain ⟨new, hn, rfl⟩ := List.mem_map.mp hj
    obtain ⟨p, x, hx, rfl⟩ := batch_spend hn
    have installed := tracked.spends old ho
    have pool : old.pool = p := congrArg Prod.fst same
    have key : old.nullifier = x.1 := congrArg Prod.snd same
    rw [pool, key, (fresh p).2 _ (List.mem_map_of_mem hx)] at installed
    contradiction

end Zcash.Experimental.NU8.Monetary
