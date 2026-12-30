module

public import Zcash.Chain.Historical.Monetary.CreatorInventory

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Orchard.Statement (Primitives AuxiliaryInputs PublicInputs)
open Zcash.Pools.Sapling.Statement (OutputWitness SpendInputs SpendWitness)
open Zcash.Pools.Orchard.Historical (Action Bundle)

private theorem zipAt {a : List α} {b : List β} {i : Nat} :
    (a.zip b)[i]? = (a[i]?).bind (fun x => (b[i]?).map (x, ·)) := by
  induction i generalizing a b with
  | zero => cases a <;> cases b <;> rfl
  | succ i ih =>
    cases a <;> cases b
    · rfl
    · rfl
    · simp [List.zip]
    · exact ih

private theorem spends_in_row {select : Nat → PoolValues} {start : Nat} {txs : List Transaction} {x : Hash32 × Nat}
    (inRows : x ∈ (PoolValues.concat (rowsFrom select start txs)).spends) :
    ∃ i tx, txs[i]? = some tx ∧ x ∈ (select (start + i)).spends := by
  induction txs generalizing start with
  | nil => simp [rowsFrom, PoolValues.concat] at inRows
  | cons tx rest ih =>
    change x ∈ (select start).spends ++ (PoolValues.concat (rowsFrom select (start + 1) rest)).spends at inRows
    rcases List.mem_append.mp inRows with head | tail
    · exact ⟨0, tx, rfl, by simpa using head⟩
    · obtain ⟨i, t, hit, mem⟩ := ih tail
      exact ⟨i + 1, t, hit, by simpa only [Nat.add_assoc, Nat.add_comm 1 i] using mem⟩

private theorem output_in_row {select : Nat → PoolValues} {keys : Transaction → List Hash32}
    {start : Nat} {txs : List Transaction} {i j : Nat} {tx : Transaction} {x : Hash32 × Nat}
    (sizes : ∀ k t, txs[k]? = some t → (select (start + k)).outputs.length = (keys t).length)
    (atTx : txs[i]? = some tx) (item : (select (start + i)).outputs[j]? = some x) :
    (PoolValues.concat (rowsFrom select start txs)).outputs[((txs.take i).flatMap keys).length + j]? = some x := by
  induction txs generalizing start i with
  | nil => simp at atTx
  | cons first tail ih =>
    cases i with
    | zero =>
      have hit : (select start).outputs[j]? = some x := by simpa using item
      simp only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add]
      change ((select start).outputs ++ (PoolValues.concat (rowsFrom select (start + 1) tail)).outputs)[j]? = some x
      rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
    | succ i =>
      have eq : start + 1 + i = start + (i + 1) := by omega
      have tailHit := ih (start := start + 1) (i := i) (fun k t found => by
        simpa only [show start + 1 + k = start + (k + 1) by omega] using sizes (k + 1) t found)
        atTx (eq.symm ▸ item)
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, Nat.add_assoc]
      change ((select start).outputs ++ (PoolValues.concat (rowsFrom select (start + 1) tail)).outputs)[(keys first).length +
        (((tail.take i).flatMap keys).length + j)]? = some x
      have headLen : (select start).outputs.length = (keys first).length := by simpa using sizes 0 first rfl
      rw [← headLen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact tailHit

private theorem BlockOpenings.creationAt {e : Branch.Edge} {p hash}
    (f : BlockOpenings e Pallas.group p hash) (install : Installation e)
    {pool ordinal index tx cm value} (atTx : e.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (row : (f.values pool ordinal).outputs[index]? = some (cm, value)) (origins : ShieldedPool → Hash32 → Option Occurrence) :
    (⟨⟨pool, e.result.commitments.projection.block.hash, pool.leafCount e.before +
      ((e.result.commitments.projection.block.transactions.take ordinal).flatMap (PoolOutputKeys pool)).length + index⟩,
      cm, value⟩ : Note) ∈ (openedBatch e f.rows origins).creations := by
  have atOutput := output_in_row (start := 0) (select := f.values pool) (keys := PoolOutputKeys pool)
    (fun k t found => by
      have eq : ((f.values pool k).outputs.map Prod.fst) = PoolOutputKeys pool t := by
        cases pool
        · exact (f.sapling.readback found (install.transactions t (List.mem_of_getElem? found))).commitments_eq
        · exact (f.actions.readback .orchard found).commitments_eq
        · exact (f.actions.readback .ironwood found).commitments_eq
      simpa using congrArg List.length eq) atTx (by simpa using row)
  let note : Note := ⟨⟨pool, e.result.commitments.projection.block.hash, pool.leafCount e.before +
      ((e.result.commitments.projection.block.transactions.take ordinal).flatMap (PoolOutputKeys pool)).length + index⟩,
      cm, value⟩
  have here : note ∈ ((f.rows pool).batch pool e.result.commitments.projection.block.hash
      (pool.leafCount e.before) (origins pool)).creations := by
    apply List.mem_of_getElem? (i := ((e.result.commitments.projection.block.transactions.take ordinal).flatMap
      (PoolOutputKeys pool)).length + index)
    simp only [PoolValues.batch, List.getElem?_mapIdx, BlockOpenings.rows, atOutput, Option.map_some, Nat.add_assoc, note]
  cases pool <;> simp only [openedBatch, Batch.append, List.mem_append]
  · exact .inl here
  · exact .inr (.inl here)
  · exact .inr (.inr here)

theorem BlockOpenings.saplingCreation {e : Branch.Edge} {p hash} (f : BlockOpenings e Pallas.group p hash)
    (install : Installation e) {ordinal index tx cm ws} {o : OutputWitness}
    (atTx : e.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (atOutput : tx.saplingCommitments[index]? = some cm)
    (selected : f.sapling.selected ordinal = some ws) (atOpening : ws.outputs[index]? = some o) (origins) :
    (⟨⟨.sapling, e.result.commitments.projection.block.hash, e.before.sapling.current.leafCount +
      ((e.result.commitments.projection.block.transactions.take ordinal).flatMap Transaction.saplingCommitments).length + index⟩,
      cm, o.value.toNat⟩ : Note) ∈ (openedBatch e f.rows origins).creations := by
  exact f.creationAt install (pool := .sapling) atTx
    (by simp [BlockOpenings.values, SaplingFamily.values, atTx, selected, saplingValues, zipAt, atOutput, atOpening]) origins

theorem BlockOpenings.actionCreation {e : Branch.Edge} {p hash} (f : BlockOpenings e Pallas.group p hash)
    (install : Installation e) {pool : ActionAuthorization.Pool} {ordinal index tx bundle action source plan ws}
    {o : AuxiliaryInputs} (atTx : e.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : pool.projected tx = some bundle) (atAction : bundle.actions[index]? = some action)
    (selected : f.actions.selected pool ordinal = some (source, plan, ws)) (atOpening : ws[index]? = some o) (origins) :
    (⟨⟨actionPool pool, e.result.commitments.projection.block.hash, (actionPool pool).leafCount e.before +
      ((e.result.commitments.projection.block.transactions.take ordinal).flatMap (PoolOutputKeys (actionPool pool))).length + index⟩,
      action.commitment, o.newValue.toNat⟩ : Note) ∈ (openedBatch e f.rows origins).creations := by
  apply f.creationAt install atTx _ origins
  have eq : f.values (actionPool pool) ordinal = f.actions.values pool ordinal := by cases pool <;> rfl
  simp [eq, ActionFamily.values, atTx, present, selected, actionValues, zipAt, atAction, atOpening]

/-- Traverse the selected Sapling counts in their original transaction and
Spend order. The returned witness is the one read by this weighted row. -/
theorem BlockOpenings.saplingSpend {e : Branch.Edge} {p hash} (f : BlockOpenings e Pallas.group p hash)
    {x : Hash32 × Nat} (member : x ∈ (f.rows .sapling).spends) (origin : Option Occurrence) :
    ∃ i w, SaplingSpendSource f.sapling ⟨.sapling, x.1, x.2, origin⟩ i w := by
  obtain ⟨ordinal, tx, atTx, atValue⟩ := spends_in_row (select := f.values .sapling) (start := 0) member
  rw [Nat.zero_add] at atValue
  change x ∈ (f.sapling.values ordinal).spends at atValue
  cases hit : f.sapling.selected ordinal with
  | none => simp [SaplingFamily.values, atTx, hit, PoolValues.empty] at atValue
  | some ws =>
    obtain ⟨index, found⟩ := List.getElem?_of_mem atValue
    simp only [SaplingFamily.values, atTx, hit, saplingValues, zipAt, List.getElem?_map] at found
    cases atSpend : tx.saplingSpends[index]? with
    | none => simp [atSpend] at found
    | some physical =>
      -- Recover the exact site directly rather than inverting by the wire key.
      have present : semanticHasSaplingBundle tx = true := by
        cases hs : tx.saplingSpends with
        | nil => simp [hs] at atSpend
        | cons => simp [semanticHasSaplingBundle, hs]
      have valid := f.sapling.valid atTx
      rw [hit, present] at valid
      obtain ⟨i, w, atW, rel, anchor, key⟩ := valid.spendAt atSpend
      have pair : (physical.nullifier, w.value.toNat) = x := by simpa [atSpend, atW] using found
      subst x
      exact ⟨i, w, ⟨ordinal, index, tx, physical, ws, atTx, atSpend, hit, atW, rel, anchor, key, rfl⟩, rfl, rfl⟩

theorem BlockOpenings.actionSpend {e : Branch.Edge} {p sha hash} (f : BlockOpenings e Pallas.group p hash)
    (pool : ActionAuthorization.Pool)
    (projection : MixedBlockProjection.Source sha hash ⟨e.source.raw, 0, e.source.raw.size⟩ e.result.commitments.projection)
    {x : Hash32 × Nat} (member : x ∈ (f.rows (actionPool pool)).spends) (origin : Option Occurrence) :
    ∃ rev i w, ActionSpendSource f.actions pool ⟨actionPool pool, x.1, x.2, origin⟩ rev i w := by
  obtain ⟨ordinal, tx, atTx, atValue⟩ := spends_in_row (select := f.values (actionPool pool)) (start := 0) member
  have eq : f.values (actionPool pool) ordinal = f.actions.values pool ordinal := by cases pool <;> rfl
  rw [Nat.zero_add, eq] at atValue
  cases present : pool.projected tx with
  | none => simp [ActionFamily.values, atTx, present, PoolValues.empty] at atValue
  | some bundle =>
    cases hit : f.actions.selected pool ordinal with
    | none => simp [ActionFamily.values, atTx, present, hit, PoolValues.empty] at atValue
    | some triple =>
      obtain ⟨source, plan, ws⟩ := triple
      simp only [ActionFamily.values, atTx, Option.bind_some, present, hit] at atValue
      obtain ⟨index, found⟩ := List.getElem?_of_mem atValue
      simp only [actionValues, zipAt, List.getElem?_map] at found
      cases atAction : bundle.actions[index]? with
      | none => simp [atAction] at found
      | some action =>
        have valid := f.actions.valid (pool := pool) atTx
        rw [hit, present] at valid
        obtain ⟨use, w, atUse, atW, rel, key, _, anchor, _, _⟩ := valid.row projection atAction
        have pair : (action.nullifier, w.oldValue.toNat) = x := by simpa [atAction, atW] using found
        subst x
        exact ⟨source.revision, use.inputs, w, ⟨ordinal, index, tx, bundle, action, source, plan, ws, use,
          atTx, present, atAction, hit, atUse, rfl, rfl, atW, rel, anchor, key, rfl⟩, rfl, rfl⟩

end Zcash.Chain.Historical.Monetary
