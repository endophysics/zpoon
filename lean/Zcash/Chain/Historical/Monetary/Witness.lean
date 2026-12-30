module

public import Zcash.Chain.Historical.Monetary.Inventory
public import Zcash.Chain.Historical.ActionCompositionProofs
public import Zcash.Validation.Historical.SaplingBalanceSpec

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Orchard.Statement (OrderedActions)

/-- The accounting namespace is selected by the original job, not by the
commitment encoding or by sharing a circuit. -/
def actionPool : ActionAuthorization.Pool → ShieldedPool
  | .orchard => .orchard
  | .ironwood => .ironwood

/-- Weighted wire keys in their original order. In particular these lists
keep zero-valued descriptions and equal encodings at distinct positions. -/
structure PoolValues where
  spends : List (Hash32 × Nat)
  outputs : List (Hash32 × Nat)

namespace PoolValues

def append (earlier later : PoolValues) : PoolValues :=
  ⟨earlier.spends ++ later.spends, earlier.outputs ++ later.outputs⟩

def concat (txs : List PoolValues) : PoolValues := txs.foldr append ⟨[], []⟩

def spendValue (v : PoolValues) : Int := (v.spends.map fun x => Int.ofNat x.2).sum

def outputValue (v : PoolValues) : Int := (v.outputs.map fun x => Int.ofNat x.2).sum

def net (v : PoolValues) : Int := v.spendValue - v.outputValue

theorem concat_net (rows : List PoolValues) : (concat rows).net = (rows.map net).sum := by
  induction rows with
  | nil => rfl
  | cons first later ih =>
    change (append first (concat later)).net = first.net + (later.map net).sum
    rw [← ih]
    simp only [net, spendValue, outputValue, append, List.map_append, List.sum_append]
    omega

/-- A root or an opening alone does not determine the wire stream. A block
assembler uses this ordered pair of exact readbacks and the derived net. -/
structure Readback (rows : PoolValues) (nullifiers commitments : List Hash32) (balance : Int) : Prop where
  nullifiers_eq : rows.spends.map Prod.fst = nullifiers
  commitments_eq : rows.outputs.map Prod.fst = commitments
  balance_eq : balance = rows.net

theorem concat_readback {α : Type} {rows : List PoolValues} {txs : List α}
    {nullifiers commitments : α → List Hash32} {balance : α → Int}
    (ordered : OrderedActions (fun t r => r.Readback (nullifiers t) (commitments t) (balance t)) txs rows) :
    (concat rows).Readback (txs.flatMap nullifiers) (txs.flatMap commitments) (txs.map balance).sum := by
  induction ordered with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | @cons tx row txs rows hd _ ih =>
    have sums : (concat (row :: rows)).net = row.net + (concat rows).net := by
      rw [concat_net, List.map_cons, List.sum_cons, concat_net]
    refine ⟨?_, ?_, by rw [List.map_cons, List.sum_cons, sums, hd.balance_eq, ih.balance_eq]⟩
    · simpa only [concat, List.foldr_cons, append, List.map_append, hd.nullifiers_eq,
        List.flatMap_cons] using congrArg (nullifiers tx ++ ·) ih.nullifiers_eq
    · simpa only [concat, List.foldr_cons, append, List.map_append, hd.commitments_eq,
        List.flatMap_cons] using congrArg (commitments tx ++ ·) ih.commitments_eq

end PoolValues

/-- Zip only after proving both inventories are exhaustive. Subsequent lemmas
consume both projections, never the truncated behavior of `List.zip`. -/
theorem exactZip {α β : Type} {a : List α} {b : List β} (size : a.length = b.length) :
    (List.zip a b).map Prod.fst = a ∧ (List.zip a b).map Prod.snd = b := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp_all
  | cons first more ih =>
    cases b with
    | nil => simp at size
    | cons h t =>
      have tail : more.length = t.length := by simpa using size
      obtain ⟨left, right⟩ := ih tail
      exact ⟨congrArg (first :: ·) left, congrArg (h :: ·) right⟩

theorem exactZip_values {keys : List Hash32} {values : List Nat} (size : keys.length = values.length) :
    ((List.zip keys values).map fun x => Int.ofNat x.2).sum = (values.map Int.ofNat).sum := by
  have eq := congrArg (fun vs : List Nat => (vs.map Int.ofNat).sum) (exactZip size).2
  simpa only [List.map_map, Function.comp_def] using eq

/-- Assemble the newly allocated note positions from the actual preceding
pool stream length. `origin` is chosen from the same opening family later;
zero rows do not consume a note even if their supplied path happens to match. -/
def PoolValues.batch (rows : PoolValues) (pool : ShieldedPool) (creator : Hash32) (start : Nat)
    (origin : Hash32 → Option Occurrence) : Batch :=
  ⟨rows.spends.map (fun x => ⟨pool, x.1, x.2, if x.2 = 0 then none else origin x.1⟩),
    rows.outputs.mapIdx (fun i x => ⟨⟨pool, creator, start + i⟩, x.1, x.2⟩)⟩

end Zcash.Chain.Historical.Monetary
