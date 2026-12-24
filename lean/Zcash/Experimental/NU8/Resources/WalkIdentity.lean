module

public import Zcash.Experimental.NU8.Resources.WalkCoins

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.WalkIdentity

open Zcash.Experimental.NU8 Zcash.Types

/-- Ordered identity-set construction, counting every attempted insertion,
including repeated creator IDs. -/
structure Run where
  result : Coins.Ids
  visits : Nat
  inserts : Nat

def build : Coins.Ids → List (OutPoint × Coins.Coin) → Run
  | table, [] => ⟨table, 0, 0⟩
  | table, entry :: entries =>
    let r := build (table.insert entry.1.hash) entries
    ⟨r.result, r.visits + 1, r.inserts + 1⟩

theorem build_fold (table : Coins.Ids) (entries : List (OutPoint × Coins.Coin)) :
    (build table entries).result = entries.foldl (fun t e => t.insert e.1.hash) table := by
  induction entries generalizing table with
  | nil => rfl
  | cons entry entries ih => simpa [build] using ih (table.insert entry.1.hash)

theorem build_counts (table : Coins.Ids) (entries : List (OutPoint × Coins.Coin)) :
    (build table entries).visits = entries.length ∧
    (build table entries).inserts = entries.length := by
  induction entries generalizing table with
  | nil => simp [build]
  | cons entry entries ih =>
    simp only [build, List.length_cons]
    have h := ih (table.insert entry.1.hash)
    omega

/-- The measured fold and the production bulk constructor have the same
membership semantics, including duplicate parent identities. -/
theorem retained_membership (p : Coins.Parent) (key : Hash32) :
    key ∈ Coins.retainedIds p ↔ key ∈ (build ∅ p.entries).result := by
  rw [build_fold]
  have h := (Std.TreeSet.ofList_equiv_foldl (l := p.entries.map (·.1.hash))
    (cmp := compare))
  simpa only [Coins.retainedIds, List.foldl_map] using h.mem_iff (k := key)

/-- Logical operations, not a claim about a tree library's comparison or
allocation count. The byte width is the transaction identity's wire width. -/
theorem retained_counts (p : Coins.Parent) :
    (build ∅ p.entries).visits = p.entries.length ∧
    (build ∅ p.entries).inserts = p.entries.length := build_counts ∅ p.entries

end Zcash.Experimental.NU8.Resources.WalkIdentity
