module

public import Zcash.Experimental.NU8.Resources.WalkTree

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.WalkConsume

open Zcash.Experimental.NU8 Zcash.Network.Historical

structure Run where
  result : Except Coins.ResolverError (Coins.Table × List Coins.Coin)
  comparisons : Nat

def consume (co : Consensus) (h tx : Nat) : Nat → Coins.Table → List Coins.Input → Run
  | _, t, [] => ⟨.ok (t, []), 0⟩
  | index, t, i :: rest =>
    if i.point.isNull = false then
      let probe := WalkTree.lookupMap t i.point
      match probe.result with
      | none => ⟨.error (.rule (.input tx index .missing)), probe.comparisons⟩
      | some c =>
        if Coins.Matched i c then
          if c.coinbase = false ∨ c.created + co.subsidy.coinbaseMaturity ≤ h then
            let tail := consume co h tx (index + 1) (t.erase i.point) rest
            ⟨tail.result.map (fun (u, cs) => (u, c :: cs)),
              probe.comparisons + tail.comparisons⟩
          else ⟨.error (.rule (.input tx index .immature)), probe.comparisons⟩
        else ⟨.error (.rule (.input tx index .kind)), probe.comparisons⟩
    else ⟨.error (.rule (.input tx index .null)), 0⟩

theorem consume_result (co : Consensus) (h tx index : Nat) (t : Coins.Table) (is : List Coins.Input) :
    (consume co h tx index t is).result = Coins.consume co h tx index t is := by
  induction is generalizing index t with
  | nil => rfl
  | cons i rest ih =>
    by_cases nonnull : i.point.isNull = false
    · cases found : t[i.point]? with
      | none =>
        simp [consume, Coins.consume, Fees.enforce, Fees.need, nonnull,
          WalkTree.lookupMap_result, found, bind, Except.bind]
      | some c =>
        by_cases matched : Coins.Matched i c
        · by_cases mature : c.coinbase = false ∨ c.created + co.subsidy.coinbaseMaturity ≤ h
          · simp only [consume, Coins.consume, Fees.enforce, Fees.need, nonnull,
              WalkTree.lookupMap_result, found, matched, mature]
            rw [ih]
            cases Coins.consume co h tx (index + 1) (t.erase i.point) rest <;>
              simp [bind, Except.bind, Except.map, pure, Except.pure, matched, mature]
          · simp [consume, Coins.consume, Fees.enforce, Fees.need, nonnull,
              WalkTree.lookupMap_result, found, matched, mature, bind, Except.bind]
        · simp [consume, Coins.consume, Fees.enforce, Fees.need, nonnull,
            WalkTree.lookupMap_result, found, matched, bind, Except.bind]
    · simp [consume, Coins.consume, Fees.enforce, nonnull, bind, Except.bind]

/-- Every reached lookup follows at most the initial parent-table cardinality;
erasures cannot increase it. Includes the failing lookup. -/
theorem consume_bound (co : Consensus) (h tx index : Nat) (t : Coins.Table) (is : List Coins.Input) :
    (consume co h tx index t is).comparisons ≤ is.length * t.size := by
  induction is generalizing index t with
  | nil => simp [consume]
  | cons i rest ih =>
    have p := WalkTree.lookupMap_bound t i.point
    have e : (t.erase i.point).size ≤ t.size := Std.TreeMap.size_erase_le
    have tail := ih (index + 1) (t.erase i.point)
    have tail' : (consume co h tx (index + 1) (t.erase i.point) rest).comparisons ≤ rest.length * t.size :=
      Nat.le_trans tail (Nat.mul_le_mul_left _ e)
    simp only [consume, List.length_cons, Nat.add_mul, Nat.one_mul]
    split
    · split
      · simp only
        omega
      · split
        · split
          · simp only
            omega
          · simp only
            omega
        · simp only
          omega
    · simp

end Zcash.Experimental.NU8.Resources.WalkConsume
