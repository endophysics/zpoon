module

public import Zcash.Validation.Historical.JoinSplitPlan.Exec

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Primitives.Historical (Receipt)

/-- Ordered, complete and exclusive call-to-receipt comparison. A transport
verdict is not a proof of the cryptographic result it reports. -/
inductive Matches : List Call → List Receipt → Prop where
  | nil : Matches [] []
  | cons {c r cs rs} : c.matches r → Matches cs rs → Matches (c :: cs) (r :: rs)

theorem compareCalls_iff (calls : List Call) (receipts : List Receipt) :
    compareCalls calls receipts = .ok () ↔ Matches calls receipts := by
  induction calls generalizing receipts with
  | nil =>
    cases receipts with
    | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
    | cons =>
      constructor <;> intro bad <;> cases bad
  | cons call calls ih =>
    cases receipts with
    | nil =>
      constructor <;> intro bad <;> cases bad
    | cons receipt receipts =>
      by_cases good : call.matches receipt
      · rw [compareCalls, ite_eq_left good, ih]
        exact ⟨.cons good, fun h => by cases h with | cons _ rest => exact rest⟩
      · rw [compareCalls, ite_eq_right good]
        constructor
        · intro bad
          cases bad
        · intro h
          cases h with | cons first _ => exact (good first).elim

theorem check_success {sha blake prepared projection receipts inventory}
    (ok : check sha blake prepared projection receipts = .ok inventory) :
    plan sha blake prepared projection = .ok inventory ∧
      Matches inventory.calls (receipts.filter receiptSelected) := by
  unfold check at ok
  cases planned : plan sha blake prepared projection with
  | error e => simp [planned, Except.bind] at ok
  | ok result =>
    rw [planned] at ok
    change compare result receipts = .ok inventory at ok
    unfold compare at ok
    cases matched : compareCalls result.calls (receipts.filter receiptSelected) with
    | error e => simp [matched, Bind.bind, Except.bind] at ok
    | ok done =>
      cases done
      have raw : (Except.ok result : Except Error Inventory) = Except.ok inventory := by
        simpa only [matched, Bind.bind, Pure.pure, Except.bind, Except.pure] using ok
      have same := Except.ok.inj raw
      subst result
      exact ⟨rfl, (compareCalls_iff _ _).mp matched⟩

/-- A complete receipt sequence succeeds precisely when it matches the
source-derived inventory. No proof-validity premise is used by this checker. -/
theorem check_iff {sha blake prepared projection receipts inventory} :
    check sha blake prepared projection receipts = .ok inventory ↔
      plan sha blake prepared projection = .ok inventory ∧
        Matches inventory.calls (receipts.filter receiptSelected) := by
  refine ⟨check_success, ?_⟩
  rintro ⟨planned, matched⟩
  unfold check compare
  rw [planned]
  change ((compareCalls inventory.calls (receipts.filter receiptSelected)).bind
    (fun _ => .ok inventory)) = .ok inventory
  rw [(compareCalls_iff _ _).mpr matched]
  rfl

theorem Matches.find {calls : List Call} {receipts : List Receipt} (matchAll : Matches calls receipts)
    {call : Call} (row : call ∈ calls) : ∃ receipt ∈ receipts, call.matches receipt := by
  induction matchAll with
  | nil => simp at row
  | @cons c r cs rs first _ ih =>
    rcases List.mem_cons.mp row with rfl | rest
    · exact ⟨r, by simp, first⟩
    · obtain ⟨receipt, mem, good⟩ := ih rest
      exact ⟨receipt, List.mem_cons_of_mem _ mem, good⟩

theorem proof_receipt {inventory : Inventory} {receipts : List Receipt} {tx : TransactionCalls}
    {row : ProofCall} (matched : Matches inventory.calls (receipts.filter receiptSelected))
    (inInventory : tx ∈ inventory) (inTx : row ∈ tx.proofs) :
    ∃ receipt ∈ receipts, (Call.proof row).matches receipt := by
  have member : Call.proof row ∈ inventory.calls :=
    List.mem_flatMap.mpr ⟨tx, inInventory, List.mem_cons_of_mem _ (List.mem_map_of_mem inTx)⟩
  obtain ⟨receipt, mem, good⟩ := matched.find member
  exact ⟨receipt, (List.mem_filter.mp mem).1, good⟩

theorem signature_receipt {inventory : Inventory} {receipts : List Receipt} {tx : TransactionCalls}
    (matched : Matches inventory.calls (receipts.filter receiptSelected)) (inInventory : tx ∈ inventory) :
    ∃ receipt ∈ receipts, (Call.signature tx.authorization).matches receipt := by
  have member : Call.signature tx.authorization ∈ inventory.calls :=
    List.mem_flatMap.mpr ⟨tx, inInventory, List.mem_cons_self⟩
  obtain ⟨receipt, mem, good⟩ := matched.find member
  exact ⟨receipt, (List.mem_filter.mp mem).1, good⟩

end Zcash.Validation.Historical.JoinSplitPlan
