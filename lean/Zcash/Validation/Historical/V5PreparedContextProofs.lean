module

public import Lean.Elab.Tactic.Omega
public import Zcash.Validation.Historical.V5SignatureDigestSpec

@[expose] public section

namespace Zcash.Validation.Historical.V5SignatureDigest

open Zcash.Validation.Historical

private theorem context_suffix {state : State} {height : Nat} {initial final : Fold}
    {transactions : List Transaction} (fold : SourceOrdinaries state height initial transactions final) :
    ∃ contexts, final.contextsRev.reverse = initial.contextsRev.reverse ++ contexts := by
  induction fold with
  | empty folded => exact ⟨[], by simp⟩
  | @append before middle after transaction transactions step rest ih =>
    obtain ⟨_, previous, _, _, _, _, _, _, _, _, next, _, _⟩ := step.spendAndReplace
    obtain ⟨contexts, recorded⟩ := ih
    exact ⟨previous :: contexts, by simp only [recorded, next, List.reverse_cons, List.append_assoc,
      List.singleton_append]⟩

private theorem ordinary_context_at {state : State} {height : Nat} {initial final : Fold}
    {transactions : List Transaction} (fold : SourceOrdinaries state height initial transactions final)
    {index : Nat} {transaction : Transaction} (selected : transactions[index]? = some transaction) :
    ∃ prefixTxs suffix before after spent previous total spentCoinbase,
      transactions = prefixTxs ++ transaction :: suffix ∧ index = prefixTxs.length ∧
        SourceOrdinaries state height initial prefixTxs before ∧
        SourceOrdinaryStep state height transaction before after ∧
        SourceOrdinaries state height after suffix final ∧
        SourceResolvedInputs state.profile.consensus height before.utxos transaction.inputs spent previous
          total spentCoinbase ∧
        final.contextsRev.reverse[initial.contextsRev.length + index]? = some previous := by
  induction fold generalizing index with
  | empty folded => simp at selected
  | @append before middle after head tail step rest ih =>
    obtain ⟨spent, previous, total, spentCoinbase, _, _, resolved, _, _, _, recorded, _, _⟩ := step.spendAndReplace
    cases index with
    | zero =>
      have same : head = transaction := by simpa using selected
      subst head
      obtain ⟨contexts, suffixEq⟩ := context_suffix rest
      refine ⟨[], tail, before, middle, spent, previous, total, spentCoinbase,
        rfl, rfl, .empty before, step, rest, resolved, ?_⟩
      rw [suffixEq, recorded, List.reverse_cons, List.append_assoc, List.singleton_append]
      simp [List.length_reverse]
    | succ index =>
      have selectedTail : tail[index]? = some transaction := by simpa using selected
      obtain ⟨prefixTxs, suffix, start, stop, spent', resolved', total', coinbase',
        split, position, prefixStep, selectedStep, suffixSteps, found, contextAt⟩ := ih selectedTail
      have ordinal : before.contextsRev.length + (index + 1) = middle.contextsRev.length + index := by
        simp only [recorded, List.length_cons]
        omega
      refine ⟨head :: prefixTxs, suffix, start, stop, spent', resolved', total', coinbase',
        ?_, ?_, .append step prefixStep, selectedStep, suffixSteps, found, ?_⟩
      · rw [split]
        rfl
      · simp [position]
      · simpa only [ordinal] using contextAt

/-- The selected ordinary transaction's context is derived from the exact
coinbase insertion and ordered prefix of the successful prepared fold. The
resolved vector, spent table, and prepared context share one source witness. -/
theorem preparedContextAt_of_fold {state : State} {block : Zcash.Primitives.Historical.Block}
    {prepared : Prepared} {index : Nat} {transaction : Transaction}
    (fold : SourcePreparedFold state block prepared) (ordinary : 0 < index)
    (selected : block.transactions[index]? = some transaction) :
    ∃ before after spent previous total spentCoinbase,
      PreparedContextAt state block prepared index transaction before after previous ∧
        SourceResolvedInputs state.profile.consensus (state.height + 1) before.utxos transaction.inputs
          spent previous total spentCoinbase := by
  obtain ⟨coinbase, all, table, amount, orchard, ironwood, folded, txs, inserted,
    _, _, _, _, _, ordinaries, _, _, _, _, _, contexts, _⟩ := fold
  cases index with
  | zero => exact (Nat.not_lt_zero _ ordinary).elim
  | succ index =>
    have selectedOrdinary : all[index]? = some transaction := by simpa [txs] using selected
    obtain ⟨prefixTxs, suffix, before, after, spent, previous, total, spentCoinbase,
      split, ordinal, prefixSteps, step, suffixSteps, resolved, contextAt⟩ :=
        ordinary_context_at ordinaries selectedOrdinary
    refine ⟨before, after, spent, previous, total, spentCoinbase, ?_, resolved⟩
    refine ⟨coinbase, prefixTxs, suffix, table, amount, orchard, ironwood, folded, ?_, ?_, inserted,
      prefixSteps, step, suffixSteps, contexts, ?_⟩
    · rw [txs, split]
      rfl
    · simp [ordinal]
    · rw [contexts]
      simpa [sourceCoinbaseFold, Nat.add_comm] using contextAt

/-- The actual recorded context at ordinal zero is the coinbase placeholder:
each ordinary step only appends to it after reversal. -/
theorem sourcePreparedFold_coinbase_context {state : State} {block : Zcash.Primitives.Historical.Block}
    {prepared : Prepared} (fold : SourcePreparedFold state block prepared) :
    prepared.scriptContexts[0]? = some [] := by
  obtain ⟨coinbase, all, table, amount, orchard, ironwood, folded, _,
    _, _, _, _, _, _, ordinaries, _, _, _, _, _, contexts, _⟩ := fold
  obtain ⟨ordinaryContexts, reverse⟩ := context_suffix ordinaries
  rw [contexts, reverse]
  simp [sourceCoinbaseFold]

end Zcash.Validation.Historical.V5SignatureDigest
