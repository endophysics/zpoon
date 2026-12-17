module

public import Lean.Elab.Tactic.Omega
public import Zcash.Validation.Historical.V5PrefixSpec

@[expose] public section

namespace Zcash.Validation.Historical.V5SignatureDigest

open Zcash.Types
open Zcash.Validation.Historical

private def OutputOrigin (state : State) (earlier : List Transaction) (point : OutPoint)
    (output : Output) : Prop :=
  (∃ coin, state.utxos[point]? = some coin ∧ coin.output = output) ∨
    ∃ transaction, transaction ∈ earlier ∧ transaction.hash = point.hash ∧
      transaction.outputs[point.index.toNat]? = some output

private def TableOrigins (state : State) (earlier : List Transaction) (table : UtxoTable) : Prop :=
  ∀ point coin, table[point]? = some coin → OutputOrigin state earlier point coin.output

private theorem TableOrigins.weaken {state : State} {earlier wider : List Transaction} {table : UtxoTable}
    (origins : TableOrigins state earlier table)
    (included : ∀ transaction, transaction ∈ earlier → transaction ∈ wider) :
    TableOrigins state wider table := by
  intro point coin found
  rcases origins point coin found with parent | ⟨transaction, member, sameHash, outputAt⟩
  · exact .inl parent
  · exact .inr ⟨transaction, included transaction member, sameHash, outputAt⟩

private theorem TableOrigins.erase {state : State} {earlier : List Transaction} {table : UtxoTable}
    {point : OutPoint} (origins : TableOrigins state earlier table) :
    TableOrigins state earlier (table.erase point) := by
  intro key coin found
  rw [Std.TreeMap.getElem?_erase] at found
  split at found
  · contradiction
  · exact origins key coin found

private theorem TableOrigins.insert {state : State} {earlier : List Transaction} {table : UtxoTable}
    {point : OutPoint} {coin : Utxo} (origins : TableOrigins state earlier table)
    (inserted : OutputOrigin state earlier point coin.output) :
    TableOrigins state earlier (table.insert point coin) := by
  intro key entry found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · rename_i equal
    obtain rfl := Std.LawfulEqCmp.eq_of_compare equal
    cases found
    exact inserted
  · exact origins key entry found

private theorem SourceResolvedInputs.origins {state : State} {earlier : List Transaction}
    {consensus : Zcash.Network.Historical.Consensus} {height : Nat} {table after : UtxoTable}
    {inputs : List TxInput} {previous : List Output} {total : Int} {spentCoinbase : Bool}
    (resolution : SourceResolvedInputs consensus height table inputs after previous total spentCoinbase)
    (origins : TableOrigins state earlier table) : TableOrigins state earlier after := by
  induction resolution with
  | empty => exact origins
  | spend _ _ _ _ inductionHypothesis =>
      exact inductionHypothesis origins.erase

private theorem SourceOutputInsertion.origins {state : State} {earlier : List Transaction}
    {transaction : Transaction} {height index : Nat} {coinbase : Bool}
    {table after : UtxoTable} {amount total : Int} {outputs : List Output}
    (insertion : SourceOutputInsertion transaction height coinbase index table amount outputs after total)
    (outputAt : ∀ (offset : Nat) (output : Output), outputs[offset]? = some output →
      transaction.outputs[index + offset]? = some output)
    (member : transaction ∈ earlier) (origins : TableOrigins state earlier table) :
    TableOrigins state earlier after := by
  induction insertion with
  | empty => exact origins
  | @skip index table amount output outputs after total _ rest inductionHypothesis =>
      apply inductionHypothesis ?_ origins
      intro offset candidate selected
      have shifted : (output :: outputs)[offset + 1]? = some candidate := by
        simpa using selected
      have reordered : index + (offset + 1) = index + 1 + offset := by omega
      have found := outputAt (offset + 1) candidate shifted
      rw [reordered] at found
      exact found
  | @insert index table amount output outputs after total bounded _ rest inductionHypothesis =>
      apply inductionHypothesis ?_ ?_
      · intro offset candidate selected
        have shifted : (output :: outputs)[offset + 1]? = some candidate := by
          simpa using selected
        have reordered : index + (offset + 1) = index + 1 + offset := by omega
        have found := outputAt (offset + 1) candidate shifted
        rw [reordered] at found
        exact found
      · apply origins.insert
        refine .inr ⟨transaction, member, rfl, ?_⟩
        simpa [UInt32.toNat_ofNatLT] using outputAt 0 output (by simp)

private theorem SourceOrdinaries.origins {state : State} {height : Nat} {initial final : Fold}
    {transactions earlier : List Transaction}
    (steps : SourceOrdinaries state height initial transactions final)
    (origins : TableOrigins state earlier initial.utxos) :
    TableOrigins state (earlier ++ transactions) final.utxos := by
  induction steps generalizing earlier with
  | empty => simpa using origins
  | @append before middle after transaction transactions step rest inductionHypothesis =>
      obtain ⟨spent, previous, transparentInputs, spentCoinbase, fee, added, resolution, _, _, insertion,
        _, _, _⟩ := step.spendAndReplace
      have spentOrigins : TableOrigins state (earlier ++ [transaction]) spent :=
        (SourceResolvedInputs.origins resolution origins).weaken (fun candidate member => List.mem_append_left _ member)
      have outputAt : ∀ (offset : Nat) (output : Output), transaction.outputs[offset]? = some output →
          transaction.outputs[0 + offset]? = some output := by
        intro offset output selected
        simpa using selected
      have middleOrigins : TableOrigins state (earlier ++ [transaction]) middle.utxos :=
        SourceOutputInsertion.origins insertion outputAt
          (List.mem_append_right earlier (List.mem_singleton_self transaction)) spentOrigins
      simpa [List.append_assoc] using
        inductionHypothesis (earlier := earlier ++ [transaction]) middleOrigins

private theorem SourceResolvedInputs.previousOrigins {state : State} {earlier : List Transaction}
    {consensus : Zcash.Network.Historical.Consensus} {height : Nat} {table after : UtxoTable}
    {inputs : List TxInput} {previous : List Output} {total : Int} {spentCoinbase : Bool}
    (resolution : SourceResolvedInputs consensus height table inputs after previous total spentCoinbase)
    (origins : TableOrigins state earlier table) :
    ∀ (inputIndex : Nat) (output : Output), previous[inputIndex]? = some output → ∃ (input : TxInput),
      inputs[inputIndex]? = some input ∧ OutputOrigin state earlier input.point output := by
  induction resolution with
  | empty => simp
  | @spend table input inputs after previous total spentCoinbase utxo amount source _ tail _ inductionHypothesis =>
      intro inputIndex output selected
      cases inputIndex with
      | zero =>
          refine ⟨input, by simp, ?_⟩
          have sameOutput : output = utxo.output := by simpa using selected.symm
          simpa [sameOutput] using origins input.point utxo source.1
      | succ inputIndex =>
          have selectedTail : previous[inputIndex]? = some output := by simpa using selected
          obtain ⟨selectedInput, selectedAt, selectedOrigin⟩ :=
            inductionHypothesis origins.erase inputIndex output selectedTail
          exact ⟨selectedInput, by simpa using selectedAt, selectedOrigin⟩

private theorem List.member_at {α : Type} {items : List α} {item : α} (member : item ∈ items) :
    ∃ index, index < items.length ∧ items[index]? = some item := by
  induction items with
  | nil => simp at member
  | cons head tail inductionHypothesis =>
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨0, by simp, by simp⟩
      · obtain ⟨index, bounded, selected⟩ := inductionHypothesis member
        exact ⟨index + 1, by simp [bounded], by simpa using selected⟩

private theorem List.get?_append_left {α : Type} (earlier suffix : List α) {index : Nat} {item : α}
    (selected : earlier[index]? = some item) : (earlier ++ suffix)[index]? = some item := by
  induction earlier generalizing index with
  | nil => simp at selected
  | cons head tail inductionHypothesis =>
      cases index with
      | zero => simpa using selected
      | succ index => simpa using inductionHypothesis selected

/-- Each output resolved for a prepared ordinary transaction comes either from
its supplied parent table or from a concrete earlier transaction occurrence in
that block's ordinary prefix. -/
theorem PreparedContextAt.resolvedPredecessors
    {state : State} {block : Zcash.Primitives.Historical.Block} {prepared : Prepared}
    {index : Nat} {transaction : Transaction} {before after : Fold} {spent : UtxoTable}
    {total : Int} {spentCoinbase : Bool} {previous : List Output}
    (context : PreparedContextAt state block prepared index transaction before after previous)
    (resolution : SourceResolvedInputs state.profile.consensus (state.height + 1) before.utxos
      transaction.inputs spent previous total spentCoinbase) :
    ResolvedPredecessors state block index transaction.inputs previous := by
  obtain ⟨coinbase, ordinary, suffix, coinbaseTable, coinbaseAmount, orchardNullifiers,
    ironwoodNullifiers, folded, blockTransactions, selectedIndex, coinbaseInsertion, ordinarySteps,
    _, _, _, _⟩ := context
  have parentOrigins : TableOrigins state [] state.utxos := by
    intro point coin found
    exact .inl ⟨coin, found, rfl⟩
  have coinbaseOutputAt : ∀ (offset : Nat) (output : Output), coinbase.outputs[offset]? = some output →
      coinbase.outputs[0 + offset]? = some output := by
    intro offset output selected
    simpa using selected
  have coinbaseInitial : TableOrigins state [coinbase] state.utxos :=
    parentOrigins.weaken (fun candidate member => (List.not_mem_nil member).elim)
  have coinbaseOrigins : TableOrigins state [coinbase] coinbaseTable :=
    SourceOutputInsertion.origins coinbaseInsertion coinbaseOutputAt (List.mem_singleton_self coinbase)
      coinbaseInitial
  have beforeOrigins : TableOrigins state (coinbase :: ordinary) before.utxos := by
    simpa [sourceCoinbaseFold] using SourceOrdinaries.origins ordinarySteps coinbaseOrigins
  intro inputIndex output outputAt
  obtain ⟨input, inputAt, origin⟩ :=
    SourceResolvedInputs.previousOrigins resolution beforeOrigins inputIndex output outputAt
  refine ⟨input, inputAt, ?_⟩
  rcases origin with parent | ⟨prior, member, sameHash, priorOutput⟩
  · exact .inl parent
  · obtain ⟨priorIndex, bounded, priorAt⟩ := List.member_at member
    refine .inr ⟨priorIndex, prior, ?_, ?_, sameHash, priorOutput⟩
    · simpa [selectedIndex] using bounded
    · rw [blockTransactions]
      exact List.get?_append_left (coinbase :: ordinary) (transaction :: suffix) priorAt

end Zcash.Validation.Historical.V5SignatureDigest
