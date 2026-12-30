module

public import Zcash.Chain.Historical.Spec
public import Zcash.Chain.Historical.BranchJournal
public import Zcash.Validation.Historical.AdmissionProofs
public import Zcash.Validation.Historical.TransparentValueProofs

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Validation.Historical Zcash.Primitives.Historical

/-- The actual transparent coin inventory, not the public transparent ledger
coordinate or the subset of coins immediately spendable by an owner. -/
def utxoValue (state : State) : Int := utxoTableValue state.utxos

theorem utxoValue_nonneg {state : State} (valid : StateInvariant state) : 0 ≤ utxoValue state :=
  utxoTableValue_nonneg valid.storedMoney

theorem utxoValue_congr {a b : State} (same : Branch.ConsensusEq a b) : utxoValue a = utxoValue b :=
  utxoTableValue_equiv (Std.TreeMap.equiv_iff_toList_eq.mpr same.2.2.2.2.2.1)

/-- Skip totals follow serialized transaction/coinbase occurrences; the
current contents of the UTXO table play no role in this computation. -/
def skippedTransactionsValue : List Transaction → Int
  | [] => 0
  | tx :: txs => skippedOutputsValue tx.outputs + skippedTransactionsValue txs

def skippedOutputValue (block : Block) : Int := skippedTransactionsValue block.transactions

/-- The excluded output value accumulated along a chosen suffix, starting
at zero at its cut. It is not retained when a different suffix is chosen. -/
def skippedOutputTotal (blocks : List Block) : Int := (blocks.map skippedOutputValue).sum

@[simp] theorem skippedOutputTotal_nil : skippedOutputTotal [] = 0 := rfl

theorem skippedOutputTotal_append (earlier suffix : List Block) :
    skippedOutputTotal (earlier ++ suffix) = skippedOutputTotal earlier + skippedOutputTotal suffix := by
  simp [skippedOutputTotal]

theorem skippedOutputValue_nonneg {state : State} {block : Block} {prepared : Prepared}
    (transactions : ∀ tx ∈ block.transactions,
      SourceTransaction state.profile.consensus prepared.era (state.height + 1) block.time tx) :
    0 ≤ skippedOutputValue block := by
  unfold skippedOutputValue
  generalize block.transactions = txs at transactions ⊢
  induction txs with
  | nil => simp [skippedTransactionsValue]
  | cons tx rest ih =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, outputs, _⟩ := transactions tx (by simp)
      exact Int.add_nonneg (skippedOutputsValue_nonneg outputs)
        (ih fun later mem => transactions later (List.mem_cons_of_mem _ mem))

theorem skippedOutputTotal_nonneg {blocks : List Block}
    (admitted : ∀ block ∈ blocks, 0 ≤ skippedOutputValue block) : 0 ≤ skippedOutputTotal blocks := by
  induction blocks with
  | nil => simp
  | cons block rest ih =>
      change 0 ≤ skippedOutputValue block + skippedOutputTotal rest
      exact Int.add_nonneg (admitted block (by simp)) (ih fun later mem => admitted later (by simp [mem]))

private theorem ordinary_transparent_value_and_fresh_tail {state : State} {height : Nat}
    {before after : Fold} {final : UtxoTable} {tx : Transaction} {rest : List Transaction}
    (step : SourceOrdinaryStep state height tx before after)
    (fresh : SourceOrdinaryInsertionsFresh state.profile.consensus height before.utxos (tx :: rest) final) :
    (utxoTableValue after.utxos + skippedOutputsValue tx.outputs - utxoTableValue before.utxos =
      after.transparentValueDelta - before.transparentValueDelta) ∧
    SourceOrdinaryInsertionsFresh state.profile.consensus height after.utxos rest final := by
  obtain ⟨spent, _, inputs, _, _, added, resolved, _, _, inserted, _, _, delta⟩ := step.spendAndReplace
  obtain ⟨otherSpent, otherAfter, _, _, _, otherResolved, freshOutputs, otherFinal⟩ := fresh
  have sameSpent := (UtxoProvenance.resolved_deterministic resolved otherResolved).1
  subst otherSpent
  have sameAfter := UtxoProvenance.insertion_deterministic inserted freshOutputs
  subst otherAfter
  have spentValue := resolved.inventory_value
  have insertedValue := inserted.inventory_value freshOutputs
  exact ⟨by omega, otherFinal⟩

/-- The ordinary transaction delta uses the same earlier outputs as its
source conservation check. Fresh output keys are required at the insertion
cut *after* inputs are erased, including same-block dependencies. -/
theorem ordinary_transparent_value {state : State} {height : Nat}
    {before after : Fold} {tx : Transaction}
    (step : SourceOrdinaryStep state height tx before after)
    (fresh : SourceOrdinaryInsertionsFresh state.profile.consensus height before.utxos [tx] after.utxos) :
    utxoTableValue after.utxos + skippedOutputsValue tx.outputs - utxoTableValue before.utxos =
      after.transparentValueDelta - before.transparentValueDelta :=
  (ordinary_transparent_value_and_fresh_tail step fresh).1

/-- Composition follows the installed cut after each transaction, rather than
looking up the entire block's inputs against the parent or final table. -/
theorem ordinaries_transparent_value {state : State} {height : Nat}
    {before after : Fold} {txs : List Transaction}
    (ordered : SourceOrdinaries state height before txs after)
    (fresh : SourceOrdinaryInsertionsFresh state.profile.consensus height before.utxos txs after.utxos) :
    utxoTableValue after.utxos + skippedTransactionsValue txs - utxoTableValue before.utxos =
      after.transparentValueDelta - before.transparentValueDelta := by
  induction ordered with
  | empty => simp [skippedTransactionsValue]
  | append step _ ih =>
      obtain ⟨current, freshTail⟩ := ordinary_transparent_value_and_fresh_tail step fresh
      have later := ih freshTail
      simp only [skippedTransactionsValue]
      omega

/-- Only the coinbase output sequence (no transparent debits) starts the
ordinary fold. Its immature retained coins contribute to the inventory. -/
theorem prepared_transparent_value {before : State} {block : Block} {prepared : Prepared}
    (fold : SourcePreparedFold before block prepared)
    (fresh : SourceNoOutputOverwrite before block prepared) :
    utxoTableValue prepared.candidateUtxos + skippedOutputValue block - utxoValue before =
      prepared.transparentDelta := by
  obtain ⟨coinbase, ordinary, table, amount, orchardNullifiers, ironwoodNullifiers, folded, txs,
    outputs, _, _, _, _, _, steps, candidate, _, _, _, _, _, _, _, _, _, delta, _⟩ := fold
  obtain ⟨otherCoinbase, otherOrdinary, otherTable, otherTxs, freshOutputs, freshOrdinary⟩ := fresh
  obtain ⟨rfl, rfl⟩ := List.cons.inj (txs.symm.trans otherTxs)
  have sameTable := UtxoProvenance.insertion_deterministic outputs freshOutputs
  subst otherTable
  rw [candidate] at freshOrdinary
  have initialValue := outputs.inventory_value freshOutputs
  have restValue := ordinaries_transparent_value steps freshOrdinary
  simp only [sourceCoinbaseFold] at restValue
  simp only [candidate, skippedOutputValue, txs, skippedTransactionsValue, utxoValue]
  omega

private theorem ordinaries_untouched_lookup {state : State} {height : Nat}
    {before after : Fold} {txs : List Transaction}
    (ordered : SourceOrdinaries state height before txs after) {point : OutPoint}
    (notSpent : ∀ tx ∈ txs, ∀ input ∈ tx.inputs, input.point ≠ point)
    (notInserted : ∀ tx ∈ txs, ∀ offset output, tx.outputs[offset]? = some output →
      SourceSpendable output → tx.hash ≠ point.hash ∨ offset ≠ point.index.toNat) :
    after.utxos[point]? = before.utxos[point]? := by
  induction ordered with
  | empty => rfl
  | @append first middle last tx rest step following ih =>
      obtain ⟨_, _, _, _, _, _, resolved, _, _, inserted, _⟩ := step.spendAndReplace
      have tail := ih (fun later mem => notSpent later (List.mem_cons_of_mem _ mem))
        (fun later mem => notInserted later (List.mem_cons_of_mem _ mem))
      have readback := inserted.untouched_lookup (point := point) (by
        simpa only [Nat.zero_add] using notInserted tx (by simp))
      rw [tail, readback, resolved.unspent_lookup (notSpent tx (by simp))]

/-- A key outside the original ordinary inputs and eligible output positions
is unchanged in the actual installed table. Coinbase inputs are not erased. -/
theorem transparent_untouched_lookup {before : State} {block : Block} {prepared : Prepared}
    {completion : Completion} {after : State}
    (fold : SourcePreparedFold before block prepared)
    (installed : SourceCompletionEffects prepared completion after) {point : OutPoint}
    (notSpent : ∀ tx ∈ block.transactions.drop 1, ∀ input ∈ tx.inputs, input.point ≠ point)
    (notInserted : ∀ tx ∈ block.transactions, ∀ offset output, tx.outputs[offset]? = some output →
      SourceSpendable output → tx.hash ≠ point.hash ∨ offset ≠ point.index.toNat) :
    after.utxos[point]? = before.utxos[point]? := by
  obtain ⟨coinbase, ordinary, table, amount, orchardNullifiers, ironwoodNullifiers, folded, txs,
    outputs, _, _, _, _, _, steps, candidate, _⟩ := fold
  rw [installed.2.2.2.2.2.1, candidate]
  have later := ordinaries_untouched_lookup steps (point := point)
    (by simpa only [txs, List.drop_succ_cons, List.drop_zero] using notSpent)
    (fun tx member => notInserted tx (by simp [txs, member]))
  have initial := outputs.untouched_lookup (point := point) (by
    simpa only [Nat.zero_add] using notInserted coinbase (by simp [txs]))
  exact later.trans initial

/-- The arithmetic consequence needs only the installation effects, not
checks of unrelated pool coordinates or any proof backend. -/
theorem transparent_step_of_effects {before : State} {block : Block} {prepared : Prepared}
    {completion : Completion} {after : State}
    (parent : prepared.before = before)
    (fold : SourcePreparedFold before block prepared)
    (fresh : SourceNoOutputOverwrite before block prepared)
    (installed : SourceCompletionEffects prepared completion after) :
    utxoValue after + skippedOutputValue block - utxoValue before =
      after.transparentValueBalance - before.transparentValueBalance := by
  simp only [SourceCompletionEffects, parent] at installed
  obtain ⟨_, _, _, _, _, table, _, _, _, _, _, _, _, _, _, transparent, _⟩ := installed
  rw [show utxoValue after = utxoTableValue prepared.candidateUtxos from congrArg utxoTableValue table,
    transparent, prepared_transparent_value fold fresh]
  omega

/-- Route-neutral readback of the actual installed state's transparent
coordinate. This uses only the preparation binding, ordered map effects and
installation; no proof/signature receipt assumptions are needed. -/
theorem transparent_step {before : State} {block : Block} {prepared : Prepared}
    {completion : Completion} {after : State}
    (binding : PreparationBinding before block prepared)
    (fold : SourcePreparedFold before block prepared)
    (fresh : SourceNoOutputOverwrite before block prepared)
    (completed : SourceCompletionRules prepared completion after) :
    utxoValue after + skippedOutputValue block - utxoValue before =
      after.transparentValueBalance - before.transparentValueBalance := by
  exact transparent_step_of_effects binding.1 fold fresh completed.2.2.2.2.2.2.2.2.2.1

/-- Local and native routes both refine the unchanged executable preparation.
Recover freshness internally from its vacancy and duplicate-transaction
checks, then account for the original candidate after installation. -/
theorem transparent_step_of_prepare {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {completion : Completion} {after : State}
    (prior : StateInvariant before)
    (preparedOk : prepareBlock before block receivedAt = .ok prepared)
    (completed : SourceCompletionRules prepared completion after) :
    utxoValue after + skippedOutputValue block - utxoValue before =
      after.transparentValueBalance - before.transparentValueBalance := by
  have binding := prepareBlock_success_binding before block receivedAt prepared preparedOk
  have fold := (prepareBlock_success_foldInvariant before block receivedAt prepared prior preparedOk).1
  have vacant := prepareBlock_success_vacant before block receivedAt prepared preparedOk
  have admission := prepareBlock_success_admission before block receivedAt prepared preparedOk
  exact transparent_step binding fold
    (sourcePreparedFold_no_output_overwrite before block prepared fold vacant admission.shape.2.2.2) completed

/-- The initial discrepancy is explicit; nothing equates a secure cut's
public transparent coordinate to its current coin inventory. -/
def transparentCutDiscrepancy (cut : State) : Int := cut.transparentValueBalance - utxoValue cut

theorem transparentCutDiscrepancy_congr {a b : State} (same : Branch.ConsensusEq a b) :
    transparentCutDiscrepancy a = transparentCutDiscrepancy b := by
  unfold transparentCutDiscrepancy
  rw [utxoValue_congr same, same.2.2.2.2.2.2.2.2.2.2.2.1]

theorem transparent_at_cut (cut : State) :
    utxoValue cut + skippedOutputTotal [] + transparentCutDiscrepancy cut = cut.transparentValueBalance := by
  simp only [skippedOutputTotal_nil, transparentCutDiscrepancy]
  omega

/-- One step extends the cut-relative relation by just the independently
computed skipped occurrences of that step. -/
theorem transparent_from_cut_snoc {cut before after : State} {block : Block} {earlier : List Block}
    (previous : utxoValue before + skippedOutputTotal earlier + transparentCutDiscrepancy cut =
      before.transparentValueBalance)
    (step : utxoValue after + skippedOutputValue block - utxoValue before =
      after.transparentValueBalance - before.transparentValueBalance) :
    utxoValue after + skippedOutputTotal (earlier ++ [block]) + transparentCutDiscrepancy cut =
      after.transparentValueBalance := by
  rw [skippedOutputTotal_append]
  change utxoValue after + (skippedOutputTotal earlier + (skippedOutputValue block + 0)) +
    transparentCutDiscrepancy cut = after.transparentValueBalance
  omega

end Zcash.Chain.Historical.Monetary

namespace Zcash.Chain.Historical

open Zcash.Validation.Historical Zcash.Primitives.Historical Monetary

theorem SourcePreparedStep.transparent {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after) :
    utxoValue after + skippedOutputValue block - utxoValue before =
      after.transparentValueBalance - before.transparentValueBalance := by
  obtain ⟨_, _, completed⟩ := step.completion
  exact transparent_step step.binding step.transactionEffects step.freshInsertions completed

end Zcash.Chain.Historical
