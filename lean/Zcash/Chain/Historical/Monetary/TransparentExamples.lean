module

import Zcash.Chain.Historical.Monetary.Transparent

/-! Supplied transparent-map examples, not authenticated block executions. -/

namespace Zcash.Chain.Historical.Monetary.TransparentExamples

open Zcash.Types Zcash.Network.Historical Zcash.Validation.Historical

private def parentPoint : OutPoint := ⟨7, 4⟩

private def parentCoin : Utxo :=
  ⟨parentPoint, ⟨5, ByteArray.empty⟩, 40, false, 5⟩

private def initial : UtxoTable := (∅ : UtxoTable).insert parentPoint parentCoin

private def excluded : Output := ⟨7, ⟨#[0x6a, 0x51]⟩⟩

-- A later OP_RETURN byte alone does not satisfy the syntactic exclusion.
private def retained : Output := ⟨11, ⟨#[0x51, 0x6a]⟩⟩

private def transaction : Transaction :=
  { hash := 9, version := 5, overwintered := true, versionGroupId := 0x26a7270a,
    expiryHeight := 42, rawSize := 0, lockTime := 0, inputs := [], outputs := [excluded, retained],
    outputsBounded := by decide, joinSplits := [], saplingBalance := 0, saplingSpends := [],
    saplingCommitments := [] }

private def skippedPoint : OutPoint := ⟨transaction.hash, 0⟩
private def insertedPoint : OutPoint := ⟨transaction.hash, 1⟩

private def installed (coinbase : Bool) : UtxoTable × Int :=
  addOutputs transaction 42 coinbase 0 initial 0 transaction.outputs transaction.outputsBounded

-- All 18 units enter output accounting; only 11 join the nonzero inventory.
-- The stored coinbase output counts immediately, despite its maturity rule.
example : (installed true).2 = 18 ∧ utxoTableValue (installed true).1 = 16 ∧
    skippedOutputsValue transaction.outputs = 7 ∧ (installed true).1[skippedPoint]? = none ∧
    ((installed true).1[insertedPoint]?).map Utxo.coinbase = some true ∧
    (installed true).1[parentPoint]? = some parentCoin := by decide

-- Oversized scripts are excluded independently of the leading opcode.
example : skippedOutputContribution ⟨3, ⟨Array.replicate (maxScriptBytes + 1) 0x51⟩⟩ = 3 := by
  have oversized : ¬ SourceSpendable ⟨3, ⟨Array.replicate (maxScriptBytes + 1) 0x51⟩⟩ := by
    intro eligible
    have size := eligible.1
    simp [ByteArray.size] at size
    omega
  simp only [skippedOutputContribution, ite_eq_right oversized]

-- The successor's ordered source spend can find an ordinary output only at
-- the new cut, then removes the selected value without touching the old coin.
private def spendingInput : TxInput := ⟨insertedPoint, 0, ByteArray.empty⟩

example (consensus : Consensus) (bounded : 11 ≤ consensus.subsidy.maxMoney) :
    let next := (installed false).1.erase insertedPoint
    initial[insertedPoint]? = none ∧
    SourceResolvedInputs consensus 42 (installed false).1 [spendingInput] next [retained] 11 false ∧
    utxoTableValue next = 5 ∧ next[parentPoint]? = some parentCoin := by
  dsimp only
  have found : SourceInputOrigin (installed false).1 spendingInput ⟨insertedPoint, retained, 42, false, 5⟩ :=
    ⟨by decide, rfl⟩
  have nonnegative : 0 ≤ consensus.subsidy.maxMoney := by omega
  have checked : sourceCheckedAdd consensus 11 0 = some 11 := by
    simp [sourceCheckedAdd, bounded, nonnegative]
  have spent := SourceResolvedInputs.spend (height := 42) found (Or.inl rfl) (.empty _) checked
  exact ⟨by decide, spent, spent.inventory_value.trans (by decide), by decide⟩

end Zcash.Chain.Historical.Monetary.TransparentExamples
