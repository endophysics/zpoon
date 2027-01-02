module

public import Zcash.Validation.Historical.StateInvariantSpec
public import Zcash.Validation.Historical.Exec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Types Zcash.Network.Historical Zcash.Validation.Historical

/-- The input walk records the actual lookup key, the retained maturity data,
and the table after each erase. The independent index invariant may additionally
identify each retained record's embedded point with the lookup key. -/
inductive PreparationInputWalk (consensus : Consensus) (height : Nat) :
    UtxoTable → List TxInput → UtxoTable → List Utxo → Prop where
  | empty (table : UtxoTable) : PreparationInputWalk consensus height table [] table []
  | spend {table input inputs after entries utxo} :
      table[input.point]? = some utxo → SourceMature consensus height utxo →
      PreparationInputWalk consensus height (table.erase input.point) inputs after entries →
      PreparationInputWalk consensus height table (input :: inputs) after (utxo :: entries)

/-- Values and shielding use the very same retained entries resolved by the
input walk. As in source accounting, the checked sum starts at the last input. -/
def PreparationInputValues (consensus : Consensus) (height : Nat) (table : UtxoTable)
    (inputs : List TxInput) (after : UtxoTable) (total : Int) (spentCoinbase : Bool) : Prop :=
  ∃ entries, PreparationInputWalk consensus height table inputs after entries ∧
    sourceSumMoney consensus (entries.map fun utxo => utxo.output.value) = some total ∧
    entries.any Utxo.coinbase = spentCoinbase

inductive SpendInputIssue (consensus : Consensus) (height : Nat) (table : UtxoTable)
    (input : TxInput) (rest : List TxInput) : RejectReason → Prop where
  | missing : table[input.point]? = none → SpendInputIssue consensus height table input rest .missingUtxo
  | immature {utxo : Utxo} : table[input.point]? = some utxo → ¬SourceMature consensus height utxo →
      SpendInputIssue consensus height table input rest .immatureCoinbase
  | amount {utxo : Utxo} {after : UtxoTable} {laterTotal : Int} {spentCoinbase : Bool} :
      table[input.point]? = some utxo → SourceMature consensus height utxo →
      PreparationInputValues consensus height (table.erase input.point) rest after laterTotal spentCoinbase →
      sourceCheckedAdd consensus utxo.output.value laterTotal = none →
      SpendInputIssue consensus height table input rest .amount

/-- `earlier.length` locates the failing input. An amount failure includes
successful resolution of the later inputs because checked sums unwind in
reverse order even though indexed lookups advance in serialized order. -/
inductive SpendInputFault (consensus : Consensus) (height : Nat)
    (table : UtxoTable) (inputs : List TxInput) : RejectReason → Prop where
  | atOccurrence {reason} (earlier : List TxInput) (input : TxInput) (rest : List TxInput)
      (reached : UtxoTable) (entries : List Utxo) :
      inputs = earlier ++ input :: rest →
      PreparationInputWalk consensus height table earlier reached entries →
      SpendInputIssue consensus height reached input rest reason →
      SpendInputFault consensus height table inputs reason

private theorem SpendInputFault.prepend {consensus height table input inputs utxo reason}
    (found : table[input.point]? = some utxo) (mature : SourceMature consensus height utxo)
    (failed : SpendInputFault consensus height (table.erase input.point) inputs reason) :
    SpendInputFault consensus height table (input :: inputs) reason := by
  obtain ⟨earlier, subject, rest, reached, entries, rfl, prefixWalk, issue⟩ := failed
  exact .atOccurrence (input :: earlier) subject rest reached (utxo :: entries) rfl
    (.spend found mature prefixWalk) issue

private theorem SpendInputIssue.atHead {consensus height table input rest reason}
    (issue : SpendInputIssue consensus height table input rest reason) :
    SpendInputFault consensus height table (input :: rest) reason :=
  .atOccurrence [] input rest table [] rfl (.empty table) issue

theorem preparationCheckedAdd_eq (consensus : Consensus) (left right : Int) :
    checkedAdd consensus left right = sourceCheckedAdd consensus left right := by
  simp [checkedAdd, sourceCheckedAdd, moneyRange, Bool.and_assoc]

private theorem mature_iff {consensus : Consensus} {height : Nat} {utxo : Utxo} :
    (utxo.coinbase && decide (utxo.originHeight + consensus.subsidy.coinbaseMaturity > height)) = false ↔
      SourceMature consensus height utxo := by
  cases flag : utxo.coinbase <;> simp [flag, SourceMature, Nat.not_lt]

private def SpendInputReadback (consensus : Consensus) (height : Nat) (table : UtxoTable) (inputs : List TxInput) :
    Except RejectReason (UtxoTable × List Output × Int × Bool) → Prop
  | .error reason => SpendInputFault consensus height table inputs reason
  | .ok (after, _, total, spentCoinbase) => PreparationInputValues consensus height table inputs after total spentCoinbase

private theorem readSpendInputs (consensus : Consensus) (height : Nat) (tx : Transaction)
    (table : UtxoTable) (inputs : List TxInput) :
    SpendInputReadback consensus height table inputs (spendInputs consensus height tx table inputs) := by
  induction inputs generalizing table with
  | nil => exact ⟨[], .empty table, rfl, rfl⟩
  | cons input rest ih =>
    cases found : table[input.point]? with
    | none =>
      simpa only [spendInputs, found, bind, Except.bind, SpendInputReadback] using
        (SpendInputIssue.missing (consensus := consensus) (height := height) (rest := rest) found).atHead
    | some utxo =>
      cases blocked : (utxo.coinbase && decide (utxo.originHeight + consensus.subsidy.coinbaseMaturity > height)) with
      | true =>
        have immature : ¬SourceMature consensus height utxo := by
          intro mature
          have no := mature_iff.mpr mature
          rw [blocked] at no
          cases no
        simpa only [spendInputs, found, blocked, ite_true, bind, Except.bind, SpendInputReadback] using
          (SpendInputIssue.immature (rest := rest) found immature).atHead
      | false =>
        have mature := mature_iff.mp blocked
        have tail := ih (table.erase input.point)
        cases ran : spendInputs consensus height tx (table.erase input.point) rest with
        | error reason =>
          rw [ran] at tail
          simpa only [spendInputs, found, blocked, Bool.false_eq_true, ite_false, bind, Except.bind, ran,
            SpendInputReadback] using SpendInputFault.prepend found mature tail
        | ok result =>
          obtain ⟨after, previous, total, spentCoinbase⟩ := result
          rw [ran] at tail
          cases sum : checkedAdd consensus utxo.output.value total with
          | none =>
            have no : sourceCheckedAdd consensus utxo.output.value total = none :=
              (preparationCheckedAdd_eq _ _ _).symm.trans sum
            simpa only [spendInputs, found, blocked, Bool.false_eq_true, ite_false, bind, Except.bind, ran,
              sum, SpendInputReadback] using (SpendInputIssue.amount found mature tail no).atHead
          | some amount =>
            obtain ⟨entries, walk, totalEq, coinbaseEq⟩ := tail
            have source : PreparationInputValues consensus height table (input :: rest) after amount
                (spentCoinbase || utxo.coinbase) := by
              refine ⟨utxo :: entries, .spend found mature walk, ?_, ?_⟩
              · simpa only [List.map_cons, sourceSumMoney, totalEq, bind, Option.bind, ←preparationCheckedAdd_eq] using sum
              · simp only [List.any_cons, coinbaseEq, Bool.or_comm]
            simpa only [spendInputs, found, blocked, Bool.false_eq_true, ite_false, bind, Except.bind, ran,
              sum, pure, Except.pure, SpendInputReadback] using source

theorem spendInputValues {consensus height tx table inputs after previous total spentCoinbase}
    (passed : spendInputs consensus height tx table inputs = .ok (after, previous, total, spentCoinbase)) :
    PreparationInputValues consensus height table inputs after total spentCoinbase := by
  have found := readSpendInputs consensus height tx table inputs
  rwa [passed] at found

theorem spendInputFault {consensus height tx table inputs reason}
    (failed : spendInputs consensus height tx table inputs = .error reason) :
    SpendInputFault consensus height table inputs reason := by
  have found := readSpendInputs consensus height tx table inputs
  rwa [failed] at found

end Zcash.Runtime.Historical.BranchProbe.LocalSource
