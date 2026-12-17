module

public import Zcash.Transaction.Exec

@[expose] public section

namespace Zcash.Transaction

open Zcash.Types

private theorem bool_false_contradiction {b : Bool} (hFalse : b = false) (hTrue : b = true) : False :=
  Bool.noConfusion (hFalse.symm.trans hTrue)

private theorem isNullPrevout_true_iff (outpoint : OutPoint) :
    outpoint.isNull = true ↔ NullPrevout outpoint := by
  simp [OutPoint.isNull, NullPrevout, HashIsAllZero, Hash32.zero]

private theorem isExactCoinbase_true_iff (transaction : TransactionView) :
    isExactCoinbase transaction = true ↔ CoinbaseTransaction transaction := by
  cases inputs : transaction.transparentInputs with
  | nil =>
      simp [isExactCoinbase, CoinbaseTransaction, inputs]
  | cons outpoint rest =>
      cases rest with
      | nil =>
          simp [isExactCoinbase, CoinbaseTransaction, inputs, isNullPrevout_true_iff]
      | cons second tail =>
          simp [isExactCoinbase, CoinbaseTransaction, inputs]

private theorem transactionHasNullPrevout_true_iff (transaction : TransactionView) :
    transactionHasNullPrevout transaction = true ↔
      ∃ outpoint ∈ transaction.transparentInputs, NullPrevout outpoint := by
  simp [transactionHasNullPrevout, isNullPrevout_true_iff]

private theorem transactionHasNullPrevout_false_iff (transaction : TransactionView) :
    transactionHasNullPrevout transaction = false ↔ TransactionHasNoNullPrevout transaction := by
  constructor
  · intro noNull outpoint member isNull
    have found : transactionHasNullPrevout transaction = true :=
      transactionHasNullPrevout_true_iff transaction |>.mpr ⟨outpoint, member, isNull⟩
    exact bool_false_contradiction noNull found
  · intro noNull
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨outpoint, member, isNull⟩ :=
      transactionHasNullPrevout_true_iff transaction |>.mp found
    exact noNull outpoint member isNull

private theorem laterTransactionsHaveNullPrevout_true_iff (transactions : List TransactionView) :
    laterTransactionsHaveNullPrevout transactions = true ↔ LaterTransactionsHaveNullPrevout transactions := by
  simp [laterTransactionsHaveNullPrevout, LaterTransactionsHaveNullPrevout,
    transactionHasNullPrevout_true_iff]

private theorem laterTransactionsHaveNullPrevout_false_iff (transactions : List TransactionView) :
    laterTransactionsHaveNullPrevout transactions = false ↔
      ∀ transaction, transaction ∈ transactions → TransactionHasNoNullPrevout transaction := by
  simp [laterTransactionsHaveNullPrevout, transactionHasNullPrevout_false_iff]

/-- Acceptance of the executable is exactly the independent reviewed layout predicate. -/
theorem checkCoinbaseLayout_accept_iff (block : BlockView) :
    checkCoinbaseLayout block = .pass ↔ CoinbaseLayoutSpec block := by
  rcases block with ⟨transactions⟩
  cases transactions with
  | nil => simp [checkCoinbaseLayout, CoinbaseLayoutSpec]
  | cons first later =>
      simp only [checkCoinbaseLayout, CoinbaseLayoutSpec]
      constructor
      · intro accepted
        split at accepted <;> try contradiction
        rename_i firstCoinbase
        split at accepted <;> try contradiction
        rename_i laterContainsNull
        have firstIsCoinbase : CoinbaseTransaction first :=
          isExactCoinbase_true_iff first |>.mp firstCoinbase
        have laterAreClean : ∀ transaction, transaction ∈ later → TransactionHasNoNullPrevout transaction :=
          laterTransactionsHaveNullPrevout_false_iff later |>.mp (by simpa using laterContainsNull)
        exact ⟨first, later, rfl, firstIsCoinbase, laterAreClean⟩
      · rintro ⟨first', later', sameTransactions, firstIsCoinbase, laterAreClean⟩
        cases sameTransactions
        have firstCoinbase : isExactCoinbase first = true :=
          isExactCoinbase_true_iff first |>.mpr firstIsCoinbase
        have laterContainsNoNull : laterTransactionsHaveNullPrevout later = false :=
          laterTransactionsHaveNullPrevout_false_iff later |>.mpr laterAreClean
        simp [firstCoinbase, laterContainsNoNull]

/-- Empty blocks are classified before any first-transaction shape check. -/
theorem checkCoinbaseLayout_empty :
    checkCoinbaseLayout { transactions := [] } = .noTransactions ∧
      LayoutResult.code .noTransactions = 1 := by
  constructor <;> rfl

/-- A non-coinbase first transaction wins precedence over every later defect. -/
theorem checkCoinbaseLayout_invalid_first (first : TransactionView) (later : List TransactionView)
    (notCoinbase : ¬ CoinbaseTransaction first) :
    checkCoinbaseLayout { transactions := first :: later } = .firstNotCoinbase ∧
      LayoutResult.code .firstNotCoinbase = 2 := by
  constructor
  · have firstNotCoinbase : isExactCoinbase first = false := by
      apply Bool.eq_false_iff.mpr
      intro firstCoinbase
      exact notCoinbase (isExactCoinbase_true_iff first |>.mp firstCoinbase)
    simp [checkCoinbaseLayout, firstNotCoinbase]
  · rfl

/-- A null prevout in a later transaction is classified after a valid first coinbase. -/
theorem checkCoinbaseLayout_invalid_later (first : TransactionView) (later : List TransactionView)
    (firstCoinbase : CoinbaseTransaction first)
    (laterContainsNull : LaterTransactionsHaveNullPrevout later) :
    checkCoinbaseLayout { transactions := first :: later } = .laterNullPrevout ∧
      LayoutResult.code .laterNullPrevout = 3 := by
  constructor
  · have executableFirst : isExactCoinbase first = true :=
      isExactCoinbase_true_iff first |>.mpr firstCoinbase
    have executableLater : laterTransactionsHaveNullPrevout later = true :=
      laterTransactionsHaveNullPrevout_true_iff later |>.mpr laterContainsNull
    simp [checkCoinbaseLayout, executableFirst, executableLater]
  · rfl

/-- A concrete structured valid witness. -/
theorem accept_single_coinbase :
    checkCoinbaseLayout { transactions := [{ transparentInputs := [nullPrevout] }] } = .pass ∧
      LayoutResult.code .pass = 0 := by
  decide

/-- A concrete structured rejection witness with a mixed later input list. -/
theorem reject_mixed_later :
    checkCoinbaseLayout {
      transactions := [
        { transparentInputs := [nullPrevout] },
        { transparentInputs := [ordinaryPrevout, nullPrevout] }
      ]
    } = .laterNullPrevout ∧
      LayoutResult.code .laterNullPrevout = 3 := by
  decide

end Zcash.Transaction
