module

public import Zcash.Transaction.Exec

public section

/-!
These eleven total alternatives are native-only mutation inputs. They are not
imported by `Zcash.Proofs`, and each isolated mutant executable selects exactly
one through `Tests.Controls.LayoutHook.checkCoinbaseLayout`.
-/
namespace Tests.Controls.Layout

open Zcash.Types Zcash.Transaction

private def classify (firstIsCoinbase laterIsInvalid : Bool) : LayoutResult :=
  if firstIsCoinbase then
    if laterIsInvalid then .laterNullPrevout else .pass
  else
    .firstNotCoinbase

private def firstHasAnyNull (transaction : TransactionView) : Bool :=
  transaction.transparentInputs.any OutPoint.isNull

private def transactionIsEmpty (transaction : TransactionView) : Bool :=
  transaction.transparentInputs.isEmpty

private def laterWithoutFinalHasNull : List TransactionView → Bool
  | [] => false
  | [_] => false
  | transaction :: later => transactionHasNullPrevout transaction || laterWithoutFinalHasNull later

private def inputsWithoutFinalHaveNull : List OutPoint → Bool
  | [] => false
  | [_] => false
  | outpoint :: inputs => OutPoint.isNull outpoint || inputsWithoutFinalHaveNull inputs

private def transactionHasNonfinalNull (transaction : TransactionView) : Bool :=
  inputsWithoutFinalHaveNull transaction.transparentInputs

private def zeroHashOnly (outpoint : OutPoint) : Bool :=
  outpoint.hash == Hash32.zero

private def maxIndexOnly (outpoint : OutPoint) : Bool :=
  outpoint.index == 0xffffffff

/-- Mutant 1: accept every shape. -/
def alwaysPass (_ : BlockView) : LayoutResult := .pass

/-- Mutant 2: reject every shape as a first-transaction fault. -/
def alwaysReject (_ : BlockView) : LayoutResult := .firstNotCoinbase

/-- Mutant 3: misclassify an empty block as accepted. -/
def acceptEmptyBlock (block : BlockView) : LayoutResult :=
  match block.transactions with
  | [] => .pass
  | first :: later => classify (isExactCoinbase first) (laterTransactionsHaveNullPrevout later)

/-- Mutant 4: accept an exact coinbase transaction in any position. -/
def allowCoinbaseAnyPosition (block : BlockView) : LayoutResult :=
  match block.transactions with
  | [] => .noTransactions
  | transactions => if transactions.any isExactCoinbase then .pass else .firstNotCoinbase

/-- Mutant 5: treat any null input in the first transaction as coinbase-shaped. -/
def allowFirstNullPlusOrdinary (block : BlockView) : LayoutResult :=
  match block.transactions with
  | [] => .noTransactions
  | first :: later => classify (firstHasAnyNull first) (laterTransactionsHaveNullPrevout later)

/-- Mutant 6: reject only an exact later coinbase, overlooking mixed later inputs. -/
def rejectOnlyExactLaterCoinbase (block : BlockView) : LayoutResult :=
  match block.transactions with
  | [] => .noTransactions
  | first :: later => classify (isExactCoinbase first) (later.any isExactCoinbase)

/-- Mutant 7: do not inspect the final later transaction. -/
def ignoreFinalTransaction (block : BlockView) : LayoutResult :=
  match block.transactions with
  | [] => .noTransactions
  | first :: later => classify (isExactCoinbase first) (laterWithoutFinalHasNull later)

/-- Mutant 8: do not inspect the final input in each later transaction. -/
def ignoreFinalInput (block : BlockView) : LayoutResult :=
  match block.transactions with
  | [] => .noTransactions
  | first :: later => classify (isExactCoinbase first) (later.any transactionHasNonfinalNull)

/-- Mutant 9: reject a later transaction with an empty transparent-input list. -/
def rejectEmptyLaterTransaction (block : BlockView) : LayoutResult :=
  match block.transactions with
  | [] => .noTransactions
  | first :: later =>
      classify (isExactCoinbase first)
        (later.any fun transaction => transactionIsEmpty transaction || transactionHasNullPrevout transaction)

/-- Mutant 10: recognize a null prevout from its zero hash while ignoring its index. -/
def ignoreIndexWhenRecognizingNull (block : BlockView) : LayoutResult :=
  let exactCoinbase (transaction : TransactionView) : Bool :=
    match transaction.transparentInputs with
    | [outpoint] => zeroHashOnly outpoint
    | _ => false
  let hasNull (transaction : TransactionView) : Bool := transaction.transparentInputs.any zeroHashOnly
  match block.transactions with
  | [] => .noTransactions
  | first :: later => classify (exactCoinbase first) (later.any hasNull)

/-- Mutant 11: recognize a null prevout from its maximal index while ignoring its hash. -/
def ignoreHashWhenRecognizingNull (block : BlockView) : LayoutResult :=
  let exactCoinbase (transaction : TransactionView) : Bool :=
    match transaction.transparentInputs with
    | [outpoint] => maxIndexOnly outpoint
    | _ => false
  let hasNull (transaction : TransactionView) : Bool := transaction.transparentInputs.any maxIndexOnly
  match block.transactions with
  | [] => .noTransactions
  | first :: later => classify (exactCoinbase first) (later.any hasNull)

end Tests.Controls.Layout
