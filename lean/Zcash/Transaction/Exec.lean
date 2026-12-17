module

public import Zcash.Transaction.Spec

@[expose] public section

namespace Zcash.Transaction

open Zcash.Types

/-- Executable exact-one-null-input test for a first transaction. -/
def isExactCoinbase (transaction : TransactionView) : Bool :=
  match transaction.transparentInputs with
  | [outpoint] => outpoint.isNull
  | _ => false

/-- Executable detection of any null prevout in one transaction. -/
def transactionHasNullPrevout (transaction : TransactionView) : Bool :=
  transaction.transparentInputs.any OutPoint.isNull

/-- Executable detection of any null prevout after the first transaction. -/
def laterTransactionsHaveNullPrevout (transactions : List TransactionView) : Bool :=
  transactions.any transactionHasNullPrevout

/-- Total deterministic implementation of coinbase layout with specified precedence. -/
def checkCoinbaseLayout (block : BlockView) : LayoutResult :=
  match block.transactions with
  | [] => .noTransactions
  | first :: later =>
      if isExactCoinbase first then
        if laterTransactionsHaveNullPrevout later then .laterNullPrevout else .pass
      else
        .firstNotCoinbase

/-- Boolean acceptance view of the structured result. -/
def acceptsCoinbaseLayout (block : BlockView) : Bool :=
  checkCoinbaseLayout block == .pass

end Zcash.Transaction
