module

public import Zcash.Types

@[expose] public section

namespace Zcash.Transaction

open Zcash.Types

/-- The ordered transparent inputs projected from one transaction. -/
structure TransactionView where
  transparentInputs : List OutPoint
deriving DecidableEq

/-- The ordered transaction projection used by `coinbase_layout_v1`. -/
structure BlockView where
  transactions : List TransactionView
deriving DecidableEq

/-- The fully-null transparent prevout used by a coinbase transaction. -/
def nullPrevout : OutPoint :=
  { hash := Hash32.zero, index := 0xffffffff }

def ordinaryPrevout : OutPoint :=
  { hash := 1, index := 0 }

/-- Declarative all-zero-hash condition, independent of the executable Boolean test. -/
def HashIsAllZero (hash : Hash32) : Prop :=
  hash = Hash32.zero

/-- Declarative exact null-prevout condition. -/
def NullPrevout (outpoint : OutPoint) : Prop :=
  HashIsAllZero outpoint.hash ∧ outpoint.index = 0xffffffff

/-- Declarative exactly-one-null-input coinbase condition. -/
def CoinbaseTransaction (transaction : TransactionView) : Prop :=
  ∃ outpoint, transaction.transparentInputs = [outpoint] ∧ NullPrevout outpoint

/-- Declarative absence of null prevouts; an empty input list satisfies it. -/
def TransactionHasNoNullPrevout (transaction : TransactionView) : Prop :=
  ∀ outpoint, outpoint ∈ transaction.transparentInputs → ¬ NullPrevout outpoint

/-- Declarative existence of a null prevout after the first transaction. -/
def LaterTransactionsHaveNullPrevout (transactions : List TransactionView) : Prop :=
  ∃ transaction ∈ transactions, ∃ outpoint ∈ transaction.transparentInputs, NullPrevout outpoint

/-- The reviewed mathematical meaning of the isolated coinbase-layout rule. -/
def CoinbaseLayoutSpec (block : BlockView) : Prop :=
  ∃ first later,
    block.transactions = first :: later ∧
    CoinbaseTransaction first ∧
    ∀ transaction, transaction ∈ later → TransactionHasNoNullPrevout transaction

/-- Diagnostic result with the required precedence and wire codes. -/
inductive LayoutResult where
  | pass
  | noTransactions
  | firstNotCoinbase
  | laterNullPrevout
deriving Repr, DecidableEq

/-- Stable BZCR result-code mapping. -/
def LayoutResult.code : LayoutResult → UInt32
  | .pass => 0
  | .noTransactions => 1
  | .firstNotCoinbase => 2
  | .laterNullPrevout => 3


end Zcash.Transaction
