module

public import Zcash.Types
public import Zcash.Accounting.Amount

@[expose] public section

namespace Zcash.Pools.Transparent

open Zcash.Types

structure Output where
  value : Int
  script : ByteArray
deriving DecidableEq, BEq

structure Utxo where
  output : Output
  height : UInt32
  coinbase : Bool
deriving DecidableEq, BEq

/-- Storage generation is monotone even when a logical parent view is restored by undo. -/
structure ParentId where
  network : UInt8
  blockHash : Hash32
  height : UInt32
  commitment : Hash32
  generation : UInt64
deriving DecidableEq, BEq

/-- `none` is an explicit parent-bound absence witness, not an omitted lookup. -/
structure ReadEntry where
  point : OutPoint
  value : Option Utxo
deriving DecidableEq, BEq

structure Snapshot where
  identity : ParentId
  entries : List ReadEntry
deriving DecidableEq, BEq

structure TxInput where
  point : OutPoint
  script : ByteArray
  sequence : UInt32
  coinbaseHeight : Option UInt32
deriving DecidableEq, BEq

/-- Exact projected fields plus the original authorization-bearing transaction bytes. -/
structure Transaction where
  id : Hash32
  raw : ByteArray
  version : UInt8
  branch : UInt32
  lockTime : UInt32
  expiry : UInt32
  sproutCount : UInt32
  saplingSpendCount : UInt32
  saplingOutputCount : UInt32
  orchardActionCount : UInt32
  ironwoodActionCount : UInt32
  saplingBalance : Int
  orchardBalance : Int
  ironwoodBalance : Int
  inputs : List TxInput
  outputs : List Output
deriving DecidableEq, BEq

structure Block where
  id : Hash32
  parentHash : Hash32
  time : UInt32
  transactions : List Transaction
deriving DecidableEq, BEq

/-- Opaque package wire code retained for request identity; seeded composition
resolves it to a transparent maturity policy above this domain. -/
structure PreparationInput where
  snapshot : Snapshot
  block : Block
  package : UInt8
  profileId : Hash32
  packageId : Hash32
  inputId : Hash32
deriving DecidableEq, BEq

/-- Ordered journal entries retain overwritten/consumed data for a genuine inverse. -/
structure Change where
  point : OutPoint
  before : Option Utxo
  after : Option Utxo
deriving DecidableEq, BEq

/-- Previous outputs are in the transaction's exact transparent-input order. -/
structure SpendContext where
  txIndex : UInt32
  previousOutputs : List Output
deriving DecidableEq, BEq

structure StatePrepared where
  height : UInt32
  fees : Int
  subsidy : Int
  changes : List Change
  contexts : List SpendContext
deriving DecidableEq, BEq

structure Binding where
  parent : ParentId
  profileId : Hash32
  packageId : Hash32
  inputId : Hash32
  blockId : Hash32
  package : UInt8
deriving DecidableEq, BEq

def bindingOf (input : PreparationInput) : Binding :=
  { parent := input.snapshot.identity, profileId := input.profileId,
    packageId := input.packageId, inputId := input.inputId,
    blockId := input.block.id, package := input.package }

/-- Kind0 is SHA256 of the exact state-transition preimage; kind1 is fixed-flag NU5 script verification. -/
structure Job where
  binding : Binding
  id : UInt32
  kind : UInt8
  txIndex : UInt32
  inputIndex : UInt32
  input : ByteArray
deriving DecidableEq, BEq

structure Plan where
  binding : Binding
  height : UInt32
  fees : Int
  subsidy : Int
  changes : List Change
  contexts : List SpendContext
  jobs : List Job
deriving DecidableEq, BEq

/-- Foreign primitive outputs, not a host-computed block/state validity decision. -/
structure PrimitiveResult where
  job : Job
  output : ByteArray
deriving DecidableEq, BEq

structure AcceptedTransition where
  plan : Plan
  results : List PrimitiveResult
  commitment : Hash32
deriving DecidableEq, BEq

structure CommitRecord where
  transition : AcceptedTransition
  committed : ParentId
deriving DecidableEq, BEq

structure UndoOutput where
  restored : ParentId
  changes : List Change
deriving DecidableEq, BEq

inductive KernelError where
  | invalidContext
  | unsupported
  | invalidSnapshot
  | invalidLayout
  | duplicateTransaction
  | missingContext
  | missingUtxo
  | duplicateSpend
  | outputCollision
  | immatureCoinbase
  | unshieldedCoinbase
  | amountRange
  | negativeFee
  | coinbaseReward
  | invalidTiming
  | planMismatch
  | missingResult
  | duplicateResult
  | unexpectedResult
  | primitiveFailed
  | staleParent
  | generationOverflow
  | undoMismatch
deriving Repr, DecidableEq, BEq

def KernelError.code : KernelError → UInt32
  | .invalidContext => 1 | .unsupported => 2 | .invalidSnapshot => 3
  | .invalidLayout => 4 | .duplicateTransaction => 5 | .missingContext => 6
  | .missingUtxo => 7 | .duplicateSpend => 8 | .outputCollision => 9
  | .immatureCoinbase => 10 | .unshieldedCoinbase => 11 | .amountRange => 12
  | .negativeFee => 13 | .coinbaseReward => 14 | .invalidTiming => 15
  | .planMismatch => 16 | .missingResult => 17 | .duplicateResult => 18
  | .unexpectedResult => 19 | .primitiveFailed => 20 | .staleParent => 21
  | .generationOverflow => 22 | .undoMismatch => 23

def maxHeight : Nat := 2147483647

end Zcash.Pools.Transparent
