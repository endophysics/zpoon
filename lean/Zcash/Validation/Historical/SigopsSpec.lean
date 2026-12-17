module

public import Zcash.Pools.Transparent.Script.Spec
public import Zcash.Validation.Historical.MixedBlockProjectionSpec
public import Zcash.Validation.Historical.Integration

@[expose] public section

namespace Zcash.Validation.Historical.Sigops

open Zcash.Encoding.Fields (Span)
open Zcash.Pools.Transparent.Script
open Zcash.Primitives.Historical
open Zcash.Transaction

/-- The legacy component belongs to the serialized field, not to the UTXO
index. `redeem`, when present, uses accurate mode and payload coordinates
relative to this very scriptSig. Ordinals are positions in the ordered lists. -/
structure InputCount where
  span : Span
  legacy : Nat
  redeem : Option Redeem

structure OutputCount where
  span : Span
  legacy : Nat

structure TransactionCount where
  index : Nat
  previous : List Output
  inputs : List InputCount
  outputs : List OutputCount

structure Plan where
  transactions : List TransactionCount

def InputCount.additional (input : InputCount) : Nat :=
  (input.redeem.map Redeem.count).getD 0

def TransactionCount.legacy (tx : TransactionCount) : Nat :=
  (tx.inputs.map InputCount.legacy).sum + (tx.outputs.map OutputCount.legacy).sum

def TransactionCount.additional (tx : TransactionCount) : Nat :=
  (tx.inputs.map InputCount.additional).sum

def Plan.legacy (plan : Plan) : Nat := (plan.transactions.map TransactionCount.legacy).sum

def Plan.total (plan : Plan) : Nat :=
  plan.legacy + (plan.transactions.map TransactionCount.additional).sum

/-- Every original field, including the null input and every skipped output,
has one entry. Equal bytes at different positions cannot substitute for it. -/
structure TransactionSource (raw : ByteArray) (ordinal : Nat) (view : Supported.View)
    (previous : List Output) (row : TransactionCount) : Prop where
  index : row.index = ordinal
  context : row.previous = previous
  aligned : previous.length = if ordinal = 0 then 0 else view.inputs.length
  inputCount : row.inputs.length = view.inputs.length
  outputCount : row.outputs.length = view.outputs.length
  input : ∀ (i : Nat) (wire : Transparent.Wire.InputView), view.inputs[i]? = some wire →
    ∃ item : InputCount, row.inputs[i]? = some item ∧
    item.span = wire.scriptSig ∧ CountSpec .legacy (wire.scriptSig.extract raw) item.legacy ∧
      (if ordinal = 0 then item.redeem = none else
        ∃ spent : Output, previous[i]? = some spent ∧
          P2SHSpec (wire.scriptSig.extract raw) spent.scriptPubKey item.redeem)
  output : ∀ (i : Nat) (wire : Transparent.Wire.OutputView), view.outputs[i]? = some wire →
    ∃ item : OutputCount, row.outputs[i]? = some item ∧
    item.span = wire.scriptPubKey ∧ CountSpec .legacy (wire.scriptPubKey.extract raw) item.legacy

structure Inventory (raw : ByteArray) (views : List Supported.View)
    (contexts : List (List Output)) (plan : Plan) : Prop where
  contextsLength : contexts.length = views.length
  length : plan.transactions.length = views.length
  occurrence : ∀ (i : Nat) (view : Supported.View), views[i]? = some view → ∃ previous row,
    contexts[i]? = some previous ∧ plan.transactions[i]? = some row ∧
      TransactionSource raw i view previous row

/-- Distinguish all Script jobs, even those with no transparent spends. A
non-counting role cannot consume a row or contribute to the accumulator. -/
inductive ReplyRows : List TransactionCount → List Receipt → Prop where
  | nil : ReplyRows [] []
  | script {row : TransactionCount} {rows} {receipt : Receipt} {receipts} :
      receipt.job.kind = .scripts → receipt.job.txIndex = row.index →
      receipt.job.previousOutputs = row.previous → receipt.sigops = row.additional →
      ReplyRows rows receipts → ReplyRows (row :: rows) (receipt :: receipts)
  | other {rows} {receipt : Receipt} {receipts} :
      receipt.job.kind ≠ .scripts → receipt.job.kind ≠ .header → receipt.sigops = 0 →
      ReplyRows rows receipts → ReplyRows rows (receipt :: receipts)

def Replies (plan : Plan) (receipts : List Receipt) : Prop :=
  ∃ header rest, receipts = header :: rest ∧ header.job.kind = .header ∧
    header.sigops = plan.legacy ∧ ReplyRows plan.transactions rest

/-- Interpreter success only. No count-valued primitive occurs here. -/
abbrev ScriptValidity := NativeBlockContext → Nat → List Output → Prop

def ValidScriptReplies (valid : ScriptValidity) (context : NativeBlockContext)
    (receipts : List Receipt) : Prop :=
  ∀ receipt ∈ receipts, receipt.job.kind = .scripts → receipt.ok = true →
    valid context receipt.job.txIndex receipt.job.previousOutputs

end Zcash.Validation.Historical.Sigops
