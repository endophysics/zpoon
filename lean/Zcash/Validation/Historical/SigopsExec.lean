module

public import Zcash.Pools.Transparent.Script.Exec
public import Zcash.Validation.Historical.SigopsSpec

@[expose] public section

namespace Zcash.Validation.Historical.Sigops

open Zcash.Pools.Transparent.Script
open Zcash.Primitives.Historical
open Zcash.Transaction

/-- Use array lookup only within one transaction. In particular there is no
repeated traversal of a list of all preceding inputs for each input. -/
def transaction (raw : ByteArray) (ordinal : Nat) (view : Supported.View)
    (previous : List Output) : TransactionCount :=
  let spent := previous.toArray
  let inputs := view.inputs.mapIdx fun i wire =>
    let script := wire.scriptSig.extract raw
    let redeem := if ordinal = 0 then none else
      spent[i]?.bind fun output => p2sh script output.scriptPubKey
    (⟨wire.scriptSig, count .legacy script, redeem⟩ : InputCount)
  let outputs := view.outputs.map fun wire =>
    (⟨wire.scriptPubKey, count .legacy (wire.scriptPubKey.extract raw)⟩ : OutputCount)
  ⟨ordinal, previous, inputs, outputs⟩

/-- Only use `zip` behind exact cardinality checks. An imported mismatched
context is not a coinbase or a shielded-only spend. -/
def build (raw : ByteArray) (views : List Supported.View) (contexts : List (List Output)) : Option Plan :=
  if contexts.length = views.length then
    let rows := (views.zip contexts).mapIdx fun i pair => transaction raw i pair.1 pair.2
    if rows.all fun row => decide (row.previous.length = if row.index = 0 then 0 else row.inputs.length)
    then some ⟨rows⟩ else none
  else none

def fromOriginal (projection : MixedBlockProjection.Projection) (prepared : Prepared) : Option Plan :=
  build projection.view.cursor.bytes projection.view.transactions prepared.scriptContexts

/-- Called after the existing exact receipt fold, which checks all echoes,
cardinalities, successful codes and data shapes. No reply is rewritten. -/
def checkRows : List TransactionCount → List Receipt → Bool
  | rows, [] => rows.isEmpty
  | rows, receipt :: rest =>
    if receipt.job.kind = .scripts then
      match rows with
      | [] => false
      | row :: tail =>
        decide (receipt.job.txIndex = row.index ∧ receipt.job.previousOutputs = row.previous ∧
          receipt.sigops = row.additional) && checkRows tail rest
    else decide (receipt.job.kind ≠ .header ∧ receipt.sigops = 0) && checkRows rows rest

def checkReplies (plan : Plan) : List Receipt → Bool
  | [] => false
  | header :: rest =>
    decide (header.job.kind = .header ∧ header.sigops = plan.legacy) && checkRows plan.transactions rest

def agrees (projection : MixedBlockProjection.Projection) (prepared : Prepared) (receipts : List Receipt) : Bool :=
  (fromOriginal projection prepared).any fun plan => checkReplies plan receipts

end Zcash.Validation.Historical.Sigops
