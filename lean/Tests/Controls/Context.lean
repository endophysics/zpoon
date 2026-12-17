module

public import Zcash.Runtime.ContextProtocol

public section

namespace Tests.Controls.Context

open Zcash.Network Zcash.Accounting Zcash.Transaction.Context Zcash.Encoding
open Zcash.Runtime.ContextProtocol

private def compactWithoutCanonicality (operation : UInt32) (cursor : Cursor) : Evaluation :=
  match (do
    let (tag, next) ← Fields.readLE 1 cursor
    if tag < 253 then pure (tag, next)
    else Fields.readLE (if tag = 253 then 2 else if tag = 254 then 4 else 8) next :
      Except Fields.DecodeError (Nat × Cursor)) with
  | .error _ => { outcome := .reject }
  | .ok (value, next) =>
      if operation = 1 ∧ 2097152 < value then { outcome := .reject }
      else accepted (.compact value (next.position - cursor.position))

private def signedAmountsOnly (cursor : Cursor) : Evaluation :=
  match (do
    let (_, next) ← Fields.readLE 1 cursor
    let (value, last) ← Fields.readAmount true next
    if last.position = last.limit then pure value else throw Fields.DecodeError.trailingBytes :
      Except Fields.DecodeError Int) with
  | .error _ => { outcome := .reject }
  | .ok value => accepted (.amount value)

private def delayedRangeCheck (input : AccountingInput) : CheckOutcome :=
  let original := checkAccounting input
  if original = .unsupported then original else
  let output := input.transparent.foldl (· + ·) 0 - input.sapling - input.orchard -
    input.ironwood + input.deferred
  let contribution := if input.network = 0 then
      if input.height ≥ 3543405 then input.fees * 6 / 10 else 0
    else if input.height ≥ 4465026 then input.fees * 6 / 10 else 0
  let totalInput := input.subsidy + input.fees - contribution
  if (checkedAmount true output).isSome && (checkedAmount false totalInput).isSome then
    let requiresEquality := if input.network = 0 then input.height ≥ 2726400 else input.height ≥ 2976000
    if if requiresEquality then output = totalInput else output ≤ totalInput then .accept else .reject
  else .reject

private def accounting (name : String) (cursor : Cursor) : Evaluation :=
  match decodeAccounting cursor with
  | .error _ => { outcome := .reject }
  | .ok input =>
      let original := checkAccounting input
      if name = "omit-ironwood" then { outcome := checkAccounting { input with ironwood := 0 } }
      else if name = "late-range-only" then { outcome := delayedRangeCheck input }
      else if name = "allow-nu6-underclaim" then
        if original = .unsupported then { outcome := original } else
        match accountingTotals input with
        | some (output, totalInput) => { outcome := if output ≤ totalInput then .accept else .reject }
        | none => { outcome := .reject }
      else if name = "require-pre-nu6-equality" then
        if original != .accept then { outcome := original } else
        match accountingTotals input with
        | some (output, totalInput) => { outcome := if output = totalInput then .accept else .reject }
        | none => { outcome := .reject }
      else evaluate 6 cursor

private def timing (name : String) (cursor : Cursor) : Evaluation :=
  match decodeTiming cursor with
  | .error _ => { outcome := .reject }
  | .ok input =>
      if name = "inclusive-locktime" && input.mode = 0 && input.lockTime != 0 then
        { outcome := checkTiming { input with lockTime := input.lockTime - 1 } }
      else if name = "ignore-expiry" && (input.mode = 1 || input.mode = 2) then
        { outcome := .accept }
      else if name = "invent-missing-time" && input.mode = 0 then
        { outcome := checkTiming { input with flags := input.flags ||| 4 } }
      else evaluate 7 cursor

private def lateActivation (cursor : Cursor) : Evaluation :=
  match (do
    let (network, next) ← Fields.readLE 1 cursor
    let (height, _) ← Fields.readLE 4 next
    pure (network, height) : Except Fields.DecodeError (Nat × Nat)) with
  | .error _ => { outcome := .reject }
  | .ok (network, height) =>
      if network > 1 || height > 2147483647 then evaluate 5 cursor else
      let network := if network = 0 then Network.mainnet else Network.testnet
      let upgrade := selectUpgrade network (UInt32.ofNat (height - 1))
      accepted (.activation upgrade (activationHeight network upgrade))

/-- Test-only substitutions. Production context workers never accept a mutation selector. -/
def evaluate (name : String) (operation : UInt32) (cursor : Cursor) : Evaluation :=
  if name = "noncanonical-compact" && (operation = 1 || operation = 8) then
    compactWithoutCanonicality operation cursor
  else if name = "signed-amounts-only" && operation = 2 then signedAmountsOnly cursor
  else if operation = 6 then accounting name cursor
  else if operation = 7 then timing name cursor
  else if name = "late-activation" && operation = 5 then lateActivation cursor
  else Zcash.Runtime.ContextProtocol.evaluate operation cursor

end Tests.Controls.Context
