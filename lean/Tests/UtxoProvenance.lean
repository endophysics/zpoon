module

import Zcash.Runtime.Historical.Protocol
meta import Zcash.Runtime.Historical.Protocol

namespace Tests.UtxoProvenance

open Lean Zcash.Network.Historical Zcash.Validation.Historical
open Zcash.Runtime.Historical.Protocol (decodeTransactionProjection hexOfBytes)
open Zcash.Types (OutPoint Hash32)


/-- Only money and maturity are used by the local transparent operations. -/
private def policy (maturity : Nat) (maxMoney : Int) : Consensus :=
  { genesis := ⟨Hash32.zero, Hash32.zero, "", Hash32.zero, ByteArray.empty, Hash32.zero, ByteArray.empty⟩
    activations := ⟨none, none, none, none, none, none, none, none, none, none, none, none⟩
    pow := ⟨0, 0, 0, 0, 0, 0, 0, 0, false, none⟩
    subsidy := ⟨maxMoney, 0, 0, 0, 0, maturity, false, #[], 0, #[], #[]⟩
    exceptions := ⟨0, none, 0, false, none⟩ }

private def outputJson (output : Output) : Json := Json.mkObj [
  ("value", toJson output.value), ("scriptPubKey", toJson (hexOfBytes output.scriptPubKey))]

private def coinJson (key : OutPoint) (coin : Utxo) : Json := Json.mkObj [
  ("hash", toJson key.hash.displayHex), ("index", toJson key.index.toNat),
  ("pointHash", toJson coin.point.hash.displayHex), ("pointIndex", toJson coin.point.index.toNat),
  ("value", toJson coin.output.value), ("scriptPubKey", toJson (hexOfBytes coin.output.scriptPubKey)),
  ("originHeight", toJson coin.originHeight), ("coinbase", toJson coin.coinbase),
  ("originVersion", toJson coin.originVersion)]

private def atCut (height : Nat) (table : UtxoTable) (vectors : Array Json) (delta : Int) : Json := Json.mkObj [
  ("height", toJson height), ("inventory", .arr (table.toArray.map fun (key, coin) => coinJson key coin)),
  ("contexts", .arr vectors), ("delta", toJson delta)]

private def rejected (height : Nat) (ordinal : Option Nat) (reason : String) : Json := Json.mkObj [
  ("height", toJson height), ("transactionOrdinal", toJson ordinal), ("reason", toJson reason)]

private def rejectCode : RejectReason → String
  | .missingUtxo => "missing_utxo"
  | .immatureCoinbase => "immature_coinbase"
  | .amount => "amount"
  | _ => "unexpected-spend-rejection"

/-- Trace complete tables and ordered actual output vectors. This component
exercises the historical executable effects, not header admission or crypto. -/
private def observe (consensus : Consensus) (blocks : Array (List Transaction)) : Array Json × Json := Id.run do
  let mut table : UtxoTable := ∅
  let mut cuts := #[atCut 0 table #[.arr #[]] 0]
  for height in [1:blocks.size] do
    let txs := blocks[height]!
    if !(noBip30Overwrite table txs) then
      return (cuts, rejected height none "vacancy")
    let mut contexts := #[]
    let mut delta := 0
    for tx in txs do
      let ordinal := contexts.size
      let coinbase := ordinal == 0
      if coinbase then
        contexts := contexts.push (.arr #[])
      else
        match spendInputs consensus height tx table tx.inputs with
        | .error reason => return (cuts, rejected height (some ordinal) (rejectCode reason))
        | .ok (spent, previous, total, _) =>
          table := spent
          contexts := contexts.push (.arr (previous.toArray.map outputJson))
          delta := delta - total
      let (installed, amount) := addOutputs tx height coinbase 0 table 0 tx.outputs (by simpa using tx.outputsBounded)
      table := installed
      delta := delta + amount
    cuts := cuts.push (atCut height table contexts delta)
  return (cuts, .null)

private def decodeTx (tx : Json) : Except String Transaction :=
  (decodeTransactionProjection tx).mapError fun (.malformed reason) => reason

private def run (request : Json) : Except String Json := do
  let maturity ← (← request.getObjVal? "maturity").getNat?
  let maxMoney ← (← request.getObjVal? "maxMoney").getInt?
  let rows ← (← request.getObjVal? "blocks").getArr?
  if rows.isEmpty then throw "genesis component input required"
  let blocks ← rows.mapM fun block => do
    let transactions ← block.getArr?
    transactions.toList.mapM decodeTx
  let (cuts, failure) := observe (policy maturity maxMoney) blocks
  return Json.mkObj [("cuts", .arr cuts), ("failure", failure)]

end Tests.UtxoProvenance

open Lean

public def main : IO Unit := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result ← IO.ofExcept (Json.parse line >>= Tests.UtxoProvenance.run)
    out.putStrLn result.compress
