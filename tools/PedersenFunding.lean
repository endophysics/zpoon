module

import Zcash.Accounting.Historical.Proofs
import Zcash.Runtime.Historical.Protocol
import Zcash.Validation.Historical.ConcretePedersen
import Zcash.Primitives.Sha256.Exec
import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Validation.Historical.ConcretePedersen
meta import Zcash.Primitives.Sha256.Exec
meta import Zcash.Runtime.LegacyIdentity.Sha256

open Lean Zcash.Types Zcash.Pools.Sapling Zcash.Primitives
open Zcash.Validation.Historical Zcash.Network.Historical
open Zcash.Primitives.Historical (Receipt)
open Zcash.Upgrades.Historical (rewardsAt)
open Zcash.Runtime.Historical.Protocol (decodeGenesisLine decodeFinalizeFrame hexOfBytes recoveredJson)

namespace PedersenFunding

private def exact {ε α} (label : String) : Except ε α → IO α
  | .ok value => pure value
  | .error _ => throw (IO.userError label)

private def ensure (condition : Bool) (label : String) : IO Unit :=
  unless condition do throw (IO.userError label)

private def json (path : System.FilePath) : IO Json := do
  exact "invalid JSON" (Json.parse (← IO.FS.readFile path))

private def field (row : Json) (name : String) : IO Json :=
  exact ("missing " ++ name) (row.getObjVal? name)

private def parsed [FromJson α] (row : Json) (name : String) : IO α :=
  exact ("invalid " ++ name) (row.getObjValAs? α name)

-- The output type retains the source obligation whenever the real checker
-- returns true; it cannot reflect a forced or externally supplied verdict.
private def checkedFunding (consensus : Consensus) (height : Nat) (subsidy : Int)
    (coinbase : Transaction) (recovered : List RecoveredOutput) :
    { yes : Bool // yes = true → SourceFundingSatisfied consensus height subsidy coinbase recovered } :=
  ⟨fundingSatisfied (rewardsAt consensus height) consensus height subsidy coinbase recovered,
    fundingSatisfied_source consensus height subsidy coinbase recovered⟩

private def fundingPaymentJson (p : FundingPayment) : Json :=
  Json.mkObj [("streamId", toJson p.streamId),
    ("kind", toJson (if p.recipient.kind == .sapling then "sapling" else "transparent")),
    ("address", toJson p.recipient.encoded), ("recipient", toJson (hexOfBytes p.recipient.scriptPubKey)),
    ("value", toJson p.value)]

private def report (label policy : String) (consensus : Consensus) (height : Nat) (subsidy : Int)
    (coinbase : Transaction) (recovered : List RecoveredOutput) : IO Unit := do
  let passed := (checkedFunding consensus height subsidy coinbase recovered).val
  IO.println (Json.mkObj [("case", toJson label), ("policy", toJson policy),
    ("height", toJson height), ("totalSubsidy", toJson subsidy),
    ("payments", toJson ((activeFundingPayments (rewardsAt consensus height) consensus height subsidy).map fundingPaymentJson)),
    ("transparentOutputs", toJson (coinbase.outputs.map fun t => Json.mkObj [
      ("value", toJson t.value), ("scriptPubKey", toJson (hexOfBytes t.scriptPubKey))])),
    ("recovered", toJson (recovered.map recoveredJson)), ("fundingSatisfied", toJson passed)]).compress

public def run (root : System.FilePath) : IO Unit := do
  let seed ← IO.FS.readFile (root / "initialize.jsonl")
  let (profile, _, _) ← exact "bad original profile frame" (decodeGenesisLine seed)
  let received ← json (root / "healthy.stdin.jsonl")
  let accepted ← json (root / "healthy.stdout.jsonl")
  let witness ← json (root / "policy.json")
  ensure ((← parsed accepted "status" : String) == "ok") "not the original accepted frame"
  let request ← field received "request"
  ensure (request == (← field accepted "request")) "different request"
  let rawHex : String ← parsed request "sourceHex"
  let raw ← exact "bad block hex" (Zcash.Runtime.LegacyIdentity.decodeHex rawHex)
  ensure ((← parsed request "start" : Nat) == 0 && (← parsed request "limit" : Nat) == raw.size)
    "not an exact original block"
  let projection ← exact "original block projection refused" <|
    MixedBlockProjection.decodeExact Sha256.hash Blake2b256.hash ⟨raw, 0, raw.size⟩
  let [coinbase] := projection.block.transactions | throw (IO.userError "expected only the original coinbase")
  let some tx := SaplingRecovery.selected projection | throw (IO.userError "not a modern coinbase")
  let receipts ← exact "original finalize frame refused" (decodeFinalizeFrame (← field received "finalize").compress)
  let [receipt] := SaplingRecovery.responses receipts | throw (IO.userError "missing unique original recovery receipt")
  let before ← field accepted "before"
  let height := (← parsed before "height" : Nat) + 1
  ensure (height == 425 && receipt.ok && receipt.job.height == height && receipt.job.txIndex == 0 &&
    receipt.job.profileSha256 == profile.profileSha256 && receipt.job.rawSha256 == projection.block.rawSha256 &&
    receipt.job.blockHash == projection.block.hash && receipt.job.parentHash == projection.block.parentHash)
    "recovery receipt not associated with the accepted block"
  let rows := receipt.recoveredOutputs
  let readback := (accepted.getObjValAs? (List Json) "saplingRecovered").toOption
  ensure (readback == some (rows.map recoveredJson)) "different installed recovery records"
  let originalOutputs := (SaplingAuthorization.componentOf tx).outputs
  exact "local Gd/Commit or original output association refused" <|
    ConcretePedersen.checkRowsM (m := Id) (fun _ _ _ _ => ()) tx projection.block.rawSha256 0
      originalOutputs receipt.saplingRecovery rows
  let [first, target, last] := rows | throw (IO.userError "expected original three recovered occurrences")
  let targetRecipient : String ← parsed witness "recipient"
  let recipientBytes ← exact "bad funding address payload" (Zcash.Runtime.LegacyIdentity.decodeHex targetRecipient)
  let address : String ← parsed witness "address"
  let streamId : Nat ← parsed witness "streamId"
  let numerator : Nat ← parsed witness "numerator"
  let denominator : Nat ← parsed witness "denominator"
  ensure (target.outputIndex == 1 && target.recipient == recipientBytes && recipientBytes.size == 43 &&
    target.value == 200000 && streamId == 4 && numerator == 2 && denominator == 3125)
    "not the selected positive H425 occurrence or policy"
  let state ← field accepted "fullBefore"
  let reserve : Int ← parsed state "nsmRaw"
  let base := profile.consensus
  let subsidy := sourceTotalBlockSubsidy base height reserve
  ensure (reserve == 0 && subsidy == 312500000) "not the genuine H425 subsidy"
  -- Replace none of the genuine coinbase bytes or recovered notes. Only this
  -- component fixture adds the single scheduled obligation to an in-memory policy.
  let stream : FundingStream := ⟨streamId, height, height+1, numerator, denominator,
    #[.direct ⟨.sapling, address, recipientBytes⟩]⟩
  let funded := { base with subsidy := { base.subsidy with fundingStreams := base.subsidy.fundingStreams.push stream } }
  let redirection := { target with recipient := target.recipient.set! 42 (target.recipient[42]! ^^^ 1) }
  let wrongValue := { target with value := target.value + 1 }
  report "original" "recorded" base height subsidy coinbase rows
  report "original-omitted" "recorded" base height subsidy coinbase []
  report "funded" "component" funded height subsidy coinbase rows
  report "omitted" "component" funded height subsidy coinbase [first, last]
  report "recipient-mismatch" "component" funded height subsidy coinbase [first, redirection, last]
  report "value-mismatch" "component" funded height subsidy coinbase [first, wrongValue, last]
  report "restored" "component" funded height subsidy coinbase rows

end PedersenFunding

public def main : List String → IO Unit
  | [root] => PedersenFunding.run root
  | _ => throw (IO.userError "expected the detached funding input directory")
