module

import Zcash.Experimental.NU8.Zip219.BatchExec
import Zcash.Runtime.WireV7.Transport
import Zcash.Runtime.Historical.Protocol
meta import Zcash.Experimental.NU8.Zip219.BatchExec
meta import Zcash.Runtime.WireV7.Transport
meta import Zcash.Runtime.Historical.Protocol

namespace Zcash.Runtime.Zip219Probe
open Lean Zcash.Network.Historical Zcash.Encoding.Fields Zcash.Experimental.NU8.Zip219
open Zcash.Runtime.WireV7.Transport

private def cursor (j : Json) : Except String Cursor := do
  return ⟨← decodeHex (← j.getObjVal? "bytes"), ← fieldNat j "start", ← fieldNat j "limit"⟩

private def factsJson (f : Facts) : Json := Json.mkObj [
  ("version",dec f.version), ("branch",dec f.branch), ("present",toJson f.present),
  ("physical",optional signed f.physical), ("balance",signed f.balance),
  ("spends",dec f.spends), ("outputs",dec f.outputs), ("coinbase",toJson f.coinbase),
  ("legacyInputs",optional dec f.legacyInputs)]

private def decisionName : Decision → String
  | .inactive => "inactive"
  | .allowed => "allowed"
  | .negative => "negative"
  | .coinbaseOutputs => "coinbaseOutputs"

private def sourceName : SourceError → String
  | .malformed => "malformed"
  | .unsupportedFormat => "unsupportedFormat"
  | .unsupportedSapling => "unsupportedSapling"
  | .resource => "resource"

private def rowJson (r : Row) : Json :=
  let fields := [("ordinal",dec r.ordinal), ("source",Json.mkObj [
    ("bytes",toJson (encodeHex r.source.bytes)), ("start",dec r.source.position), ("limit",dec r.source.limit)])]
  Json.mkObj (fields ++ match r.outcome with
    | .error e => [("error",toJson (sourceName e))]
    | .ok (f,d) => [("facts",factsJson f), ("decision",toJson (decisionName d)), ("delta",signed f.flow.delta)])

private def amountJson : Except AmountError (List Int) → Json
  | .ok after => Json.mkObj [("balances",toJson (after.map signed))]
  | .error .parentRange => Json.mkObj [("error",.str "parentRange")]
  | .error (.operandRange i) => Json.mkObj [("error",.str "operandRange"),("ordinal",dec i)]
  | .error (.poolRange i) => Json.mkObj [("error",.str "poolRange"),("ordinal",dec i)]

/-- Qualification binds the base document separately from the explicit schedule
coordinate. This overlay is never a historical worker or public network profile. -/
def evaluate (base : Consensus) (j : Json) : Except String Json := do
  let a ← j.getObjVal? "activation"
  let activation ← if a == .null then pure none else some <$> nat a
  let p : Profile := ⟨"zip219-research-overlay",
    "f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e",
    {base with activations := {base.activations with nu8 := activation}}, false⟩
  let parent ← fieldNat j "parent"
  let candidate ← fieldNat j "candidate"
  let some start := (← j.getObjValAs? String "balance").toInt? | throw "expected signed decimal"
  let cs ← (← (← j.getObjVal? "transactions").getArr?).toList.mapM cursor
  return match Zcash.Experimental.NU8.Zip219.run p ⟨⟨parent⟩,candidate⟩ start cs with
    | .error .invalidDeployment => Json.mkObj [("error",.str "invalidDeployment")]
    | .error .unresolvedCandidate => Json.mkObj [("error",.str "unresolvedCandidate")]
    | .ok r => Json.mkObj [("active",toJson r.active),("transactions",toJson (r.rows.map rowJson)),
        ("amount",optional amountJson r.amount)]

end Zcash.Runtime.Zip219Probe

public def main : IO Unit := do
  let raw ← IO.FS.readFile "../profiles/configured-regtest-nu7.json"
  let decoded := Lean.Json.parse raw >>= (·.getObjVal? "consensus") >>=
    Zcash.Runtime.Historical.Protocol.decodeConsensus
  let .ok base := decoded | throw (IO.userError "invalid configured-regtest-nu7 base")
  Zcash.Runtime.WireV7.Transport.runBatch (Zcash.Runtime.Zip219Probe.evaluate base)
