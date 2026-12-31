module

import Zcash.Runtime.NU8MixedShieldedWire

open Lean Zcash.Runtime.NU8MixedShieldedWire

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def escapedOwner : Json := Json.mkObj [("owner",.str "quote\" slash\\\n accentedé 水")]

private def byteQuotas (healthy : String) (trace : IO.Ref (List Json)) : IO Unit := do
  let physical := (Zcash.Runtime.NU8Framing.line escapedOwner).utf8ByteSize
  let echo := Json.mkObj [("request",escapedOwner)]
  let output := (Zcash.Runtime.NU8Framing.line echo).utf8ByteSize
  let boundary ← collectWithTrace {productionLimits with requestBytes := physical, outputBytes := output}
    healthy [escapedOwner] trace
  require (boundary.toOption == some [echo]) "exact escaped request and reply byte quotas"
  let shortRequest ← collectWithTrace {productionLimits with requestBytes := physical - 1} healthy [escapedOwner] trace
  require (match shortRequest with | .error "limit" => true | _ => false) "one byte below escaped request"
  let shortReply ← collectWithTrace {productionLimits with outputBytes := output - 1} healthy [escapedOwner] trace
  require (match shortReply with | .error "limit" => true | _ => false) "one byte below escaped reply"
  IO.println s!"exact escaped request={physical}, reply={output}; each one-byte-short quota refused"

public def main (args : List String) : IO Unit := do
  if let ["--capacity",healthy] := args then return ← byteQuotas healthy (← IO.mkRef [])
  let [healthy,foreign,malformed] := args
    | throw (IO.userError "expected healthy, foreign and malformed provider paths")
  let request := Json.mkObj [("job",toJson (7 : Nat))]
  let expected := Json.mkObj [("request",request)]
  let trace ← IO.mkRef []
  let good ← collectWithTrace productionLimits healthy [request] trace
  require (match good with | .ok [j] => j == expected | _ => false) "healthy exchange"
  let bad ← collectWithTrace productionLimits foreign [request] trace
  require (match bad with | .error "foreign" => true | _ => false) "foreign association"
  let bad ← collectWithTrace productionLimits malformed [request] trace
  require (match bad with | .error _ => true | _ => false) "malformed response"
  let logged ← trace.get
  require (!logged.isEmpty) "malformed response trace"
  let limited ← collectWithTrace { productionLimits with requestBytes := 1 } healthy [request] trace
  require (match limited with | .error "limit" => true | _ => false) "request limit"
  let again ← collect healthy [request]
  require (match again with | .ok [j] => j == expected | _ => false) "healthy continuation"
  byteQuotas healthy trace
  let escaped := escapedOwner
  let response := (Json.mkObj [("request",escaped)]).compress
  let chunks := [(response.take 19).toString, (response.drop 19).toString, "\n"]
  let reparsed := framesParts [escaped] (.ok chunks)
  require (reparsed.result.toOption == some [Json.mkObj [("request",escaped)]])
    "split escaped UTF-8 reply"
  require ((framesParts [escaped] (.ok (chunks.take 2))).result.isOk == false)
    "unterminated reply must not authorize"
  let ballast := String.ofList (List.replicate 65000 'a') ++ "水\\\"\n"
  let projection := fun i : Nat => Except.ok (Json.mkObj [("ordinal",toJson i),("scope",.str ballast)])
  let sizes ← IO.mkRef ({} : Zcash.Runtime.NU8Framing.Water)
  let growth ← collectChecked productionLimits healthy (List.range 520) projection
    (fun reply => (reply.getObjVal? "request").bind (·.getObjValAs? Nat "ordinal")) trace sizes.set
  require (match growth with | .ok (.ok ordinals) => ordinals == List.range 520 | _ => false)
    "growth across former request cap, exact source ordinals"
  let high ← sizes.get
  require (high.requestBytes > 32 * 1024 * 1024 && high.responseBytes > 32 * 1024 * 1024 &&
    high.requestPeak < 66 * 1024 && high.responsePeak < 66 * 1024)
    "measured spool high-water counts physical records, not batch size"
  IO.println s!"spool request={high.requestBytes}, requestPeak={high.requestPeak}, response={high.responseBytes}, responsePeak={high.responsePeak}"
  let source := Json.mkObj [("pool",.str "orchard"),("bundle",Json.mkObj [
    ("flags",toJson (255 : Nat)),("actions",toJson [Json.mkObj [("nf",.str (String.join (List.replicate 32 "ff")))]] )])]
  let failure (kind code : String) (site index : Json) (detail : String) := Json.mkObj [
    ("kind",.str kind),("code",.str code),("site",site),("index",index),("detail",.str detail)]
  let response (req f : Json) := Json.mkObj [("request",req),("failure",f)]
  let negative := response source (failure "invalid" "field-encoding" (.str "actions.nf") (toJson (0 : Nat)) "arbitrary diagnostic")
  require (match decodeEvidence negative with | .error "invalid" => true | _ => false) "bound native negative"
  let wrongIndex := response source (failure "invalid" "field-encoding" (.str "actions.nf") (toJson (1 : Nat)) "")
  require (match decodeEvidence wrongIndex with | .error "invalid" => false | _ => true) "foreign occurrence"
  let wrongCode := response source (failure "invalid" "unknown" (.str "actions.nf") (toJson (0 : Nat)) "")
  require (match decodeEvidence wrongCode with | .error "invalid" => false | _ => true) "unknown code"
  let wrongSite := response source (failure "invalid" "point-encoding" (.str "actions.nf") (toJson (0 : Nat)) "")
  require (match decodeEvidence wrongSite with | .error "invalid" => false | _ => true) "wrong code and site"
  let unsupported := response source (failure "unsupported" "capability" Json.null Json.null "")
  require (match decodeEvidence unsupported with | .error "unsupported" => true | _ => false) "unsupported category"
  let operational := response source (failure "operational" "unavailable" Json.null Json.null "")
  require (match decodeEvidence operational with | .error "operational" => true | _ => false) "operational category"
  let zero : Json := .str (String.join (List.replicate 32 "00"))
  let receipt := Json.mkObj [("role",.str "aggregateProof"),("index",Json.null),
    ("args",Json.mkObj [("kind",.str "proof"),("instances",toJson ([] : List Nat)),("proof",.str "")]),
    ("accepted",toJson false)]
  let evidence := Json.mkObj [("request",source),("derived",zero),("calls",toJson [receipt])]
  require (match decodeEvidence evidence with | .ok e => e.receipts.any (fun r => !r.accepted) | _ => false) "false receipt retained"
  let legacy := Json.mkObj [("request",source),("rejected",.str "invalid")]
  require (match decodeEvidence legacy with | .error "invalid" => false | _ => true) "legacy is not invalid"
  let empty := response source (Json.mkObj [])
  require (match decodeEvidence empty with | .error "invalid" => false | _ => true) "empty failure"
  let unknownKind := response source (failure "unknown" "capability" Json.null Json.null "")
  require (match decodeEvidence unknownKind with | .error "invalid" => false | _ => true) "unknown category"
  let contradictory := response source (failure "operational" "unavailable" (.str "flags") Json.null "")
  require (match decodeEvidence contradictory with | .error "operational" => false | _ => true) "contradictory location"
  let extra := Json.mkObj [("request",source),("failure",failure "invalid" "flags" (.str "flags") Json.null ""),("calls",toJson ([] : List Nat))]
  require (match decodeEvidence extra with | .error "invalid" => false | _ => true) "contradictory response"
  IO.println "transport caller: association, closed refusal, location, categories, continuation"
