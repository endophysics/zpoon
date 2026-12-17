module

import Tests.HistoricalMonetaryCases
import Tests.HistoricalTransitionCases
import Tests.HistoricalNullifierCases
import Tests.WireV1Cases
import Zcash.Runtime.Historical.Protocol
meta import Tests.HistoricalMonetaryCases
meta import Tests.HistoricalTransitionCases
meta import Tests.HistoricalNullifierCases
meta import Tests.WireV1Cases
meta import Zcash.Runtime.Historical.Protocol

namespace Tests.HistoricalAdversarial

open Lean Zcash.Network.Historical

def loadProfile (document : Json) (profileSha256 : String) : Except String Profile := do
  return {
    profileId := ← document.getObjValAs? String "profileId"
    profileSha256
    consensus := ← Zcash.Runtime.Historical.Protocol.decodeConsensus (← document.getObjVal? "consensus")
    zebraCompatible := ← (← document.getObjVal? "network").getObjValAs? Bool "zebraCompatible" }

private def observe (profile : Profile) (entry : Json) : Except String Json := do
  let id ← entry.getObjValAs? String "id"
  let domain ← entry.getObjValAs? String "domain"
  let input ← entry.getObjVal? "input"
  let operation ← input.getObjValAs? String "op"
  if operation == "legacy-v1-wire" then
    let (decoded, observed) ← (Tests.WireV1Cases.run input).mapError (fun problem => s!"{id}: {problem}")
    return Json.mkObj [("id", id), ("decoded", decoded), ("observed", observed)]
  let run := if domain == "monetary" || domain == "funding" then Tests.HistoricalMonetaryCases.run
    else if domain == "transition" && "nullifier-".isPrefixOf operation then Tests.HistoricalNullifierCases.run
    else Tests.HistoricalTransitionCases.run
  let (decoded, observed) ← (run profile input).mapError (fun problem => s!"{id}: {problem}")
  return Json.mkObj [("id", id), ("decoded", decoded), ("observed", observed)]

private def report (profileText profileSha256 caseText : String) : Except String Json := do
  let profile ← loadProfile (← Json.parse profileText) profileSha256
  let batch ← (← Json.parse caseText).getArr?
  let rows ← batch.mapM (observe profile)
  return Json.mkObj [ ("schemaVersion", toJson (1 : Nat)), ("profileSha256", profileSha256),
    ("observations", toJson rows)]

def run (args : List String) : IO UInt32 := do
  match args with
  | [profile, sha, cases] =>
    match report (← IO.FS.readFile profile) sha (← IO.FS.readFile cases) with
    | .ok result => IO.println result.compress; return 0
    | .error problem => IO.eprintln problem; return 1
  | _ => IO.eprintln "historical_adversarial_probe PROFILE PROFILE-SHA256 CASES"; return 2

end Tests.HistoricalAdversarial

public def main := Tests.HistoricalAdversarial.run
