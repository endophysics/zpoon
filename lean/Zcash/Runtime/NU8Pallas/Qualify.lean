module

import Zcash.Experimental.NU8.Acceptance.Pallas
import Zcash.Runtime.NU8MixedShieldedWire
import Zcash.Runtime.NU8Prefix
import Zcash.Runtime.TypedCoinInput
meta import Zcash.Experimental.NU8.Acceptance.Pallas
meta import Zcash.Runtime.NU8MixedShieldedWire
meta import Zcash.Runtime.NU8Prefix
meta import Zcash.Runtime.TypedCoinInput

open Lean Zcash.Types Zcash.Encoding.Fields Zcash.Experimental.NU8
open Zcash.Experimental.NU8.Acceptance Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Runtime Zcash.Runtime.WireV7.Transport

private def require (condition : Bool) (reason : String) : IO Unit :=
  unless condition do throw (IO.userError reason)

private def policyError : Policy.Failure → String
  | .selection x => x.code
  | .preflight s | .header s | .resolver s | .authorization s | .resource s => s

private def liftFailure {α} (result : Except Acceptance.Failure α) : IO α :=
  IO.ofExcept (result.mapError fun f => reprStr f)

/-- Use the retained parent projection, not the retained plan, messages, or
resolved per-input answers. The production resolver computes all of those
from the original block and the full supplied parent inventory. -/
private def resolve (base : Zcash.Network.Historical.Profile) (raw : ByteArray) (caseData : Json) :
    Except String MixedShielded.Plan := do
  let parent ← caseData.getObjVal? "parent"
  let cut ← parent.getObjVal? "context"
  let counts := "2000000"
  let job ← caseData.getObjValAs? Nat "job"
  let parentHistory ← caseData.getObjValAs? String "parentHistory"
  let some history := Hash32.ofDisplayHex parentHistory | throw "parent history width"
  let resolverInput := parent.setObjVal! "id" (.str "pallas-nu8-qualification")
    |>.setObjVal! "budget" (.str counts)
    |>.setObjVal! "job" (.str (toString job))
    |>.setObjVal! "epoch" (.str "1122054290")
    |>.setObjVal! "transactions" (.arr #[])
    |>.setObjVal! "funding" (Json.mkObj [("cut", cut),
      ("subsidy", ← caseData.getObjVal? "subsidy"), ("deposits", .arr #[]),
      ("mechanisms", .str "fees-and-fields-only")])
  let (_, selected, decoded) ← TypedCoinInput.decodeRequest base.consensus resolverInput
  let profile := { base with consensus := selected.consensus }
  let k := decoded.parent.economics.cut
  let some tip := Hash32.ofWireBytes k.parentId | throw "parent tip width"
  let deployment : Policy.Deployment := ⟨⟨profile, k.parent, tip, some history⟩, none⟩
  let input : Block.Input := ⟨⟨raw, 0, raw.size⟩, job, 65536, 2000000⟩
  let request : Policy.Request := ⟨deployment, input, decoded.parent, decoded.funding⟩
  let prepared ← (Policy.prepare request (Policy.pureBuilder Digest.sha input)).mapError policyError
  MixedShielded.prepare prepared

private def ordinal : MixedShielded.Job → Nat
  | .old r _ => r.ordinal
  | .modern j => j.ordinal

private def poolName : MixedShielded.OldPool → String
  | .ironwood => "ironwood"
  | .orchard => "orchard"
  | .sapling => "sapling"

private def label (j : MixedShielded.Job) : String :=
  (match j with | .old .. => "old" | .modern _ => "v7") ++ ":" ++ poolName j.pool ++ ":" ++ toString (ordinal j)

private abbrev Reply := MixedShielded.Evidence

private def changedKey (key : Hash32) (e : Reply) : Reply :=
  .mk key (e.receipts.map fun receipt =>
    match receipt.call.role, receipt.call.args with
    | .binding, .signature _ msg sig => { receipt with call := ⟨.binding, .signature key msg sig⟩ }
    | _, _ => receipt)

private def copiedAuth (foreign current : Reply) : Reply :=
  match foreign.receipts, current.receipts with
  | first :: rest, head :: _ =>
    -- Keep the target's matrix and key; transplant the foreign signatures.
    changedKey current.derived (.mk foreign.derived ({first with call := head.call} :: rest))
  | _, _ => foreign

private def collapsedMessages (e : Reply) : Reply :=
  match e.receipts with
  | proof :: spend :: rest =>
    match spend.call.args with
    | .signature _ common _ => .mk e.derived (proof :: spend :: rest.map fun r =>
      match r.call.args with
      | .signature key _ sig => { r with call := { r.call with args := .signature key common sig } }
      | _ => r)
    | _ => e
  | _ => e

private def rejectCorrespondence (p : MixedShielded.Plan)
    (localPlan : Zcash.Experimental.NU8.Acceptance.Pallas.PreparedJobs Zcash.Validation.Historical.Pallas.realization (MixedShielded.jobs p))
    (es : List Reply) (control : String) : IO Unit := do
  let .error (.provider "shielded concrete correspondence") := Zcash.Experimental.NU8.Acceptance.Pallas.finish p localPlan es
    | throw (IO.userError s!"correspondence control escaped: {control}")
  IO.println (Json.mkObj [("control", .str control), ("outcome", .str "provider: shielded concrete correspondence")]).compress

private def rawRoleControls (p : ActionPlan) : IO Unit := do
  let first :: tail := p.actions | throw (IO.userError "missing Action")
  let setEffect := fun effect => { p with actions := {first with effect := effect} :: tail }
  let test := Zcash.Experimental.NU8.Acceptance.Pallas.prepareModern Zcash.Validation.Historical.Pallas.realization
  let .ok identityCv := test (setEffect {first.effect with cv := 0})
    | throw (IO.userError "identity commitment refused")
  let .ok original := test p | throw (IO.userError "original Action plan refused")
  require (identityCv.val.derived != original.val.derived) "identity commitment must enter the fold"
  let malformed := fun effect => match test (setEffect effect) with
    | .error (.rejected "shielded input") => true
    | _ => false
  require (malformed {first.effect with rk := 0}) "identity randomized key admitted"
  require (malformed {first.effect with ephemeralKey := 0}) "identity ephemeral key admitted"
  require (malformed {first.effect with ephemeralKey := BitVec.ofNat 256 (2^255)}) "sign-only ephemeral key admitted"
  IO.println (Json.mkObj [("control", .str "raw-point roles"),
    ("outcome", .str "identity cv folded; identity rk/epk and sign-only epk refused")]).compress

private structure Case where
  name : String
  sha : String
  jobs : List String
  valid : Bool := true

private def cases : List Case := [
  ⟨"h601", "f6f2124ecd4e811599414650685cef2cdce518b0bf8ad5f24034bfba4eba19cc", ["v7:ironwood:3"], true⟩,
  ⟨"h602", "3e8d4f9c5aeed5f01a10b10e3931517aa30db9f12139cbc619f05edd98de69bb", ["v7:ironwood:0"], true⟩,
  ⟨"h603-bad-old-binding", "5102e5378ced12c31eb94565d21b9170bbe6397b61f144e4c08ab3ba233a2778",
    ["old:sapling:1", "old:orchard:1"], false⟩,
  ⟨"h603", "79bc43f3cffdf8f39abe7361bab7c51c5665cd79511cbaefb2c679bbac647098",
    ["old:sapling:1", "old:orchard:1"], true⟩]

private def run (root : System.FilePath) (native : String) : IO Unit := do
  let profileBytes ← IO.FS.readBinFile (root / "configured-regtest-nu7.json")
  let profile ← IO.ofExcept (NU8Prefix.decodeProfile profileBytes)
  require (profile.profileSha256 == "f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e")
    "wrong profile identity"
  let mut priorIronwood : Option Reply := none
  for case in cases do
    let raw ← IO.FS.readBinFile (root / (case.name ++ ".raw"))
    require (encodeHex (Digest.sha raw).val == case.sha) (case.name ++ ": original bytes")
    let input ← IO.ofExcept (Json.parse (← IO.FS.readFile (root / (case.name ++ ".json"))))
    let expected ← IO.ofExcept (input.getObjValAs? (List Json) "shielded")
    let plan ← IO.ofExcept (resolve profile raw input)
    let js := MixedShielded.jobs plan
    require (js.map label == case.jobs) (case.name ++ ": resolved job order")
    let start ← IO.monoMsNow
    let prepared ← liftFailure (Zcash.Experimental.NU8.Acceptance.Pallas.prepareResolved plan)
    let preflightMs := (← IO.monoMsNow) - start
    let trace ← IO.mkRef []
    let start ← IO.monoMsNow
    let (fresh, rawTrace) ← IO.ofExcept (← NU8MixedShieldedWire.runWithTrace
      NU8MixedShieldedWire.productionLimits native plan trace)
    let nativeMs := (← IO.monoMsNow) - start
    require (rawTrace == expected) (case.name ++ ": original request/response readback differs")
    require (fresh.all fun r => r.local?.isNone) (case.name ++ ": expected only native control replies")
    let checked := Zcash.Experimental.NU8.Acceptance.Pallas.finish plan prepared fresh
    let baseline := MixedShielded.finish plan fresh
    if case.valid then
      let .ok () := baseline | throw (IO.userError (case.name ++ ": default route refused"))
      let .ok () := checked | throw (IO.userError (case.name ++ ": concrete route refused"))
    else
      let .error .invalid := baseline | throw (IO.userError (case.name ++ ": default verdict"))
      let .error (.rejected "shielded authorization") := checked
        | throw (IO.userError (case.name ++ ": concrete verdict"))
    IO.println (Json.mkObj [("case", .str case.name), ("sourceSha256", .str case.sha),
      ("jobs", toJson case.jobs), ("default", .str (if case.valid then "accepted" else "invalid")),
      ("concrete", .str (if case.valid then "accepted" else "invalid")),
      ("concretePreflightMs", toJson preflightMs), ("nativeCollectionMs", toJson nativeMs), ("fresh", toJson rawTrace)]).compress
    if case.name == "h601" || case.name == "h602" then
      let [.modern j] := js | throw (IO.userError "not a singleton modern job")
      let .protocol p := j.bundle | throw (IO.userError "not an Action bundle")
      let [e] := fresh | throw (IO.userError "not a singleton native reply")
      let signatures := e.receipts.filterMap fun rec => match rec.call.args with
        | .signature _ msg _ => some msg
        | _ => none
      require (signatures.length == 3 && decide signatures.Nodup) "expected three distinct V7 site messages"
      rejectCorrespondence plan prepared [collapsedMessages e] "common-message substitution"
      rejectCorrespondence plan prepared [] "missing job"
      if let some previous := priorIronwood then
        require (previous.derived != e.derived) "indistinct Ironwood keys"
        let wrong := changedKey previous.derived e
        -- In isolation the existing readback permits a coherent wrong key;
        -- the decisive check is the independently derived local result.
        let .ok () := MixedShielded.finish plan [wrong] | throw (IO.userError "wrong-key control did not reach local comparison")
        rejectCorrespondence plan prepared [wrong] "same-pool foreign key repaired in binding receipt"
        rejectCorrespondence plan prepared [copiedAuth previous e] "same-pool foreign signatures with local proof row and key"
      else
        rawRoleControls p
      priorIronwood := some e
    else if case.valid then
      let [s, e] := fresh | throw (IO.userError "not a mixed old reply")
      let some i := priorIronwood | throw (IO.userError "missing selected V7 case")
      require (e.derived != i.derived) "indistinct Orchard/Ironwood keys"
      let wrong := changedKey i.derived e
      let .ok () := MixedShielded.finish plan [s, wrong] | throw (IO.userError "cross-pool control did not reach local comparison")
      rejectCorrespondence plan prepared [s, wrong] "Ironwood key in Orchard binding receipt"
      let .ok () := Zcash.Experimental.NU8.Acceptance.Pallas.finish plan prepared [s, e] | throw (IO.userError "healthy continuation refused")
      IO.println (Json.mkObj [("control", .str "healthy continuation"), ("outcome", .str "accepted")]).compress

public def main : List String → IO Unit
  | [root, native] => run root native
  | _ => throw (IO.userError "expected witness directory and shielded-native executable")
