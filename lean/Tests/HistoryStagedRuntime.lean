module

import Zcash.Validation.Historical.HistoryStaged
import Zcash.Runtime.SignatureDigest.Blake2b
meta import Zcash.Validation.Historical.HistoryStaged
meta import Zcash.Runtime.SignatureDigest.Blake2b

namespace Tests.HistoryStagedRuntime

open Lean
open Zcash.Runtime.LegacyIdentity (encodeHex)
open Zcash.Runtime.SignatureDigest (requestJson)
open Zcash.Commitments.History (Epoch HashCall Plan)
open Zcash.Primitives.Blake2b256 (Digest)
open Zcash.Primitives.Blake2b256.Batch (Reply Request Stage)
open Zcash.Validation.Historical.HistoryStaged

private def bytes (width : Nat) (value : UInt8) : ByteArray :=
  ⟨Array.replicate width value⟩

private def epoch : Epoch := ⟨.v2, 0x5437f330⟩

private def carry : HashCall := ⟨epoch, .carry, 4, 2, bytes 424 0xaa⟩

private def planFrom (initial : HashCall) : Plan Digest := .hash initial fun digest =>
  Plan.request ⟨epoch, .root, 0, 6, digest.val ++ bytes 180 0xbb⟩

private abbrev Exchange := Request × Except Error (List Reply)

private def runControl (fault : Request → Except Error (List Reply))
    (initial : HashCall := carry) (phase : Phase := .next) (job : Nat := 7)
    (limit : Nat := maxRounds) : Except Error Digest × List Exchange :=
  let exchange (_ : HashCall) (request : Request) : StateM (List Exchange) (Except Error (List Reply)) := do
    let response := if request.stage = .historyCarry then fault request else
      .ok [⟨request, bytes 32 0x22⟩]
    modify ((request, response) :: ·)
    pure response
  let action := if limit == maxRounds then run exchange job phase (planFrom initial)
    else runLoop exchange job phase limit (planFrom initial)
  let (result, observed) := action.run []
  (result, observed.reverse)

private def replyWith (changed : Request → Request) (request : Request) : Except Error (List Reply) :=
  .ok [⟨changed request, bytes 32 0x11⟩]

private def errorName : Error → String
  | .reply .wrongCardinality => "wrongCardinality"
  | .reply .requestMismatch => "requestMismatch"
  | .reply .digestWidth => "digestWidth"
  | .requestLimit => "requestLimit"
  | .roundLimit => "roundLimit"
  | .transportFailure => "transportFailure"
  | .malformedReply => "malformedReply"
  | other => reprStr other

private def errorJson (error : Error) : Json :=
  Json.mkObj [("error", toJson (errorName error))]

private def resultJson : Except Error Digest → Json
  | .ok digest => Json.mkObj [("digest", toJson (encodeHex digest.val))]
  | .error error => errorJson error

private def replyJson (reply : Reply) : Json :=
  Json.mkObj [("request", requestJson reply.request), ("digest", toJson (encodeHex reply.digest))]

private def exchangeJson : Except Error (List Reply) → Json
  | .ok replies => toJson (replies.map replyJson)
  | .error error => errorJson error

private def callJson (call : HashCall) : Json :=
  let role := match call.role with
    | .carry => "carry"
    | .bag => "bag"
    | .root => "root"
  let version : Nat := match call.epoch.format with
    | .v1 => 1
    | .v2 => 2
    | .v3 => 3
  Json.mkObj [("version", toJson version), ("branch", toJson call.epoch.branch.toNat),
    ("role", toJson role), ("start", toJson call.start), ("leaves", toJson call.leaves),
    ("message", toJson (encodeHex call.message))]

private def emit (fields : List (String × Json)) : IO Unit :=
  IO.println ("history-case: " ++ (Json.mkObj fields).compress)

private def emitRun (name : String) (result : Except Error Digest) (observed : List Exchange)
    (initial : HashCall) (phase : Phase) (job limit : Nat) : IO Unit :=
  emit [("id", toJson name), ("result", resultJson result), ("call", callJson initial),
    ("job", toJson job), ("phase", toJson phase.occurrence), ("limit", toJson limit),
    ("requests", toJson (observed.map fun (request, _) => requestJson request)),
    ("exchanges", toJson (observed.map fun (_, response) => exchangeJson response))]

private def checkFailure (name : String) (fault : Request → Except Error (List Reply))
    (expected : Error) (stages : List Stage := [.historyCarry])
    (initial : HashCall := carry) (phase : Phase := .next) (job : Nat := 7)
    (limit : Nat := maxRounds) : IO Unit := do
  let (result, observed) := runControl fault initial phase job limit
  match result with
  | .error found =>
    unless found == expected && (observed.map fun (request, _) => request.stage) == stages do
      throw (IO.userError s!"{name} had the wrong failure disposition or continued")
    emitRun name result observed initial phase job limit
  | _ => throw (IO.userError s!"{name} unexpectedly succeeded")

#eval do
  let (result, observed) := runControl (replyWith id)
  match result, observed with
  | .ok root, [(first, _), (final, _)] =>
    unless first.job == 7 && first.occurrence == 1 && first.stage == Stage.historyCarry &&
        first.index == 17_179_869_186 && first.signingRequest == none && first.version == none &&
        final.stage == Stage.historyRoot && final.index == 6 && final.personalization == epoch.personalization &&
        final.input == bytes 32 0x11 ++ bytes 180 0xbb && root.val == bytes 32 0x22 do
      throw (IO.userError "healthy digest did not feed the exact dependent request")
    emitRun "healthy" result observed carry .next 7 maxRounds
  | _, _ => throw (IO.userError "healthy carry/root schedule did not complete")

#eval do
  let (_, observed) := runControl (replyWith id)
  let [(_, .ok first), (_, .ok final)] := observed |
    throw (IO.userError "could not capture the actual carry/root trace")
  let trace := [first, final, final]
  let result := replay 7 .next (planFrom carry) trace
  match result with
  | .error (.reply .wrongCardinality) =>
    emit [("id", toJson "replay-extra-round"), ("job", toJson (7 : Nat)),
      ("phase", toJson Phase.next.occurrence), ("trace", toJson (trace.map (List.map replyJson))),
      ("result", resultJson result)]
  | _ => throw (IO.userError "replay accepted an unconsumed reply round")

#eval checkFailure "missing-reply" (fun _ => .ok []) (.reply .wrongCardinality)
#eval checkFailure "extra-reply" (fun request => .ok (List.replicate 2 ⟨request, bytes 32 0x11⟩)) (.reply .wrongCardinality)
#eval checkFailure "digest-width" (fun request => .ok [⟨request, bytes 31 0x11⟩]) (.reply .digestWidth)
#eval checkFailure "transport-failure" (fun _ => .error .transportFailure) .transportFailure
#eval checkFailure "malformed-reply" (fun _ => .error .malformedReply) .malformedReply
#eval checkFailure "foreign-job" (replyWith fun request => { request with job := 6 }) (.reply .requestMismatch)
#eval checkFailure "wrong-phase" (replyWith fun request => { request with occurrence := 0 }) (.reply .requestMismatch)
#eval checkFailure "wrong-role" (replyWith fun request => { request with stage := .historyBag }) (.reply .requestMismatch)
#eval checkFailure "wrong-range" (replyWith fun request => { request with index := request.index + 1 }) (.reply .requestMismatch)
#eval checkFailure "wrong-branch" (replyWith fun request => { request with personalization := (⟨.v2, 0xc8e71055⟩ : Epoch).personalization }) (.reply .requestMismatch)
#eval checkFailure "wrong-bytes" (replyWith fun request => { request with input := bytes 424 0xab }) (.reply .requestMismatch)
#eval checkFailure "foreign-signing-ordinal" (replyWith fun request => { request with signingRequest := some 0 }) (.reply .requestMismatch)
#eval checkFailure "foreign-digest-version" (replyWith fun request => { request with version := some 6 }) (.reply .requestMismatch)

#eval checkFailure "request-range" (replyWith id) .requestLimit [] { carry with start := 2 ^ 32 - 1 }
#eval checkFailure "request-empty-range" (replyWith id) .requestLimit [] { carry with leaves := 0 }
#eval checkFailure "request-width" (replyWith id) .requestLimit [] { carry with message := bytes 423 0xaa }
#eval checkFailure "request-oversize" (replyWith id) .requestLimit [] { carry with message := bytes 489 0xaa }
#eval checkFailure "request-phase" (replyWith id) .requestLimit [] carry .parent
#eval checkFailure "request-job" (replyWith id) .requestLimit [] carry .next (2 ^ 64)
#eval checkFailure "round-limit" (fun request => .ok [⟨request, bytes 32 1⟩]) .roundLimit [.historyCarry] carry .next 7 1

end Tests.HistoryStagedRuntime
