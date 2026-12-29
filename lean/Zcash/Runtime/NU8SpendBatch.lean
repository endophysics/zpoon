module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.LocalExperiment
import Zcash.Runtime.Historical.Frames
import Zcash.Runtime.LegacyIdentity.Sha256

namespace Zcash.Runtime.NU8SpendBatch

open Lean Zcash.Types Zcash.Primitives Zcash.Experimental.NU8.Parallel.SpendBatch
open Zcash.Runtime.LegacyIdentity (decodeHex)
open Zcash.Runtime.Historical.Frames (Reader)

private def exactFields (j : Json) (required : List String) (optional : List String := []) :
    Except String Unit := do
  let object ← j.getObj?
  let onlyKnown := object.foldl (init := true) (fun seen k _ =>
    seen && (required.contains k || optional.contains k))
  unless onlyKnown && required.all (fun k => (object.get? k).isSome) do
    throw "missing or unexpected fields"

private def readBytes (j : Json) (key : String) (width : Nat) :
    Except String { bytes : ByteArray // bytes.size = width } := do
  let bytes ← decodeHex (← j.getObjVal? key)
  if h : bytes.size = width then return ⟨bytes, h⟩
  else throw s!"expected {width} bytes for {key}"

private def readMember (j : Json) : Except String Member := do
  exactFields j ["index", "key", "message", "signature"]
  let index ← j.getObjValAs? Nat "index"
  let key ← readBytes j "key" 32
  let message ← readBytes j "message" 32
  let signature ← readBytes j "signature" 64
  return ⟨index, Hash32.ofWireBytes32 key.val key.property, message, signature.val⟩

private def admittedKey (key : Hash32) : Bool :=
  match Pallas.decodeBytes key.toWireBytes with
  | some (.affine ..) => true
  | _ => false

public def keyAdmitted (m : Member) : Bool := admittedKey m.key

public theorem keyAdmitted_iff (m : Member) : keyAdmitted m = true ↔ m.ActionKeyAdmitted := by
  cases h : Pallas.decodeBytes m.key.toWireBytes with
  | none => simp [keyAdmitted, admittedKey, Member.ActionKeyAdmitted, h]
  | some vk => cases vk <;> simp [keyAdmitted, admittedKey, Member.ActionKeyAdmitted, h]

private def readRoster (j : Json) (read : Json → Except String α) (index : α → Nat) :
    Except String (Nat × List α) := do
  let rows ← j.getObjValAs? (List Json) "members"
  unless 0 < rows.length && rows.length ≤ 16 do throw "expected 1–16 members"
  let members ← rows.mapM read
  let some first := members.head? | throw "expected 1–16 members"
  let start := index first
  unless start + members.length ≤ 16 && members.map index == List.range' start members.length do
    throw "member indices must form a source-ordered chunk within the 16-member group limit"
  return (start, members)

public def readMembers (j : Json) : Except String (Nat × List Member) := do
  let (start, members) ← readRoster j readMember Member.index
  unless members.all keyAdmitted do throw "invalid Action randomized key"
  return (start, members)

private def readKeyEntry (j : Json) : Except String (Nat × Hash32) := do
  exactFields j ["index", "key"]
  let index ← j.getObjValAs? Nat "index"
  let key ← readBytes j "key" 32
  return (index, Hash32.ofWireBytes32 key.val key.property)

private def abortName : SamplerAbort → String
  | .unavailable => "unavailable"
  | .transport => "transport"
  | .fillFailure => "fillFailure"
  | .drawCheck => "drawCheck"
  | .underread => "underread"
  | .overread => "overread"
  | .wrongCall => "wrongCall"

private def aggregateReply (r : Option SamplerReply) : Json :=
  let (verdict, count, abort) := match r with
    | none => (none, none, some "allocationSize")
    | some ⟨.ok b, count⟩ => (some b, count, none)
    | some ⟨.error e, count⟩ => (none, count, some (abortName e))
  Json.mkObj [("aggregate", toJson verdict), ("randomBytes", toJson count), ("abort", toJson abort)]

/-- Worker-internal JSONL endpoint. The monitored dispatcher owns freezing,
    entropy acquisition and accepted history. This entry point itself is not
    a public randomness service or a consensus publication endpoint. -/
public def evaluate (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "operation" with
  | "keys" =>
    exactFields j ["operation", "members"]
    let (_, roster) ← readRoster j readKeyEntry Prod.fst
    unless roster.all (fun (_, key) => admittedKey key) do throw "invalid Action randomized key"
    return Json.mkObj [("admitted", toJson true)]
  | "prefix" =>
    exactFields j ["operation", "members"]
    let (_, members) ← readMembers j
    return Json.mkObj [("prefix", toJson (encodingPrefixLength members))]
  | "individual" =>
    exactFields j ["operation", "members"]
    let (_, members) ← readMembers j
    return Json.mkObj [("individual", toJson (members.map Member.individual))]
  | "aggregate" =>
    exactFields j ["operation", "members", "allocation"] ["history"]
    let (start, members) ← readMembers j
    let history ← match j.getObjVal? "history" with
      | .ok value => decodeHex value
      | .error _ => pure ByteArray.empty
    unless history.size ≤ 16 * start do throw "history exceeds preceding group members"
    let some prior := decodeLocalHistory history | throw "invalid group draw history"
    let allocation ← decodeHex (← j.getObjVal? "allocation")
    return aggregateReply (evaluateLocalAllocation members prior allocation ⟨.available, .exact⟩)
  | _ => throw "unknown local operation"

private def errorReply (reason : String) : Json := Json.mkObj [("error", toJson reason)]

private def evaluateInvocation (j : Json) : Except String Json := do
  exactFields j ["invocation", "request"]
  let invocation ← j.getObjVal? "invocation"
  let request ← j.getObjVal? "request"
  let result := match evaluate request with
    | .ok response => response
    | .error e => errorReply e
  return Json.mkObj [("invocation", invocation), ("result", result)]

public def serve : IO Unit := do
  let reader ← Reader.ofStream (← IO.getStdin) (16 * 1024)
  let output ← IO.getStdout
  repeat
    let reply ← match ← reader.readFrame with
      | .ok none => break
      | .error e => pure (errorReply e)
      | .ok (some line) =>
        pure <| match Json.parse line >>= evaluateInvocation with
        | .ok response => response
        | .error e => errorReply e
    output.putStrLn reply.compress
    output.flush

end Zcash.Runtime.NU8SpendBatch
