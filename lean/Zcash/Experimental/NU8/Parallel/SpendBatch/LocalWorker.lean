module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.LocalExperiment
import Zcash.Runtime.Historical.Frames
import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Experimental.NU8.Parallel.SpendBatch.LocalExperiment
meta import Zcash.Runtime.Historical.Frames
meta import Zcash.Runtime.LegacyIdentity.Sha256

namespace Zcash.Experimental.NU8.Parallel.SpendBatch.LocalWorker

open Lean Zcash.Types Zcash.Primitives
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

public def keyAdmitted (m : Member) : Bool :=
  match Pallas.decodeBytes m.key.toWireBytes with
  | some (.affine ..) => true
  | _ => false

public theorem keyAdmitted_iff (m : Member) : keyAdmitted m = true ↔ m.ActionKeyAdmitted := by
  cases h : Pallas.decodeBytes m.key.toWireBytes with
  | none => simp [keyAdmitted, Member.ActionKeyAdmitted, h]
  | some vk => cases vk <;> simp [keyAdmitted, Member.ActionKeyAdmitted, h]

private def readMembers (j : Json) : Except String (Nat × List Member) := do
  let rows ← j.getObjValAs? (List Json) "members"
  unless 0 < rows.length && rows.length ≤ 16 do throw "expected 1–16 members"
  let members ← rows.mapM readMember
  let some first := members.head? | throw "expected 1–16 members"
  let start := first.index
  unless start + members.length ≤ 16 && members.map Member.index == List.range' start members.length do
    throw "member indices must form a source-ordered chunk within the 16-member group limit"
  unless members.all keyAdmitted do throw "invalid Action randomized key"
  return (start, members)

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

public def serve : IO Unit := do
  let reader ← Reader.ofStream (← IO.getStdin) (16 * 1024)
  let output ← IO.getStdout
  repeat
    let reply ← match ← reader.readFrame with
      | .ok none => break
      | .error e => pure (Json.mkObj [("error", toJson e)])
      | .ok (some line) =>
        pure <| match Json.parse line >>= evaluate with
        | .ok response => response
        | .error e => Json.mkObj [("error", toJson e)]
    output.putStrLn reply.compress
    output.flush

end Zcash.Experimental.NU8.Parallel.SpendBatch.LocalWorker

/-- Invoke from `lean/` with `lake --offline env lean --run
    Zcash/Experimental/NU8/Parallel/SpendBatch/LocalWorker.lean`. -/
public def main : IO Unit := Zcash.Experimental.NU8.Parallel.SpendBatch.LocalWorker.serve
