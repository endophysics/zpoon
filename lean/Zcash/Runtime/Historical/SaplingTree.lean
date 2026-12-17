module

public import Zcash.Runtime.Historical.NoteTree
public import Zcash.Pools.Sapling.NoteTree.Compression
public import Zcash.Validation.Historical.SaplingTreeStagedSpec

public section

namespace Zcash.Runtime.Historical.SaplingTree

open Lean Zcash.Encoding.Fields
open Zcash.Runtime.LegacyIdentity (encodeHex decodeHex)
open Zcash.Validation.Historical.SaplingTreeStaged
open Zcash.Pools.Sapling.NoteTree

private def transportError : Zcash.Validation.Historical.NoteTreeStaged.Error → Error
  | .requestLimit => .requestLimit
  | .roundLimit => .roundLimit
  | .malformedReply => .malformedReply
  | .association => .association
  | .cardinality => .cardinality
  | .transportFailure => .transportFailure
  | .nativeRefusal => .nativeRefusal

private def requestJson (request : Request) : Except Error Json := do
  let ctx := request.context
  let call := request.call
  let (phase, position) := match call.role with
    | .empty => ("empty", 0)
    | .parent pos => ("parent", pos)
    | .append pos => ("append", pos)
    | .next pos => ("next", pos)
  if ctx.job ≥ 2 ^ 64 || position ≥ 2 ^ 32 then throw .requestLimit
  if request.round ≥ 2 ^ 32 then throw .roundLimit
  return Json.mkObj [
    ("job", toJson ctx.job), ("round", toJson request.round),
    ("candidate", .str ctx.candidate.displayHex), ("parent", .str ctx.parent.displayHex),
    ("rawSha256", .str ctx.rawSha256.displayHex), ("pool", .str "sapling"),
    ("phase", .str phase), ("position", toJson position), ("level", toJson call.level.val),
    ("left", .str (encodeHex (nodeBytes call.left))), ("right", .str (encodeHex (nodeBytes call.right))),
    ("domain", .str domain), ("message", .str (encodeHex (packedMessage call.level call.left call.right)))]

private def parseResult (rows : Array Json) : Except Error Node := do
  let value ← rows[0]!.getObjVal? "result" |>.mapError fun _ => Error.malformedReply
  let text ← value.getStr?.mapError fun _ => Error.malformedReply
  if text.utf8ByteSize != 64 || !text.toList.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) then
    throw .malformedReply
  let bytes ← decodeHex value |>.mapError fun _ => Error.malformedReply
  let (word, _) ← (readLE 32 ⟨bytes, 0, bytes.size⟩).mapError fun _ => Error.malformedReply
  if h : word < Zcash.Pools.Sapling.Statement.jubjubQ then return ⟨word, h⟩
  else throw .malformedReply

/-- The shared framing and association check do not assert Pedersen truth. -/
def exchange (backend : NoteTree.Backend) (trace : Option (IO.Ref (Array Json)))
    (request : Request) : IO (Except Error (List Reply)) := do
  let action : ExceptT Error IO (List Reply) := do
    let expected ← ExceptT.mk (pure (requestJson request))
    let rows ← ExceptT.mk ((backend.exchangeJson request.context.job expected).map (·.mapError transportError))
    let result ← ExceptT.mk (pure (parseResult rows))
    if let some trace := trace then
      trace.modify (·.push (Json.mkObj [("request", expected), ("replies", .arr rows)]))
    return [⟨request, result⟩]
  let result ← action.run
  if let .error _ := result then backend.retire
  return result

end Zcash.Runtime.Historical.SaplingTree
