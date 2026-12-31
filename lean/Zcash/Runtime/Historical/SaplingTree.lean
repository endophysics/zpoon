module

public import Zcash.Runtime.Historical.NoteTree
public import Zcash.Pools.Sapling.NoteTree.Compression
public import Zcash.Validation.Historical.SaplingTreeStagedSpec
import Zcash.Encoding.Fields.Proofs

public section

namespace Zcash.Runtime.Historical.SaplingTree

open Lean Zcash.Encoding.Fields
open Zcash.Runtime.LegacyIdentity (decodeHex)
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

def requestWire (request : Request) : Except Error NoteTree.Wire.Query :=
  let ctx := request.context
  let call := request.call
  let phase : NoteTree.Wire.Phase := match call.role with
    | .empty => .empty
    | .parent _ => .parent
    | .append _ => .append
    | .next _ => .next
  if fits : ctx.job < NoteTree.Wire.jobBound ∧ call.role.position < NoteTree.Wire.wordBound then
    if round : request.round < NoteTree.Wire.wordBound then
      .ok {
        job := ⟨ctx.job, fits.1⟩, round := ⟨request.round, round⟩
        candidate := ctx.candidate, parent := ctx.parent, rawSha256 := ctx.rawSha256
        pool := .sapling, phase, position := ⟨call.role.position, fits.2⟩, level := call.level
        left := ⟨nodeBytes call.left, by simp [nodeBytes, appendLE_size]⟩
        right := ⟨nodeBytes call.right, by simp [nodeBytes, appendLE_size]⟩
        message := ⟨packedMessage call.level call.left call.right, by simp [packedMessage, appendLE_size]⟩ }
    else .error .roundLimit
  else .error .requestLimit

def requestJson (request : Request) : Except Error Json :=
  (requestWire request).map NoteTree.Wire.Query.json

def parseResult (value : Json) : Except Error Node := do
  let text ← value.getStr?.mapError fun _ => Error.malformedReply
  if text.utf8ByteSize != 64 || !text.all NoteTree.Wire.lowerHex then
    throw .malformedReply
  let bytes ← decodeHex value |>.mapError fun _ => Error.malformedReply
  let (word, _) ← (readLE 32 ⟨bytes, 0, bytes.size⟩).mapError fun _ => Error.malformedReply
  if h : word < Zcash.Pools.Sapling.Statement.jubjubQ then return ⟨word, h⟩
  else throw .malformedReply

/-- The shared framing and association check do not assert Pedersen truth. -/
def exchange (backend : NoteTree.Backend) (trace : Option (IO.Ref (Array Json)))
    (request : Request) : IO (Except Error (List Reply)) := do
  let result ← match requestWire request with
    | .error error => pure (.error error)
    | .ok query => do
      match ← backend.exchangeJson query with
      | .error error => pure (.error (transportError error))
      | .ok rows =>
        match ((NoteTree.replyValue rows).mapError transportError).bind parseResult with
        | .error error => pure (.error error)
        | .ok node =>
          NoteTree.recordTrace trace rows
          pure (.ok [⟨request, node⟩])
  if let .error _ := result then backend.retire
  return result

end Zcash.Runtime.Historical.SaplingTree
