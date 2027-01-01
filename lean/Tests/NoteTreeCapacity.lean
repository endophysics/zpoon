module

import Zcash.Runtime.Historical.NoteTreeCapacity
meta import Zcash.Runtime.Historical.NoteTreeCapacity

namespace Tests.NoteTreeCapacity

open Zcash.Runtime.Historical Zcash.Runtime.Historical.NoteTree
open Zcash.Validation.Historical

example {context round call request}
    (checked : NoteTreeStaged.checkRequest context round call = .ok request) :
    ∃ query, requestWire request = .ok query ∧ CanonicalSingletonFits query :=
  action_frame_capacity checked

example {context round call request}
    (checked : SaplingTreeStaged.checkRequest context round call = .ok request) :
    ∃ query, SaplingTree.requestWire request = .ok query ∧ CanonicalSingletonFits query :=
  sapling_frame_capacity checked

private def fullWidthRequest (round : Nat) : NoteTreeStaged.Request :=
  ⟨⟨2 ^ 64 - 1, BitVec.ofNat 256 (2 ^ 256 - 1), BitVec.ofNat 256 (2 ^ 256 - 2),
      BitVec.ofNat 256 (2 ^ 256 - 3)⟩, round,
    ⟨.parent .ironwood (2 ^ 32 - 1), ⟨31, by decide⟩,
      Zcash.Pools.Orchard.NoteTree.uncommitted, Zcash.Pools.Orchard.NoteTree.uncommitted⟩⟩

private def input (text : String) : IO Frames.Reader := do
  let buffer ← IO.mkRef ({data := text.toUTF8} : IO.FS.Stream.Buffer)
  Frames.Reader.ofStream (IO.FS.Stream.ofBuffer buffer) (maxFrameBytes - 1)

private def checkCapacity : IO Unit := do
  let queries ← IO.ofExcept <| ((List.range Wire.maxBatch).mapM fun i =>
    requestWire (fullWidthRequest (2 ^ 32 - 1 - i))).mapError reprStr
  let some query := queries.head? | throw (IO.userError "empty tree batch")
  let result : Wire.Result := some query.left
  let rows := queries.map fun q => (q, result)
  let request := Wire.requestLine queries
  let full := Wire.replyLine rows
  let singleton := Wire.replyBody [(query, result)]
  unless request.utf8ByteSize == 10850 && full.utf8ByteSize == 12258 do
    throw (IO.userError "maximum tree frame changed")
  let reader ← input (full ++ singleton)
  let got ← reader.readFrame
  unless got.toOption == some (some (Wire.replyBody rows)) do
    throw (IO.userError "maximum tree reply was not read exactly, including its LF")
  unless !(← reader.readFrame).isOk do
    throw (IO.userError "unterminated tree reply was accepted")
  -- A fresh reader receives the next owned reply; the previous truncated
  -- body cannot satisfy this exchange or consume any part of the new one.
  let healthy ← input (Wire.replyLine [(query, result)])
  let accepted ← exchangeCore (pure (some query.job.val)) (fun line => do
    unless line == Wire.requestLine [query] do throw (IO.userError "wrong tree request on the wire")
    match ← healthy.readFrame with
    | .ok (some body) => pure (.ok body)
    | _ => pure (.error .transportFailure)) query
  match accepted with
  | .ok #[row] =>
    unless row.getObjValD "request" == query.json && row.getObjValD "result" == Wire.resultJson result do
      throw (IO.userError "tree response lost its request or result")
  | _ => throw (IO.userError "healthy tree command failed")

private def checkLastJob : IO Unit := do
  let note ← Backend.create ""
  let sapling ← Backend.createSapling ""
  let last := Wire.jobBound - 1
  note.nextJob.set last
  sapling.nextJob.set last
  for tree in [note, sapling] do
    let issued ← tree.allocateJob
    unless issued.toOption == some last && (← tree.activeJob.get) == some last do
      throw (IO.userError "the final tree identifier was not allocated and activated")
  for tree in [note, sapling] do
    match ← tree.allocateJob with
    | .error .requestLimit =>
      unless (← tree.nextJob.get) == Wire.jobBound && (← tree.activeJob.get).isNone do
        throw (IO.userError "tree exhaustion changed the clock or kept its last job active")
    | _ => throw (IO.userError "tree allocation did not refuse after the final identifier")

#eval checkLastJob
#eval checkCapacity

end Tests.NoteTreeCapacity
