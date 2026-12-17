module

import Zcash.Validation.Historical.MixedBlockProjectionExec
import Zcash.Validation.Historical.SaplingTreeOccurrences
import Zcash.Pools.Orchard.NoteTree.Exec
import Zcash.Pools.Sapling.Statement.Spec
import Zcash.Runtime.Historical.Frames
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Runtime.Historical.SaplingTree
import Zcash.Runtime.Historical.SaplingTreePureReplay
import Zcash.Validation.Historical.SaplingTreeValidation
meta import Zcash.Validation.Historical.MixedBlockProjectionExec
meta import Zcash.Validation.Historical.SaplingTreeOccurrences
meta import Zcash.Pools.Orchard.NoteTree.Exec
meta import Zcash.Pools.Sapling.Statement.Spec
meta import Zcash.Runtime.Historical.Frames
meta import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Runtime.Historical.SaplingTree
meta import Zcash.Runtime.Historical.SaplingTreePureReplay
meta import Zcash.Validation.Historical.SaplingTreeValidation

namespace Tests.SaplingTreeComponent

open Lean Zcash.Types Zcash.Pools.Orchard.NoteTree
open Zcash.Pools.Sapling.Statement (jubjubQ)
open Zcash.Validation.Historical
open Zcash.Runtime.Historical
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)

def toy (level : Fin h) (a b : Nat) : Nat :=
  (3 + 17 * level.val + 13 * a + 31 * b) % jubjubQ

private def leaf : Tip Nat h → Nat
  | .leaf n => n
  | .left child | .right _ child => leaf child

private def ommers (position : Nat) : {h : Nat} → Tip Nat h → List (Nat × Nat × Nat)
  | 0, .leaf _ => []
  | _ + 1, .left child => ommers position child
  | h + 1, .right earlier child =>
    let width := capacity h
    ((position / width - 1) * width, width, earlier) :: ommers position child

private def model (request : Json) : Except String Json := do
  let h ← request.getObjValAs? Nat "depth"
  let batches ← request.getObjValAs? (List (List Nat)) "batches"
  if h = 0 || h > 3 then throw "model depth"
  let empty := Plan.eval toy (EmptyRoots.build () 1 h (Nat.le_refl h))
  let mut frontier : Frontier Nat h := none
  let mut observations := #[]
  for leaves in batches do
    let some next := Plan.eval toy (appendMany (fun _ => ()) frontier leaves) | throw "model capacity"
    let root := Plan.eval toy (next.root () empty)
    let siblings := next.elim [] fun tip => (ommers tip.position tip).reverse
    observations := observations.push (Json.mkObj [
      ("count", toJson next.count), ("position", toJson (next.map Tip.position)),
      ("root", .str (Hash32.displayHexNat root)), ("leaf", toJson (next.map leaf)),
      ("siblings", .arr (siblings.toArray.map fun (start, width, value) =>
        .arr #[toJson start, toJson width, toJson value]))])
    frontier := next
  return .arr observations

/-- Parse original block bytes only; this is not block admission. -/
private def original (request source : Json) : Except String Json := do
  let bytes ← decodeHex source
  let start ← request.getObjValAs? Nat "start"
  let limit ← request.getObjValAs? Nat "limit"
  let parent ← request.getObjValAs? Nat "parentCount"
  let decoded ← (MixedBlockProjection.planExact ⟨bytes, start, limit⟩).mapError reprStr
  let rows := (SaplingTreeOccurrences.fromBlockView parent decoded.view).toArray.map fun entry =>
    Json.mkObj [("tx", toJson entry.transactionIndex), ("format", toJson entry.format),
      ("output", toJson entry.outputIndex), ("position", toJson entry.position),
      ("span", toJson [entry.cmuSpan.start, entry.cmuSpan.stop]),
      ("wire", .str (encodeHex (entry.cmuSpan.extract bytes))), ("value", .str entry.value.displayHex)]
  return .arr rows

private def codec (source : Json) : Except String Json := do
  let bytes ← decodeHex source
  let showResult (result : Except Zcash.Pools.Sapling.NoteTree.Codec.Error
      (Frontier Zcash.Pools.Sapling.NoteTree.Node 32)) : Json :=
    match result with
    | .error _ => .null
    | .ok frontier => Json.mkObj [("count", toJson frontier.count),
        ("frontier", .str (encodeHex (Zcash.Pools.Sapling.NoteTree.Codec.encode frontier)))]
  return Json.mkObj [("read", showResult (Zcash.Pools.Sapling.NoteTree.Codec.read bytes)),
    ("decode", showResult (Zcash.Pools.Sapling.NoteTree.Codec.decode bytes))]

private def boundary (request : Json) : Except String Json := do
  let job ← request.getObjValAs? Nat "job"
  let round ← request.getObjValAs? Nat "round"
  let position ← request.getObjValAs? Nat "position"
  let context : SaplingTreeStaged.Context := ⟨job, 1, 2, 3⟩
  let call : SaplingTreeStaged.CompressionCall :=
    ⟨.append position, ⟨0, by decide⟩, Zcash.Pools.Sapling.NoteTree.uncommitted,
      Zcash.Pools.Sapling.NoteTree.uncommitted⟩
  return toJson ((SaplingTreeStaged.checkRequest context round call).isOk)

private abbrev SaplingNode := Zcash.Pools.Sapling.NoteTree.Node
private abbrev Backend := Zcash.Runtime.Historical.NoteTree.Backend

private def decodeLeaf (raw : Json) : Except String SaplingNode := do
  let bytes ← decodeHex raw
  if bytes.size != 32 then throw "leaf width"
  let (value, _) ← (Zcash.Encoding.Fields.readLE 32 ⟨bytes, 0, bytes.size⟩).mapError fun _ => "leaf width"
  if h : value < jubjubQ then return ⟨value, h⟩ else throw "leaf field"

private def treeJson (tree : TreeState) : Json :=
  Json.mkObj [("count", toJson tree.leafCount), ("root", .str tree.root.displayHex),
    ("frontier", .str (encodeHex tree.frontier)),
    ("position", toJson (if tree.leafCount = 0 then none else some (tree.leafCount - 1)))]

private def native (backend : Backend) (trace : IO.Ref (Array Json))
    (request : Json) : ExceptT String IO Json := do
  let parsed : Except String SaplingTreeValidation.Input := do
    let bytes ← decodeHex (← request.getObjVal? "parentFrontier")
    let frontier ← (Zcash.Pools.Sapling.NoteTree.Codec.decode bytes).mapError fun e => s!"parent bytes: {reprStr e}"
    let count ← request.getObjValAs? Nat "parentCount"
    if frontier.count != count then throw "parent count"
    let some root := Hash32.ofDisplayHex (← request.getObjValAs? String "parentRoot") | throw "parent root encoding"
    let some initial := Hash32.ofDisplayHex (← request.getObjValAs? String "initialRoot") | throw "initial root encoding"
    let leaves ← (← request.getObjValAs? (List Json) "leaves").mapM decodeLeaf
    if count + leaves.length > capacity 32 then throw "capacity"
    return ⟨⟨root, bytes, count⟩, frontier, leaves, initial⟩
  let input ← ExceptT.mk (pure parsed)
  let job ← ExceptT.mk ((·.mapError reprStr) <$> backend.allocateJob)
  let context : SaplingTreeStaged.Context := ⟨job, 1, 2, 3⟩
  let recorder ← SaplingTreePureReplay.create
  let exchange (request : SaplingTreeStaged.Request) := do
    let result ← Zcash.Runtime.Historical.SaplingTree.exchange backend (some trace) request
    if let .ok replies := result then SaplingTreePureReplay.recordSapling recorder request replies
    return result
  let program := SaplingTreeValidation.build input
  let staged ← ExceptT.mk ((·.mapError reprStr) <$> SaplingTreeStaged.run exchange context program)
  let pedersen ← ExceptT.mk (SaplingTreePureReplay.interpretation recorder)
  let pureResult := Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen) program
  match pureResult, staged with
  | .ok a, .ok b => unless a == b do throw "pure/staged disagreement"
  | .error a, .error b => unless reprStr a == reprStr b do throw "pure/staged disagreement"
  | _, _ => throw "pure/staged disagreement"
  let tree ← ExceptT.mk (pure (staged.mapError reprStr))
  return treeJson tree

private def serve (backend : Option Backend) : IO Unit := do
  let input ← Frames.Reader.ofStream (← IO.getStdin) (16 * 1024 * 1024)
  let out ← IO.getStdout
  while true do
    let some line ← IO.ofExcept (← input.readFrame) | break
    let request ← IO.ofExcept (Json.parse line)
    let trace ← IO.mkRef #[]
    let result ← match backend with
      | none => pure (match request.getObjVal? "sourceHex" with
        | .ok source => original request source
        | .error _ => match request.getObjVal? "codecHex" with
          | .ok source => codec source
          | .error _ => match request.getObjVal? "boundary" with
            | .ok source => boundary source
            | .error _ => model request)
      | some backend => (native backend trace request).run
    let row := Json.mkObj <| [("trace", Json.arr (← trace.get))] ++ match result with
      | .ok value => [("result", value)]
      | .error error => [("error", .str error)]
    out.putStrLn row.compress
  out.flush

def main : List String → IO UInt32
  | [] => serve none *> pure 0
  | [provider] => do
    let backend ← Zcash.Runtime.Historical.NoteTree.Backend.createSapling provider
    try serve (some backend) finally backend.stop
    return 0
  | _ => IO.eprintln "usage: historical_sapling_tree_component [NATIVE]" *> pure 2

end Tests.SaplingTreeComponent

public def main : List String → IO UInt32 := Tests.SaplingTreeComponent.main
