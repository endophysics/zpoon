module

import Zcash.Runtime.Historical.NoteTree
import Zcash.Validation.Historical.NoteTreeValidation
import Zcash.Validation.Historical.MixedBlockProjectionExec
meta import Zcash.Runtime.Historical.NoteTree
meta import Zcash.Validation.Historical.NoteTreeValidation
meta import Zcash.Validation.Historical.MixedBlockProjectionExec

namespace Tests.NoteTreeComponent

open Lean Zcash.Types Zcash.Encoding.Fields Zcash.Pools.Orchard.NoteTree
open Zcash.Pools.Orchard.Statement (pallasQ)
open Zcash.Validation.Historical
open Zcash.Validation.Historical.NoteTreeOccurrences (Pool)
open Zcash.Runtime.Historical
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)

abbrev Backend := Zcash.Runtime.Historical.NoteTree.Backend

def toy (level : Fin h) (a b : Nat) : Nat :=
  if a = 0 ∧ b = 2 then 0 else (3 + 17 * (h - 1 - level.val) + 13 * a + 31 * b) % pallasQ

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
  if h > 3 then throw "model depth"
  let empty := Plan.eval toy (EmptyRoots.build () 2 h (Nat.le_refl h))
  let mut frontier : Frontier Nat h := none
  let mut observations := #[]
  for leaves in batches do
    let some next := Plan.eval toy (appendMany (fun _ => ()) frontier leaves) | throw "model capacity"
    let root := Plan.eval toy (next.root () empty)
    let position := next.map Tip.position
    let siblings := next.elim [] fun tip => (ommers tip.position tip).reverse
    observations := observations.push (Json.mkObj [
      ("count", toJson next.count), ("position", toJson position), ("root", .str (Hash32.displayHexNat root)),
      ("leaf", toJson (next.map leaf)), ("siblings", .arr (siblings.toArray.map fun (start, width, value) =>
        .arr #[toJson start, toJson width, toJson value]))])
    frontier := next
  return .arr observations

/-- Structural-only input: parse original bytes but do not evaluate any
identity, cryptographic verification or admission stage. -/
private def original (request : Json) (source : Json) : Except String Json := do
  let bytes ← decodeHex source
  let start ← request.getObjValAs? Nat "start"
  let limit ← request.getObjValAs? Nat "limit"
  let decoded ← (MixedBlockProjection.planExact ⟨bytes, start, limit⟩).mapError reprStr
  let rows (pool : Pool) (count : Nat) :=
    (NoteTreeOccurrences.fromBlockView pool count decoded.view).toArray.map fun entry =>
      Json.mkObj [("tx", toJson entry.transactionIndex), ("action", toJson entry.actionIndex),
        ("position", toJson entry.position), ("flags", toJson entry.flags.toNat),
        ("span", toJson [entry.cmxSpan.start, entry.cmxSpan.stop]),
        ("wire", .str (encodeHex (entry.cmxSpan.extract bytes))),
        ("value", .str entry.value.displayHex)]
  let orchard ← request.getObjValAs? Nat "orchardCount"
  let ironwood ← request.getObjValAs? Nat "ironwoodCount"
  return Json.mkObj [("orchard", .arr (rows .orchard orchard)), ("ironwood", .arr (rows .ironwood ironwood))]

private def decodeLeaf (raw : Json) : Except String Node := do
  let bytes ← decodeHex raw
  if bytes.size != 32 then throw "leaf width"
  let (value, _) ← (readLE 32 ⟨bytes, 0, bytes.size⟩).mapError fun _ => "leaf width"
  if h : value < pallasQ then return ⟨value, h⟩ else throw "leaf field"

private def native (backend : Backend) (trace : IO.Ref (Array Json)) (request : Json) : ExceptT String IO Json := do
  let parsed : Except String (Pool × TreeState × Frontier Node depth × List Node) := do
    let pool ← match ← request.getObjValAs? String "pool" with
      | "orchard" => pure Pool.orchard
      | "ironwood" => pure Pool.ironwood
      | _ => throw "unknown pool"
    let bytes ← decodeHex (← request.getObjVal? "parentFrontier")
    let frontier ← (Codec.decode bytes).mapError fun e => s!"parent bytes: {reprStr e}"
    let count ← request.getObjValAs? Nat "parentCount"
    if frontier.count != count then throw "parent count"
    let some root := Hash32.ofDisplayHex (← request.getObjValAs? String "parentRoot") | throw "parent root encoding"
    let leaves ← (← request.getObjValAs? (List Json) "leaves").mapM decodeLeaf
    if count + leaves.length > capacity depth then throw "capacity"
    return (pool, ⟨root, bytes, count⟩, frontier, leaves)
  let (pool, state, frontier, leaves) ← ExceptT.mk (pure parsed)
  let job ← ExceptT.mk ((·.mapError reprStr) <$> backend.allocateJob)
  -- These are supplied-state components, not accepted block or parent IDs.
  let context : NoteTreeStaged.Context := ⟨job, 1, 2, 3⟩
  let program : NoteTreeStaged.Program (Except NoteTreeValidation.Error TreeState) := do
    let empty ← NoteTreeValidation.emptyRoots
    NoteTreeValidation.buildPool empty ⟨pool, state, frontier, leaves⟩
  let result ← ExceptT.mk ((·.mapError reprStr) <$> NoteTreeStaged.run (backend.exchange (some trace)) context program)
  let tree ← ExceptT.mk (pure (result.mapError reprStr))
  return Json.mkObj [("count", toJson tree.leafCount), ("root", .str tree.root.displayHex),
    ("frontier", .str (encodeHex tree.frontier)),
    ("position", toJson (if tree.leafCount = 0 then none else some (tree.leafCount - 1)))]

private def serve (backend : Option Backend) : IO Unit := do
  let input ← Frames.Reader.ofStream (← IO.getStdin) (16 * 1024)
  let out ← IO.getStdout
  while true do
    let some line ← IO.ofExcept (← input.readFrame) | break
    let request ← IO.ofExcept (Json.parse line)
    let trace ← IO.mkRef #[]
    let result ← match backend with
      | none => pure (match request.getObjVal? "sourceHex" with
        | .ok source => original request source
        | .error _ => model request)
      | some backend => (native backend trace request).run
    let row := Json.mkObj <| [("trace", Json.arr (← trace.get))] ++ match result with
      | .ok value => [("result", value)]
      | .error error => [("error", .str error)]
    out.putStrLn row.compress
  out.flush

def run : List String → IO UInt32
  | [] => serve none *> pure 0
  | [provider] => do
    let backend ← Zcash.Runtime.Historical.NoteTree.Backend.create provider
    try serve (some backend) finally backend.stop
    return 0
  | _ => IO.eprintln "usage: historical_note_tree_component [NATIVE]" *> pure 2

end Tests.NoteTreeComponent

public def main : List String → IO UInt32 := Tests.NoteTreeComponent.run
