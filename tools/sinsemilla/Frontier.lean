import Zcash.Validation.Historical.ConcreteSinsemilla
import Zcash.Runtime.Historical.NoteTree

open Lean Zcash.Pools.Orchard.NoteTree Zcash.Validation.Historical
open Zcash.Validation.Historical.NoteTreeOccurrences (Pool)
open Zcash.Validation.Historical.NoteTreeStaged
open Zcash.Runtime.LegacyIdentity (encodeHex)
open Zcash.Primitives.Sinsemilla (tree)

private def ctx : Context := ⟨7, 1, 2, 3⟩

private def controls : IO Unit := do
  let call : CompressionCall := ⟨.parent .orchard 0, ⟨0, by decide⟩, uncommitted, uncommitted⟩
  let .ok req := checkRequest ctx 3 call | throw (IO.userError "request")
  let .ok [reply] := ConcreteSinsemilla.exchange req | throw (IO.userError "exchange")
  let .ok value := checkReply req [reply] | throw (IO.userError "reply")
  unless value == combine tree call.level call.left call.right do throw (IO.userError "positive")
  for other in [{ req with round := 4 }, { req with context.rawSha256 := 4 },
      { req with call.role := .parent .ironwood 0 }, { req with call.role := .parent .orchard 1 }] do
    let .error .association := checkReply req [{ reply with echo := other }]
      | throw (IO.userError "association")
  for replies in [[], [reply, reply]] do
    let .error .cardinality := checkReply req replies | throw (IO.userError "cardinality")
  for issued in [checkRequest {ctx with job := 2 ^ 64} 3 call, checkRequest ctx (2 ^ 32) call,
      checkRequest ctx 3 {call with role := .append .orchard (capacity depth)}] do
    let .error .requestLimit := issued | throw (IO.userError "bounds")
  let .ok last := checkRequest {ctx with job := 2 ^ 64 - 1} (2 ^ 32 - 1)
    {call with role := .append .orchard (capacity depth - 1)} | throw (IO.userError "included endpoints")
  let .ok zero := checkReply last [⟨last, none⟩] | throw (IO.userError "exception")
  unless zero == exceptional do throw (IO.userError "exceptional leaf")
  let p : Program Node := Plan.request call.role call.level call.left call.right
  let .error .transportFailure := run (m := Id) (fun _ => .error .transportFailure) ctx p
    | throw (IO.userError "transport")
  let .ok recovered := run (m := Id) ConcreteSinsemilla.exchange ctx p | throw (IO.userError "retry")
  unless recovered == value do throw (IO.userError "recovery")

private def observe (pool : Pool) (parent : TreeState) (batch : List Nat) : IO TreeState := do
  let .ok frontier := Codec.decode parent.frontier | throw (IO.userError "frontier")
  let leaves ← batch.mapM fun n => if h : n < Zcash.Pools.Orchard.Statement.pallasQ then
      pure (⟨n, h⟩ : Node) else throw (IO.userError "field")
  let p : Program (Except NoteTreeValidation.Error TreeState) := do
    let empty ← NoteTreeValidation.emptyRoots
    NoteTreeValidation.buildPool empty ⟨pool, parent, frontier, leaves⟩
  let .ok (.ok state) := run (m := Id) ConcreteSinsemilla.exchange ctx p | throw (IO.userError "staged")
  let .ok expected := Plan.eval (combine tree) p | throw (IO.userError "pure")
  unless state == expected do throw (IO.userError "pure/staged")
  let name := match pool with | .orchard => "orchard" | .ironwood => "ironwood"
  IO.println <| Json.compress <| Json.mkObj [("pool", toJson name), ("batch", toJson batch),
    ("frontier", toJson (encodeHex state.frontier)), ("count", toJson state.leafCount),
    ("root", toJson state.root.displayHex)]
  return state

def main : IO Unit := do
  controls
  for pool in [Pool.orchard, Pool.ironwood] do
    let mut parent := emptyOrchardState.current
    let a := match pool with | .orchard => 11 | .ironwood => 17
    for batch in [[], [a], [7], [a], [a], [], [23, 7, a], [31], [a], []] do
      parent ← observe pool parent batch
