module

import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla
import Zcash.Validation.Historical.NoteTreeValidation
import Zcash.Runtime.LegacyIdentity.Sha256

namespace Tests.NU8ProtocolSinsemilla

open Lean Zcash.Validation.Historical Zcash.Pools.Orchard.NoteTree
open Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla
open Zcash.Primitives

private def ctx : NoteTreeStaged.Context := ⟨7, 1, 2, 3⟩

private def level : Zcash.Pools.Orchard.NoteTree.Level := ⟨2, by decide⟩

private def sameShape : NoteTreeStaged.Program (Node × Node) := do
  let left ← Plan.request (.append .orchard 3) level 4 5
  let right ← Plan.request (.append .ironwood 3) level 4 5
  return (left, right)

private def require (condition : Bool) (atCase : String) : IO Unit :=
  unless condition do throw (IO.userError atCase)

private abbrev Reply := Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)

private def expectError (label : String) (error : NoteTreeStaged.Error) (send : NoteTreeStaged.Request → Reply) : IO Unit := do
  let .error actual := NoteTreeStaged.run (m := Id) send ctx sameShape
    | throw (IO.userError label)
  require (decide (actual = error)) label

private def localExchange : NoteTreeStaged.Request → Reply := action (m := Id) (fun _ _ => ())

private def fromWrong (change : NoteTreeStaged.Request → NoteTreeStaged.Request)
    (req : NoteTreeStaged.Request) : Reply := localExchange (change req)

private def compression : IO Unit := do
  let expected := combine Sinsemilla.tree level 4 5
  let .ok (left,right) := NoteTreeStaged.run (m := Id) localExchange ctx sameShape
    | throw (IO.userError "original rounds refused")
  require (decide (left = expected ∧ right = expected)) "original rounds"
  expectError "different pool at equal-shaped round" .association
    (fromWrong fun req => {req with call := {req.call with role := .append .orchard 3}})
  expectError "echoed round 0 at equal-shaped round 1" .association
    (fromWrong fun req => {req with round := 0})
  expectError "foreign generation" .association
    (fromWrong fun req => {req with context := {req.context with job := 6}})
  expectError "wrong level" .association
    (fromWrong fun req => {req with call := {req.call with level := ⟨3, by decide⟩}})
  expectError "wrong order" .association
    (fromWrong fun req => {req with call := {req.call with left := req.call.right, right := req.call.left}})
  expectError "missing reply" .cardinality (fun _ => .ok [])
  expectError "surplus equal reply" .cardinality (fun req => (localExchange req).map fun replies => replies ++ replies)
  expectError "transport is not mathematical bottom" .transportFailure (fun _ => .error .transportFailure)
  let call : NoteTreeStaged.CompressionCall := ⟨.parent .orchard 3,level,4,5⟩
  let first : NoteTreeStaged.Request := ⟨ctx,0,call⟩
  let (_, stored) := Memo.empty.exchange first
  let next : NoteTreeStaged.Request := ⟨{ctx with job := 8},1,{call with role := .parent .ironwood 3}⟩
  let .ok [replayed] := (stored.exchange next).1 | throw (IO.userError "memoized compression refused")
  require (decide (replayed.echo = next ∧ replayed.result.getD exceptional = expected))
    "memo reused an owner or changed the value"
  let .ok (left,right) := NoteTreeStaged.run (m := Id) (fun req => .ok [⟨req,none⟩]) ctx sameShape
    | throw (IO.userError "mathematical bottom refused")
  require (decide (left = exceptional ∧ right = exceptional)) "Merkle fallback"
  let base := emptyOrchardState.current
  let empty := Plan.eval (combine Sinsemilla.tree) NoteTreeValidation.emptyRoots
  let seed : NoteTreeValidation.Input := ⟨.orchard,base,none,[2,3,4]⟩
  let build := fun input => NoteTreeStaged.run (m := Id) localExchange ctx (NoteTreeValidation.buildPool empty input)
  let .ok (.ok first) := build seed | throw (IO.userError "first append")
  let .ok frontier := Codec.decode first.frontier | throw (IO.userError "first frontier format")
  let next : NoteTreeValidation.Input := ⟨.orchard,first,frontier,[5,6]⟩
  let .ok (.ok child) := build next | throw (IO.userError "carry append")
  require (child.leafCount == 5 && child.root != first.root) "carry failed to extend"
  let .ok (.ok unchanged) := build {next with leaves := []} | throw (IO.userError "empty append refused")
  require (decide (unchanged = first)) "empty append changed bytes"
  let foreign : NoteTreeValidation.Input := {next with parent := {first with root := base.root}}
  let .ok (.error (.parentRoot .orchard)) := build foreign
    | throw (IO.userError "wrong retained root masked by frontier")
  let foreign : NoteTreeValidation.Input := {next with frontier := none}
  let .ok (.error (.parentRoot .orchard)) := build foreign
    | throw (IO.userError "wrong frontier masked by stored root")
  IO.println "Action association, cardinality, bottom, empty append, carry and retained-root controls passed"

private def rolePair (row : Json) : Except String Bool := do
  let key ← Zcash.Runtime.LegacyIdentity.decodeHex (← row.getObjVal? "key")
  let msg ← Zcash.Runtime.LegacyIdentity.decodeHex (← row.getObjVal? "message")
  let sig ← Zcash.Runtime.LegacyIdentity.decodeHex (← row.getObjVal? "signature")
  let role ← row.getObjValAs? String "role"
  match role with
  | "actionSignature" => return RedPallas.verify .spendAuth key msg sig && !(RedPallas.verify .binding key msg sig)
  | "binding" => return RedPallas.verify .binding key msg sig && !(RedPallas.verify .spendAuth key msg sig)
  | _ => throw "unknown role"

/-- Cross-apply the two roles to a genuine recorded positive; do not generate
new signatures or replace the accepted site's message or key. -/
private def roles : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let rows ← IO.ofExcept (Json.parse input >>= Json.getArr?)
  require (rows.any ((· == .ok "actionSignature") ∘ (·.getObjValAs? String "role")) &&
    rows.any ((· == .ok "binding") ∘ (·.getObjValAs? String "role"))) "both original roles required"
  for row in rows do
    let separated ← IO.ofExcept (rolePair row)
    require separated "wrong role did not change validity"
  IO.println s!"Role substitution separated {rows.size} original invocations"

end Tests.NU8ProtocolSinsemilla

public def main : List String → IO Unit
  | [] => Tests.NU8ProtocolSinsemilla.compression
  | ["roles"] => Tests.NU8ProtocolSinsemilla.roles
  | _ => throw (IO.userError "expected no options or roles")
