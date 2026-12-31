-- Component checks on exact proof and row captures. These do not validate blocks or signatures.
import Lean.Data.Json
import Ironwood.Snark.Fixtures.Shared.Hex
import Zcash.Primitives.Ironwood
import Zcash.Primitives.Pallas.Decode

open Lean Zcash.Snark Zcash.Primitives.Ironwood Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Historical (CircuitRevision)
open Zcash.Primitives.Pallas (decodeBytes decodeField)

private structure Action where
  cv : String
  rk : String
  nullifier : String
  cmx : String
  instanceRows : List String
  deriving FromJson

private structure Case where
  label : String
  revision : String
  pool : String
  anchor : String
  flags : Nat
  proof : String
  actions : List Action
  deriving FromJson

private def bytes (s : String) : Option ByteArray :=
  (hexDecode? s).map fun bs => ⟨bs.toArray⟩

private def Case.input (v : Case) : Option Input := do
  let r ← match v.revision with
    | "insecurePreNu62" => some CircuitRevision.insecurePreNu62
    | "fixedPostNu62" => some CircuitRevision.fixedPostNu62
    | "postNu63" => some CircuitRevision.postNu63
    | _ => none
  let anchor ← decodeField (← bytes v.anchor)
  let cross ← match r, v.pool with
    | .postNu63, "orchard" => some (some true)
    | .postNu63, "ironwood" => some (some (!v.flags.testBit 2))
    | .insecurePreNu62, "orchard" | .fixedPostNu62, "orchard" => some none
    | _, _ => none
  let actions ← v.actions.mapM fun a => do
    let cv ← decodeBytes (← bytes a.cv)
    let rk ← decodeBytes (← bytes a.rk)
    let nf ← decodeField (← bytes a.nullifier)
    let cmx ← decodeField (← bytes a.cmx)
    return ⟨anchor, cv, nf, rk, cmx, v.flags.testBit 0, v.flags.testBit 1, cross⟩
  return ⟨r, actions, ← bytes v.proof⟩

private def requireCase (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError label)

private def run (v : Case) : IO Unit := do
  let some b := v.input | throw (IO.userError s!"{v.label}: malformed source")
  let n := b.actions.length
  let k := Selected.parameters b.revision
  let original := b.proof.data.toList
  let padded := { b with proof := b.proof.push 0 }
  let shortened := { b with proof := b.proof.extract 0 (b.proof.size - 1) }
  let names := List.ofFn fun p : Fin n =>
    (b.columns k p).map (·.map (fun x => (scalarRepr x).toList))
  let observed := v.actions.mapM (fun a => a.instanceRows.mapM hexDecode? |>.map (· :: []))
  requireCase (v.label ++ ": logical inputs differ from native observation") (observed == some names)
  requireCase (v.label ++ ": genuine original proof rejected") (Selected.check b)
  requireCase (v.label ++ ": genuine proof rejected with SDK columns")
    (k.checkWith (Selected.reader b.revision) n (Selected.sdkColumns b) original)
  let permitsSuffix := b.revision == .insecurePreNu62
  requireCase (v.label ++ ": wrong treatment of remaining byte") (Selected.check padded == permitsSuffix)
  requireCase (v.label ++ ": accepted truncated payload") (!Selected.check shortened)
  let wrongKey := Selected.parameters
    (if permitsSuffix then .fixedPostNu62 else .insecurePreNu62)
  if b.revision != .postNu63 then
    requireCase (v.label ++ ": genuine earlier input accepted under the other earlier key")
      (!wrongKey.checkWith .exact n (b.columns wrongKey) original)
  IO.println s!"{v.label}: {v.revision}, {n} Action(s), original and SDK columns accepted, one-byte-short rejected, suffix accepted={permitsSuffix}"

def main : List String → IO Unit
  | [file] => do
    let input ← IO.FS.readFile file
    let cases ← IO.ofExcept (Json.parse input >>= fromJson? (α := List Case))
    for entry in cases do run entry
  | _ => throw (IO.userError "supply the JSON array of retained component inputs")
