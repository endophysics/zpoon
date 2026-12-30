-- Run on retained original comparison sources; no Boundary is read.
import Zcash.Runtime.Ironwood.Transport

open Lean Zcash.Primitives.Ironwood Zcash.Validation.Historical.Ironwood

private def load (path pool : String) : IO Input := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let s ← IO.ofExcept (j.getObjValAs? Replay.Source "source")
  unless s.pool = pool do throw (IO.userError s!"expected {pool} source, got {s.pool}")
  let some input := s.input | throw (IO.userError s!"could not decode {pool} source")
  return input

private def verify (name : String) (input : Input) (expected : Local.Result) : IO Unit := do
  let actual := Local.check input
  unless actual = expected do
    throw (IO.userError s!"{name}: expected {repr expected}, got {repr actual}")
  IO.println s!"{name}: {repr actual}"

def main : List String → IO Unit
  | [orchardFile, ironwoodFile] => do
    let orchard ← load orchardFile "orchard"
    let ironwood ← load ironwoodFile "ironwood"
    unless orchard.actions.length > 1 ∧ ironwood.actions.length > 0 do
      throw (IO.userError "expected nonempty Ironwood and multi-Action Orchard")
    verify "original Orchard" orchard .accepted
    verify "original Ironwood" ironwood .accepted
    verify "fixed NU6.2 key is outside this route" { orchard with revision := .fixedPostNu62 } .unsupported
    verify "trailing proof byte" { ironwood with proof := ironwood.proof.push 0 } .invalid
    verify "truncated proof" { ironwood with proof := ironwood.proof.extract 0 (ironwood.proof.size - 1) } .invalid
    let zeroPoint : ByteArray := ⟨Array.replicate 32 0⟩
    verify "same-length identity proof point"
      { ironwood with proof := zeroPoint ++ ironwood.proof.extract 32 ironwood.proof.size } .invalid
    verify "reordered source Actions" { orchard with actions := orchard.actions.reverse } .invalid
  | _ => throw (IO.userError "supply original multi-Action Orchard and nonempty Ironwood comparison job paths")
