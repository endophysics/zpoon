module

import Lean.Data.Json
import Zcash.Primitives.Sinsemilla.Concrete
meta import Zcash.Primitives.Sinsemilla.Concrete

namespace SinsemillaRepresentatives

open Lean Zcash.Pools.Orchard.Statement
open Zcash.Primitives.Sinsemilla Zcash.Primitives.Pallas.Generators

private def le32 (n : Nat) : String := String.ofList <| (List.range 32).flatMap fun i =>
  let digits := "0123456789abcdef".toList.toArray
  let byte := n / 256^i % 256
  [digits[byte / 16]!, digits[byte % 16]!]

private def pointOut (p : Option Point) : Json :=
  toJson (p.map fun point => le32 point.representation.toNat)

-- Only the supported Sinsemilla fields are exercised by these statement calls.
private def action : Primitives := specialize {
  groupHash := fun _ _ => .identity
  sinsemillaCommit := fun _ _ _ => none
  sinsemillaHashToPoint := fun _ _ => none
  poseidon := fun _ _ => 0
}

private def randomizers : List ScalarBits :=
  [⟨pallasR, by decide⟩, ⟨pallasR + 1, by decide⟩, ⟨2^255 - 1, by decide⟩]

private def run : IO Unit := do
  let gd := merkleQ
  let pk := noteCommitR
  let value : UInt64 := 0x0102030405060708
  let rho : BaseField := 23
  let psi : BaseField := 42
  let message := noteCommitInput gd pk value rho psi
  let rows ← randomizers.mapM fun raw => do
    let reduced : Scalar := ⟨raw.val % pallasR, Nat.mod_lt _ (by decide)⟩
    let .ok comparison := commit Commitment.note.label reduced message
      | throw (IO.userError "reduced NoteCommit was not admitted")
    return Json.mkObj [
      ("raw_r", toJson (le32 raw.val)), ("reduced_r", toJson (le32 reduced.val)),
      ("raw_point", pointOut (action.noteCommit raw gd pk value rho psi)),
      ("reduced_point", pointOut comparison)]
  let level := 3
  let left : ScalarBits := ⟨pallasQ, by decide⟩
  let reducedLeft : ScalarBits := 0
  let right : ScalarBits := 7
  IO.println (Json.mkObj [
    ("note", Json.mkObj [
      ("raw_origin", toJson "specialize/Primitives.noteCommit (raw ScalarBits)"),
      ("comparison_origin", toJson "Sinsemilla.commit (reduced Scalar)"),
      ("gd", toJson (le32 gd.representation.toNat)), ("pk", toJson (le32 pk.representation.toNat)),
      ("value", toJson (toString value.toNat)), ("rho", toJson (le32 rho.val)),
      ("psi", toJson (le32 psi.val)), ("randomizers", toJson rows)]),
    ("merkle", Json.mkObj [
      ("raw_origin", toJson "specialize/Primitives.merkleCRH (raw left bits)"),
      ("comparison_origin", toJson "specialize/Primitives.merkleCRH (reduced left bits)"),
      ("level", toJson level), ("raw_left", toJson (le32 left.val)),
      ("reduced_left", toJson (le32 reducedLeft.val)), ("right", toJson (le32 right.val)),
      ("raw_root", toJson (le32 (action.merkleCRH level left right).val)),
      ("reduced_root", toJson (le32 (action.merkleCRH level reducedLeft right).val))])]).compress

end SinsemillaRepresentatives

public def main : IO Unit := SinsemillaRepresentatives.run
