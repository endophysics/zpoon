module

import Zcash.Pools.Orchard.Recovery.CommitmentProofs
meta import Zcash.Pools.Orchard.Recovery.Commitment

open Zcash.Pools.Orchard
open Zcash.Pools.Orchard.Recovery Zcash.Primitives.Pallas

example (p : Primitives) (op : Operation) (valid : op.Valid) {answer : Option ByteArray}
    (owned : commitmentAnswer op = some answer) :
    op.eval (keyPrimitives (commitmentPrimitives p)) = answer :=
  commitmentAnswer_eval p op valid owned

public def main : IO Unit := do
  let d := ByteArray.mk #[0, 0x80, 0, 1, 0xff, 5, 6, 7, 8, 9, 10]
  let some gd := diversifyBytes d | throw (IO.userError "binary diversifier refused")
  let some zeroGd := diversifyBytes (zeros 11) | throw (IO.userError "zero diversifier refused")
  unless gd.size == 32 && zeroGd.size == 32 && gd != zeroGd &&
      (decodeBytes gd).isSome && commitmentAnswer (.Gd d) == some (some gd) do
    throw (IO.userError "DiversifyHash response or representation mismatch")
  let some point := decodeBytes gd | throw (IO.userError "compressed DiversifyHash output")
  let pkd := group.neg spendBase
  let r : Statement.Scalar := 0
  let rho : Statement.BaseField := 1
  let psi : Statement.BaseField := 2
  let amount : UInt64 := 0xffffffffffffffff
  let op := Operation.Commit (zeros 32) gd (encode pkd) (le 8 amount.toNat) (le 32 rho.val) (le 32 psi.val)
  let some cmx := noteCommit r point pkd amount rho psi | throw (IO.userError "typed NoteCommit bottom")
  unless cmx.size == 32 && commitmentAnswer op == some (some cmx) do
    throw (IO.userError "raw and typed NoteCommit disagree")
  unless commitmentAnswer (.Commit (le 32 scalarModulus) gd (encode pkd) (le 8 amount.toNat)
      (le 32 rho.val) (le 32 psi.val)) == some none && commitmentAnswer (.Pkd gd) == none do
    throw (IO.userError "owned refusal and unowned operation conflated")
  IO.println "Ironwood recovery commitment client: ok"
