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
  -- Byte vectors computed with the pinned pasta_curves 0.6.1 SDK.
  unless gd == le 32 0xb78a57a50db28b9938e30de0052c0d19d1b7d530c3bf5d8d6cfb35b8984b5f03 &&
      zeroGd == le 32 0x9fddc8e4c3ce14f5158e2676f3150d6965f8c409dabda34eca297a04b2d07e1d &&
      commitmentAnswer (.Gd d) == some (some gd) do
    throw (IO.userError "DiversifyHash response or representation mismatch")
  let some point := decodeBytes gd | throw (IO.userError "compressed DiversifyHash output")
  let pkdBytes := le 32 0x18423bfb6954a83f1024b8486a92a59493bb0ce826351ea21196e347df5cddba
  let some pkd := decodeBytes pkdBytes | throw (IO.userError "compressed SDK recipient")
  let r : Statement.Scalar := ⟨scalarModulus - 1, by decide⟩
  let rho : Statement.BaseField := ⟨baseModulus - 1, by decide⟩
  let psi : Statement.BaseField := 13
  let amount : UInt64 := 0xffffffffffffffff
  let op := Operation.Commit (le 32 r.val) gd pkdBytes (le 8 amount.toNat) (le 32 rho.val) (le 32 psi.val)
  let some cmx := noteCommit r point pkd amount rho psi | throw (IO.userError "typed NoteCommit bottom")
  -- Independent sinsemilla 0.2.0 short commitment at the large-value vector.
  unless cmx == le 32 0x29ac577063c66c2f72fca9d194bd870bb1283c9bbfc2070d1385f00bf46dd62a &&
      commitmentAnswer op == some (some cmx) do
    throw (IO.userError "raw and typed NoteCommit disagree")
  unless commitmentAnswer (.Commit (le 32 scalarModulus) gd pkdBytes (le 8 amount.toNat)
      (le 32 rho.val) (le 32 psi.val)) == some none && commitmentAnswer (.Pkd gd) == none do
    throw (IO.userError "owned refusal and unowned operation conflated")
  IO.println "Ironwood recovery commitment client: ok"
