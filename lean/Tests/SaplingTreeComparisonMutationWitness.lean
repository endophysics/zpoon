module

import Lean
import Zcash.Validation.Historical.MixedBlockValidationExec
meta import Zcash.Validation.Historical.MixedBlockValidationExec

open Lean Zcash.Validation.Historical Zcash.Validation.Historical.MixedBlockValidation

private def nativeTree : TreeState := ⟨7, ⟨#[0, 0, 0]⟩, 0⟩
private def otherFrontier : TreeState :=
  ⟨7, ⟨#[1] ++ Array.replicate 32 0 ++ #[0, 0]⟩, 1⟩
private def otherCount : TreeState := ⟨7, ⟨#[0, 0, 0]⟩, 1⟩
private def native : Completion :=
  { sigops := 0, sprout := nativeTree, sapling := nativeTree, trace := [], history := none, recovered := [] }

private def observation (tree : TreeState) : Json :=
  match compareSapling native tree with
  | .error (.saplingTree .comparison) => Json.str "comparison"
  | .error _ => Json.str "other"
  | .ok result => Json.mkObj [("count", toJson result.sapling.leafCount),
      ("frontier", toJson (result.sapling.frontier.data.toList.map UInt8.toNat))]

public def main : IO Unit := do
  IO.println (Json.mkObj [("equal", observation nativeTree),
    ("frontier", observation otherFrontier), ("count", observation otherCount)]).compress
