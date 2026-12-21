module

import SemanticMutant
meta import SemanticMutant

open Zcash.Upgrades.Historical Zcash.Validation.Historical
open Zcash.Pools.Orchard.Historical
 
private def transaction : Transaction :=
  { hash := 0, version := 6, overwintered := true, versionGroupId := 0xd884b698,
    expiryHeight := 600, rawSize := 1000, lockTime := 0, inputs := [], outputs := [],
    outputsBounded := by decide, joinSplits := [], saplingBalance := 0,
    saplingSpends := [], saplingCommitments := List.replicate 150 0,
    orchard := some ⟨false, true, 0, 0, List.replicate 200 ⟨0, 0⟩, 0, false⟩ }
 
-- This is the original owner theorem, rechecked after the isolated edit.
#check checkNu7ShieldedBudget_iff_source

public def main (args : List String) : IO Unit := do
  let [mode] := args | throw (IO.userError "expected baseline or mutant")
  let expected ← match mode with
    | "baseline" => pure 350
    | "mutant" => pure 200
    | _ => throw (IO.userError "unknown mode")
  let sample : Nu7ShieldedCounts := ⟨200, 0, 0, 150, 0⟩
  let actual := sample.sharedActions
  unless actual == expected do throw (IO.userError s!"unexpected {mode} charge {actual}")
  let accepted := checkNu7ShieldedBudget [transaction]
  unless accepted == (mode == "mutant") do
    throw (IO.userError s!"unexpected {mode} executable verdict")
  letI : Decidable (SourceNu7ShieldedBudget [transaction]) := by
    unfold SourceNu7ShieldedBudget
    infer_instance
  unless decide (SourceNu7ShieldedBudget [transaction]) == accepted do
    throw (IO.userError s!"{mode} source and executable disagree")
  -- Frozen independent arithmetic and bounds: 200 + 150 = 350 > 330,
  -- while each separate pool limit still holds.
  unless 200 + 150 == (350 : Nat) && (350 : Nat) > 330 do
    throw (IO.userError "invalid fixed budget expectation")
  IO.println s!"{mode}: source and executable agree, sharedActions={actual}, accepted={accepted}; frozen expected=350, reject"
