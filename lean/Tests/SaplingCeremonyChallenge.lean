module

import Lean.Data.Json
import Zcash.Primitives.EthLib.Base.Hex
import Zcash.Primitives.Groth16.SaplingCeremonyChallenge
meta import Zcash.Primitives.EthLib.Base.Hex
meta import Zcash.Primitives.Groth16.SaplingCeremonyChallenge

open Lean EthLib.Base Zcash.Primitives.Groth16
open SaplingCeremonyChallenge (hashToG2)

private def bytes (row : Json) (field : String) : IO ByteArray := do
  let text ← IO.ofExcept (row.getObjValAs? String field)
  let some out := hexBytes? text.toList | throw (IO.userError s!"invalid hex in {field}")
  return out

private def reproduced (role : String) (index : Nat) (digest : ByteArray) (expected : ByteArray) : IO Unit := do
  let some p := hashToG2 digest | throw (IO.userError s!"{role} record {index}: challenge refused")
  if KeyWire.encodeG2 p != expected then
    throw (IO.userError s!"{role} record {index}: legacy challenge differs")

-- Input: the pinned native transcript replay of each original selected parameter file.
private def compare (role : String) (path : System.FilePath) : IO Unit := do
  let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  if (← IO.ofExcept (doc.getObjValAs? String "role")) != role then
    throw (IO.userError s!"{path}: expected role {role}")
  let transcript ← IO.ofExcept (doc.getObjVal? "phase2")
  let records ← IO.ofExcept (transcript.getObjValAs? (Array Json) "records")
  if records.size != 97 then throw (IO.userError s!"{role}: expected 97 selected records")
  for h : i in [:records.size] do
    let row := records[i]
    if (← IO.ofExcept (row.getObjValAs? Nat "index")) != i then
      throw (IO.userError s!"{role} record {i}: incorrect index")
    let digest ← bytes row "digest"
    let expected ← bytes row "challengeG2"
    reproduced role i digest expected
    if i == 0 then
      -- The second half of a digest is not fed into the historical PRNG.
      let changed := digest.extract 0 32 ++ ⟨Array.replicate 32 0⟩
      reproduced role i changed expected
      for bad in [digest.extract 0 63, digest.push 0] do
        if (hashToG2 bad).isSome then throw (IO.userError "non-64-byte digest admitted")
  IO.println s!"{role}: matched {records.size} historical uncompressed G2 challenges"

public def main (args : List String) : IO Unit := do
  let [spend, output] := args | throw (IO.userError "expected Spend and Output transcript JSON files")
  compare "spend" spend
  compare "output" output
