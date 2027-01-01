module

import Lean.Data.Json
import Zcash.Pools.Sprout.Circuit.HistoricalSetup
import Zcash.Primitives.Blake2b512.Exec
import Zcash.Primitives.EthLib.Base.Hex
import Zcash.Primitives.Groth16.SaplingCeremonyChallenge
meta import Zcash.Pools.Sprout.Circuit.HistoricalSetup
meta import Zcash.Primitives.Blake2b512.Exec
meta import Zcash.Primitives.EthLib.Base.Hex
meta import Zcash.Primitives.Groth16.SaplingCeremonyChallenge

open Lean EthLib.Base Zcash.Primitives Zcash.Primitives.Groth16
open SaplingCeremonyChallenge (fieldDrawLimit hashToG2 startsWithRejectedFieldDraw)

private def bytes (row : Json) (field : String) : IO ByteArray := do
  let text ← IO.ofExcept (row.getObjValAs? String field)
  let some out := hexBytes? text.toList | throw (IO.userError s!"invalid hex in {field}")
  return out

private def challengeMatches (digest expected : ByteArray) : Option Bool :=
  (hashToG2 digest).map fun p => KeyWire.encodeG2 p == expected

private def reproduced (role : String) (index : Nat) (digest expected : ByteArray) : IO Unit := do
  match challengeMatches digest expected with
  | none => throw (IO.userError s!"{role} record {index}: challenge refused")
  | some false => throw (IO.userError s!"{role} record {index}: legacy challenge differs")
  | some true => pure ()

private def seedControls (role : String) (digest expected : ByteArray) : IO Unit := do
  -- The second half of a digest is not fed into the historical PRNG.
  let changed := digest.extract 0 32 ++ ⟨Array.replicate 32 0⟩
  reproduced role 0 changed expected
  for bad in [digest.extract 0 63, digest.push 0] do
    if (hashToG2 bad).isSome then throw (IO.userError "non-64-byte digest admitted")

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
    if i == 0 then seedControls role digest expected
  IO.println s!"{role}: matched {records.size} historical uncompressed G2 challenges"

private def blake (bytes : ByteArray) : ByteArray := (Blake2b512.unpersonalized bytes).val

private def readSuffix (size : Nat) : IO ByteArray := do
  let stdin ← IO.getStdin
  let mut suffix := ByteArray.emptyWithCapacity size
  while suffix.size < size do
    let chunk ← stdin.read (size - suffix.size).toUSize
    if chunk.isEmpty then throw (IO.userError "truncated Sprout suffix")
    suffix := suffix ++ chunk
  unless (← stdin.read 1).isEmpty do throw (IO.userError "trailing bytes in Sprout suffix")
  return suffix

open Zcash.Pools.Sprout.Circuit.HistoricalSetup in
/-- Compare the original ordered phase-2 suffix against the retained pinned Rust
    run, using the same challenge generator as the Lean certificate producer.
    This checks challenge mapping, not the setup's pairing equations. -/
private def compareSprout (path : System.FilePath) : IO Unit := do
  let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  unless (← IO.ofExcept (doc.getObjValAs? String "format")) == "zpoon-sprout-setup-origin-v1" &&
      (← IO.ofExcept (doc.getObjValAs? String "role")) == "sprout" &&
      (← IO.ofExcept (doc.getObjValAs? String "check")) == "full-native-association" do
    throw (IO.userError s!"{path}: expected the retained full Sprout observation")
  let params ← IO.ofExcept (doc.getObjVal? "parameters")
  unless (← IO.ofExcept (params.getObjValAs? Nat "bytes")) == parameterSize &&
      (← bytes params "sha256") == parameterDigest do
    throw (IO.userError s!"{path}: observation is not for the selected Sprout parameters")
  let phase2 ← IO.ofExcept (doc.getObjVal? "phase2")
  let records ← IO.ofExcept (phase2.getObjValAs? (Array Json) "records")
  unless records.size == contributionCount do
    throw (IO.userError s!"sprout: expected {contributionCount} selected records")
  let suffix ← readSuffix (68 + 544 * contributionCount)
  let root := suffix.extract 0 64
  unless root == transcriptRoot && root == (← bytes phase2 "initialCoreBlake2b512") &&
      suffix.extract 64 68 == KeyWire.countBytes contributionCount do
    throw (IO.userError "sprout: incorrect root or contribution count")
  let mut history := root
  let mut firstDrawRejections := 0
  for h : i in [:records.size] do
    let row := records[i]
    unless (← IO.ofExcept (row.getObjValAs? Nat "index")) == i do
      throw (IO.userError s!"sprout record {i}: incorrect index")
    let off := 68 + 544 * i
    let record := suffix.extract off (off + 544)
    unless blake record == (← bytes row "recordBlake2b512") do
      throw (IO.userError s!"sprout record {i}: original bytes differ")
    -- frame in BellmanSetupTranscript uses these two canonical G1 encodings.
    -- The next prefix incorporates the complete original record.
    let digest := blake (history ++ record.extract 96 288)
    unless digest == record.extract 480 544 && digest == (← bytes row "digest") do
      throw (IO.userError s!"sprout record {i}: transcript digest differs")
    let expected ← bytes row "challengeG2"
    reproduced "sprout" i digest expected
    if startsWithRejectedFieldDraw digest then firstDrawRejections := firstDrawRejections + 1
    if i == 0 then
      seedControls "sprout" digest expected
      -- A distinct, valid challenge from the next ordered record must not
      -- pass for record zero, even though its transcript is otherwise intact.
      let swapped ← bytes records[1]! "challengeG2"
      unless challengeMatches digest swapped == some false do
        throw (IO.userError "sprout record 0: altered-challenge control did not reach mismatch")
    history := history ++ record
  unless firstDrawRejections > 0 do
    throw (IO.userError "sprout: rejection sampling was not exercised")
  IO.println s!"sprout: matched {records.size} ordered transcript digests and uncompressed G2 challenges"
  IO.println s!"sprout: all mapped within {fieldDrawLimit} field draws; {firstDrawRejections} rejected the first draw"
  IO.println "sprout record 0: rejected record 1's challenge at the ordered point comparison"

public def main (args : List String) : IO Unit := do
  match args with
  | ["--sprout", reference] => compareSprout reference
  | [spend, output] =>
    compare "spend" spend
    compare "output" output
  | _ => throw (IO.userError "expected --sprout REFERENCE_JSON with the suffix on stdin, or SPEND_JSON OUTPUT_JSON")
