module

import Lean.Data.Json
import Zcash.Primitives.Blake2b256.Exec
import Zcash.Primitives.Sha256.Exec
import Zcash.Validation.Historical.MixedBlockProjectionExec
import Zcash.Validation.Historical.MixedBlockValidationExec
meta import Zcash.Primitives.Blake2b256.Exec
meta import Zcash.Primitives.Sha256.Exec
meta import Zcash.Validation.Historical.MixedBlockProjectionExec
meta import Zcash.Validation.Historical.MixedBlockValidationExec

open Lean Zcash.Types Zcash.Validation.Historical
open Zcash.Primitives.Historical (AnchorTrace)

private def decodeDigit (ch : Char) : Except String Nat :=
  if '0' ≤ ch && ch ≤ '9' then .ok (ch.toNat - '0'.toNat)
  else if 'a' ≤ ch && ch ≤ 'f' then .ok (ch.toNat - 'a'.toNat + 10)
  else .error "not a hexadecimal character"

private def decodeHex : List Char → ByteArray → Except String ByteArray
  | [], bytes => .ok bytes
  | hi :: lo :: rest, bytes => do
    let digit ← decodeDigit hi
    let low ← decodeDigit lo
    decodeHex rest (bytes.push (UInt8.ofNat (16 * digit + low)))
  | _, _ => .error "not a hexadecimal byte string"

private def bytes (value : Json) : Except String ByteArray := do
  let text ← value.getStr?
  decodeHex text.toList (ByteArray.emptyWithCapacity (text.length / 2))

private def hex (data : ByteArray) : String := Id.run do
  let digit := fun n => Char.ofNat (if n < 10 then '0'.toNat + n else 'a'.toNat + n - 10)
  let mut out := ""
  for byte in data do
    out := (out.push (digit (byte.toNat / 16))).push (digit (byte.toNat % 16))
  return out

private def hash (value : Json) : Except String Hash32 := do
  let text ← value.getStr?
  let some parsed := Hash32.ofDisplayHex text | throw "not a display hash"
  pure parsed

private def readTree (row : Json) : Except String TreeState := do
  pure ⟨← hash (← row.getObjVal? "root"), ← bytes (← row.getObjVal? "frontier"), ← row.getObjValAs? Nat "leafCount"⟩

private def treeJson (tree : TreeState) : Json := Json.mkObj [
  ("root", toJson tree.root.displayHex), ("frontier", toJson (hex tree.frontier)),
  ("leafCount", toJson tree.leafCount)]

private def traceJson (row : SproutConstruction.TraceRow) : Json :=
  let t := row.trace
  Json.mkObj [("txIndex", toJson t.txIndex), ("joinSplitIndex", toJson t.joinSplitIndex),
    ("inputRoot", toJson t.inputRoot.displayHex), ("inputFrontier", toJson (hex t.inputFrontier)),
    ("inputLeafCount", toJson row.input.state.leafCount), ("outputRoot", toJson t.outputRoot.displayHex),
    ("outputFrontier", toJson (hex t.outputFrontier)), ("outputLeafCount", toJson row.output.state.leafCount)]

private def traceRow (row : Json) : Except String AnchorTrace := do
  pure ⟨← row.getObjValAs? Nat "txIndex", ← row.getObjValAs? Nat "joinSplitIndex",
    ← hash (← row.getObjVal? "inputRoot"), ← bytes (← row.getObjVal? "inputFrontier"),
    ← hash (← row.getObjVal? "outputRoot"), ← bytes (← row.getObjVal? "outputFrontier")⟩

private def refusal (error : SproutConstruction.Error) : Json :=
  match error with
  | .unknownAnchor tx js => Json.mkObj [("refusal", toJson s!"missing anchor at {tx}:{js}")]
  | .anchorCapacity tx js => Json.mkObj [("refusal", toJson s!"anchor capacity at {tx}:{js}")]
  | .anchorCache tx js => Json.mkObj [("refusal", toJson s!"anchor cache at {tx}:{js}")]
  | .currentCache => Json.mkObj [("refusal", toJson "current cache")]
  | .globalCapacity => Json.mkObj [("refusal", toJson "global capacity")]
  | .sourceMismatch => Json.mkObj [("refusal", toJson "source mismatch")]

private def compareResult (result : Except MixedBlockValidation.Error Completion) : String :=
  match result with
  | .ok _ => "ok"
  | .error .sproutCurrentComparison => "sprout-current-comparison"
  | .error .sproutTraceComparison => "sprout-trace-comparison"
  | .error _ => "unrelated completion refusal"

/-- Pure structural component: exact projection, local tree construction and
actual completion comparator. Supplied parent caches are not accepted history. -/
private def observe (input : Json) : Except String Json := do
  let raw ← bytes (← input.getObjVal? "raw")
  let current ← readTree (← input.getObjVal? "current")
  let anchorRows ← (← input.getObjVal? "anchors").getArr?
  let mut anchors := ∅
  for item in anchorRows do
    let t ← readTree item
    anchors := (anchors : Std.TreeMap Hash32 TreeState).insert t.root t
  let parent : SproutState := ⟨current, anchors, ∅, 0⟩
  let projection ← (MixedBlockProjection.decodeExact Zcash.Primitives.Sha256.hash
    Zcash.Primitives.Blake2b256.hash ⟨raw, 0, raw.size⟩).mapError reprStr
  let sources := SproutSource.fromOriginal projection
  let mut leaves := #[]
  for row in sources do
    for slot in [0, 1] do
      let commitment := if slot == 0 then row.description.scalars.commitments.1 else row.description.scalars.commitments.2
      let span := row.description.commitmentSpan (if slot == 0 then 0 else 1)
      leaves := leaves.push (Json.mkObj [("txIndex", toJson row.txIndex), ("joinSplitIndex", toJson row.joinSplitIndex),
        ("commitmentIndex", toJson slot), ("value", toJson commitment.displayHex),
        ("source", toJson (hex (span.extract raw)))])
  let constructed : Except SproutConstruction.Error SproutConstruction.Result := do
    let appended ← SproutConstruction.appendCurrent current sources
    let rows ← SproutConstruction.traceGo parent none ∅ sources
    pure ⟨appended, rows⟩
  match constructed with
  | .error error => pure (refusal error)
  | .ok result =>
    let mut compared := #[]
    if let .ok variants := input.getObjValAs? (Array Json) "comparisons" then
      for variant in variants do
        let current ← readTree (← variant.getObjVal? "global")
        let trace ← (← (← variant.getObjVal? "trace").getArr?).toList.mapM traceRow
        let supplied : Completion := {
          sigops := 0, sprout := current, sapling := current
          trace := trace, history := none, recovered := [] }
        compared := compared.push (compareResult (MixedBlockValidation.compareSprout supplied result))
    pure <| Json.mkObj [("global", treeJson result.current), ("trace", toJson (result.rows.map traceJson)),
      ("leaves", .arr leaves), ("comparisons", toJson compared)]

private def run : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match (Json.parse line).bind observe with
    | .error error => throw (IO.userError error)
    | .ok result => output.putStrLn result.compress
  output.flush

public def main : IO Unit := run
