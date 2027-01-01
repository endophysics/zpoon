module

import Zcash.Validation.Historical.Pallas.Realization
import Zcash.Validation.Historical.ActionAuthorizationExec
import Zcash.Primitives.Blake2b256.Exec
meta import Zcash.Validation.Historical.Pallas.Realization
meta import Zcash.Validation.Historical.ActionAuthorizationExec
meta import Zcash.Primitives.Blake2b256.Exec

open Zcash.Types Zcash.Pools.Orchard.Statement Zcash.Encoding.Fields
open Zcash.Validation.Historical.ActionAuthorization
open Zcash.Primitives.Historical (Job)

namespace Zcash.Runtime.Pallas.Arithmetic

private def hex (bytes : ByteArray) : String :=
  let digit (n : Nat) := Char.ofNat (if n < 10 then 48 + n else 87 + n)
  String.ofList (bytes.data.toList.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)])

private def unhex (input : String) : Except String ByteArray := do
  let digit (c : Char) : Except String Nat :=
    if '0' ≤ c && c ≤ '9' then .ok (c.toNat - 48)
    else if 'a' ≤ c && c ≤ 'f' then .ok (c.toNat - 87)
    else .error s!"invalid hex digit {c}"
  let rec loop (chars : List Char) (out : ByteArray) := do
    match chars with
    | [] => pure out
    | a :: b :: rest => loop rest (out.push (UInt8.ofNat (16 * (← digit a) + (← digit b))))
    | [_] => throw "odd hex width"
  loop input.toList ByteArray.empty

private def integer (text : String) : Except String Int := do
  if text.startsWith "0x" || text.startsWith "-0x" then
    let negative := text.startsWith "-"
    let digits := String.ofList (text.toList.drop (if negative then 3 else 2))
    let magnitude := (← unhex digits).data.foldl (fun n b => n * 256 + b.toNat) 0
    return if negative then -(Int.ofNat magnitude) else Int.ofNat magnitude
  else
    let some n := text.toInt? | throw s!"invalid integer {text}"
    return n

private def fieldHex (element : BaseField) : String := hex (encodeBase element).toWireBytes
private def pointHex (point : Point) : String := hex (Zcash.Primitives.Pallas.encode point)

private def witness (point : Point) : String :=
  let (x, y) := point.coordinates
  s!"{pointHex point}/{fieldHex x}/{fieldHex y}"

private def pointRole : PointRole → String
  | .valueCommitment => "cv"
  | .spendKey => "spend"
  | .ephemeralKey => "ephemeral"

private def fieldRole : FieldRole → String
  | .anchor => "anchor"
  | .nullifier => "nullifier"
  | .noteCommitment => "cmx"

private def job (pool : Pool) : Job := {
  kind := pool.jobKind, height := 1, parentHash := 0, blockHash := 0, rawSha256 := 0,
  profileSha256 := "arithmetic-component-fixture", txIndex := 0, joinSplitIndex := 0,
  previousOutputs := [], sproutFrontier := ByteArray.empty, saplingFrontier := ByteArray.empty,
  sproutAnchorTrees := [], history := none }

private def source (op : String) (wire : ByteArray) : Except String Occurrence := do
  let cursor : Cursor := ⟨wire, 0, wire.size⟩
  let isV5 := op == "plan5"
  let tx ← if isV5 then
    (Zcash.Transaction.V5.decodeExact cursor).map TxView.v5 |>.mapError reprStr
  else
    (Zcash.Transaction.V6.decodeExact cursor).map TxView.v6 |>.mapError reprStr
  let pool := if op == "plan6-ironwood" then Pool.ironwood else Pool.orchard
  let some component := tx.region pool | throw "no fixture pool region"
  let some tail := component.tail | throw "empty fixture pool region"
  return ⟨job pool, pool, if isV5 then .insecurePreNu62 else .postNu63, tx, component, tail⟩

private def rowWitness (raw : ByteArray) (use : ActionUse) (instanceRow : List BaseField) : String :=
  let fields := String.intercalate "," (instanceRow.map fieldHex)
  let signature := use.signature.extract raw
  let tag := hex (signature.extract 0 1)
  s!"|{fields}/{pointHex use.ephemeral}/{tag}"

/-- Logical demand slots and abstract group-operation counts, not field
multiplications, variable-time branches, or an implementation speed measurement. -/
private structure Work where
  fields : Nat := 0
  points : Nat := 0
  additions : Nat := 0
  negations : Nat := 0
  scales : Nat := 0

private def Work.tsv (work : Work) : String :=
  s!"{work.fields}\t{work.points}\t{work.additions}\t{work.negations}\t{work.scales}"

private def planDiagnostic : PlanError → Except String String
  | .point role => .ok ("point:" ++ pointRole role)
  | .pointIdentity role => .ok ("identity:" ++ pointRole role)
  | .field role => .ok ("field:" ++ fieldRole role)
  | .pointMismatch role => .ok ("readback-mismatch:" ++ pointRole role)
  | .atAction _ cause => planDiagnostic cause
  | e => .error s!"unexpected plan infrastructure result: {reprStr e}"

private def planObservation (occurrence : Occurrence) : Except String (String × Work) := do
  let n := occurrence.component.actions.length
  let slots : Work := { fields := 1 + 2*n, points := 3*n }
  match buildPlan Zcash.Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder Zcash.Primitives.Blake2b256.hash occurrence with
  | .error error => return (← planDiagnostic error, slots)
  | .ok admitted =>
    let plan := admitted.val
    let rows := plan.actions.zipWith (rowWitness occurrence.transaction.bytes) plan.instances
    return (pointHex plan.bindingKey ++ String.join rows,
      { slots with additions := n + 2, negations := 1, scales := 2 })

private def encodedWitness : Option ByteArray → String
  | none => "none"
  | some bytes => match Zcash.Primitives.Pallas.decodeBytes bytes with
    | none => "output-does-not-decode:" ++ hex bytes
    | some p => if Zcash.Primitives.Pallas.encode p == bytes then witness p
      else "output-changed-on-decode:" ++ hex bytes ++ ":" ++ witness p

private def observe (op a b : String) : Except String (String × Work) := do
  match op with
  | "base" =>
    let p ← match a with
      | "value" => .ok Zcash.Primitives.Pallas.group.valueBase
      | "randomness" => .ok Zcash.Primitives.Pallas.group.randomnessBase
      | "spend" => .ok Zcash.Primitives.Pallas.group.spendBase
      | _ => .error s!"unknown base {a}"
    return (witness p, {})
  | "field" =>
    let raw ← unhex a
    return ((Zcash.Primitives.Pallas.decodeField raw).map fieldHex |>.getD "none", { fields := 1 })
  | "point" =>
    let raw ← unhex a
    let decoded := Zcash.Primitives.Pallas.decodeBytes raw
    let word := Hash32.ofWireBytes raw
    let bytesOutput := decoded.map witness |>.getD "none"
    let output := if decide (word.bind Zcash.Primitives.Pallas.decode = decoded) then bytesOutput
      else "hash-bytes-disagree:" ++ bytesOutput
    return (output, { points := if word.isSome then 2 else 1 })
  | "add" =>
    let input ← unhex a
    let other ← unhex b
    let result := Zcash.Primitives.Pallas.addBytes input other
    let work : Work := {
      points := if result.isSome then 3 else 2
      additions := if result.isSome then 1 else 0
    }
    return (encodedWitness result, work)
  | "neg" =>
    let input ← unhex a
    match Zcash.Primitives.Pallas.decodeBytes input with
    | none => return ("none", { points := 1 })
    | some point => return (witness (Zcash.Primitives.Pallas.group.neg point), { points := 1, negations := 1 })
  | "scale" =>
    let input ← unhex a
    let balance ← integer b
    let result := Zcash.Primitives.Pallas.scaleBytes balance input
    let work : Work := {
      points := if result.isSome then 2 else 1
      scales := if result.isSome then 1 else 0
    }
    return (encodedWitness result, work)
  | "bits" | "lift" =>
    let input ← unhex a
    let scalar ← if op == "bits" then do
        let n := (← integer b).toNat
        if h : n < 2^255 then .ok (ScalarBits.toScalar ⟨n, h⟩) else .error "bits width"
      else do
        let bytes ← unhex b
        let some field := Zcash.Primitives.Pallas.decodeField bytes | throw "noncanonical lift fixture"
        pure field.canonicalScalar
    let slots : Work := { points := 1, fields := if op == "lift" then 1 else 0 }
    match Zcash.Primitives.Pallas.decodeBytes input with
    | none => return ("none", slots)
    | some point => return (witness (Zcash.Primitives.Pallas.group.scale scalar point), { slots with scales := 1 })
  | "fold" =>
    let commitments ← (if a == "-" then [] else a.splitOn ",").mapM unhex
    let balance ← integer b
    let slots : Work := { points := commitments.length }
    match Zcash.Primitives.Pallas.bindingKeyBytes commitments balance with
    | none => return ("none", slots)
    | some result =>
      let work := { slots with
        additions := commitments.length + 1
        negations := 1
        scales := 1
      }
      return (hex result, work)
  | "money" =>
    let balance ← integer a
    let maximum ← integer b
    let bundle : Zcash.Pools.Orchard.Historical.Bundle := ⟨true, true, balance, 0, [⟨0, 0⟩], 4992, false⟩
    return (if Zcash.Pools.Orchard.Historical.validBundle maximum (some bundle) then "ok" else "refused", {})
  | "plan5" | "plan6-orchard" | "plan6-ironwood" => planObservation (← source op (← unhex a))
  | _ => throw s!"unknown operation {op}"

private def run (observeOnly : Bool) (input : String) : IO Unit := do
  let mut failed := false
  let text ← IO.FS.readFile input
  for line in text.splitOn "\n" do
    unless line.isEmpty do
      let [id, op, a, b, expected] := line.splitOn "\t" | throw (IO.userError "malformed reference row")
      let (actual, work) ← match observe op a b with
        | .ok result => pure result
        | .error error => throw (IO.userError s!"{id}: {error}")
      IO.println s!"{id}\t{op}\t{a}\t{b}\t{actual}\t{work.tsv}"
      if !observeOnly && actual != expected then
        IO.eprintln s!"{id}: expected {expected}, observed {actual}"
        failed := true
  if failed then throw (IO.userError "arithmetic observations differ from the pinned SDK/source reference")

end Zcash.Runtime.Pallas.Arithmetic

public def main (args : List String) : IO Unit :=
  match args with
  | [] => Zcash.Runtime.Pallas.Arithmetic.run false "../tools/pallas/arithmetic-expected.tsv"
  | [input] => Zcash.Runtime.Pallas.Arithmetic.run false input
  | ["--observe", input] => Zcash.Runtime.Pallas.Arithmetic.run true input
  | _ => throw (IO.userError "usage: lean --run Zcash/Runtime/Pallas/Arithmetic.lean [--observe] [reference.tsv]")
