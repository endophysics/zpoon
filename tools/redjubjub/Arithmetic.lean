module

import Zcash.Validation.Historical.RedJubjub.Route
import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Validation.Historical.RedJubjub.Route
meta import Zcash.Runtime.LegacyIdentity.Sha256

/-! Public-data component observations only. The contextual rows exercise the actual
Sapling field constructors, not the proof verifier or a simulated transaction. -/
namespace Arithmetic

open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Primitives.RedJubjub
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)
open Zcash.Encoding.Fields (littleEndianValue)

private abbrev g := Coordinates.group

private def bytes (s : String) := decodeHex (.str s)

private def word (s : String) : Except String Hash32 := do
  let some w := Hash32.ofWireBytes (← bytes s) | throw "expected 32-byte word"
  return w

private def point (s : String) : Except String Point := do
  let some p := Jubjub.decode (← bytes s) | throw "expected point"
  return p.val

private def points (s : String) : Except String (List Point) :=
  if s.isEmpty then pure [] else (s.splitOn ",").mapM point

private def integer (s : String) : Except String Int := do
  let some i := s.toInt? | throw "expected integer"
  return i

private def witness (p : Point) : String :=
  s!"{encodeHex p.representation.toWireBytes}:{p.u.val}:{p.v.val}"

private def contextResult {α : Type} : Except Zcash.Validation.Historical.SaplingAuthorization.Error α → Except String String
  | .ok _ => pure "ok"
  | .error .point => pure "point"
  | .error .smallOrder => pure "smallOrder"
  | .error .field => pure "field"
  | .error _ => throw "unexpected Sapling admission failure"

private def contextual (field : String) (w : Hash32) : Except String String := do
  let other := g.spendBase.representation
  match field with
  | "rk" | "spend-cv" | "anchor" =>
    let cv := if field == "spend-cv" then w else other
    let rk := if field == "rk" then w else other
    let anchor := if field == "anchor" then w else 0
    contextResult (Zcash.Validation.Historical.RedJubjub.spend (some anchor) ⟨⟨0, 96⟩, cv, 0, rk⟩)
  | "epk" | "output-cv" | "cmu" =>
    let cv := if field == "output-cv" then w else other
    let epk := if field == "epk" then w else other
    let cmu := if field == "cmu" then w else 0
    contextResult (Zcash.Validation.Historical.RedJubjub.output ⟨⟨0, 756⟩, cv, cmu, epk⟩)
  | _ => throw "unknown Sapling field"

-- Mutants are deliberately separate executable policies, not failed elaborations
-- of altered proofs. Every mutated input also runs through the unmodified API.
private def checkSignature (fault : String) (role : Role) (key msg sig : ByteArray) : Except String Bool := do
  if fault.isEmpty then return verify role key msg sig
  let some vk := Jubjub.decode key | throw "mutation requires a canonical key"
  unless sig.size == 64 do throw "mutation requires a full signature"
  let raw := sig.extract 0 32
  let s := littleEndianValue sig 32 32
  if fault == "reduce-s" then
    return verify role key msg (raw ++ Hash32.toWireBytes (BitVec.ofNat 256 (s % jubjubR)))
  if fault == "value-base" then return verifyPoint g.valueBase vk.val msg sig
  if fault == "swap-role" then
    let other := if role == .spendAuth then Role.binding else Role.spendAuth
    return verify other key msg sig
  let some r := Jubjub.decode raw | throw "mutation requires canonical R"
  unless s < jubjubR do throw "mutation requires a canonical scalar"
  let nonce := r.val.representation
  let k := vk.val.representation
  match fault with
  | "uncofactored" =>
    let c := challenge nonce k msg
    return decide (g.scale (Int.ofNat s) role.base = g.add r.val (g.scale (Int.ofNat c.val) vk.val))
  | "reordered-hash" => return decide (Equation role.base vk.val r.val s (challenge k nonce msg))
  | "prefixed-person" =>
    let zero := Zcash.Primitives.Blake2b512.zeroPersonalization
    let digest := Zcash.Primitives.Blake2b512.hash zero (personalization.val ++ challengeInput nonce k msg)
    let c := Fin.ofNat jubjubR (littleEndianValue digest.val 0 64)
    return decide (Equation role.base vk.val r.val s c)
  | _ => throw "unknown verification mutation"

private def swapFirst : List α → List α
  | x :: y :: xs => y :: x :: xs
  | xs => xs

open Zcash.Validation.Historical.SaplingAuthorization in
private def multiple (raw : ByteArray) : Except String String := do
  -- Standalone, shielded-only V5 component. No chain or Groth16 claim.
  let tx ← (Zcash.Transaction.V5.decodeExact ⟨raw, 0, raw.size⟩).mapError reprStr
  let some (balance, span) := tx.sapling.balance | throw "missing balance"
  let some binding := tx.sapling.bindingSig | throw "missing binding signature"
  let job : Zcash.Primitives.Historical.Job := {
    kind := .sapling, height := 1, parentHash := 0, blockHash := 0, rawSha256 := 0,
    profileSha256 := "standalone-v5-component", txIndex := 0, joinSplitIndex := 0,
    previousOutputs := [], sproutFrontier := ByteArray.empty, saplingFrontier := ByteArray.empty,
    sproutAnchorTrees := [], history := none }
  let source : Occurrence := ⟨job, .v5 tx, balance, span, binding⟩
  let built ← (Zcash.Validation.Historical.RedJubjub.build source).mapError reprStr
  let p := built.val
  let batch := p.batch source
  let spends := batch.spends.map fun s => String.intercalate "/"
    [encodeHex s.cv.toWireBytes, encodeHex s.rk.toWireBytes, encodeHex s.nullifier.toWireBytes, encodeHex s.signature]
  let outputs := batch.outputs.map fun o => String.intercalate "/"
    [encodeHex o.cv.toWireBytes, encodeHex o.ephemeralKey.toWireBytes, encodeHex o.cmu.toWireBytes]
  let compare := fun b => match compareBatch source p.toFields p.message b with
    | .ok _ => "match"
    | .error .discrepancy => "discrepancy"
    | .error _ => "unexpected"
  let check := fun spans =>
    match Zcash.Validation.Historical.RedJubjub.checkSpends raw p.message 0 p.spends spans with
    | .ok _ => "verified"
    | .error none => "arity"
    | .error (some i) => s!"invalid-{i}"
  let sigs := source.component.spendAuthSigs
  let bindingOk := verifyPoint g.randomnessBase p.bindingKey p.message.val source.bindingSignature
  let some first := batch.spends.head? | throw "missing Spend"
  let changed := { first with inputs := first.inputs.modify 0 (· + 1) }
  let controls := [check sigs, check (swapFirst sigs), check sigs.dropLast, toString bindingOk,
    compare batch, compare { batch with spends := swapFirst batch.spends },
    compare { batch with outputs := swapFirst batch.outputs },
    compare { batch with spends := changed :: batch.spends.drop 1 },
    compare { batch with spends := batch.spends.dropLast },
    compare { batch with outputs := batch.outputs.dropLast },
    compare { batch with bindingSignature := ByteArray.empty },
    compare { batch with bindingKey := first.rk }]
  return String.intercalate "\t" [witness p.bindingKey, encodeHex p.message.val, String.intercalate "," spends,
    String.intercalate "," outputs, String.intercalate "," controls]

private def observe (fault : String) : List String → Except String String
  | ["multiple", text] => do multiple (← bytes text)
  | ["decode", text] => do
    let some p := Jubjub.decode (← bytes text) | return "invalid"
    let subgroup := decide (g.scale (Int.ofNat jubjubR) p.val = g.identity)
    if fault == "subgroup-only" && !subgroup then return "invalid"
    return s!"{encodeHex (Jubjub.encode p)}:{p.val.u.val}:{p.val.v.val}:{!g.nonSmall p.val}:{subgroup}"
  | ["context", field, text] => do contextual field (← word text)
  | ["base", name] => do
    match name with
    | "spend" => return witness g.spendBase
    | "binding" => return witness g.randomnessBase
    | "value" => return witness g.valueBase
    | "proving" => return witness g.provingBase
    | _ => throw "unknown base"
  | ["scale", text, n] => do
    let k ← integer n
    let multiplier := if fault == "universal-reduction" then k % Int.ofNat jubjubR else k
    return witness (g.scale multiplier (← point text))
  | ["add", left, right] => do return witness (g.add (← point left) (← point right))
  | ["fold", inputs, outputs, amount] => do
    let ss ← points inputs
    let os ← points outputs
    let balance ← integer amount
    let key := match fault with
      | "positive-outputs" => g.bindingKey ss (os.map g.neg) balance
      | "reversed-balance" => g.bindingKey ss os (-balance)
      | "source-independent" => g.bindingKey [] [] 0
      | _ => g.bindingKey ss os balance
    return witness key
  | ["hstar", r, key, msg] => do return toString (challenge (← word r) (← word key) (← bytes msg)).val
  | [op, k, m, sig] => do
    let role ← match op with
      | "spend" => pure Role.spendAuth
      | "binding" => pure Role.binding
      | _ => throw "unknown role"
    return toString (← checkSignature fault role (← bytes k) (← bytes m) (← bytes sig))
  | _ => throw "malformed observation"

private def row (line : String) : Except String String := do
  let [text, ""] := line.splitOn "\n" | throw "expected one terminated row"
  let id :: fields := text.splitOn "\t" | throw "missing observation id"
  match fields with
  | "mutate" :: fault :: args => return s!"{id}\t{← observe "" args}\t{← observe fault args}"
  | args => return s!"{id}\t{← observe "" args}"

def run : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn (← IO.ofExcept (row line))

end Arithmetic

public def main : IO Unit := Arithmetic.run
