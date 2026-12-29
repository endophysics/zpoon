module

import Zcash.Pools.Sapling.Circuit.ArtifactWire
import Zcash.Pools.Sapling.Circuit.SystemStrict
import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Pools.Sapling.Circuit.ArtifactWire
meta import Zcash.Pools.Sapling.Circuit.SystemStrict
meta import Zcash.Runtime.LegacyIdentity.Sha256

open Lean Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Pools.Sapling.Circuit
open Zcash.Encoding.Fields (appendLE littleEndianValue)

private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)

private def readWord (json : Json) : Except String Nat := do
  let bytes ← Zcash.Runtime.LegacyIdentity.decodeHex json
  unless bytes.size == 32 do throw "expected exactly 32 bytes"
  pure (littleEndianValue bytes 0 32)

private def readField (json : Json) : Except String BaseField := do
  let n ← readWord json
  if h : n < jubjubQ then pure ⟨n, h⟩ else throw "not a canonical Fr element"

private def readExpected (kind : SaplingCircuitKind) (doc : Json) : Except String kind.Inputs := do
  let source ← doc.getObjVal? "witnessSource"
  let fields ← (← (← doc.getObjVal? "explicitSdkNative").getArr?).toList.mapM readField
  match (dependent := true) kind with
  | .spend =>
    let [rku, rkv, cvu, cvv, _, _, _] := fields | throw "Spend input arity"
    let anchor ← readField (← source.getObjVal? "anchor")
    let nullifier ← readWord (← source.getObjVal? "nullifier")
    pure ⟨anchor, Coordinates.point cvu.val cvv.val, BitVec.ofNat 256 nullifier,
      Coordinates.point rku.val rkv.val⟩
  | .output =>
    let [cvu, cvv, epku, epkv, _] := fields | throw "Output input arity"
    let cmu ← readField (← source.getObjVal? "cmu")
    pure ⟨Coordinates.point cvu.val cvv.val, cmu, Coordinates.point epku.val epkv.val⟩

private def caseCheck {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind)
    (base caseName : String) : IO (R1CS.Assignment × kind.Inputs) := do
  let stem := base ++ "-" ++ caseName
  let a ← IO.ofExcept ((artifact.readAssignment (← IO.FS.readBinFile (stem ++ ".assignment"))).mapError reprStr)
  let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile (stem ++ ".json")))
  let input ← IO.ofExcept (readExpected kind doc)
  let native ← IO.ofExcept ((doc.getObjVal? "explicitSdkNative").bind Json.getArr? >>= fun v =>
    v.toList.mapM readField)
  require (stem ++ ": SDK explicit input order") (decide (kind.instances input = native))
  require (stem ++ ": statement instances and all constraints") (artifact.checkInput input a)
  let valueText ← IO.ofExcept (doc.getObjVal? "witnessSource" >>= (·.getObjVal? "value") >>= Json.getStr?)
  let some expectedValue := valueText.toNat? | throw (IO.userError "non-decimal value")
  let value := System.captureValue kind a.get
  require (stem ++ ": value bit projection") (value.toNat == expectedValue)
  IO.println s!"{stem}: {artifact.system.rows.length} rows, exact primary inputs, projected value {value}"
  pure (a, input)

private def controls {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind)
    (a : R1CS.Assignment) (input : kind.Inputs) : IO Unit := do
  let p := a.primary
  let swapped := if kind == .spend then p.set! 6 p[7]! |>.set! 7 p[6]!
    else p.set! 3 p[4]! |>.set! 4 p[3]!
  require "swapped coordinates or nullifier limbs rejected by the matrix"
    (!(artifact.check {a with primary := swapped}))
  require "swapped coordinates or nullifier limbs rejected by independent statement projection"
    (decide (({a with primary := swapped} : R1CS.Assignment).publicInputs ≠ kind.primary input))
  require "false leading constant one" (!(artifact.check {a with primary := p.set! 0 0}))
  require "missing leading constant one"
    (!(artifact.check {a with primary := (p.toList.drop 1).toArray}))
  require "duplicate leading constant one"
    (!(artifact.check {a with primary := #[1] ++ p}))
  IO.println "primary controls: swapped slots and wrong, missing, or duplicated one rejected"

private def runKind (kind : SaplingCircuitKind) (base : String) : IO Unit := do
  let bytes ← IO.FS.readBinFile (base ++ ".r1cs")
  let artifact ← IO.ofExcept ((Artifact.validate kind bytes).mapError reprStr)
  let other := if kind == .spend then .output else .spend
  require "cross-kind artifact substitution" (match Artifact.validate other bytes with
    | .error (.kind _) => true
    | _ => false)
  let some strict := System.Strict.fragments kind | throw (IO.userError "invalid strict decomposition shape")
  let fragments := (System.captureFragments kind ++ strict).mergeSort (·.start ≤ ·.start)
  for fragment in fragments do
    require s!"exact gadget rows at {fragment.start}" (fragment.check artifact.system)
  let some model := System.captureModel artifact fragments | throw (IO.userError "invalid layout")
  require "exact decomposition" (System.checkMatch artifact model)
  IO.println s!"{base}: exact recomposition, including source-regenerated boundary rows and density tail"
  let (a, input) ← caseCheck artifact base "nominal"
  controls artifact a input
  let _ ← caseCheck artifact base "max-high"
  if kind == .spend then
    let (a, _) ← caseCheck artifact base "zero-waiver"
    require "real zero-value root waiver" (decide (a.get (.aux 76803) ≠ a.get (.primary 5)))
    IO.println "Spend zero-value root waiver: computed root differs from exposed anchor"
  else
    let _ ← caseCheck artifact base "zero"

/-- A toy sparse row exercises repeated terms, zero-coefficient bounds and
    canonical input decoding without modifying a genuine circuit. -/
private def toySystem (extra : List (Nat × Nat × Nat)) : ByteArray := Id.run do
  let mut out := "ZPR1CS01".toUTF8.push 1
  for n in [6, 1, 1] do
    out := appendLE out 4 n
  let terms := [(1, 0, 1), (1, 0, 1)] ++ extra
  for lc in [terms, [(0, 0, 1)], [(0, 0, 2)]] do
    out := appendLE out 4 lc.length
    for (tag, index, coeff) in lc do
      out := appendLE (appendLE (out.push (UInt8.ofNat tag)) 4 index) 32 coeff
  pure out

private def toyControls : IO Unit := do
  let positive := toySystem [(1, 0, 0)]
  let artifact ← IO.ofExcept ((Artifact.validate .output positive).mapError reprStr)
  let a : R1CS.Assignment := ⟨#[1, 0, 0, 0, 0, 0], #[1]⟩
  require "toy repeated terms contribute twice" (artifact.check a)
  require "toy changed witness rejected" (!(artifact.check {a with aux := #[2]}))
  let noZero ← IO.ofExcept ((Artifact.validate .output (toySystem [])).mapError reprStr)
  require "a zero term is still part of literal identity"
    (!(System.sameRows artifact.system.rows noZero.system.rows))
  require "out-of-bounds zero coefficient term" (match Artifact.validate .output (toySystem [(1, 1, 0)]) with
    | .error .variableBounds => true
    | _ => false)
  require "Fr modulus itself is not a legal coefficient"
    (match Artifact.validate .output (toySystem [(1, 0, jubjubQ)]) with
    | .error (.fieldElement _) => true
    | _ => false)
  require "unknown variable namespace rejected" (match Artifact.validate .output (toySystem [(2, 0, 0)]) with
    | .error (.variableTag _ 2) => true
    | _ => false)
  require "trailing bytes rejected" (match Artifact.validate .output (positive.push 0) with
    | .error .trailingBytes => true
    | _ => false)
  IO.println "toy row controls: exact multiplicity, zero terms, bounds, canonical field, tag, and endpoint"

/-- Supply the directory of the real SDK recorder artifacts, not a local fallback. -/
public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: SaplingCircuitArtifact <sdk-capture-dir>")
  toyControls
  runKind .output (dir ++ "/output")
  runKind .spend (dir ++ "/spend")

#print axioms Artifact.Wire.decodeSystem_exact
#print axioms System.satisfies_iff
#print axioms System.materialize_satisfied
#print axioms System.capture_root_waiver
#print axioms System.capture_path_congruences
#print axioms System.Strict.Block.bits_and_coordinate
