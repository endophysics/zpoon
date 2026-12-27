module

import Zcash.Pools.Sapling.Statement.Concrete
meta import Zcash.Pools.Sapling.Statement.Concrete

open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Primitives.SaplingPRF

example (x y : Hash32) :
    (prfNf x y).toWireBytes = (Spec.prfNf (wire x) (wire y)).val ∧
      crhIvk x y = Spec.crhIvk (wire x) (wire y) ∧ (crhIvk x y).val < jubjubR :=
  ⟨prfNf_refines x y, crhIvk_refines x y, Concrete.ivk_lt_scalarOrder _⟩

example (ivk : Ivk) :
    (encodeIvk ivk).size = 32 ∧ Zcash.Encoding.Fields.littleEndianValue (encodeIvk ivk) 0 32 = ivk.val :=
  encodeIvk_value ivk

example (i : SpendInputs) :
    Hash32.toWireBytes (BitVec.ofNat 256 (i.instanceValues[5].val + 2^254 * i.instanceValues[6].val)) =
      i.nullifier.toWireBytes := Concrete.packedNullifier_wire i

public def main : IO Unit := do
  let x : Hash32 := 0x1f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100
  let y : Hash32 := 0xe0e1e2e3e4e5e6e7e8e9eaebecedeeeff0f1f2f3f4f5f6f7f8f9fafbfcfdfeff
  let nf : Hash32 := 0x19d02a278eff7e183f7fa982794b36745ea462abcb4d3e09922c386488b86492
  let ivk : Ivk := 0x06afeaac89377e242ee900b7dd5a4d2dde2e27aa12d314b8a9853ebed7cb9d1a
  unless prfNfBytes x.toWireBytes y.toWireBytes == some nf.toWireBytes &&
      crhIvkBytes x.toWireBytes y.toWireBytes == some ivk &&
      (prfNfBytes x.toWireBytes (y.toWireBytes.push 0)).isNone do
    throw (IO.userError "Sapling hash byte or width mismatch")
  let g := Coordinates.group
  let w : SpendWitness := ⟨⟨List.replicate 32 0, by decide, 0⟩, g.spendBase, g.identity,
    0, 0, g.spendBase, 0, 0, g.spendBase, 0⟩
  -- Explicit derivation operands, not an accepted Spend or a proof witness claim.
  let d := Concrete.derive w
  unless d.nullifier == (0x95d30dc91812fe3463bf601b4709c6c2f8d13d9d8f5f0b7701c658d1c0ead0d2 : Hash32) &&
      d.nk.representation == 1 && d.rho.representation == g.spendBase.representation &&
      d.ivk == (0x6939716dd225664ff6ddcbe869d405cd14a4ab25a775486dab9748164eb9f0b : Ivk) do
    throw (IO.userError "Sapling position-zero / proving-scalar-zero derivation mismatch")
  IO.println "ok: Sapling PRF/CRH exact bytes and explicit position-zero derivation"
