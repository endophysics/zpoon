module

import Zcash.Primitives.Groth16.Verifier

open Zcash.Pools.Sapling Zcash.Primitives.Groth16
open Zcash.Pools.Sapling.Statement (SpendInputs OutputInputs)

example (key : SelectedKey .spend) (inputs : SpendInputs) (original : ByteArray)
    (h : checkSaplingProof key inputs original = .ok ()) :
    ∃ proof : Proof, proof.Valid ∧ proof.encode = original ∧
      Groth16Equation key.key (saplingExplicitInputs .spend inputs) proof :=
  checkSaplingProof_iff.mp h

example (key : SelectedKey .output) (inputs : OutputInputs) (proof : Proof)
    (admitted : proof.Valid)
    (equation : Groth16Equation key.key (saplingExplicitInputs .output inputs) proof) :
    checkSaplingProof key inputs proof.encode = .ok () :=
  checkSaplingProof_complete key inputs admitted equation

example (inputs : OutputInputs) (original : ByteArray)
    (h : checkSelectedSaplingProof .output inputs original = .ok ()) :
    ∃ key : SelectedKey .output, selectedKey .output = .ok key ∧ SaplingProofEquation key inputs original :=
  checkSelectedSaplingProof_iff.mp h

#print axioms Zcash.Primitives.Groth16.accumulate_point
#print axioms Zcash.Primitives.Groth16.accumulate_subgroup
#print axioms Zcash.Primitives.Groth16.pairing_eq_reference
#print axioms Zcash.Primitives.Groth16.verify_iff
#print axioms Zcash.Primitives.Groth16.verify_agrees_individual
#print axioms Zcash.Primitives.Groth16.PreparedKey.verify_iff
#print axioms Zcash.Primitives.Groth16.checkSaplingProof_iff
#print axioms Zcash.Primitives.Groth16.checkSelectedSaplingProof_iff
