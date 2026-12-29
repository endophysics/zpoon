module

public import Zcash.Primitives.EthLib.Cryptography.Bls.Pairing
public import Zcash.Primitives.Groth16.Codec
public import Zcash.Primitives.Groth16.Verifier.Accumulator

@[expose] public section

namespace Zcash.Primitives.Groth16

open EthLib.Cryptography.Bls (Fp G1 G2 MillerLines pairingCheck pairingCheckLines pairingLines)
open Zcash.Pools.Sapling (SaplingCircuitKind)
open Zcash.Pools

/-- The inverse terms are on the G2 side, so their Miller lines can be reused. -/
def verificationPairs (vk : VerifyingKey) (proof : Proof) (acc : G1) : Array (G1 × G2) :=
  #[(proof.a, proof.b), (vk.alpha, G1.neg vk.beta), (acc, G1.neg vk.gamma), (proof.c, G1.neg vk.delta)]

/-- Run one signed pairing check, after consuming the entire explicit input and IC vectors. -/
def verify (vk : VerifyingKey) (inputs : List Sapling.Fr) (proof : Proof) : Bool :=
  match accumulate vk.ic inputs with
  | none => false
  | some acc => pairingCheck (verificationPairs vk proof acc)

/-- Cached lines are bound to this exact typed key, not to an external label
    or to a caller-supplied array of unverified lines. -/
structure PreparedKey where
  key : VerifyingKey
  negBeta : Option (MillerLines Fp)
  negGamma : Option (MillerLines Fp)
  negDelta : Option (MillerLines Fp)
  negBeta_eq : negBeta = pairingLines (G1.neg key.beta)
  negGamma_eq : negGamma = pairingLines (G1.neg key.gamma)
  negDelta_eq : negDelta = pairingLines (G1.neg key.delta)

def prepare (vk : VerifyingKey) : PreparedKey :=
  ⟨vk, pairingLines (G1.neg vk.beta), pairingLines (G1.neg vk.gamma), pairingLines (G1.neg vk.delta),
    rfl, rfl, rfl⟩

/-- The only uncached Miller lines are those of this proof's B point. -/
def PreparedKey.verify (pvk : PreparedKey) (inputs : List Sapling.Fr) (proof : Proof) : Bool :=
  match accumulate pvk.key.ic inputs with
  | none => false
  | some acc => pairingCheckLines #[(proof.a, pairingLines proof.b),
      (pvk.key.alpha, pvk.negBeta), (acc, pvk.negGamma), (proof.c, pvk.negDelta)]

theorem PreparedKey.verify_eq (pvk : PreparedKey) (inputs : List Sapling.Fr) (proof : Proof) :
    pvk.verify inputs proof = Groth16.verify pvk.key inputs proof := by
  unfold PreparedKey.verify Groth16.verify
  rw [pvk.negBeta_eq, pvk.negGamma_eq, pvk.negDelta_eq]
  split
  · rfl
  · apply congrArg pairingCheckLines
    rw [← Array.toList_inj]
    simp [verificationPairs]

/-- The source instance order, with no extra constant-one input. -/
def saplingExplicitInputs (k : SaplingCircuitKind) (inputs : k.Inputs) : List Sapling.Fr :=
  (k.instances inputs).map Sapling.Statement.Jubjub.toField

@[simp] theorem saplingExplicitInputs_length (k : SaplingCircuitKind) (inputs : k.Inputs) :
    (saplingExplicitInputs k inputs).length = k.arity := by simp [saplingExplicitInputs]

theorem sapling_primary_eq (k : SaplingCircuitKind) (inputs : k.Inputs) :
    k.primary inputs = 1 :: saplingExplicitInputs k inputs := rfl

inductive CheckError where
  | key : DecodeError → CheckError
  | proof : DecodeError → CheckError
  | equation
  deriving Repr

/-- Check the exact original bytes against a key selected for this input family. -/
def checkSaplingProof {k : SaplingCircuitKind} (key : SelectedKey k) (inputs : k.Inputs)
    (bytes : ByteArray) : Except CheckError Unit :=
  match decodeProof bytes with
  | .error err => .error (.proof err)
  | .ok proof =>
    if verify key.key (saplingExplicitInputs k inputs) proof then .ok () else .error .equation

/-- Select the fixed key for this family before checking the exact proof bytes. -/
def checkSelectedSaplingProof (k : SaplingCircuitKind) (inputs : k.Inputs)
    (bytes : ByteArray) : Except CheckError Unit :=
  match selectedKey k with
  | .error err => .error (.key err)
  | .ok key => checkSaplingProof key inputs bytes

end Zcash.Primitives.Groth16
