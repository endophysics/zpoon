module

public import Zcash.Pools.Sprout
public import Zcash.Primitives.Blake2b256.Spec

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Types (Hash32)
open Zcash.Pools.Sprout (ProofRevision)
open Zcash.Encoding.Fields (appendLE)
open Zcash.Primitives.Blake2b256 (Personalization)

/-- Logical Sprout statement inputs. Each `Hash32` retains exactly 32 original
wire bytes in little-endian `uint256` order; it is not a reduced field word.
The two public values are unsigned 64-bit statement values. Contextual amount
admission is separate. -/
structure PublicInputs where
  anchor : Hash32
  nullifier0 : Hash32
  nullifier1 : Hash32
  commitment0 : Hash32
  commitment1 : Hash32
  vpubOld : UInt64
  vpubNew : UInt64
  hSig : Hash32
  mac0 : Hash32
  mac1 : Hash32
  deriving DecidableEq, BEq

inductive SignatureRevision where
  | preCanopy
  | canopy
  deriving DecidableEq, BEq, Repr

/-- Original Ed25519 encodings and the raw 32-byte signing digest, not a
signature with a Script hash-type suffix or a re-encoded point. -/
structure SignatureInput where
  revision : SignatureRevision
  key : ByteArray
  signature : ByteArray
  message : ByteArray
  deriving DecidableEq, BEq

instance : Repr SignatureInput where
  reprPrec input prec := reprPrec (input.revision, input.key.data, input.signature.data, input.message.data) prec

def hSigPersonalization : Personalization := ⟨"ZcashComputehSig".toUTF8, by decide⟩

/-- The order and original encodings agree with both pinned source lanes. -/
def hSigMessage (seed nf0 nf1 : Hash32) (key : ByteArray) : ByteArray :=
  let out := seed.appendWireBytes (ByteArray.emptyWithCapacity 128)
  let out := nf0.appendWireBytes out
  let out := nf1.appendWireBytes out
  out.fastAppend key

/-- Physical byte ordering used by the C++ `witness_map` and by Zebra's
`joinsplit_to_item`. This ordering is not the logical tuple order. -/
def PublicInputs.packingBytes (inputs : PublicInputs) : ByteArray :=
  let out := inputs.anchor.appendWireBytes (ByteArray.emptyWithCapacity 272)
  let out := inputs.hSig.appendWireBytes out
  let out := inputs.nullifier0.appendWireBytes out
  let out := inputs.mac0.appendWireBytes out
  let out := inputs.nullifier1.appendWireBytes out
  let out := inputs.mac1.appendWireBytes out
  let out := inputs.commitment0.appendWireBytes out
  let out := inputs.commitment1.appendWireBytes out
  let out := appendLE out 8 inputs.vpubOld.toNat
  appendLE out 8 inputs.vpubNew.toNat

/-- Setup and verifier key identity (SHA-256 of the selected verification key,
not of the full parameters including the proving key). -/
def keySha256 : ProofRevision → String
  | .phgr => "4bd498dae0aacfd8e98dc306338d017d9c08dd0918ead18172bd0aec2fc5df82"
  | .groth16 => "4f8894d5456596e912d8a55c138c155f338131ea4ec747847b5dd6dba5efabdc"

/-- Values at the proof validation boundary, not a proof of decoding,
subgroup membership, or satisfaction of the JoinSplit statement. -/
structure ProofInput where
  revision : ProofRevision
  keySha256 : String
  proof : ByteArray
  inputs : PublicInputs
  packed : List Nat
  deriving DecidableEq, BEq

/-- Scalar-field capacity, not its encoded width. The verifier's constant-one
target is implicit in its verifying key and not a primary-input row. -/
def capacity : ProofRevision → Nat
  | .phgr => 253
  | .groth16 => 254

/-- Use the bit at offset `index` in the input byte stream, MSB first. -/
def packingBit (bytes : ByteArray) (index : Nat) : Bool :=
  bytes[index / 8]!.toNat.testBit (7 - index % 8)

/-- Each chunk's first bit has coefficient 2⁰; the last chunk has no additional
source bits. The produced integers are unreduced and serialize as 32-byte LE
canonical field elements. -/
def packChunk (bytes : ByteArray) (start : Nat) : Nat → Nat
  | 0 => 0
  | width + 1 =>
    let word := packChunk bytes start width
    if packingBit bytes (start + width) then word ||| (1 <<< width) else word

def pack (revision : ProofRevision) (bytes : ByteArray) : List Nat :=
  let capacity := capacity revision
  let bitLength := bytes.size * 8
  (List.range ((bitLength + capacity - 1) / capacity)).map fun row =>
    let start := row * capacity
    packChunk bytes start (min capacity (bitLength - start))

end Zcash.Validation.Historical.JoinSplitPlan
