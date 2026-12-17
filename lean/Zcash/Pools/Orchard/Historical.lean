module

public import Zcash.Types

@[expose] public section

namespace Zcash.Pools.Orchard.Historical

open Zcash.Types

/-- The historical Orchard verifier has three supported circuit revisions.
The post-NU6.3 revision applies to both Orchard and Ironwood Actions. -/
inductive CircuitRevision where
  | insecurePreNu62
  | fixedPostNu62
  | postNu63
  deriving DecidableEq, BEq

/-- Contextual Action fields in serialization order. Proofs, ciphertexts and
signatures stay in the original bytes. Even a disabled spend or output still
has a serialized nullifier or commitment. -/
structure Action where
  nullifier : Hash32
  commitment : Hash32
  deriving DecidableEq, BEq

structure Bundle where
  enableSpends : Bool
  enableOutputs : Bool
  valueBalance : Int
  anchor : Hash32
  actions : List Action
  /-- Byte length of this pool's actual serialized proof field. -/
  proofLength : Nat
  /-- Bit 2 of the wire flags, not the implicit pre-NU6.3 circuit policy. -/
  enableCrossAddress : Bool := false
  deriving DecidableEq, BEq

/-- ZIP-224, empty depth-32 Sinsemilla tree; interpreted in uint256 display order. -/
def emptyRoot : Hash32 := 0x2fd8e51a03d9bbe2dd809831b1497aeb68a6e37ddf707ced4aa2d8dff13529ae

/-- Empty ZIP-224 frontier serialized with `write_frontier_v1`. -/
def emptyFrontier : ByteArray := ByteArray.empty.push 0

def balance (bundle : Option Bundle) : Int :=
  bundle.elim 0 Bundle.valueBalance

def actionCount (bundle : Option Bundle) : Nat :=
  bundle.elim 0 (·.actions.length)

def hasInputs (bundle : Option Bundle) : Bool :=
  bundle.any fun b => b.enableSpends && !b.actions.isEmpty

def hasOutputs (bundle : Option Bundle) : Bool :=
  bundle.any fun b => b.enableOutputs && !b.actions.isEmpty

def validBundle (maxMoney : Int) (bundle : Option Bundle) : Bool :=
  bundle.all fun b => !b.actions.isEmpty && b.actions.length < 65536 &&
    (b.enableSpends || b.enableOutputs) && -maxMoney ≤ b.valueBalance && b.valueBalance ≤ maxMoney

/-- ZIP-257's actual proof-byte formula for the fixed post-NU6.2 circuit. -/
def canonicalProofLength (actions : Nat) : Nat := 2720 + 2272 * actions

/-- Independent source arithmetic for a serialized proof field. -/
def SourceProofLength (actions proofLength : Nat) : Prop :=
  proofLength = 2720 + 2272 * actions

/-- A missing bundle carries no proof field and therefore needs no base proof
length. Present bundles are measured from the projected serialized field. -/
def SourceCanonicalProofLength : Option Bundle → Prop
  | none => True
  | some bundle => SourceProofLength bundle.actions.length bundle.proofLength

def canonicalProofLengthValid (bundle : Option Bundle) : Bool :=
  bundle.all fun data => data.proofLength == canonicalProofLength data.actions.length

theorem canonicalProofLengthValid_iff (bundle : Option Bundle) :
    canonicalProofLengthValid bundle = true ↔ SourceCanonicalProofLength bundle := by
  cases bundle <;> simp [canonicalProofLengthValid, SourceCanonicalProofLength, SourceProofLength,
    canonicalProofLength]

/-- ZIP-224/Protocol §7.1.2; the reserved-bit and canonical encoding checks
belong to the faithful native decoder, not to a Boolean projection. -/
def SourceBundle (maxMoney : Int) : Option Bundle → Prop
  | none => True
  | some b => b.actions ≠ [] ∧ b.actions.length < 2^16 ∧
      (b.enableSpends = true ∨ b.enableOutputs = true) ∧
      -maxMoney ≤ b.valueBalance ∧ b.valueBalance ≤ maxMoney

theorem validBundle_iff (maxMoney : Int) (bundle : Option Bundle) :
    validBundle maxMoney bundle = true ↔ SourceBundle maxMoney bundle := by
  cases bundle <;> simp [validBundle, SourceBundle, and_assoc]

end Zcash.Pools.Orchard.Historical
