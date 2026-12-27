module

public import Zcash.Pools.Orchard.Recovery.CommitmentDiversify
public import Zcash.Pools.Orchard.Recovery.Keys
public import Zcash.Primitives.Sinsemilla.Concrete

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

open Statement Zcash.Primitives.Pallas Zcash.Primitives.Sinsemilla

def noteDomain : Commitment := .note

def noteMessageDomain : ByteArray := noteDomain.message.label.toUTF8

def noteRandomnessDomain : ByteArray := (noteDomain.label ++ "-r").toUTF8

/-- `rcm` is a canonical scalar (including zero), not a base-field element and
    not the nonzero private-scalar type of the key-agreement sites. -/
def commitmentScalar (raw : ByteArray) : Option Scalar :=
  if h : raw.size = 32 ∧ number raw < scalarModulus then some ⟨number raw, h.2⟩ else none

def extractCommitmentX (p : Point) : ByteArray := le 32 p.extract.val

def extractCommitmentBytes (raw : ByteArray) : Option ByteArray :=
  (decodeBytes raw).map extractCommitmentX

/-- The selected incomplete hash. `chunks` pads the last word on the right. -/
def noteHash (msg : BitVec n) : Option Point :=
  fold Generators.S noteDomain.message.initial (chunks msg)

/-- Complete final addition, then canonical extraction, including the zero
    x-coordinate if cancellation produces the identity. -/
def blindExtract (r : Scalar) (point : Option Point) : Option ByteArray :=
  (blind noteDomain.randomness r point).map extractCommitmentX

/-- Typed protocol NoteCommit, with no possible framing or field admission error. -/
def noteCommit (r : Scalar) (gd pkd : Point) (value : UInt64) (rho psi : BaseField) : Option ByteArray :=
  blindExtract r (noteHash (noteCommitInput gd pkd value rho psi))

inductive CommitmentInputError where
  | width | noncanonicalRandomness
  deriving DecidableEq, BEq, Repr

/-- The raw recovery relation consumes the exact bit strings of `commitBits`.
    In particular arbitrary 32-byte `rho`/`psi` are not reduced modulo the
    Pallas base field, and bit 255 of each compressed point is retained.
    Source-canonical inputs correspond to `noteCommit`; `ok none` is only
    mathematical Sinsemilla bottom, distinct from a malformed request. -/
def noteCommitBytes (rcm gd pkd value rho psi : ByteArray) :
    Except CommitmentInputError (Option ByteArray) := do
  if !(decide (Operation.Commit rcm gd pkd value rho psi).Valid) then throw .width
  let some r := commitmentScalar rcm | throw .noncanonicalRandomness
  return blindExtract r (noteHash (BitVec.ofBoolListLE (commitBits gd pkd value rho psi)))

/-- Only these five primitive fields are replaced. Unsupported hash/message
    and base domains are not claimed by this specialization. In the owned
    domain, a partial Sinsemilla result never goes back to the provider. -/
def commitmentPrimitives (p : Primitives) : Primitives :=
  { p with
    hashToCurve := fun domain msg =>
      if domain == diversifyDomain then
        match GroupHash.hash domain.data.toList msg.data.toList with
        | some point => encode point
        | none => p.hashToCurve domain msg
      else p.hashToCurve domain msg
    sinsemilla := fun domain msg =>
      if domain == noteMessageDomain then
        if msg.length ≤ maxBits then (noteHash (BitVec.ofBoolListLE msg)).map encode
        else none
      else p.sinsemilla domain msg
    fixedBaseMul := fun domain raw =>
      if domain == noteRandomnessDomain then
        (commitmentScalar raw).map (fun r => encode (group.scale r noteDomain.randomness))
      else p.fixedBaseMul domain raw
    pointAdd := addBytes
    extractX := extractCommitmentBytes }

/-- The three states are unowned, locally refused, and locally computed bytes.
    Only Gd and Commit are owned. A malformed reached request is caught by
    replay's `Operation.Valid` check before dispatch. -/
def commitmentAnswer : Operation → Option (Option ByteArray)
  | .Gd d => some (diversifyBytes d)
  | .Commit r gd pkd value rho psi => some ((noteCommitBytes r gd pkd value rho psi).toOption.join)
  | _ => none

end Zcash.Pools.Orchard.Recovery
