module

public import Zcash.Validation.Historical.JoinSplitPlan.Inputs

@[expose] public section

namespace Zcash.Pools.Sprout.Statement.Ed25519

open Zcash.Encoding.Fields (littleEndianValue)
open Zcash.Validation.Historical.JoinSplitPlan (SignatureInput)

def p : Nat := 2 ^ 255 - 19
def ell : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

/-- `-121665 / 121666 (mod p)`, in canonical field representation. -/
def d : Int := 37095705934669439343138083508754565189542113879843219016388785533085940283555

structure Point where
  x : Fin p
  y : Fin p

def identity : Point := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

def base : Point :=
  ⟨⟨15112221349535400772501151409588531511454012693041857206046113283949847762202, by decide⟩,
    ⟨46316835694926478169428394003475163141307993866256225615783033603165251855960, by decide⟩⟩

def congruent (a b : Int) : Prop := a % (p : Int) = b % (p : Int)

def Point.onCurve (q : Point) : Prop :=
  let x : Int := q.x.val
  let y : Int := q.y.val
  congruent (y ^ 2 - x ^ 2) (1 + d * x ^ 2 * y ^ 2)

/-- The selected consensus point decoder. The low 255 bits give a y-coordinate
reduced mod p. The sign bit chooses parity at nonzero x; x = 0 accepts either
sign, unlike strict RFC 8032 point decoding. -/
def Decodes (raw : Nat) (q : Point) : Prop :=
  raw < 2 ^ 256 ∧ q.y.val = (raw % 2 ^ 255) % p ∧
    q.onCurve ∧ (q.x.val = 0 ∨ q.x.val % 2 = raw / 2 ^ 255)

/-- Cross-multiplied complete twisted Edwards addition for a = -1.
There is no opaque signature-validity or whole-transaction primitive here. -/
def Adds (a b c : Point) : Prop :=
  let ax : Int := a.x.val
  let ay : Int := a.y.val
  let bx : Int := b.x.val
  let by' : Int := b.y.val
  let t := d * ax * bx * ay * by'
  a.onCurve ∧ b.onCurve ∧ c.onCurve ∧
    congruent ((c.x.val : Int) * (1 + t)) (ax * by' + ay * bx) ∧
    congruent ((c.y.val : Int) * (1 - t)) (ay * by' + ax * bx)

/-- Scalar multiplication as a mathematical relation, not a deployed
Ed25519 implementation. The derivation is logarithmic in the scalar. -/
inductive Scales : Nat → Point → Point → Prop where
  | zero (q : Point) : q.onCurve → Scales 0 q identity
  | even : 0 < n → Scales n q half → Adds half half out → Scales (2 * n) q out
  | odd : Scales n q half → Adds half half twice → Adds twice q out → Scales (2 * n + 1) q out

/-- These are original R encodings interpreted as LE words, not excluded
points; in particular this is not a prime-order check on the public key. -/
def excludedPreCanopyR : List Nat :=
  [0, 1,
   0x05fc536d880238b13933c6d305acdfd5f098eff289f4c345b027b2c28f95e826,
   0x7a03ac9277fdc74ec6cc392cfa53202a0f67100d760b3cba4fd84d3d706a17c7,
   0x85fc536d880238b13933c6d305acdfd5f098eff289f4c345b027b2c28f95e813,
   0xfa03ac9277fdc74ec6cc392cfa53202a0f67100d760b3cba4fd84d3d706a17b4,
   p - 1, p, p + 1, 2 * p - 1, 2 * p]

def rEncoding (input : SignatureInput) : Nat := littleEndianValue input.signature 0 32

def scalar (input : SignatureInput) : Nat := littleEndianValue input.signature 32 32

def keyEncoding (input : SignatureInput) : Nat := littleEndianValue input.key 0 32

def WellFormed (input : SignatureInput) : Prop :=
  input.key.size = 32 ∧ input.signature.size = 64 ∧ input.message.size = 32 ∧ scalar input < ell

/-- Residual operation: the 64 SHA-512 result bytes interpreted as an integer
in little-endian order (the first output byte has coefficient 2⁰). -/
abbrev Sha512 := ByteArray → BitVec 512

def challengeMessage (input : SignatureInput) : ByteArray :=
  ((input.signature.extract 0 32).fastAppend input.key).fastAppend input.message

def challenge (sha512 : Sha512) (input : SignatureInput) : Nat :=
  (sha512 (challengeMessage input)).toNat

/-- Protocol Ed25519 equation over the original R, public key and 32-byte
message. Before Canopy only R is checked against the protocol exclusion list.
After Canopy both sides use the cofactor and the exclusion list is not used. -/
def Valid (sha512 : Sha512) (input : SignatureInput) : Prop :=
  WellFormed input ∧ ∃ a r sb ka,
    Decodes (keyEncoding input) a ∧ Decodes (rEncoding input) r ∧
      Scales (scalar input) base sb ∧ Scales (challenge sha512 input) a ka ∧
      match input.revision with
      | .preCanopy => rEncoding input ∉ excludedPreCanopyR ∧ Adds r ka sb
      | .canopy => ∃ sb8 r8 ka8,
          Scales 8 sb sb8 ∧ Scales 8 r r8 ∧ Scales 8 ka ka8 ∧ Adds r8 ka8 sb8

/-- Separate meaning of the shipped non-ED25519_COMPAT libsodium 1.0.15
compatibility call (`ref10/open.c`). It rejects the all-zero key, reduces the
challenge scalar, and compares R to the canonical recomputed point bytes.
Do not silently treat this adapter as strict RFC decoding or claim that its
positive result already proves the protocol equation for an arbitrary key. -/
def LegacySodiumValid (sha512 : Sha512) (input : SignatureInput) : Prop :=
  input.revision = .preCanopy ∧ WellFormed input ∧ keyEncoding input ≠ 0 ∧
    rEncoding input ∉ ((2 * p + 1) :: excludedPreCanopyR) ∧ ∃ a r sb ka,
      Decodes (keyEncoding input) a ∧
      rEncoding input = r.y.val + 2 ^ 255 * (r.x.val % 2) ∧
      Scales (scalar input) base sb ∧ Scales (challenge sha512 input % ell) a ka ∧ Adds r ka sb

end Zcash.Pools.Sprout.Statement.Ed25519
