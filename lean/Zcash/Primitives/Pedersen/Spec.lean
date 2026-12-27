module

public import Zcash.Pools.Sapling.Statement.JubjubGroup
public import Zcash.Primitives.Blake2s256.Spec

@[expose] public section

namespace Zcash.Primitives.Pedersen

open Zcash.Pools.Sapling.Statement

abbrev Domain := Blake2s256.Personalization
abbrev Generator := Domain → Fin (2 ^ 32) → Option {p : Point // Coordinates.group.InSubgroup p}

/-- The caller bounds both storage and work. A base lookup is indexed by the
    exact domain and zero-based segment number (encoded by LE32 in the protocol). -/
structure Request where
  domain : Domain
  width : Nat
  bits : BitVec width
  budget : Nat

inductive Error where
  | empty
  | budget
  | segmentIndex
  | missingBase (index : Nat)
  deriving Repr, DecidableEq

def chunkCount (width : Nat) : Nat := (width + 2) / 3

def segmentCount (width : Nat) : Nat := (chunkCount width + 62) / 63

def segmentLength (width segment : Nat) : Nat := min 63 (chunkCount width - 63 * segment)

def signedDigit (a b sign : Bool) : Int :=
  (1 - 2 * Int.ofNat sign.toNat) * (1 + Int.ofNat a.toNat + 2 * Int.ofNat b.toNat)

/-- Out-of-range positions are zero *bits*, not bytes; only the last chunk
    is padded. This is separate from any byte representation of the input. -/
def window (bits : BitVec width) (chunk : Nat) : Int :=
  signedDigit (bits.getLsbD (3 * chunk)) (bits.getLsbD (3 * chunk + 1))
    (bits.getLsbD (3 * chunk + 2))

/-- The source weights restart at 16^0 for every segment. -/
def segment (bits : BitVec width) (index : Nat) : Int :=
  ((List.range (segmentLength width index)).map fun j =>
    window bits (63 * index + j) * 16 ^ j).sum

/-- Mathematical meaning for an already identified family of generators.
    No scalar reduction or representation-level group operations occur here.
    This helper's empty sum is zero; the checked public request rejects it. -/
def pointSpec (bits : BitVec width) (base : Nat → Jubjub.Affine) : Jubjub.Affine :=
  ((List.range (segmentCount width)).map fun i => segment bits i • base i).sum

def commitSpec (bits : BitVec width) (base : Nat → Jubjub.Affine)
    (randomnessBase : Jubjub.Affine) (randomness : Int) : Jubjub.Affine :=
  pointSpec bits base + randomness • randomnessBase

end Zcash.Primitives.Pedersen
