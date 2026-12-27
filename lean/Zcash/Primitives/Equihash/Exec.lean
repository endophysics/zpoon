module

public import Zcash.Primitives.Equihash.Codec
public import Zcash.Primitives.Blake2b.Digest
public import Zcash.Primitives.Blake2b.Model

@[expose] public section

namespace Zcash.Primitives.Equihash

open Spec

/-- The two profiles deployed by historical validation. Selection precedes all size arithmetic. -/
inductive Profile where
  | n200k9 | n48k5
  deriving DecidableEq, Repr

def Profile.select (n k : Nat) : Option Profile :=
  if n = 200 ∧ k = 9 then some .n200k9
  else if n = 48 ∧ k = 5 then some .n48k5 else none

def Profile.params : Profile → Spec.Params
  | .n200k9 => ⟨200, 9, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | .n48k5 => ⟨48, 5, by decide, by decide, by decide, by decide, by decide, by decide⟩

def Profile.count (p : Profile) : Nat := 2 ^ p.params.k

def Profile.indexWidth (p : Profile) : Nat := p.params.digitBits + 1

def Profile.solutionBytes (p : Profile) : Nat := p.count * p.indexWidth / 8

def Profile.hashBytes (p : Profile) : Nat := (genHashParams p.params).len

/-- The bounds reserve one leaf per original occurrence; no deduplication or whole-space search. -/
structure WorkBound where
  decodedIndices : Nat
  decodedBits : Nat
  leafHashes : Nat
  compressions : Nat
  xorBits : Nat
  duplicateComparisons : Nat
  orderComparisons : Nat
  deriving Repr

def Profile.bounds (p : Profile) : WorkBound :=
  ⟨p.count, p.count * p.indexWidth, p.count, 2 * p.count,
    (p.count - 1) * p.params.n, p.count * (p.count - 1) / 2, p.count - 1⟩

def bytes (array : ByteArray) : List Byte := array.data.toList.map UInt8.toBitVec

def hashWith (hash : (n : Nat) → 0 < n → n ≤ 64 → Vector UInt8 16 → ByteArray → Vector UInt8 n) :
    HashFn := fun p msg =>
  let personal : Vector UInt8 16 := ⟨p.personal.toList.toArray.map UInt8.ofBitVec, by simp⟩
  let digest := hash p.len p.len_pos p.len_le personal ⟨msg.toArray.map UInt8.ofBitVec⟩
  ⟨digest.toList.map UInt8.toBitVec, by simp⟩

/-- The Eq. §5.4.1.11 interpretation uses the independently specified BLAKE parameter block. -/
def modelHash : HashFn := hashWith Blake2b.Spec.hashSized

def execHash : HashFn := hashWith Blake2b.hashSized

/-- Spec §7.7.1: original 140-byte PoW header, canonical encoding, and the independent
    quantified index, birthday, collision and ordering relation. -/
def Valid (p : Profile) (powheader solution : ByteArray) : Prop :=
  powheader.size = 140 ∧ ∃ indices, EncodesSolution p.params (bytes solution) indices ∧
    ValidSolution modelHash p.params (bytes powheader) indices

/-- One operational row's untrimmed XOR; its ordered original indices are the reducer input. -/
def merge (digit r : Nat) (left right : List Nat) (x y : Bits) : Option Bits :=
  if (x.drop (r * digit)).take digit == (y.drop (r * digit)).take digit &&
      left.headD 0 <= right.headD 0 && left.all (fun j => !(right.contains j)) then
    some (xor x y)
  else none

/-- Bottom-up balanced reconstruction. Each visited leaf hashes exactly its one supplied index. -/
def reduce (digit : Nat) (leaf : Nat → Bits) : Nat → List Nat → Option Bits
  | 0, [j] => some (leaf j)
  | 0, _ => none
  | r + 1, indices => do
    let left := indices.take (2 ^ r)
    let right := indices.drop (2 ^ r)
    let x ← reduce digit leaf r left
    let y ← reduce digit leaf r right
    merge digit r left right x y

/-- Output of reconstruction includes the remaining digit, which must also be zero. -/
def rootZero (digit depth : Nat) (root : Bits) : Bool :=
  (root.drop (depth * digit)).take digit == zeros digit

inductive Refusal where
  | unsupportedProfile | budget | fixedHeaderLength
  deriving DecidableEq, Repr

/-- Budget is a cap on leaf work, not a consensus validity rule. A wrong solution length is a
    negative verdict, not a truncating parse. The input excludes solution framing and payload. -/
def verifyProfile (p : Profile) (budget : Nat) (powheader solution : ByteArray) : Except Refusal Bool :=
  if budget < p.count then .error .budget
  else if powheader.size ≠ 140 then .error .fixedHeaderLength
  else if solution.size ≠ p.solutionBytes then .ok false
  else
    let indices := chunks p.indexWidth p.count (bitsOfBytes (bytes solution))
    let result := reduce p.params.digitBits (X0 execHash p.params (bytes powheader)) p.params.k indices
    .ok (result.any (rootZero p.params.digitBits p.params.k))

/-- Exact input verifier for the two historical profiles. Unknown parameters stop before decoding. -/
def verify (n k budget : Nat) (powheader solution : ByteArray) : Except Refusal Bool :=
  match Profile.select n k with
  | none => .error .unsupportedProfile
  | some p => verifyProfile p budget powheader solution

end Zcash.Primitives.Equihash
