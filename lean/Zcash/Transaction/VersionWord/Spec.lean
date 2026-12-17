module

public import Zcash.Encoding.Fields.Spec
public import Zcash.Transaction.Historical

@[expose] public section

namespace Zcash.Transaction.VersionWord

open Zcash.Encoding

/-- The high bit of a serialized transaction version word. -/
def overwinterFlag : Nat := 2_147_483_648

/-- The number of values representable by a four-byte transaction version word. -/
def wordSize : Nat := 4_294_967_296

/-- The lossless four-byte transaction header field.

`original` is retained so that callers never have to reconstruct the encoded word
from its interpreted pieces. -/
structure Word where
  original : UInt32
  deriving DecidableEq, BEq, Repr

namespace Word

/-- The lower 31 source bits, before any format or consensus interpretation. -/
def raw (word : Word) : Nat := word.original.toNat % overwinterFlag

/-- The source high bit.  This is not an admission decision. -/
def overwintered (word : Word) : Bool := decide (overwinterFlag ≤ word.original.toNat)

/-- Reconstruct a word from the two lossless source pieces. -/
def fromSplit (raw : Nat) (overwintered : Bool) : Word :=
  ⟨UInt32.ofNat (raw + if overwintered then overwinterFlag else 0)⟩

/-- The constructor used by the fixed-width field reader. -/
def fromNat (value : Nat) : Word := ⟨UInt32.ofNat value⟩

/-- The independent relation between an original word and its source split. -/
def Split (word : Word) : Prop :=
  word.raw = word.original.toNat % overwinterFlag ∧
    word.overwintered = decide (overwinterFlag ≤ word.original.toNat)

end Word

/-- Independent meaning of one four-byte version field in a bounded cursor view.

The scalar relation fixes the exact source range and little-endian value.  `Split`
records the lower-31-bit and high-bit interpretation without applying format,
era, or network-admission policy. -/
def WireSpec (cursor : Fields.Cursor) (word : Word) (next : Fields.Cursor) : Prop :=
  Fields.LESpec 4 cursor word.original.toNat next ∧ Word.Split word

/-- The historical source-domain relation for the retained raw field. -/
def SourceField (word : Word) : Prop :=
  Historical.SourceVersionField (Int.ofNat word.raw)

/-- The historical effective-layout relation without replacing the retained raw field. -/
def SourceEffective (word : Word) (effective : Int) : Prop :=
  Historical.SourceEffectiveVersion (Int.ofNat word.raw) word.overwintered effective

/-- Derive the historical layout value while retaining the original source field. -/
def effectiveVersion (word : Word) : Int :=
  if word.overwintered then Int.ofNat word.raw else min 2 (Int.ofNat word.raw)

/-- Classification for a caller selecting only the V1 body. `unsupported`
means outside that selector; it is not a claim about legacy dispatch or admission. -/
inductive V1Dispatch where
  | v1 (word : Word)
  | unsupported (word : Word)
  deriving DecidableEq, Repr

/-- Exact original-word predicate for selecting the V1 body grammar. -/
def selectsV1 (word : Word) : Bool := word.original == UInt32.ofNat 1

end Zcash.Transaction.VersionWord
