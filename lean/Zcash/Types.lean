module

public import Zcash.Encoding.Fields.LittleEndian
public import Zcash.Encoding.Fields.Spec

@[expose] public section

namespace Zcash.Types

/-- A 256-bit numeric identity. Wire encodings of uint256 use little-endian
bytes; conventional display puts the most significant nibble first. Raw byte
length and hex syntax are checked before conversion into this type. -/
abbrev Hash32 := BitVec 256

namespace Hash32

def zero : Hash32 := 0

def value (hash : Hash32) : Nat := hash.toNat

/-- Convert a width-checked sequence of raw digest bytes in wire order. -/
def ofWireBytes32 (bytes : ByteArray) (_width : bytes.size = 32) : Hash32 :=
  BitVec.ofNat 256 (Zcash.Encoding.Fields.littleEndianValue bytes 0 32)

/-- Read exactly 32 bytes in little-endian wire order. -/
def ofWireBytes (bytes : ByteArray) : Option Hash32 :=
  if width : bytes.size = 32 then some (ofWireBytes32 bytes width) else none

/-- Append the canonical little-endian representation without a separate slice. -/
def appendWireBytes (out : ByteArray) (hash : Hash32) : ByteArray :=
  Zcash.Encoding.Fields.appendLE out 32 hash.toNat

def toWireBytes (hash : Hash32) : ByteArray :=
  appendWireBytes (ByteArray.emptyWithCapacity 32) hash

private def nibble (byte : UInt8) : Option Nat :=
  let n := byte.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else none

/-- Conventional fixed-width lowercase hexadecimal; not a wire decoder. -/
@[no_expose]
def ofDisplayHex (text : String) : Option Hash32 := do
  if text.utf8ByteSize != 64 then none else
    let mut value := 0
    for byte in text.toUTF8 do
      value := (value <<< 4) + (← nibble byte)
    pure (BitVec.ofNat 256 value)

/-- Conventional fixed-width lowercase hexadecimal of a natural number's low
256 bits. This is shared by numeric `Hash32` display and independent raw-byte
representations without constructing an intermediate byte array. -/
def displayHexNat (value : Nat) : String := Id.run do
  let mut out : String := ""
  for i in [:64] do
    let n := (value >>> (4 * (63 - i))) &&& 15
    out := out.push (Char.ofNat (if n < 10 then n + 48 else n + 87))
  return out

def displayHex (hash : Hash32) : String := displayHexNat hash.toNat

end Hash32

/-- Canonical transaction output reference. The second component is bounded at
projection, not modulo-reduced from a malformed wire input. Ordering compares
the unsigned 256-bit identity first, then the unsigned 32-bit output index. -/
structure OutPoint where
  hash : Hash32
  index : UInt32
  deriving Repr, DecidableEq, BEq

instance instOrdOutPoint : Ord OutPoint where
  compare := compareLex (compareOn OutPoint.hash) (compareOn OutPoint.index)

instance : Std.TransCmp (compare : OutPoint → OutPoint → Ordering) := by
  change Std.TransCmp (compareLex (compareOn OutPoint.hash) (compareOn OutPoint.index))
  infer_instance

instance : Std.LawfulEqCmp (compare : OutPoint → OutPoint → Ordering) where
  eq_of_compare := fun {left right} equal => by
    change compareLex (compareOn OutPoint.hash) (compareOn OutPoint.index) left right = .eq at equal
    rw [compareLex_eq_eq] at equal
    have hashes : left.hash = right.hash := Std.LawfulEqOrd.compare_eq_iff_eq.mp equal.1
    have indices : left.index = right.index := Std.LawfulEqOrd.compare_eq_iff_eq.mp equal.2
    cases left
    cases right
    simp_all

/-- Exact 288-bit trie key. It is never truncated to a host word or hash. -/
def OutPoint.key (point : OutPoint) : Nat :=
  point.hash.toNat * 4294967296 + point.index.toNat

def OutPoint.isNull (point : OutPoint) : Bool :=
  point.hash = 0 && point.index = 0xffffffff

def maxBlockBytes : Nat := 2_000_000
def maxTransactionBytes : Nat := 100_000
def maxScriptBytes : Nat := 10_000
def maxBlockSigops : Nat := 20_000

end Zcash.Types
