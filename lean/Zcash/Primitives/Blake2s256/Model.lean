module

public import Zcash.Primitives.Blake2s256.Spec
public import Zcash.Primitives.Blake2s256.Compression.Spec

@[expose] public section

namespace Zcash.Primitives.Blake2s256.Model

open Compression.Spec (Word compress)

def padded (bytes : ByteArray) (i : Nat) : UInt8 := (bytes.data[i]?).getD 0

/-- Sequential unkeyed 32-byte digest parameter block: personal at bytes 24–31.
See BLAKE2 specification §2.8, Table 1, for optional parameter fields. -/
def parameterByte (p : Personalization) : Nat → UInt8
  | 0 => 32
  | 2 | 3 => 1
  | i => if i < 24 then 0 else padded p.val (i - 24)

def word (bytes : Nat → UInt8) (offset : Nat) : Word :=
  let b := fun i => (bytes (offset + i)).toBitVec
  ((b 3 ++ b 2) ++ b 1) ++ b 0

def initial (p : Personalization) : Vector Word 8 :=
  Vector.ofFn fun i => Compression.IV[i].toBitVec ^^^ word (parameterByte p) (4 * i.val)

def block (msg : ByteArray) (k : Nat) : Vector Word 16 :=
  Vector.ofFn fun i => word (padded msg) (64 * k + 4 * i.val)

def fullBlocks (p : Personalization) (msg : ByteArray) : Nat → Vector Word 8
  | 0 => initial p
  | k + 1 => compress 10 (fullBlocks p msg k) (block msg k)
      (BitVec.ofNat 64 (64 * (k + 1))) false

def blockCount (n : Nat) : Nat := max 1 ((n + 63) / 64)

def output (h : Vector Word 8) : Digest :=
  let bytes := Vector.ofFn fun i : Fin 32 =>
    UInt8.ofBitVec (h[i.val / 4].extractLsb' (8 * (i.val % 4)) 8)
  ⟨⟨bytes.toArray⟩, bytes.size_toArray⟩

/-- The total model uses counters modulo 2^64, while the standard nonwrapping
message domain has length strictly below 2^64. -/
def hash (p : Personalization) (msg : ByteArray) : Digest :=
  let k := blockCount msg.size - 1
  output (compress 10 (fullBlocks p msg k) (block msg k) (BitVec.ofNat 64 msg.size) true)

end Zcash.Primitives.Blake2s256.Model
