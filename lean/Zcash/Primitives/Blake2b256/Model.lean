module

public import Zcash.Primitives.Blake2b256.Spec
public import Zcash.Primitives.Blake2b256.Compression.Spec

@[expose] public section

namespace Zcash.Primitives.Blake2b256.Model

open Compression.Spec (Word compress)

/-- Read the input as an infinite sequence with zero padding on the right. -/
def padded (bytes : ByteArray) (i : Nat) : UInt8 := (bytes.data[i]?).getD 0

/-- BLAKE2 specification §2.8, Table 1 (the optional fields are not specified
by RFC 7693). The 64 parameter bytes are `20 00 01 01`, 44 zeros, then the
16 personalization bytes. No key, salt, or tree parameters. -/
def parameterByte (p : Personalization) : Nat → UInt8
  | 0 => 32
  | 2 | 3 => 1
  | i => if i < 48 then 0 else padded p.val (i - 48)

/-- Little endian: the first byte is the least significant octet. -/
def word (bytes : Nat → UInt8) (offset : Nat) : Word :=
  let b := fun i => (bytes (offset + i)).toBitVec
  let high := ((b 7 ++ b 6) ++ b 5) ++ b 4
  (((high ++ b 3) ++ b 2) ++ b 1) ++ b 0

def initial (p : Personalization) : Vector Word 8 :=
  Vector.ofFn fun i => Compression.IV[i].toBitVec ^^^ word (parameterByte p) (8 * i.val)

def block (msg : ByteArray) (k : Nat) : Vector Word 16 :=
  Vector.ofFn fun i => word (padded msg) (128 * k + 8 * i.val)

/-- State after the first `k` complete, nonfinal blocks (RFC 7693 §3.3). -/
def fullBlocks (p : Personalization) (msg : ByteArray) : Nat → Vector Word 8
  | 0 => initial p
  | k + 1 => compress 12 (fullBlocks p msg k) (block msg k)
      (BitVec.ofNat 128 (128 * (k + 1))) false

/-- Ceiling division except the empty message also has one block. -/
def blockCount (n : Nat) : Nat := max 1 ((n + 127) / 128)

/-- Emit the low four words in little-endian order, not a display-order ID. -/
def output (h : Vector Word 8) : Digest :=
  let bytes := Vector.ofFn fun i : Fin 32 =>
    UInt8.ofBitVec (h[i.val / 8].extractLsb' (8 * (i.val % 8)) 8)
  ⟨⟨bytes.toArray⟩, bytes.size_toArray⟩

/-- Unkeyed, sequential BLAKE2b-256. Only the final compression sets the flag;
its count is the actual message length, not the padded length. The RFC domain
is `msg.size < 2^128`; the total interpretation uses modular counters beyond it. -/
def hash (p : Personalization) (msg : ByteArray) : Digest :=
  let k := blockCount msg.size - 1
  output (compress 12 (fullBlocks p msg k) (block msg k) (BitVec.ofNat 128 msg.size) true)

end Zcash.Primitives.Blake2b256.Model
