import Zcash.Encoding.Fields.CompositionExec
import Zcash.Encoding.Words.Exec
import Zcash.Pools.Sprout.Wire.Spec

namespace Zcash.Pools.Sprout.Wire

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Types

/-- Read one raw `uint64_t` without an intermediate byte slice. -/
def readUInt64 (cursor : Cursor) : Except DecodeError (UInt64 × Cursor) := do
  let (word, next) ← readLE 8 cursor
  pure (UInt64.ofNat word, next)


/-- Decode exactly one raw pre-Sapling JoinSplit prefix. A single initial
1802-byte bounds check eliminates partial opaque reads and no proof or
ciphertext byte array is allocated. -/
def read (cursor : Cursor) : Except DecodeError (View × Cursor) := do
  if !(wireBytes ≤ cursor.remaining) then
    throw .truncated
  let (vpubOld, afterOld) ← readUInt64 cursor
  let (vpubNew, afterNew) ← readUInt64 afterOld
  let (anchor, afterAnchor) ← readHash32 afterNew
  let (nullifier0, afterNullifier0) ← readHash32 afterAnchor
  let (nullifier1, afterNullifier1) ← readHash32 afterNullifier0
  let (commitment0, afterCommitment0) ← readHash32 afterNullifier1
  let (commitment1, afterCommitment1) ← readHash32 afterCommitment0
  let (ephemeralKey, afterEphemeral) ← readHash32 afterCommitment1
  let (randomSeed, afterRandom) ← readHash32 afterEphemeral
  let (mac0, afterMac0) ← readHash32 afterRandom
  let (mac1, afterMac1) ← readHash32 afterMac0
  let afterProof ← consume proofBytes afterMac1
  let afterCiphertext0 ← consume ciphertextBytes afterProof
  let next ← consume ciphertextBytes afterCiphertext0
  let view : View :=
    { span := { start := cursor.position, stop := next.position }
      vpubOld := vpubOld
      vpubNew := vpubNew
      anchor := anchor
      nullifiers := (nullifier0, nullifier1)
      commitments := (commitment0, commitment1)
      ephemeralKey := ephemeralKey
      randomSeed := randomSeed
      macs := (mac0, mac1) }
  pure (view, next)

/-- Exact framing for one JoinSplit in a bounded cursor view. -/
def readExact (cursor : Cursor) : Except DecodeError View := do
  let (view, next) ← read cursor
  if next.position = cursor.limit then pure view else throw .trailingBytes

/-- Append one raw `uint64_t` little-endian word. -/
def appendUInt64 (out : ByteArray) (value : UInt64) : ByteArray :=
  appendLE out 8 value.toNat

/-- Append one raw JoinSplit value to an accumulator; its caller checks the
representation domain with `Value.WellFormed`. -/
def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := appendUInt64 out value.vpubOld
  let out := appendUInt64 out value.vpubNew
  let out := value.anchor.appendWireBytes out
  let out := value.nullifiers.1.appendWireBytes out
  let out := value.nullifiers.2.appendWireBytes out
  let out := value.commitments.1.appendWireBytes out
  let out := value.commitments.2.appendWireBytes out
  let out := value.ephemeralKey.appendWireBytes out
  let out := value.randomSeed.appendWireBytes out
  let out := value.macs.1.appendWireBytes out
  let out := value.macs.2.appendWireBytes out
  let out := out.fastAppend value.proof
  let out := out.fastAppend value.ciphertexts.1
  out.fastAppend value.ciphertexts.2

/-- Encode one complete, fixed-width raw record. -/
def encode (value : Value) : Option ByteArray :=
  if value.WellFormed then some (append ByteArray.empty value) else none

/-- The native checker on the same raw word. -/
def nativeMonetary (maxMoney : Int) (word : UInt64) : Bool :=
  0 ≤ nativeCAmount word && nativeCAmount word ≤ maxMoney

/-- Native two-vpub monetary and exclusive-disposition decision, stated through
the existing JoinSplit validity predicate. -/
def nativeValidJoinSplit (maxMoney : Int) (view : View) : Bool :=
  Zcash.Pools.Sprout.validJoinSplit maxMoney (nativeFields view)

def hasBCTV14G1Lead (bytes : ByteArray) (offset : Nat) : Bool :=
  byteAt bytes offset == some (UInt8.ofNat 0x02) ||
    byteAt bytes offset == some (UInt8.ofNat 0x03)

def hasBCTV14G2Lead (bytes : ByteArray) (offset : Nat) : Bool :=
  byteAt bytes offset == some (UInt8.ofNat 0x0a) ||
    byteAt bytes offset == some (UInt8.ofNat 0x0b)

/-- Executable BCTV14 PHGR lead-byte shape check over an explicitly bounded
296-byte proof span. -/
def bctv14PrefixShape (bytes : ByteArray) (proof : Span) : Bool :=
  decide (proof.start ≤ proof.stop) && decide (proof.stop ≤ bytes.size) &&
    proof.length == proofBytes &&
    hasBCTV14G1Lead bytes (proof.start + 0) &&
    hasBCTV14G1Lead bytes (proof.start + 33) &&
    hasBCTV14G2Lead bytes (proof.start + 66) &&
    hasBCTV14G1Lead bytes (proof.start + 131) &&
    hasBCTV14G1Lead bytes (proof.start + 164) &&
    hasBCTV14G1Lead bytes (proof.start + 197) &&
    hasBCTV14G1Lead bytes (proof.start + 230) &&
    hasBCTV14G1Lead bytes (proof.start + 263)

end Zcash.Pools.Sprout.Wire
