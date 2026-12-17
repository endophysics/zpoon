module

public import Zcash.Encoding.Fields.CompositionExec
public import Zcash.Encoding.Words.Exec
public import Zcash.Pools.Sprout.Fields

@[expose] public section

namespace Zcash.Pools.Sprout.Fields

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Types

/-- Read one raw `uint64_t` without an intermediate byte slice. -/
def readUInt64 (cursor : Cursor) : Except DecodeError (UInt64 × Cursor) := do
  let (word, next) ← readLE 8 cursor
  pure (UInt64.ofNat word, next)

/-- Read the scalar prefix without allocating any opaque proof or ciphertext bytes. -/
def read (cursor : Cursor) : Except DecodeError (Scalars × Cursor) := do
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
  let (mac1, next) ← readHash32 afterMac0
  pure (Scalars.mk vpubOld vpubNew anchor (nullifier0, nullifier1)
    (commitment0, commitment1) ephemeralKey randomSeed (mac0, mac1), next)

/-- Append one raw `uint64_t` little-endian word. -/
def appendUInt64 (out : ByteArray) (value : UInt64) : ByteArray :=
  appendLE out 8 value.toNat

/-- Append the fixed scalar prefix in protocol order. -/
def append (out : ByteArray) (value : Scalars) : ByteArray :=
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
  value.macs.2.appendWireBytes out

end Zcash.Pools.Sprout.Fields
