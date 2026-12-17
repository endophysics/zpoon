module

public import Zcash.Encoding.Fields.CompositionExec
public import Zcash.Encoding.Words.Exec
public import Zcash.Pools.Sapling.WireV4.Spec

@[expose] public section

namespace Zcash.Pools.Sapling.WireV4

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

namespace Spend

/-- Read one V4 Sapling spend without allocating proof or signature byte arrays. -/
def read (cursor : Cursor) : Except DecodeError (View × Cursor) := do
  if !(wireBytes ≤ cursor.remaining) then
    throw .truncated
  let (cv, afterCv) ← readHash32 cursor
  let (anchor, afterAnchor) ← readHash32 afterCv
  let (nullifier, afterNullifier) ← readHash32 afterAnchor
  let (rk, afterRk) ← readHash32 afterNullifier
  let afterProof ← consume proofBytes afterRk
  let next ← consume spendAuthSigBytes afterProof
  pure ({ span := { start := cursor.position, stop := next.position }, cv, anchor, nullifier, rk }, next)

/-- Read exactly one bounded V4 Sapling spend description. -/
def readExact (cursor : Cursor) : Except DecodeError View := do
  let (view, next) ← read cursor
  if next.position = cursor.limit then pure view else throw .trailingBytes

/-- Append one materialized V4 Sapling spend description. -/
def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := value.cv.appendWireBytes out
  let out := value.anchor.appendWireBytes out
  let out := value.nullifier.appendWireBytes out
  let out := value.rk.appendWireBytes out
  let out := out.fastAppend value.proof
  out.fastAppend value.spendAuthSig

/-- Encode a V4 Sapling spend only when its opaque fields have their fixed widths. -/
def encode (value : Value) : Option ByteArray :=
  if value.WellFormed then some (append ByteArray.empty value) else none

end Spend

namespace Output

/-- Read one V4 Sapling output without allocating ciphertext or proof byte arrays. -/
def read (cursor : Cursor) : Except DecodeError (View × Cursor) := do
  if !(wireBytes ≤ cursor.remaining) then
    throw .truncated
  let (cv, afterCv) ← readHash32 cursor
  let (cmu, afterCmu) ← readHash32 afterCv
  let (ephemeralKey, afterEphemeral) ← readHash32 afterCmu
  let afterEnc ← consume encCiphertextBytes afterEphemeral
  let afterOut ← consume outCiphertextBytes afterEnc
  let next ← consume proofBytes afterOut
  pure ({ span := { start := cursor.position, stop := next.position }, cv, cmu, ephemeralKey }, next)

/-- Read exactly one bounded V4 Sapling output description. -/
def readExact (cursor : Cursor) : Except DecodeError View := do
  let (view, next) ← read cursor
  if next.position = cursor.limit then pure view else throw .trailingBytes

/-- Append one materialized V4 Sapling output description. -/
def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := value.cv.appendWireBytes out
  let out := value.cmu.appendWireBytes out
  let out := value.ephemeralKey.appendWireBytes out
  let out := out.fastAppend value.encCiphertext
  let out := out.fastAppend value.outCiphertext
  out.fastAppend value.proof

/-- Encode a V4 Sapling output only when its opaque fields have their fixed widths. -/
def encode (value : Value) : Option ByteArray :=
  if value.WellFormed then some (append ByteArray.empty value) else none

end Output

end Zcash.Pools.Sapling.WireV4
