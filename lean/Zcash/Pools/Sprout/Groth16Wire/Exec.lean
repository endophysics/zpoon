module

public import Zcash.Encoding.Fields.CompositionExec
public import Zcash.Pools.Sprout.FieldsExec
public import Zcash.Pools.Sprout.Groth16Wire.Spec

@[expose] public section

namespace Zcash.Pools.Sprout.Groth16Wire

open Zcash.Encoding.Fields

/-- Decode one raw Groth16 Sprout JoinSplit prefix. The initial whole-record
bounds check prevents partial opaque reads and keeps proof/ciphertext contents zero-copy. -/
def read (cursor : Cursor) : Except DecodeError (View × Cursor) := do
  if !(wireBytes ≤ cursor.remaining) then
    throw .truncated
  let (scalars, afterScalars) ← Zcash.Pools.Sprout.Fields.read cursor
  let afterProof ← consume proofBytes afterScalars
  let afterCiphertext0 ← consume ciphertextBytes afterProof
  let next ← consume ciphertextBytes afterCiphertext0
  pure (⟨scalars, { start := cursor.position, stop := next.position }⟩, next)

/-- Decode exactly one bounded Groth16 JoinSplit. -/
def readExact (cursor : Cursor) : Except DecodeError View := do
  let (view, next) ← read cursor
  if next.position = cursor.limit then pure view else throw .trailingBytes

/-- Append one complete Groth16 raw record. Callers establish `Value.WellFormed`. -/
def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := Zcash.Pools.Sprout.Fields.append out value.toScalars
  let out := out.fastAppend value.proof
  let out := out.fastAppend value.ciphertexts.1
  out.fastAppend value.ciphertexts.2

/-- Checked fixed-width encoding. -/
def encode (value : Value) : Option ByteArray :=
  if value.WellFormed then some (append ByteArray.empty value) else none

end Zcash.Pools.Sprout.Groth16Wire
