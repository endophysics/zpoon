module

public import Zcash.Encoding.Fields.CompositionSpec
public import Zcash.Encoding.Words.Spec

@[expose] public section

namespace Zcash.Pools.Sapling.WireV4

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

/- The V4 Sapling spend description retains opaque proof and authorization
signature bytes only when its zero-copy view is materialized. -/
namespace Spend

/-- Width of the V4 Groth16 proof carried by a Sapling spend. -/
def proofBytes : Nat := 192
/-- Width of the V4 Sapling spend authorization signature. -/
def spendAuthSigBytes : Nat := 64
/-- Serialized width of a V4 Sapling spend description. -/
def wireBytes : Nat := 384

structure Value where
  cv : Hash32
  anchor : Hash32
  nullifier : Hash32
  rk : Hash32
  proof : ByteArray
  spendAuthSig : ByteArray
  deriving DecidableEq

/-- Representation-domain condition for one materialized spend description. -/
def Value.WellFormed (value : Value) : Prop :=
  value.proof.size = proofBytes ∧ value.spendAuthSig.size = spendAuthSigBytes

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed
  infer_instance

/-- A V4 spend view retains scalar values and one source interval; opaque bytes
remain slices of caller-supplied backing storage. -/
structure View where
  span : Span
  cv : Hash32
  anchor : Hash32
  nullifier : Hash32
  rk : Hash32
  deriving DecidableEq

namespace View

/-- The proof follows the four 32-byte scalar fields. -/
def proofSpan (view : View) : Span :=
  { start := view.span.start + 128, stop := view.span.start + 320 }

/-- The spend authorization signature closes a V4 spend description. -/
def spendAuthSigSpan (view : View) : Span :=
  { start := view.span.start + 320, stop := view.span.start + 384 }

/-- Copy opaque material only on explicit materialization against supplied backing bytes. -/
def materialize (bytes : ByteArray) (view : View) : Value :=
  { cv := view.cv
    anchor := view.anchor
    nullifier := view.nullifier
    rk := view.rk
    proof := view.proofSpan.extract bytes
    spendAuthSig := view.spendAuthSigSpan.extract bytes }

end View

/-- Independent ordered grammar for a zero-copy V4 Sapling spend description. -/
def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.span.start = cursor.position ∧
  view.span.stop = next.position ∧
  ∃ afterCv afterAnchor afterNullifier afterRk afterProof,
    Hash32WireSpec cursor view.cv afterCv ∧
    Hash32WireSpec afterCv view.anchor afterAnchor ∧
    Hash32WireSpec afterAnchor view.nullifier afterNullifier ∧
    Hash32WireSpec afterNullifier view.rk afterRk ∧
    BytesSpec proofBytes afterRk view.proofSpan afterProof ∧
    BytesSpec spendAuthSigBytes afterProof view.spendAuthSigSpan next

/-- Value-level source relation through an exact zero-copy spend view. -/
def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ View.materialize cursor.bytes view = value

end Spend

/- The V4 Sapling output description retains encrypted material and proof
bytes only when its zero-copy view is materialized. -/
namespace Output

/-- Width of the V4 encrypted note ciphertext. -/
def encCiphertextBytes : Nat := 580
/-- Width of the V4 outgoing ciphertext. -/
def outCiphertextBytes : Nat := 80
/-- Width of the V4 Groth16 proof carried by a Sapling output. -/
def proofBytes : Nat := 192
/-- Serialized width of a V4 Sapling output description. -/
def wireBytes : Nat := 948

structure Value where
  cv : Hash32
  cmu : Hash32
  ephemeralKey : Hash32
  encCiphertext : ByteArray
  outCiphertext : ByteArray
  proof : ByteArray
  deriving DecidableEq

/-- Representation-domain condition for one materialized output description. -/
def Value.WellFormed (value : Value) : Prop :=
  value.encCiphertext.size = encCiphertextBytes ∧
    value.outCiphertext.size = outCiphertextBytes ∧
      value.proof.size = proofBytes

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed
  infer_instance

/-- A V4 output view retains scalar values and one source interval; opaque bytes
remain slices of caller-supplied backing storage. -/
structure View where
  span : Span
  cv : Hash32
  cmu : Hash32
  ephemeralKey : Hash32
  deriving DecidableEq

namespace View

/-- The encrypted note ciphertext follows the three 32-byte scalar fields. -/
def encCiphertextSpan (view : View) : Span :=
  { start := view.span.start + 96, stop := view.span.start + 676 }

/-- The outgoing ciphertext follows the encrypted note ciphertext. -/
def outCiphertextSpan (view : View) : Span :=
  { start := view.span.start + 676, stop := view.span.start + 756 }

/-- The Groth16 proof closes a V4 output description. -/
def proofSpan (view : View) : Span :=
  { start := view.span.start + 756, stop := view.span.start + 948 }

/-- Copy opaque material only on explicit materialization against supplied backing bytes. -/
def materialize (bytes : ByteArray) (view : View) : Value :=
  { cv := view.cv
    cmu := view.cmu
    ephemeralKey := view.ephemeralKey
    encCiphertext := view.encCiphertextSpan.extract bytes
    outCiphertext := view.outCiphertextSpan.extract bytes
    proof := view.proofSpan.extract bytes }

end View

/-- Independent ordered grammar for a zero-copy V4 Sapling output description. -/
def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.span.start = cursor.position ∧
  view.span.stop = next.position ∧
  ∃ afterCv afterCmu afterEphemeral afterEnc afterOut,
    Hash32WireSpec cursor view.cv afterCv ∧
    Hash32WireSpec afterCv view.cmu afterCmu ∧
    Hash32WireSpec afterCmu view.ephemeralKey afterEphemeral ∧
    BytesSpec encCiphertextBytes afterEphemeral view.encCiphertextSpan afterEnc ∧
    BytesSpec outCiphertextBytes afterEnc view.outCiphertextSpan afterOut ∧
    BytesSpec proofBytes afterOut view.proofSpan next

/-- Value-level source relation through an exact zero-copy output view. -/
def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ View.materialize cursor.bytes view = value

end Output

end Zcash.Pools.Sapling.WireV4
