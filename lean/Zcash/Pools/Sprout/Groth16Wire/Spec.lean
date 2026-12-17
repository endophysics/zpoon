module

public import Zcash.Encoding.Fields.CompositionSpec
public import Zcash.Pools.Sprout.Fields

@[expose] public section

namespace Zcash.Pools.Sprout.Groth16Wire

open Zcash.Encoding.Fields
open Zcash.Types

/-- The Sapling-era Sprout JoinSplit contains a 192-byte Groth16 proof. -/
def proofBytes : Nat := 192

def ciphertextBytes : Nat := 601

/-- Shared scalar prefix: two uint64 values and nine Hash32 fields. -/
def scalarBytes : Nat := Zcash.Pools.Sprout.Fields.scalarBytes

/-- Complete serialized width of a Groth16 Sprout JoinSplit. -/
def wireBytes : Nat := 1698

/-- A complete raw Groth16 Sprout JoinSplit. -/
structure Value extends Zcash.Pools.Sprout.Fields.Scalars where
  proof : ByteArray
  ciphertexts : ByteArray × ByteArray
  deriving DecidableEq

/-- Representation-domain conditions for the opaque fixed-width components. -/
def Value.WellFormed (value : Value) : Prop :=
  value.proof.size = proofBytes ∧
    value.ciphertexts.1.size = ciphertextBytes ∧ value.ciphertexts.2.size = ciphertextBytes

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed
  infer_instance

/-- A parsed Groth16 JoinSplit retains shared scalar fields plus one whole-record span.
Opaque contents remain zero-copy source spans. -/
structure View extends Zcash.Pools.Sprout.Fields.Scalars where
  span : Span
  deriving DecidableEq

namespace View

/-- The Groth16 proof immediately follows the common scalar prefix. -/
def proofSpan (view : View) : Span :=
  { start := view.span.start + scalarBytes, stop := view.span.start + scalarBytes + proofBytes }

/-- First Sprout note ciphertext. -/
def firstCiphertextSpan (view : View) : Span :=
  { start := view.span.start + scalarBytes + proofBytes,
    stop := view.span.start + scalarBytes + proofBytes + ciphertextBytes }

/-- Second Sprout note ciphertext. -/
def secondCiphertextSpan (view : View) : Span :=
  { start := view.span.start + scalarBytes + proofBytes + ciphertextBytes,
    stop := view.span.start + scalarBytes + proofBytes + ciphertextBytes + ciphertextBytes }

/-- Materialize the raw opaque fields from the supplied backing bytes. -/
def materialize (bytes : ByteArray) (view : View) : Value :=
  ⟨view.toScalars, view.proofSpan.extract bytes,
    (view.firstCiphertextSpan.extract bytes, view.secondCiphertextSpan.extract bytes)⟩

end View

/-- The complete independent source grammar for the Groth16 layout. -/
def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.span.start = cursor.position ∧
  view.span.stop = next.position ∧
  ∃ afterScalars afterProof afterCiphertext0,
    Zcash.Pools.Sprout.Fields.ScalarWireSpec cursor view.toScalars afterScalars ∧
    BytesSpec proofBytes afterScalars view.proofSpan afterProof ∧
    BytesSpec ciphertextBytes afterProof view.firstCiphertextSpan afterCiphertext0 ∧
    BytesSpec ciphertextBytes afterCiphertext0 view.secondCiphertextSpan next

/-- Value-level grammar connected to a zero-copy source view. -/
def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ View.materialize cursor.bytes view = value

/-- The source and native projections use the same raw-word adapters as BCTV14. -/
abbrev sourceMonetary := Zcash.Pools.Sprout.Fields.sourceMonetary
abbrev nativeMonetary := Zcash.Pools.Sprout.Fields.nativeMonetary

/-- Source projection of the retained JoinSplit fields. -/
def sourceFields (view : View) : Zcash.Pools.Sprout.JoinSplit :=
  Zcash.Pools.Sprout.Fields.sourceFields view.toScalars

/-- Native signed-CAmount projection of the retained JoinSplit fields. -/
def nativeFields (view : View) : Zcash.Pools.Sprout.JoinSplit :=
  Zcash.Pools.Sprout.Fields.nativeFields view.toScalars

/-- Native monetary and exclusive-disposition decision over a raw view. -/
def nativeValidJoinSplit (maxMoney : Int) (view : View) : Bool :=
  Zcash.Pools.Sprout.Fields.nativeValidJoinSplit maxMoney view.toScalars

end Zcash.Pools.Sprout.Groth16Wire
