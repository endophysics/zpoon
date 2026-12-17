module

public import Zcash.Encoding.Fields.CompositionSpec
public import Zcash.Encoding.Words.Spec
public import Zcash.Pools.Sprout
public import Zcash.Pools.Sprout.Fields

@[expose] public section

namespace Zcash.Pools.Sprout.Wire

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Types

/-- The pre-Sapling JoinSplit encoding contains a 296-byte PHGR proof and two
601-byte Sprout note ciphertexts. -/
def proofBytes : Nat := 296
def ciphertextBytes : Nat := 601
def wireBytes : Nat := 1802

/-- Exact unsigned little-endian representation of one raw `uint64_t` field. -/
def UInt64WireSpec (cursor : Cursor) (value : UInt64) (next : Cursor) : Prop :=
  ∃ raw, LESpec 8 cursor raw next ∧ value = UInt64.ofNat raw


/-- A complete raw JoinSplit. Opaque cryptographic material is only copied when
this value representation is explicitly materialized. -/
structure Value where
  vpubOld : UInt64
  vpubNew : UInt64
  anchor : Hash32
  nullifiers : Hash32 × Hash32
  commitments : Hash32 × Hash32
  ephemeralKey : Hash32
  randomSeed : Hash32
  macs : Hash32 × Hash32
  proof : ByteArray
  ciphertexts : ByteArray × ByteArray
  deriving DecidableEq
/-- Shared scalar portion used by both BCTV14 and Groth16 Sprout encodings. -/
def Value.scalarFields (value : Value) : Zcash.Pools.Sprout.Fields.Scalars :=
  { vpubOld := value.vpubOld
    vpubNew := value.vpubNew
    anchor := value.anchor
    nullifiers := value.nullifiers
    commitments := value.commitments
    ephemeralKey := value.ephemeralKey
    randomSeed := value.randomSeed
    macs := value.macs }


/-- The fixed-width representation-domain conditions for a raw JoinSplit value. -/
def Value.WellFormed (value : Value) : Prop :=
  value.proof.size = proofBytes ∧
    value.ciphertexts.1.size = ciphertextBytes ∧
      value.ciphertexts.2.size = ciphertextBytes

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed
  infer_instance

/-- A parsed JoinSplit retains scalar fields and exactly one whole-record span.
All opaque subspans are derived from that span, so parsing retains no proof or
ciphertext copy and replacement sources preserve the view unchanged. -/
structure View where
  span : Span
  vpubOld : UInt64
  vpubNew : UInt64
  anchor : Hash32
  nullifiers : Hash32 × Hash32
  commitments : Hash32 × Hash32
  ephemeralKey : Hash32
  randomSeed : Hash32
  macs : Hash32 × Hash32
  deriving DecidableEq

namespace View

/-- The PHGR proof follows the eleven fixed scalar fields. -/
def proofSpan (view : View) : Span :=
  { start := view.span.start + 304, stop := view.span.start + 600 }

/-- First fixed Sprout note ciphertext. -/
def firstCiphertextSpan (view : View) : Span :=
  { start := view.span.start + 600, stop := view.span.start + 1201 }

/-- Second fixed Sprout note ciphertext. -/
def secondCiphertextSpan (view : View) : Span :=
  { start := view.span.start + 1201, stop := view.span.start + 1802 }

/-- Materialize opaque proof and ciphertext bytes against caller-supplied backing
bytes; this intentionally does not retain a backing byte array in `View`. -/
def materialize (bytes : ByteArray) (view : View) : Value :=
  { vpubOld := view.vpubOld
    vpubNew := view.vpubNew
    anchor := view.anchor
    nullifiers := view.nullifiers
    commitments := view.commitments
    ephemeralKey := view.ephemeralKey
    randomSeed := view.randomSeed
    macs := view.macs
    proof := view.proofSpan.extract bytes
    ciphertexts := (view.firstCiphertextSpan.extract bytes,
      view.secondCiphertextSpan.extract bytes) }

end View

def fieldsWithAmounts (view : View) (vpubOld vpubNew : Int) :
    Zcash.Pools.Sprout.JoinSplit :=
  { vpubOld
    vpubNew
    anchor := view.anchor
    nullifiers := view.nullifiers
    commitments := view.commitments }

/-- Source amount projection shared with the Groth16 raw-word representation. -/
def sourceAmount (word : UInt64) : Int :=
  Zcash.Pools.Sprout.Fields.sourceAmount word

/-- Native CAmount interpretation shared with the Groth16 raw-word representation. -/
def nativeCAmount (word : UInt64) : Int :=
  Zcash.Pools.Sprout.Fields.nativeCAmount word

/-- Source projection of consensus-relevant JoinSplit fields from one raw view. -/
def sourceFields (view : View) : Zcash.Pools.Sprout.JoinSplit :=
  fieldsWithAmounts view (sourceAmount view.vpubOld) (sourceAmount view.vpubNew)

/-- Native projection of the same raw JoinSplit fields. -/
def nativeFields (view : View) : Zcash.Pools.Sprout.JoinSplit :=
  fieldsWithAmounts view (nativeCAmount view.vpubOld) (nativeCAmount view.vpubNew)

/-- Source monetary bound on an unsigned raw public-value word. -/
def sourceMonetary (maxMoney : Int) (word : UInt64) : Bool :=
  sourceAmount word ≤ maxMoney

/-- The BCTV14 PHGR proof lead-byte shape. This is an independent proof-byte
check, deliberately separate from the raw JoinSplit framing relation. -/
def BCTV14PrefixShape (bytes : ByteArray) (proof : Span) : Prop :=
  proof.ValidFor bytes ∧
  proof.length = proofBytes ∧
  (byteAt bytes (proof.start + 0) = some (UInt8.ofNat 0x02) ∨
    byteAt bytes (proof.start + 0) = some (UInt8.ofNat 0x03)) ∧
  (byteAt bytes (proof.start + 33) = some (UInt8.ofNat 0x02) ∨
    byteAt bytes (proof.start + 33) = some (UInt8.ofNat 0x03)) ∧
  (byteAt bytes (proof.start + 66) = some (UInt8.ofNat 0x0a) ∨
    byteAt bytes (proof.start + 66) = some (UInt8.ofNat 0x0b)) ∧
  (byteAt bytes (proof.start + 131) = some (UInt8.ofNat 0x02) ∨
    byteAt bytes (proof.start + 131) = some (UInt8.ofNat 0x03)) ∧
  (byteAt bytes (proof.start + 164) = some (UInt8.ofNat 0x02) ∨
    byteAt bytes (proof.start + 164) = some (UInt8.ofNat 0x03)) ∧
  (byteAt bytes (proof.start + 197) = some (UInt8.ofNat 0x02) ∨
    byteAt bytes (proof.start + 197) = some (UInt8.ofNat 0x03)) ∧
  (byteAt bytes (proof.start + 230) = some (UInt8.ofNat 0x02) ∨
    byteAt bytes (proof.start + 230) = some (UInt8.ofNat 0x03)) ∧
  (byteAt bytes (proof.start + 263) = some (UInt8.ofNat 0x02) ∨
    byteAt bytes (proof.start + 263) = some (UInt8.ofNat 0x03))

/-- Independent ordered grammar for the raw pre-Sapling JoinSplit layout. Every
opaque portion is an exact fixed-length source range rather than a copied value. -/
def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.span.start = cursor.position ∧
  view.span.stop = next.position ∧
  ∃ afterOld afterNew afterAnchor afterNullifier0 afterNullifier1
      afterCommitment0 afterCommitment1 afterEphemeral afterRandom afterMac0 afterMac1
      afterProof afterCiphertext0,
    UInt64WireSpec cursor view.vpubOld afterOld ∧
    UInt64WireSpec afterOld view.vpubNew afterNew ∧
    Hash32WireSpec afterNew view.anchor afterAnchor ∧
    Hash32WireSpec afterAnchor view.nullifiers.1 afterNullifier0 ∧
    Hash32WireSpec afterNullifier0 view.nullifiers.2 afterNullifier1 ∧
    Hash32WireSpec afterNullifier1 view.commitments.1 afterCommitment0 ∧
    Hash32WireSpec afterCommitment0 view.commitments.2 afterCommitment1 ∧
    Hash32WireSpec afterCommitment1 view.ephemeralKey afterEphemeral ∧
    Hash32WireSpec afterEphemeral view.randomSeed afterRandom ∧
    Hash32WireSpec afterRandom view.macs.1 afterMac0 ∧
    Hash32WireSpec afterMac0 view.macs.2 afterMac1 ∧
    BytesSpec proofBytes afterMac1 view.proofSpan afterProof ∧
    BytesSpec ciphertextBytes afterProof view.firstCiphertextSpan afterCiphertext0 ∧
    BytesSpec ciphertextBytes afterCiphertext0 view.secondCiphertextSpan next

/-- Value-level grammar connected to an exact zero-copy source view. -/
def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ View.materialize cursor.bytes view = value

end Zcash.Pools.Sprout.Wire
