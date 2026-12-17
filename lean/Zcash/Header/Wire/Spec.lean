module

public import Zcash.Encoding.Fields.CompositionSpec
public import Zcash.Encoding.Words.Spec

@[expose] public section

namespace Zcash.Header.Wire

open Zcash.Encoding.Fields
open Zcash.Types

/-- The materialized raw block-header representation.  `nonce` and `solution`
remain opaque wire-order bytes: profile checks are deliberately separate. -/
structure Value where
  rawVersion : UInt32
  parentHash : Hash32
  merkleRoot : Hash32
  commitment : Hash32
  time : UInt32
  nBits : UInt32
  nonce : ByteArray
  solution : ByteArray
deriving DecidableEq

/-- A raw header source view.  Opaque `nonce` and `solution` fields retain their
original byte coordinates until a caller explicitly materializes them. -/
structure View where
  cursor : Cursor
  span : Span
  rawVersion : UInt32
  parentHash : Hash32
  merkleRoot : Hash32
  commitment : Hash32
  time : UInt32
  nBits : UInt32
  nonce : Span
  solution : Span
deriving DecidableEq

namespace View

/-- The backing bytes owned by this view. -/
def bytes (view : View) : ByteArray :=
  view.cursor.bytes

/-- The source cursor immediately after this header. -/
def next (view : View) : Cursor :=
  { view.cursor with position := view.span.stop }

/-- Materialize the two opaque source ranges without applying a profile rule. -/
def materialize (view : View) : Value :=
  { rawVersion := view.rawVersion
    parentHash := view.parentHash
    merkleRoot := view.merkleRoot
    commitment := view.commitment
    time := view.time
    nBits := view.nBits
    nonce := view.nonce.extract view.bytes
    solution := view.solution.extract view.bytes }

end View

/-- Interpret a retained unsigned version word as the lossless signed int32
source value.  This is interpretation only, not header-version admission. -/
def signedVersion (rawVersion : UInt32) : Int :=
  let word := rawVersion.toNat
  if word < 2_147_483_648 then Int.ofNat word else Int.ofNat word - 4_294_967_296

/-- The separately retained historical header-version admission threshold. -/
def VersionAtLeastFour (rawVersion : UInt32) : Prop :=
  4 ≤ signedVersion rawVersion

/-- Fixed prefix through the opaque nonce. -/
def fixedPrefixLength : Nat := 140

/-- The Equihash input ends before the time/bits-independent nonce field. -/
def equihashInputPrefixLength : Nat := 108

/-- Canonical serialized width for a raw header with this solution length. -/
def encodedLength (solutionLength : Nat) : Nat :=
  fixedPrefixLength + compactSizeWidth solutionLength + solutionLength

/-- Structural solution length selected from the actual Equihash parameters,
not from a network name. -/
def ExpectedSolutionLength (n k solutionLength : Nat) : Prop :=
  (n = 200 ∧ k = 9 ∧ solutionLength = 1_344) ∨
    (n = 48 ∧ k = 5 ∧ solutionLength = 36)

/-- The raw grammar accepts all canonical full-u64 solution lengths.  It does
not state Equihash validity, version admission, target validity, or an
era-specific interpretation of `commitment`. -/
def RawHeaderWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.cursor = cursor ∧
  view.span.start = cursor.position ∧
  view.span.stop = next.position ∧
  ∃ afterVersion afterParent afterMerkle afterCommitment afterTime afterBits afterNonce afterLength,
    Zcash.Encoding.Words.UInt32WireSpec cursor view.rawVersion afterVersion ∧
    Zcash.Encoding.Words.Hash32WireSpec afterVersion view.parentHash afterParent ∧
    Zcash.Encoding.Words.Hash32WireSpec afterParent view.merkleRoot afterMerkle ∧
    Zcash.Encoding.Words.Hash32WireSpec afterMerkle view.commitment afterCommitment ∧
    Zcash.Encoding.Words.UInt32WireSpec afterCommitment view.time afterTime ∧
    Zcash.Encoding.Words.UInt32WireSpec afterTime view.nBits afterBits ∧
    BytesSpec 32 afterBits view.nonce afterNonce ∧
    CompactSize64Spec afterNonce view.solution.length afterLength ∧
    BytesSpec view.solution.length afterLength view.solution next

/-- The value-level grammar factors through the raw source view. -/
def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, RawHeaderWireSpec cursor view next ∧ view.materialize = value

/-- Values accepted by the checked encoder retain the fixed 32-byte nonce and
a solution length in the canonical full-u64 CompactSize domain. -/
def Value.WellFormed (value : Value) : Prop :=
  value.nonce.size = 32 ∧ value.solution.size ≤ maxCompactSize64

instance (value : Value) : Decidable value.WellFormed :=
  inferInstanceAs
    (Decidable (value.nonce.size = 32 ∧ value.solution.size ≤ maxCompactSize64))

end Zcash.Header.Wire
