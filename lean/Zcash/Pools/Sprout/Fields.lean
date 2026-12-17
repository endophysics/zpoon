module

public import Zcash.Encoding.Fields.CompositionSpec
public import Zcash.Encoding.Words.Spec
public import Zcash.Pools.Sprout

@[expose] public section

namespace Zcash.Pools.Sprout.Fields

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Types

/-- The eleven fixed scalar fields shared by both Sprout JoinSplit proof encodings. -/
structure Scalars where
  vpubOld : UInt64
  vpubNew : UInt64
  anchor : Hash32
  nullifiers : Hash32 × Hash32
  commitments : Hash32 × Hash32
  ephemeralKey : Hash32
  randomSeed : Hash32
  macs : Hash32 × Hash32
  deriving DecidableEq

/-- Exact unsigned little-endian representation of one raw `uint64_t` field. -/
def UInt64WireSpec (cursor : Cursor) (value : UInt64) (next : Cursor) : Prop :=
  ∃ raw, LESpec 8 cursor raw next ∧ value = UInt64.ofNat raw

/-- The independent ordered grammar for the 304-byte fixed scalar prefix. -/
def ScalarWireSpec (cursor : Cursor) (value : Scalars) (next : Cursor) : Prop :=
  ∃ afterOld afterNew afterAnchor afterNullifier0 afterNullifier1
      afterCommitment0 afterCommitment1 afterEphemeral afterRandom afterMac0,
    UInt64WireSpec cursor value.vpubOld afterOld ∧
    UInt64WireSpec afterOld value.vpubNew afterNew ∧
    Hash32WireSpec afterNew value.anchor afterAnchor ∧
    Hash32WireSpec afterAnchor value.nullifiers.1 afterNullifier0 ∧
    Hash32WireSpec afterNullifier0 value.nullifiers.2 afterNullifier1 ∧
    Hash32WireSpec afterNullifier1 value.commitments.1 afterCommitment0 ∧
    Hash32WireSpec afterCommitment0 value.commitments.2 afterCommitment1 ∧
    Hash32WireSpec afterCommitment1 value.ephemeralKey afterEphemeral ∧
    Hash32WireSpec afterEphemeral value.randomSeed afterRandom ∧
    Hash32WireSpec afterRandom value.macs.1 afterMac0 ∧
    Hash32WireSpec afterMac0 value.macs.2 next

/-- Raw width of the shared public-value and hash-field prefix. -/
def scalarBytes : Nat := 304

/-- Source amount projection before the native signed CAmount adapter. -/
def sourceAmount (word : UInt64) : Int := Int.ofNat word.toNat

/-- Native CAmount interpretation of one raw uint64 word. -/
def nativeCAmount (word : UInt64) : Int := signedI64FromWord word.toNat

def fieldsWithAmounts (value : Scalars) (vpubOld vpubNew : Int) :
    Zcash.Pools.Sprout.JoinSplit :=
  { vpubOld, vpubNew, anchor := value.anchor, nullifiers := value.nullifiers
    commitments := value.commitments }

/-- Source projection of the consensus-relevant scalar fields. -/
def sourceFields (value : Scalars) : Zcash.Pools.Sprout.JoinSplit :=
  fieldsWithAmounts value (sourceAmount value.vpubOld) (sourceAmount value.vpubNew)

/-- Native projection of the same fields through the signed CAmount adapter. -/
def nativeFields (value : Scalars) : Zcash.Pools.Sprout.JoinSplit :=
  fieldsWithAmounts value (nativeCAmount value.vpubOld) (nativeCAmount value.vpubNew)

/-- Source monetary range check on an unsigned raw public-value word. -/
def sourceMonetary (maxMoney : Int) (word : UInt64) : Bool := sourceAmount word ≤ maxMoney

/-- Native monetary range check on the same raw word. -/
def nativeMonetary (maxMoney : Int) (word : UInt64) : Bool :=
  0 ≤ nativeCAmount word && nativeCAmount word ≤ maxMoney

/-- Native two-vpub monetary and exclusive-disposition decision. -/
def nativeValidJoinSplit (maxMoney : Int) (value : Scalars) : Bool :=
  Zcash.Pools.Sprout.validJoinSplit maxMoney (nativeFields value)

end Zcash.Pools.Sprout.Fields
