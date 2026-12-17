module

public import Zcash.Pools.Sprout.Wire.Spec
public import Zcash.Transaction.Legacy.Spec
public import Zcash.Transaction.Historical

@[expose] public section

namespace Zcash.Validation.Historical.LegacyProjection

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Transaction Zcash.Types

/-- The legacy transaction-ID function is supplied by the caller. Its digest
implementation is outside the byte/projection theorem. -/
abbrev Digest := ByteArray → Hash32

/-- The original bytes of the entire supplied transaction slice, not a
reserialization. -/
def originalBytes (cursor : Cursor) : ByteArray :=
  cursor.bytes.extract cursor.position cursor.limit

/-- Retain the consensus-relevant non-opaque fields of one JoinSplit using the
unsigned interpretation declared by the raw wire format. -/
def sourceJoinSplit (view : Zcash.Pools.Sprout.Wire.View) : Zcash.Pools.Sprout.JoinSplit :=
  Zcash.Pools.Sprout.Wire.sourceFields view

/-- The C++-compatible projection of a raw JoinSplit. It is deliberately named
separately from `sourceJoinSplit`: bit 63 changes its mathematical value. -/
def nativeJoinSplit (view : Zcash.Pools.Sprout.Wire.View) : Zcash.Pools.Sprout.JoinSplit :=
  Zcash.Pools.Sprout.Wire.nativeFields view

/-- All Sprout fields retained by a legacy view under their unsigned source
interpretation. -/
def sourceJoinSplits : Zcash.Transaction.Legacy.View → List Zcash.Pools.Sprout.JoinSplit
  | .v1 _ => []
  | .effectiveV2 view => view.joinSplits.map sourceJoinSplit

/-- All Sprout fields retained by a legacy view under C++'s signed amount
interpretation. This is the projection used by complete native-record checks. -/
def nativeJoinSplits : Zcash.Transaction.Legacy.View → List Zcash.Pools.Sprout.JoinSplit
  | .v1 _ => []
  | .effectiveV2 view => view.joinSplits.map nativeJoinSplit

/-- Common historical record construction for a transaction representation with
transparent, Sprout, and Sapling components. The caller chooses retained
version/group/expiry scalars, amount interpretation, and source-derived Sapling
components; no result is copied or repaired after construction. -/
abbrev fieldsWithComponents (digest : Digest) (cursor : Cursor) (version : VersionWord.Word)
    (versionGroupId expiryHeight : Nat) (lockTime : UInt32)
    (inputs : List Transparent.Wire.InputView) (outputs : List Transparent.Wire.OutputView)
    (joinSplits : List Zcash.Pools.Sprout.JoinSplit) (saplingBalance : Int)
    (saplingSpends : List Zcash.Pools.Sapling.Spend) (saplingCommitments : List Hash32)
    (bounded : outputs.length ≤ UInt32.size) :
    Transaction where
  hash := digest (originalBytes cursor)
  version := Int.ofNat version.raw
  overwintered := version.overwintered
  versionGroupId
  expiryHeight
  rawSize := cursor.limit - cursor.position
  lockTime := lockTime.toNat
  inputs := inputs.map fun input =>
    { point := input.previousOutput
      sequence := input.sequence.toNat
      scriptSig := input.scriptSig.extract cursor.bytes }
  outputs := outputs.map fun output =>
    { value := output.value
      scriptPubKey := output.scriptPubKey.extract cursor.bytes }
  outputsBounded := by simpa using bounded
  joinSplits
  saplingBalance
  saplingSpends
  saplingCommitments
  consensusBranchId := none
  authDigest := none
  orchard := none
  ironwood := none

/-- Common historical record construction. The caller supplies only the amount
interpretation for the raw Sprout descriptions; all remaining legacy fields
have one source-derived construction. -/
def fieldsWithJoinSplits (digest : Digest) (cursor : Cursor) (view : Zcash.Transaction.Legacy.View)
    (joinSplits : List Zcash.Pools.Sprout.JoinSplit) (bounded : view.outputs.length ≤ UInt32.size) :
    Transaction :=
  fieldsWithComponents digest cursor view.version 0 0 view.lockTime view.inputs view.outputs joinSplits
    0 [] [] bounded

/-- Historical fields with raw Sprout public values interpreted as unsigned
source quantities. This record is not the C++ comparison projection. -/
def sourceFields (digest : Digest) (cursor : Cursor) (view : Zcash.Transaction.Legacy.View)
    (bounded : view.outputs.length ≤ UInt32.size) : Transaction :=
  fieldsWithJoinSplits digest cursor view (sourceJoinSplits view) bounded

/-- Historical fields with C++-compatible signed Sprout public amounts. -/
def fields (digest : Digest) (cursor : Cursor) (view : Zcash.Transaction.Legacy.View)
    (bounded : view.outputs.length ≤ UInt32.size) : Transaction :=
  fieldsWithJoinSplits digest cursor view (nativeJoinSplits view) bounded

/-- The source-money premise under which unsigned raw amounts and C++ signed
amounts agree. It is separate from grammar and is not imposed by parsing. -/
def AmountsWithin (maxMoney : Nat) : Zcash.Transaction.Legacy.View → Prop
  | .v1 _ => True
  | .effectiveV2 view =>
      ∀ joinSplit ∈ view.joinSplits,
        joinSplit.vpubOld.toNat ≤ maxMoney ∧ joinSplit.vpubNew.toNat ≤ maxMoney

/-- Exact legacy grammar and C++-compatible historical field interpretation for
one supplied view. -/
def DerivedFrom (digest : Digest) (cursor : Cursor) (tx : Transaction)
    (view : Zcash.Transaction.Legacy.View) : Prop :=
  Zcash.Transaction.Legacy.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
    ∃ bounded : view.outputs.length ≤ UInt32.size, tx = fields digest cursor view bounded

/-- Exact legacy grammar and unsigned-source historical field interpretation. -/
def SourceAmountDerivedFrom (digest : Digest) (cursor : Cursor) (tx : Transaction)
    (view : Zcash.Transaction.Legacy.View) : Prop :=
  Zcash.Transaction.Legacy.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
    ∃ bounded : view.outputs.length ≤ UInt32.size, tx = sourceFields digest cursor view bounded

/-- The C++-compatible source property without requiring the caller to retain
the parsed view. -/
def SourceFields (digest : Digest) (cursor : Cursor) (tx : Transaction) : Prop :=
  ∃ view, DerivedFrom digest cursor tx view

/-- The unsigned source-record property without requiring the caller to retain
the parsed view. -/
def SourceAmountFields (digest : Digest) (cursor : Cursor) (tx : Transaction) : Prop :=
  ∃ view, SourceAmountDerivedFrom digest cursor tx view

/-- External premise identifying the actual transaction at an index of a block.
An exact transaction decoder alone does not establish this property. -/
abbrev BlockFraming := ByteArray → Nat → Span → Prop

/-- Original-block application: block framing/index is supplied separately from
Lean's interpretation of the supported transaction slice. -/
def AtBlockIndex (framing : BlockFraming) (digest : Digest) (raw : ByteArray)
    (index : Nat) (span : Span) (tx : Transaction) : Prop :=
  framing raw index span ∧ SourceFields digest ⟨raw, span.start, span.stop⟩ tx

end Zcash.Validation.Historical.LegacyProjection
