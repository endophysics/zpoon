module

public import Zcash.Transaction.V1.Spec
public import Zcash.Transaction.Historical

@[expose] public section

namespace Zcash.Validation.Historical.V1Projection

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Transaction Zcash.Types

/-- The legacy transaction-ID function is supplied by the caller. Its digest
implementation is outside the byte/projection theorem. -/
abbrev Digest := ByteArray → Hash32

/-- The original bytes of the entire supplied transaction slice, not a reserialization. -/
def originalBytes (cursor : Cursor) : ByteArray :=
  cursor.bytes.extract cursor.position cursor.limit

/-- Interpret the independently described fields as a historical record. The
bound concerns historical output ordinals, not the transaction wire grammar. -/
def fields (digest : Digest) (cursor : Cursor) (view : V1.View)
    (bounded : view.outputs.length ≤ UInt32.size) : Transaction where
  hash := digest (originalBytes cursor)
  version := Int.ofNat view.version.raw
  overwintered := view.version.overwintered
  versionGroupId := 0
  expiryHeight := 0
  rawSize := cursor.limit - cursor.position
  lockTime := view.lockTime.toNat
  inputs := view.inputs.map fun input =>
    { point := input.previousOutput
      sequence := input.sequence.toNat
      scriptSig := input.scriptSig.extract cursor.bytes }
  outputs := view.outputs.map fun output =>
    { value := output.value
      scriptPubKey := output.scriptPubKey.extract cursor.bytes }
  outputsBounded := by simpa using bounded
  joinSplits := []
  saplingBalance := 0
  saplingSpends := []
  saplingCommitments := []
  consensusBranchId := none
  authDigest := none
  orchard := none
  ironwood := none

/-- Exact V1 grammar and historical field interpretation for a supplied view.
No block parser, native projection or digest implementation is assumed. -/
def DerivedFrom (digest : Digest) (cursor : Cursor) (tx : Transaction) (view : V1.View) : Prop :=
  V1.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
    ∃ bounded : view.outputs.length ≤ UInt32.size, tx = fields digest cursor view bounded

/-- The same source property without requiring the caller to retain the view. -/
def SourceFields (digest : Digest) (cursor : Cursor) (tx : Transaction) : Prop :=
  ∃ view, DerivedFrom digest cursor tx view

/-- External premise identifying the actual transaction at an index of a block.
An exact transaction decoder alone does not establish this property. -/
abbrev BlockFraming := ByteArray → Nat → Span → Prop

/-- Original-block application: block framing/index is supplied separately from
Lean's interpretation of the supported transaction slice. -/
def AtBlockIndex (framing : BlockFraming) (digest : Digest) (raw : ByteArray)
    (index : Nat) (span : Span) (tx : Transaction) : Prop :=
  framing raw index span ∧ SourceFields digest ⟨raw, span.start, span.stop⟩ tx

end Zcash.Validation.Historical.V1Projection
