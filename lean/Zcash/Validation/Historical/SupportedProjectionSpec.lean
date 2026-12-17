module

public import Zcash.Transaction.Supported.Spec
public import Zcash.Transaction.Identity.PreV5.Spec
public import Zcash.Validation.Historical.LegacyProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.SupportedProjection

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Transaction Zcash.Types

/-- The transaction-ID implementation is supplied by the caller; this module
only fixes its original-byte input. -/
abbrev Digest := Zcash.Validation.Historical.LegacyProjection.Digest

/-- Retain Sprout public values under their unsigned source interpretation. -/
def sourceJoinSplits : Zcash.Transaction.Supported.View → List Zcash.Pools.Sprout.JoinSplit
  | .legacy view => Zcash.Validation.Historical.LegacyProjection.sourceJoinSplits view
  | .v3 view => view.joinSplits.map Zcash.Validation.Historical.LegacyProjection.sourceJoinSplit
  | .v4 view => view.joinSplits.map Zcash.Pools.Sprout.Groth16Wire.sourceFields
  | .v5 _ => []
  | .v6 _ => []

/-- Retain Sprout public values using the named C++-compatible amount adapter. -/
def nativeJoinSplits : Zcash.Transaction.Supported.View → List Zcash.Pools.Sprout.JoinSplit
  | .legacy view => Zcash.Validation.Historical.LegacyProjection.nativeJoinSplits view
  | .v3 view => view.joinSplits.map Zcash.Validation.Historical.LegacyProjection.nativeJoinSplit
  | .v4 view => view.joinSplits.map Zcash.Pools.Sprout.Groth16Wire.nativeFields
  | .v5 _ => []
  | .v6 _ => []


/-- Common legacy-digest projection for every pre-V5 representation. Legacy
and V3 supply their established empty Sapling components; V4 supplies its
signed balance, ordered spends, and ordered commitments directly from the
source view. -/
def fieldsWithJoinSplits (digest : Digest) (cursor : Cursor)
    (view : Zcash.Transaction.Supported.View)
    (domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
    (joinSplits : List Zcash.Pools.Sprout.JoinSplit)
    (bounded : view.outputs.length ≤ UInt32.size) : Transaction :=
  match view with
  | .legacy body =>
      Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents digest cursor body.version 0 0
        body.lockTime body.inputs body.outputs joinSplits 0 [] []
          (by simpa [Zcash.Transaction.Supported.View.outputs] using bounded)
  | .v3 body =>
      Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents digest cursor body.version
        body.groupId.toNat body.expiryHeight.toNat body.lockTime body.inputs body.outputs joinSplits 0 [] []
          (by simpa [Zcash.Transaction.Supported.View.outputs] using bounded)
  | .v4 body =>
      Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents digest cursor body.version
        body.groupId.toNat body.expiryHeight.toNat body.lockTime body.inputs body.outputs joinSplits
          body.saplingBalance
          (body.spends.map fun spend => ⟨spend.anchor, spend.nullifier⟩)
          (body.saplingOutputs.map fun output => output.cmu)
          (by simpa [Zcash.Transaction.Supported.View.outputs] using bounded)
  | .v5 _ => False.elim domain
  | .v6 _ => False.elim domain

/-- Historical fields with raw Sprout public values interpreted as unsigned
source quantities.  This is independent of native record comparison. -/
def sourceFields (digest : Digest) (cursor : Cursor) (view : Zcash.Transaction.Supported.View)
    (domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
    (bounded : view.outputs.length ≤ UInt32.size) : Transaction :=
  fieldsWithJoinSplits digest cursor view domain (sourceJoinSplits view) bounded

/-- Historical fields with C++-compatible signed Sprout public amounts. -/
def fields (digest : Digest) (cursor : Cursor) (view : Zcash.Transaction.Supported.View)
    (domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
    (bounded : view.outputs.length ≤ UInt32.size) : Transaction :=
  fieldsWithJoinSplits digest cursor view domain (nativeJoinSplits view) bounded

/-- The source-money premise under which unsigned raw amounts and the named
native-compatible amounts agree.  It is not imposed by parsing. -/
def AmountsWithin (maxMoney : Nat) : Zcash.Transaction.Supported.View → Prop
  | .legacy view => Zcash.Validation.Historical.LegacyProjection.AmountsWithin maxMoney view
  | .v3 view =>
      ∀ joinSplit ∈ view.joinSplits,
        joinSplit.vpubOld.toNat ≤ maxMoney ∧ joinSplit.vpubNew.toNat ≤ maxMoney
  | .v4 view =>
      ∀ joinSplit ∈ view.joinSplits,
        joinSplit.vpubOld.toNat ≤ maxMoney ∧ joinSplit.vpubNew.toNat ≤ maxMoney
  | .v5 _ => True
  | .v6 _ => True

/-- Exact selected-format grammar and C++-compatible historical field
interpretation for one supplied view. -/
def DerivedFrom (digest : Digest) (cursor : Cursor) (tx : Transaction)
    (view : Zcash.Transaction.Supported.View) : Prop :=
  ∃ domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view,
    Zcash.Transaction.Supported.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
      ∃ bounded : view.outputs.length ≤ UInt32.size, tx = fields digest cursor view domain bounded

/-- Exact selected-format grammar and unsigned-source historical interpretation. -/
def SourceAmountDerivedFrom (digest : Digest) (cursor : Cursor) (tx : Transaction)
    (view : Zcash.Transaction.Supported.View) : Prop :=
  ∃ domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view,
    Zcash.Transaction.Supported.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
      ∃ bounded : view.outputs.length ≤ UInt32.size, tx = sourceFields digest cursor view domain bounded

/-- C++-compatible source property without retaining the parsed representation. -/
def SourceFields (digest : Digest) (cursor : Cursor) (tx : Transaction) : Prop :=
  ∃ view, DerivedFrom digest cursor tx view

/-- Unsigned-source property without retaining the parsed representation. -/
def SourceAmountFields (digest : Digest) (cursor : Cursor) (tx : Transaction) : Prop :=
  ∃ view, SourceAmountDerivedFrom digest cursor tx view

/-- External framing/index information for a transaction occurrence in a block. -/
abbrev BlockFraming := ByteArray → Nat → Span → Prop

/-- Original-block application joins a framing occurrence with independently
specified selected-format source fields. -/
def AtBlockIndex (framing : BlockFraming) (digest : Digest) (raw : ByteArray)
    (index : Nat) (span : Span) (tx : Transaction) : Prop :=
  framing raw index span ∧ SourceFields digest ⟨raw, span.start, span.stop⟩ tx

end Zcash.Validation.Historical.SupportedProjection
