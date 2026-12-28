module

public import Zcash.Validation.Historical.MixedBlockProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.SproutSource

open Zcash.Encoding.Fields (Span)
open Zcash.Pools.Sprout
open Zcash.Transaction
open Zcash.Types (Hash32)

/-- The selected proof grammar is retained together with the original scalar
fields and span. This is a wire description, not a proof-authorization result. -/
inductive Description where
  | phgr (view : Wire.View)
  | groth16 (view : Groth16Wire.View)
  deriving DecidableEq

namespace Description

def span : Description → Span
  | .phgr view => view.span
  | .groth16 view => view.span

def scalars : Description → Fields.Scalars
  | .phgr view =>
      ⟨view.vpubOld, view.vpubNew, view.anchor, view.nullifiers, view.commitments,
        view.ephemeralKey, view.randomSeed, view.macs⟩
  | .groth16 view => view.toScalars

def fields (description : Description) : JoinSplit :=
  Fields.nativeFields description.scalars

/-- Both layouts have the same two commitment intervals in their scalar
prefix; the proof grammar is still determined by `Description`. -/
def commitmentSpan (description : Description) (slot : Fin 2) : Span :=
  let start := description.span.start + 112 + slot.val * 32
  ⟨start, start + 32⟩

end Description

/-- One manifest row per physical JoinSplit, even when two rows have identical
contents. Its transaction ordinal refers to the entire original block view,
including transactions without JoinSplits. -/
structure Occurrence where
  txIndex : Nat
  joinSplitIndex : Nat
  description : Description
  deriving DecidableEq

namespace Occurrence

def triple (row : Occurrence) : Nat × Nat × JoinSplit :=
  (row.txIndex, row.joinSplitIndex, row.description.fields)

def leaves (row : Occurrence) : List Hash32 :=
  let commitments := row.description.scalars.commitments
  [commitments.1, commitments.2]

end Occurrence

def fromDescriptions {α : Type} (txIndex : Nat) (description : α → Description) :
    Nat → List α → List Occurrence → List Occurrence
  | _, [], tail => tail
  | index, head :: rest, tail =>
      ⟨txIndex, index, description head⟩ :: fromDescriptions txIndex description (index + 1) rest tail

/-- Advance the transaction ordinal through all supported formats. In
particular, select the legacy branch on the effective body, not on the low
version bits of the original envelope. -/
def fromViews : Nat → List Supported.View → List Occurrence
  | _, [] => []
  | txIndex, view :: views =>
      let tail := fromViews (txIndex + 1) views
      match view with
      | .legacy (.effectiveV2 body) => fromDescriptions txIndex .phgr 0 body.joinSplits tail
      | .v3 body => fromDescriptions txIndex .phgr 0 body.joinSplits tail
      | .v4 body => fromDescriptions txIndex .groth16 0 body.joinSplits tail
      | .legacy (.v1 _) | .v5 _ | .v6 _ => tail

def fromOriginal (projection : MixedBlockProjection.Projection) : List Occurrence :=
  fromViews 0 projection.view.transactions

/-- Global leaf order is transaction order, then JoinSplit order, then the
first and second commitments. No deduplication occurs. -/
def leaves : List Occurrence → List Hash32
  | [] => []
  | row :: rest =>
      let commitments := row.description.scalars.commitments
      commitments.1 :: commitments.2 :: leaves rest

/-- The supplied DTO stream must agree with the selected original view, also
at transactions with no JoinSplits. Exact wire provenance itself comes from
the mixed source relation; this guard does not reparse or authenticate a view. -/
def fieldsAgree : List Supported.View → List Transaction → Bool
  | [], [] => true
  | view :: views, tx :: txs =>
      decide (SupportedProjection.nativeJoinSplits view = tx.joinSplits) && fieldsAgree views txs
  | _, _ => false

end Zcash.Validation.Historical.SproutSource
