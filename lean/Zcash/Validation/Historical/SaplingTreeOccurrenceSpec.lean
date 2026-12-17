module

public import Zcash.Block.Supported.Spec

@[expose] public section

namespace Zcash.Validation.Historical.SaplingTreeOccurrences

open Zcash.Encoding.Fields (Span)
open Zcash.Types (Hash32)

/-- A physical Sapling output occurrence, not a commitment-set member. -/
structure Occurrence where
  transactionIndex : Nat
  format : Nat
  outputIndex : Nat
  cmuSpan : Span
  value : Hash32
  position : Nat
  deriving DecidableEq

/-- Both output encodings place cmu immediately after cv. -/
def cmuSpan (span : Span) : Span := ⟨span.start + 32, span.start + 64⟩

/-- Retain all physical outputs, independent of balance and authorization tails. -/
def outputs : Zcash.Transaction.Supported.View → List (Nat × Span × Hash32)
  | .v4 view => view.saplingOutputs.map fun output => (4, cmuSpan output.span, output.cmu)
  | .v5 view => view.sapling.outputs.map fun output => (5, cmuSpan output.span, output.cmu)
  | .v6 view => view.sapling.outputs.map fun output => (6, cmuSpan output.span, output.cmu)
  | _ => []

def entry (tx index position : Nat) (output : Nat × Span × Hash32) : Occurrence :=
  ⟨tx, output.1, index, output.2.1, output.2.2, position⟩

def outputSites (tx : Nat) (values : List (Nat × Span × Hash32)) : List (Nat → Occurrence) :=
  (values.zipIdx).map fun (output, index) position => entry tx index position output

def sourceSites (start : Nat) (views : List Zcash.Transaction.Supported.View) : List (Nat → Occurrence) :=
  (views.zipIdx start).flatMap fun (view, tx) => outputSites tx (outputs view)

def place (position : Nat) (sites : List (Nat → Occurrence)) : List Occurrence :=
  (sites.zipIdx position).map fun (make, index) => make index

def orderedSource (parentCount : Nat) (view : Zcash.Block.Supported.View) : List Occurrence :=
  place parentCount (sourceSites 0 view.transactions)

def OriginalSite (view : Zcash.Block.Supported.View) (tx index format : Nat)
    (span : Span) (value : Hash32) : Prop :=
  ∃ transaction, view.transactions[tx]? = some transaction ∧
    (outputs transaction)[index]? = some (format, span, value)

end Zcash.Validation.Historical.SaplingTreeOccurrences
