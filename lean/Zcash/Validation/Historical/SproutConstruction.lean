module

public import Zcash.Pools.Sprout.NoteTree
public import Zcash.Validation.Historical.MixedBlockValidationSpec
public import Zcash.Validation.Historical.SproutSource

@[expose] public section

namespace Zcash.Validation.Historical.SproutConstruction

open Zcash.Pools.Sprout
open Zcash.Primitives.Historical (AnchorTrace)
open Zcash.Types (Hash32)
open SproutSource (Occurrence)

/-- Source rejection and local cache corruption belong to different failure
classes. Errors from redundant provider comparisons are owned by the finisher. -/
inductive Error where
  | sourceMismatch
  | currentCache
  | anchorCache (txIndex joinSplitIndex : Nat)
  | globalCapacity
  | anchorCapacity (txIndex joinSplitIndex : Nat)
  | unknownAnchor (txIndex joinSplitIndex : Nat)
  deriving DecidableEq, BEq, Repr

def treeState (tree : NoteTree.Tree) : TreeState :=
  ⟨NoteTree.root tree, NoteTree.encode tree, NoteTree.count tree⟩

def readTree (state : TreeState) : Except NoteTree.Error NoteTree.Tree :=
  NoteTree.checked state.root state.frontier state.leafCount

/-- Keep the source cache bytes separately from the decoded tree. A readable
parent cache need not be the shortest writer encoding. -/
structure TreeValue where
  state : TreeState
  tree : NoteTree.Tree

inductive InputOrigin where
  | parent
  | intermediate (joinSplitIndex : Nat)
  deriving DecidableEq, BEq, Repr

structure TraceRow where
  source : Occurrence
  origin : InputOrigin
  input : TreeValue
  output : TreeValue

/-- Existing Lean association checks compare the exact selected cache bytes. -/
def TraceRow.trace (row : TraceRow) : AnchorTrace :=
  ⟨row.source.txIndex, row.source.joinSplitIndex, row.source.description.scalars.anchor,
    row.input.state.frontier, row.output.state.root, row.output.state.frontier⟩

/-- Native adapters that parse and write their input tree compare against its
writer form. Normalizing this comparison does not change the selected cache,
its identity, or the choice among equal roots. -/
def TraceRow.nativeTrace (row : TraceRow) : AnchorTrace :=
  match row.origin with
  | .parent => { row.trace with inputFrontier := NoteTree.encode row.input.tree }
  | .intermediate _ => row.trace

structure Result where
  current : TreeState
  rows : List TraceRow

def Result.trace (result : Result) : List AnchorTrace := result.rows.map TraceRow.trace

def Result.nativeTrace (result : Result) : List AnchorTrace := result.rows.map TraceRow.nativeTrace

/-- A saved intermediate is indexed by root and remembers the ordinal of the
producer in its owning transaction. Only the local trace loop uses this map. -/
abbrev Intermediates := Std.TreeMap Hash32 (Nat × TreeValue)

def activeFor (currentTx : Option Nat) (tx : Nat) (saved : Intermediates) : Intermediates :=
  if currentTx = some tx then saved else ∅

def selectInput (parent : SproutState) (active : Intermediates) (source : Occurrence) :
    Except Error (InputOrigin × TreeValue) := do
  let root := source.description.scalars.anchor
  match active[root]? with
  | some (index, tree) => pure (.intermediate index, tree)
  | none =>
      match parent.anchors[root]? with
      | none => .error (.unknownAnchor source.txIndex source.joinSplitIndex)
      | some state =>
          let error := Error.anchorCache source.txIndex source.joinSplitIndex
          if state.root ≠ root then throw error
          let tree ← (readTree state).mapError fun _ => error
          pure (.parent, ⟨state, tree⟩)

/-- Construction uses the historical Lean association's replacement semantics.
Native comparison routes with other equal-root choices are not substituted for
this map. Nothing in this traversal changes the parent's persistent anchors,
current tree, nullifiers or balances. -/
def traceGo (parent : SproutState) (currentTx : Option Nat) (saved : Intermediates) :
    List Occurrence → Except Error (List TraceRow)
  | [] => .ok []
  | source :: sources => do
      let active := activeFor currentTx source.txIndex saved
      let (origin, input) ← selectInput parent active source
      let next ← (NoteTree.append input.tree source.leaves).mapError
        fun _ => .anchorCapacity source.txIndex source.joinSplitIndex
      let output := treeState next
      let value : TreeValue := ⟨output, next⟩
      let rows ← traceGo parent (some source.txIndex)
        (active.insert output.root (source.joinSplitIndex, value)) sources
      pure (⟨source, origin, input, value⟩ :: rows)

/-- The append starts at the parent's actual current tree, never at an anchor
selected by the trace. With no source work, even the cache bytes are retained
verbatim; no tree is selected or decoded. -/
def appendCurrent (current : TreeState) (sources : List Occurrence) : Except Error TreeState :=
  match sources with
  | [] => .ok current
  | _ :: _ => do
      let tree ← (readTree current).mapError fun _ => .currentCache
      let next ← (NoteTree.append tree (SproutSource.leaves sources)).mapError fun _ => .globalCapacity
      pure (treeState next)

/-- Component entry point. The maintained mixed preparation supplies the
actual original projection, not a received list of tree leaves or trace rows.
The guard also checks the prepared projection and aggregate at this boundary. -/
def construct (prepared : Prepared) (projection : MixedBlockProjection.Projection) :
    Except Error Result := do
  if !SproutSource.fieldsAgree projection.view.transactions prepared.block.transactions then
    throw .sourceMismatch
  let sources := SproutSource.fromOriginal projection
  if prepared.sproutCommitments ≠ sources.length * 2 then throw .sourceMismatch
  let current ← appendCurrent prepared.before.sprout.current sources
  let rows ← traceGo prepared.before.sprout none ∅ sources
  pure ⟨current, rows⟩

def plan (scope : MixedBlockValidation.Prepared) : Except Error Result :=
  construct scope.prepared scope.commitments.projection

end Zcash.Validation.Historical.SproutConstruction
