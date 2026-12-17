module

public import Zcash.Pools.Sapling.NoteTree.Codec
public import Zcash.Validation.Historical.SaplingTreeOccurrences
public import Zcash.Validation.Historical.SaplingTreeStaged
public import Zcash.Validation.Historical.SaplingTreeValidationSpec

@[expose] public section

namespace Zcash.Validation.Historical.SaplingTreeValidation

open Zcash.Pools.Sapling.NoteTree
open Zcash.Pools.Orchard.NoteTree (Frontier EmptyRoots capacity appendMany)
open Zcash.Pools.Sapling.Statement (decodeBase encodeBase)
open SaplingTreeOccurrences (Occurrence fromOriginal)
open SaplingTreeStaged (Program)

inductive Error where
  | parentEncoding (reason : Codec.Error)
  | parentCount
  | parentRoot
  | activationParent
  | commitmentEncoding (transaction output : Nat)
  | sourceCount
  | capacity
  | resourceLimit
  | emptyRoot
  | nativeRefusal
  | comparison
  deriving DecidableEq, Repr

def decodeLeaf (occurrence : Occurrence) : Except Error Node :=
  match decodeBase occurrence.value with
  | some node => .ok node
  | none => .error (.commitmentEncoding occurrence.transactionIndex occurrence.outputIndex)

/-- This cache checker establishes local encoding and geometry, not provenance. -/
def checkParent (profile : Zcash.Network.Historical.Profile) (parent : NotePoolState) :
    Except Error (Frontier Node depth) := do
  if parent.active = false ∧ parent.current ≠ initialTree profile then throw .activationParent
  let frontier ← (Codec.decode parent.current.frontier).mapError Error.parentEncoding
  if frontier.count ≠ parent.current.leafCount then throw .parentCount
  return frontier

def prepare (prepared : Prepared) (projection : MixedBlockProjection.Projection) : Except Error Input := do
  if prepared.saplingCommitments > SaplingTreeStaged.maxCommitments then throw .resourceLimit
  let parent := prepared.before.sapling
  if !prepared.effective.sapling.active && parent.active then throw .activationParent
  let frontier ← checkParent prepared.before.profile parent
  let occurrences := fromOriginal parent.current.leafCount projection
  let count := occurrences.length
  if count ≠ prepared.saplingCommitments then throw .sourceCount
  if count + frontier.count > capacity depth then throw .capacity
  let leaves ← occurrences.mapM decodeLeaf
  if !prepared.effective.sapling.active && !leaves.isEmpty then throw .activationParent
  return ⟨parent.current, frontier, leaves, prepared.before.profile.consensus.genesis.emptySaplingRoot⟩

def emptyRoots : Program (EmptyRoots Node depth) :=
  EmptyRoots.build .empty uncommitted depth (Nat.le_refl _)

/-- Empty appends still validate the parent and preserve its exact bytes. -/
def build (input : Input) : Program (Except Error TreeState) := do
  let empty ← emptyRoots
  if encodeBase empty.root ≠ input.initialRoot then return .error .emptyRoot
  let count := input.frontier.count
  let parentRoot ← input.frontier.root (.parent (count - 1)) empty
  if encodeBase parentRoot ≠ input.parent.root then return .error .parentRoot
  if input.leaves.isEmpty then return .ok input.parent
  match ← appendMany .append input.frontier input.leaves with
  | none => return .error .capacity
  | some frontier =>
    let nextCount := frontier.count
    let root ← frontier.root (.next (nextCount - 1)) empty
    return .ok ⟨encodeBase root, Codec.encode frontier, nextCount⟩

def plan (prepared : Prepared) (projection : MixedBlockProjection.Projection) :
    Program (Except Error TreeState) :=
  match prepare prepared projection with
  | .error error => pure (.error error)
  | .ok input => build input

end Zcash.Validation.Historical.SaplingTreeValidation
