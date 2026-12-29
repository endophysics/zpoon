module

public import Zcash.Pools.Orchard.NoteTree.Codec
public import Zcash.Validation.Historical.HistoryExec
public import Zcash.Validation.Historical.NoteTreeOccurrences
public import Zcash.Validation.Historical.NoteTreeStaged
public import Zcash.Validation.Historical.NoteTreeValidationSpec

@[expose] public section

namespace Zcash.Validation.Historical.NoteTreeValidation

open Zcash.Pools.Orchard.NoteTree
open Zcash.Pools.Orchard.Statement (decodeBase encodeBase)
open Zcash.Primitives.Historical (Job Receipt)
open NoteTreeOccurrences (Pool Occurrence fromOriginal)
open NoteTreeStaged (Program)

inductive Error where
  | parentEncoding (pool : Pool) (reason : Codec.Error)
  | parentCount (pool : Pool)
  | parentRoot (pool : Pool)
  | activationParent (pool : Pool)
  | commitmentEncoding (pool : Pool) (transaction action : Nat)
  | sourceCount (pool : Pool)
  | capacity (pool : Pool)
  | resourceLimit
  | emptyRoot
  | nativeRefusal (pool : Pool)
  | comparison (pool : Pool)
  deriving DecidableEq, Repr

def decodeLeaf (occurrence : Occurrence) : Except Error Node :=
  match decodeBase occurrence.value with
  | some node => .ok node
  | none => .error (.commitmentEncoding occurrence.pool occurrence.transactionIndex occurrence.actionIndex)
/-- Validate the supplied local cache without hashing or replaying history. -/
def checkParent (pool : Pool) (parent : NotePoolState) : Except Error (Frontier Node depth) := do
  if parent.active = false ∧ parent.current ≠ emptyOrchardState.current then throw (.activationParent pool)
  let frontier ← (Codec.decode parent.current.frontier).mapError (.parentEncoding pool)
  if frontier.count ≠ parent.current.leafCount then throw (.parentCount pool)
  return frontier

/-- Check exactly the pools whose selected admission policy uses their counts. -/
def preflight (state : State) (orchard ironwood : Bool) : Except Error Unit := do
  if orchard then
    let _ ← checkParent .orchard state.orchard
  if ironwood then
    let _ ← checkParent .ironwood state.ironwood


def preparePool (pool : Pool) (prepared : Prepared) (projection : MixedBlockProjection.Projection) :
    Except Error (Option Input) := do
  if !Pool.active pool prepared then return none
  let parent := Pool.parent pool prepared.before
  let frontier ← checkParent pool parent
  let occurrences := fromOriginal pool parent.current.leafCount projection
  let count := occurrences.length
  if count ≠ Pool.commitments pool prepared then throw (.sourceCount pool)
  if count + frontier.count > capacity depth then throw (.capacity pool)
  let leaves ← occurrences.mapM decodeLeaf
  return some ⟨pool, parent.current, frontier, leaves⟩

/-- All supplied geometry, field encodings, and bounds are checked before
empty roots or any pool-dependent compression is requested. -/
def prepare (prepared : Prepared) (projection : MixedBlockProjection.Projection) : Except Error Inputs := do
  if prepared.orchardCommitments + prepared.ironwoodCommitments > NoteTreeStaged.maxCommitments then
    throw .resourceLimit
  let orchard ← preparePool .orchard prepared projection
  let ironwood ← preparePool .ironwood prepared projection
  return ⟨orchard, ironwood⟩

/-- An empty append still checks the supplied parent. It then preserves its
exact bytes, avoiding a duplicate digest and serialization. -/
def buildPool (empty : EmptyRoots Node depth) (input : Input) : Program (Except Error TreeState) := do
  let count := input.frontier.count
  let parentRoot ← input.frontier.root (.parent input.pool (count - 1)) empty
  if encodeBase parentRoot ≠ input.parent.root then return .error (.parentRoot input.pool)
  if input.leaves.isEmpty then return .ok input.parent
  match ← appendMany (.append input.pool) input.frontier input.leaves with
  | none => return .error (.capacity input.pool)
  | some frontier =>
    let nextCount := frontier.count
    let root ← frontier.root (.next input.pool (nextCount - 1)) empty
    return .ok ⟨encodeBase root, Codec.encode frontier, nextCount⟩

/-- The receiving role compares the complete tree state, then returns the
constructed objects. A root-only match cannot authorize other bytes or counts. -/
def compareTrees (native : Completion) (orchard ironwood : TreeState) : Except Error Completion :=
  if orchard ≠ native.orchard then .error (.comparison .orchard)
  else if ironwood ≠ native.ironwood then .error (.comparison .ironwood)
  else .ok { native with orchard, ironwood }

def usePool (empty : EmptyRoots Node depth) (native : TreeState) :
    Option Input → Program (Except Error TreeState)
  | none => pure (.ok native)
  | some input => buildPool empty input

def emptyRoots : Program (EmptyRoots Node depth) :=
  EmptyRoots.build .empty uncommitted depth (Nat.le_refl _)

def plan (inputs : Inputs) (native : Completion) : Program (Except Error Completion) := do
  if inputs.orchard.isNone && inputs.ironwood.isNone then return .ok native
  let empty ← emptyRoots
  if encodeBase empty.root != Zcash.Pools.Orchard.Historical.emptyRoot then return .error .emptyRoot
  match ← usePool empty native.orchard inputs.orchard with
  | .error error => return .error error
  | .ok orchard =>
    match ← usePool empty native.ironwood inputs.ironwood with
    | .error error => return .error error
    | .ok ironwood => return compareTrees native orchard ironwood

/-- Only a refusal associated with the exact native plan is classified as a
redundant comparison-provider failure. Shape and unrelated rejection reasons
stay with the historical receipt owner. -/
def failedAppendFor (prepared : Prepared) (jobs : List Job) (receipts : List Receipt) : Option Pool :=
  if exactFailedPrefix prepared jobs receipts then
    match receipts.getLast?.map (fun (receipt : Receipt) => receipt.job.kind) with
    | some .orchardAppend => some .orchard
    | some .ironwoodAppend => some .ironwood
    | _ => none
  else none

@[inline]
def failedAppend (prepared : Prepared) (receipts : List Receipt) : Option Pool :=
  failedAppendFor prepared prepared.jobs receipts

end Zcash.Validation.Historical.NoteTreeValidation
