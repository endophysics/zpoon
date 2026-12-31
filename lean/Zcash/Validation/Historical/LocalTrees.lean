module

public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Primitives.Blake2b256.Exec
public import Zcash.Primitives.Pedersen.Protocol
public import Zcash.Primitives.Sinsemilla.Concrete

@[expose] public section

namespace Zcash.Validation.Historical.LocalTrees

open Zcash.Primitives.Historical (Job JobKind Receipt)
open Zcash.Commitments.Historical (History)
open Zcash.Pools.Orchard.NoteTree (Plan EmptyRoots Level Node depth packedBits)
open Zcash.Primitives.Pallas.Generators (S merkleQ)
open Zcash.Primitives.Sinsemilla (fold chunks)
open CheckedHistory (PoolRoots)

/-- Owned transport slots, not a filter on either authorization or recovery. -/
def owns : JobKind → Bool
  | .sproutAppend | .sproutAnchorTrace | .saplingAppend | .orchardAppend | .ironwoodAppend
  | .historyAppend => true
  | _ => false

inductive Error where
  | sprout (reason : SproutConstruction.Error)
  | sapling (reason : SaplingTreeValidation.Error)
  | action (reason : NoteTreeValidation.Error)
  | historyPolicy (reason : CheckedHistory.Error)
  | historyParent (reason : CheckedHistory.Error)
  | historyCandidate (reason : CheckedHistory.Error)
  deriving DecidableEq

def Error.toHistorical : Error → MixedBlockValidation.Error
  | .sprout reason => .sproutConstruction reason
  | .sapling reason => .saplingTree reason
  | .action reason => .noteTree reason
  | .historyPolicy reason | .historyParent reason | .historyCandidate reason => .history reason

/-- Both action pools share a compressor but never a frontier or source list. -/
def mergeAction (level : Level) (left right : Node) : Node :=
  ((fold S merkleQ (chunks (packedBits level left right))).map
    Zcash.Pools.Orchard.Statement.Point.extract).getD 0

def actionEmpty : EmptyRoots Node depth :=
  Plan.eval mergeAction NoteTreeValidation.emptyRoots

/-- Both pools use their own checked original occurrences and actual parent.
No-work and inactive pools retain the exact parent object. -/
def buildActions (before : State) (inputs : NoteTreeValidation.Inputs) :
    Except NoteTreeValidation.Error (TreeState × TreeState) := do
  if inputs.orchard.isNone && inputs.ironwood.isNone then
    return (before.orchard.current, before.ironwood.current)
  let empty := actionEmpty
  if Zcash.Pools.Orchard.Statement.encodeBase empty.root != Zcash.Pools.Orchard.Historical.emptyRoot then
    throw .emptyRoot
  let orchard ← Plan.eval mergeAction (NoteTreeValidation.usePool empty before.orchard.current inputs.orchard)
  let ironwood ← Plan.eval mergeAction (NoteTreeValidation.usePool empty before.ironwood.current inputs.ironwood)
  return (orchard, ironwood)

/-- Decode and authenticate the retained epoch under its own domain even at
an epoch reset; only then append to the correctly selected base. -/
def buildHistory (prepared : Prepared) (roots : PoolRoots) : Except Error (Option History) := do
  let selected ← (CheckedHistory.selectWindows prepared).mapError .historyPolicy
  let old ← (CheckedHistory.retainedPlan prepared.before selected.retained).mapError .historyParent
  let retained ← (Zcash.Commitments.History.Plan.eval Zcash.Primitives.Blake2b256.hash old).mapError
    fun e => .historyParent (.history e)
  let candidate ← (CheckedHistory.candidateLeafForRoots prepared roots selected.next).mapError .historyCandidate
  (Zcash.Commitments.History.Plan.eval Zcash.Primitives.Blake2b256.hash
    (CheckedHistory.nextPlan (prepared.before.height + 1) retained candidate)).mapError
    fun e => .historyCandidate (.history e)

/-- Context-indexed, independently computed tree results. No native input is
part of this object. Consumers must obtain the value by `produce`. -/
structure Result (scope : MixedBlockValidation.Prepared) where
  sproutReady : MixedBlockValidation.SproutReady scope
  sproutWriter : TreeState
  sproutWriterEq : MixedBlockValidation.sproutNativeCurrent sproutReady.result = some sproutWriter
  sapling : TreeState
  orchard : TreeState
  ironwood : TreeState
  history : Option History

def Result.sprout (result : Result scope) : SproutConstruction.Result :=
  result.sproutReady.result

def Result.roots (result : Result scope) : PoolRoots :=
  ⟨result.sapling.root, result.orchard.root, result.ironwood.root⟩

/-- Preserve all receipt-residual fields while filling only local tree fields. -/
def Result.install (result : Result scope) (completed : Completion) : Completion :=
  { completed with
    sprout := result.sprout.current
    trace := result.sprout.trace
    sapling := result.sapling
    orchard := result.orchard
    ironwood := result.ironwood
    history := result.history }

/-- An optional prepared Sprout result already has an erased equality to this
exact scope. It cannot provide alternate roots or choose alternate anchors. -/
def produce (scope : MixedBlockValidation.Prepared)
    (sprout : Option (MixedBlockValidation.SproutReady scope) := none) : Except Error (Result scope) := do
  let prepared := scope.prepared
  let projection := scope.commitments.projection
  let sprout ← (match sprout with
    | some ready => Except.ok ready
    | none => ConcreteSprout.prepare scope).mapError .sprout
  match writerEq : MixedBlockValidation.sproutNativeCurrent sprout.result with
  | none => .error (.sprout .currentCache)
  | some writer => do
    let sapling ← (Plan.eval Zcash.Primitives.Pedersen.Protocol.compress
      (SaplingTreeValidation.plan prepared projection)).mapError .sapling
    let inputs ← (NoteTreeValidation.prepare prepared projection).mapError .action
    let (orchard, ironwood) ← (buildActions prepared.before inputs).mapError .action
    let history ← buildHistory prepared ⟨sapling.root, orchard.root, ironwood.root⟩
    return ⟨sprout, writer, writerEq, sapling, orchard, ironwood, history⟩

/-- Observations are after execution and have no return channel for a tree. -/
def produceM [Monad m] (scope : MixedBlockValidation.Prepared)
    (sprout : Option (MixedBlockValidation.SproutReady scope))
    (observe : Except Error (Result scope) → m Unit) : m (Except Error (Result scope)) := do
  let result := produce scope sprout
  observe result
  pure result

@[simp]
theorem produceM_id (scope : MixedBlockValidation.Prepared)
    (sprout : Option (MixedBlockValidation.SproutReady scope)) (observe : Except Error (Result scope) → Unit) :
    produceM (m := Id) scope sprout observe = produce scope sprout := rfl

private def baseRow (job : Job) : Receipt where
  job := job
  ok := true
  code := .ok
  sigops := 0
  merkleRoot := none
  mutated := false
  sproutRoot := none
  sproutFrontier := none
  saplingRoot := none
  saplingFrontier := none
  anchorTrace := []
  history := none
  recoveredOutputs := []
  proofs := 0
  spendSignatures := 0
  bindingSignatures := 0

/-- Internal compatibility data for the exact original slot, never a native
observation. Only the compatibility fold sees the native writer encoding;
`install` and the bound Sprout result preserve the original selected bytes. -/
@[no_expose] def Result.receipt (result : Result scope) (job : Job) : Option Receipt :=
  match job.kind with
  | .sproutAppend => some { baseRow job with
      sproutRoot := some result.sproutWriter.root
      sproutFrontier := some result.sproutWriter.frontier }
  | .sproutAnchorTrace => some { baseRow job with anchorTrace := result.sprout.nativeTrace }
  | .saplingAppend => some { baseRow job with
      saplingRoot := some result.sapling.root
      saplingFrontier := some result.sapling.frontier }
  | .orchardAppend => some { baseRow job with
      orchardRoot := some result.orchard.root
      orchardFrontier := some result.orchard.frontier }
  | .ironwoodAppend => some { baseRow job with
      ironwoodRoot := some result.ironwood.root
      ironwoodFrontier := some result.ironwood.frontier }
  | .historyAppend => result.history.map fun h => { baseRow job with history := some h }
  | _ => none

end Zcash.Validation.Historical.LocalTrees
