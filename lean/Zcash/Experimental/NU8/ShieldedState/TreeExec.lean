module

public import Zcash.Experimental.NU8.ShieldedState.Types
public import Zcash.Validation.Historical.SaplingTreeValidation
public import Zcash.Validation.Historical.NoteTreeValidation

@[expose] public section

namespace Zcash.Experimental.NU8.ShieldedState.Trees

open Zcash.Validation.Historical
open Zcash.Pools.Orchard.NoteTree (Plan capacity)

inductive Error where
  | sapling (error : SaplingTreeValidation.Error)
  | modern (error : NoteTreeValidation.Error)
  deriving DecidableEq, Repr

structure Inputs where
  sapling : SaplingTreeValidation.Input
  orchard : NoteTreeValidation.Input
  ironwood : NoteTreeValidation.Input
/-- Each physical site receives its absolute append position, even when two
sites have equal commitment values. -/
def positioned (s : State) (pool : Pool) (rows : List Events) : List (Site × Nat) :=
  (commitments pool rows).zipIdx (pool.parent s).current.leafCount


def saplingLeaf (site : Site) : Except Error Zcash.Pools.Sapling.NoteTree.Node :=
  match Zcash.Pools.Sapling.Statement.decodeBase site.field.value with
  | some node => .ok node
  | none => .error (.sapling (.commitmentEncoding site.ordinal site.field.index))

def modernLeaf (pool : NoteTreeOccurrences.Pool) (site : Site) :
    Except Error Zcash.Pools.Orchard.NoteTree.Node :=
  match Zcash.Pools.Orchard.Statement.decodeBase site.field.value with
  | some node => .ok node
  | none => .error (.modern (.commitmentEncoding pool site.ordinal site.field.index))

def prepareModern (pool : NoteTreeOccurrences.Pool) (parent : NotePoolState)
    (sites : List Site) : Except Error NoteTreeValidation.Input := do
  let frontier ← (NoteTreeValidation.checkParent pool parent).mapError Error.modern
  if frontier.count + sites.length > capacity Zcash.Pools.Orchard.NoteTree.depth then
    throw (.modern (.capacity pool))
  let leaves ← sites.mapM (modernLeaf pool)
  return ⟨pool, parent.current, frontier, leaves⟩

/-- Adapt the ordered original-event inventory directly; no historical DTO or
whole-tree provider participates. Local parent checking does not prove ancestry. -/
def prepare (s : State) (rows : List Events) : Except Error Inputs := do
  let saplingSites := commitments .sapling rows
  let orchardSites := commitments .orchard rows
  let ironwoodSites := commitments .ironwood rows
  if saplingSites.length > SaplingTreeStaged.maxCommitments then
    throw (.sapling .resourceLimit)
  if orchardSites.length + ironwoodSites.length > NoteTreeStaged.maxCommitments then
    throw (.modern .resourceLimit)
  let frontier ← (SaplingTreeValidation.checkParent s.profile s.sapling).mapError Error.sapling
  if frontier.count + saplingSites.length > capacity Zcash.Pools.Sapling.NoteTree.depth then
    throw (.sapling .capacity)
  let leaves ← saplingSites.mapM saplingLeaf
  let sapling : SaplingTreeValidation.Input :=
    ⟨s.sapling.current, frontier, leaves, s.profile.consensus.genesis.emptySaplingRoot⟩
  let orchard ← prepareModern .orchard s.orchard orchardSites
  let ironwood ← prepareModern .ironwood s.ironwood ironwoodSites
  return ⟨sapling, orchard, ironwood⟩

def saplingPlan (inputs : Inputs) : SaplingTreeStaged.Program (Except Error TreeState) := do
  return (← SaplingTreeValidation.build inputs.sapling).mapError Error.sapling

def modernPlan (inputs : Inputs) : NoteTreeStaged.Program (Except Error (TreeState × TreeState)) := do
  let empty ← NoteTreeValidation.emptyRoots
  if Zcash.Pools.Orchard.Statement.encodeBase empty.root ≠ Zcash.Pools.Orchard.Historical.emptyRoot then
    return .error (.modern .emptyRoot)
  match ← NoteTreeValidation.buildPool empty inputs.orchard with
  | .error e => return .error (.modern e)
  | .ok orchard =>
    match ← NoteTreeValidation.buildPool empty inputs.ironwood with
    | .error e => return .error (.modern e)
    | .ok ironwood => return .ok (orchard, ironwood)

def construct (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla) (inputs : Inputs) :
    Except Error (Triple TreeState) := do
  let sapling ← Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen) (saplingPlan inputs)
  let (orchard, ironwood) ← Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) (modernPlan inputs)
  return ⟨sapling, orchard, ironwood⟩

inductive RunError where
  | construction (error : Error)
  | saplingProvider (error : SaplingTreeStaged.Error)
  | modernProvider (error : NoteTreeStaged.Error)
  deriving DecidableEq, Repr

def run [Monad m]
    (saplingExchange : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (modernExchange : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (saplingContext : SaplingTreeStaged.Context) (modernContext : NoteTreeStaged.Context)
    (inputs : Inputs) : m (Except RunError (Triple TreeState)) := do
  match ← SaplingTreeStaged.run saplingExchange saplingContext (saplingPlan inputs) with
  | .error e => return .error (.saplingProvider e)
  | .ok (.error e) => return .error (.construction e)
  | .ok (.ok sapling) =>
    match ← NoteTreeStaged.run modernExchange modernContext (modernPlan inputs) with
    | .error e => return .error (.modernProvider e)
    | .ok (.error e) => return .error (.construction e)
    | .ok (.ok (orchard, ironwood)) => return .ok ⟨sapling, orchard, ironwood⟩

end Zcash.Experimental.NU8.ShieldedState.Trees
