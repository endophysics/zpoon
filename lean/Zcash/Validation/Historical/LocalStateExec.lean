module

public import Zcash.Validation.Historical.LocalStateMode
public import Zcash.Validation.Historical.LocalTrees
public import Zcash.Validation.Historical.LocalSaplingRecovery
public import Zcash.Validation.Historical.LocalIronwoodRecovery
public import Zcash.Validation.Historical.LocalOrchardRecovery
public import Zcash.Validation.Historical.LocalHeader
public import Zcash.Validation.Historical.LocalScript
public import Zcash.Validation.Historical.LocalCommitment
public import Zcash.Validation.Historical.NativeSpec

@[expose] public section

namespace Zcash.Validation.Historical.LocalState

open Zcash.Primitives.Historical
open MixedBlockValidation (ReceiptMode)

/-- The state schedule can only remove jobs from the selected authorization
schedule. In particular it cannot restore a proof or rewrite its signature job. -/
structure Plan where
  mode : Mode
  authorization : ReceiptMode
  scope : MixedBlockValidation.Prepared

def Plan.jobs (p : Plan) : List Job := p.authorization.jobs p.scope

/-- Exact, ordered requests for the remaining provider. These are the jobs
from preparation, not reissued slots with newly assigned coordinates. -/
def Plan.residualJobs (p : Plan) : List Job :=
  p.jobs.filter fun job => p.mode.external job.kind

inductive Error where
  | tree (error : LocalTrees.Error)
  | sapling (job : Job) (error : LocalSaplingRecovery.Refusal)
  | ironwood (job : Job) (error : LocalIronwoodRecovery.Error)
  | orchard (job : Job) (error : LocalOrchardRecovery.Error)
  | header (job : Job) (error : LocalHeader.Error)
  | scripts (job : Job) (error : LocalScript.Error)
  | commitment (job : Job) (error : LocalCommitment.Error)
  | localAssociation (job : Job)
  | residualAssociation (expected received : Option Job)

def Error.validation : Error → MixedBlockValidation.Error
  | .tree error => error.toHistorical
  | .sapling _ error => error.toHistorical
  | .ironwood _ error => error.toHistorical
  | .orchard _ error => error.toHistorical
  | .header _ error => error.toHistorical
  | .scripts _ error => error.toHistorical
  | .commitment _ error => error.toHistorical
  | .localAssociation _ | .residualAssociation _ _ => .completion .receipt

/-- The tree row is a writer-format compatibility value. Recovery witnesses
retain the entire authenticated plaintext and its original source, not just
the recipient/value projection consumed by the ordinary receipt fold.
Full verdict witnesses likewise retain the local computation's evidence. -/
inductive LocalResult where
  | tree (compatibility : Receipt)
  | sapling (witness : LocalSaplingRecovery.Produced)
  | ironwood (witness : LocalIronwoodRecovery.Witness)
  | orchard (witness : LocalOrchardRecovery.Witness)
  | header (witness : LocalHeader.Witness)
  | scripts (witness : LocalScript.Witness)
  | commitment (witness : LocalCommitment.Witness)

def LocalResult.receipt : LocalResult → Receipt
  | .tree row => row
  | .sapling witness => witness.receipt
  | .ironwood witness => witness.receipt
  | .orchard witness => witness.receipt
  | .header witness => witness.receipt
  | .scripts witness => witness.receipt
  | .commitment witness => witness.receipt

structure Slot where
  job : Job
  localResult : Option LocalResult

def Slot.native (s : Slot) : Bool := s.localResult.isNone

/-- A produced plan is indexed by the exact source-bound preparation,
including the retained parent. Its constructor is not a provider API. -/
structure Produced (p : Plan) where private mk ::
  trees : Option (LocalTrees.Result p.scope)
  slots : List Slot

def Produced.sprout {p : Plan} (output : Produced p) : Option (MixedBlockValidation.SproutReady p.scope) :=
  output.trees.map LocalTrees.Result.sproutReady

private def produceSlot (p : Plan) (trees : Option (LocalTrees.Result p.scope))
    (job : Job) : Except Error Slot := do
  let result : Option LocalResult ← match p.mode.owner job.kind with
    | .native => pure none
    | .tree =>
      match trees.bind (·.receipt job) with
      | none => throw (.localAssociation job)
      | some row => pure (some (.tree row))
    | .saplingRecovery => (some ∘ LocalResult.sapling) <$>
        (LocalSaplingRecovery.produce p.scope.commitments.projection p.scope.prepared job).mapError (Error.sapling job)
    | .ironwoodRecovery => (some ∘ LocalResult.ironwood) <$>
        (LocalIronwoodRecovery.produce p.scope job).mapError (Error.ironwood job)
    | .orchardRecovery => (some ∘ LocalResult.orchard) <$>
        (LocalOrchardRecovery.produce p.scope job).mapError (Error.orchard job)
    | .header => (some ∘ LocalResult.header) <$>
        (LocalHeader.produce p.scope job).mapError (Error.header job)
    | .scripts => (some ∘ LocalResult.scripts) <$>
        (LocalScript.produce p.scope job).mapError (Error.scripts job)
    | .commitment => (some ∘ LocalResult.commitment) <$>
        (LocalCommitment.produce p.scope job).mapError (Error.commitment job)
  return ⟨job, result⟩

/-- Run before requesting any residual work. Every selected producer is local
and has no observer, receipt, or transport argument. If it refuses, there is
no alternate route to the covered provider operation. -/
@[no_expose] def Plan.produce (p : Plan) : Except Error (Produced p) := do
  let trees ← if p.mode.trees then some <$> (LocalTrees.produce p.scope).mapError .tree else pure none
  let slots ← p.jobs.mapM (produceSlot p trees)
  return ⟨trees, slots⟩

/-- Full vector accepted by the existing completion fold. Only `receipts` is
a compatibility view: `residual` remains the exact external observation and
`produced` retains the typed local results. -/
structure Materialized (p : Plan) where private mk ::
  produced : Produced p
  residual : List Receipt
  receipts : List Receipt

private def weave : List Slot → List Receipt → Except Error (List Receipt)
  | [], [] => .ok []
  | [], row :: _ => .error (.residualAssociation none (some row.job))
  | s :: sites, residual =>
    match s.localResult with
    | some result => (result.receipt :: ·) <$> weave sites residual
    | none =>
      match residual with
      | [] => .error (.residualAssociation (some s.job) none)
      | row :: rest =>
        if row.job = s.job then
          if row.ok then (row :: ·) <$> weave sites rest
          else if rest.isEmpty then .ok [row]
          else .error (.residualAssociation none (rest.head?.map Receipt.job))
        else .error (.residualAssociation (some s.job) (some row.job))

/-- Insert each local result at its own original slot. An external row cannot
fill that slot. A terminal negative can end the vector only at its exact
residual position; it is still classified by the original completion rules. -/
@[no_expose] def Plan.materialize (p : Plan) (produced : Produced p) (residual : List Receipt) :
    Except Error (Materialized p) := do
  let receipts ← weave produced.slots residual
  return ⟨produced, residual, receipts⟩

private def readEnriched : List Slot → List Receipt → Option (List Receipt)
  | [], [] => some []
  | [], _ :: _ | _ :: _, [] => none
  | s :: sites, row :: rows =>
    match s.localResult with
    | some result =>
      if row = result.receipt then readEnriched sites rows else none
    | none =>
      if row.job = s.job then
        if row.ok then (row :: ·) <$> readEnriched sites rows
        else if rows.isEmpty then some [row] else none
      else none

/-- Another authorizer may attach Script and other residual evidence. It
cannot alter, insert, or reorder a row owned by a state producer. -/
@[no_expose] def Materialized.checkEnriched {p : Plan} (packet : Materialized p) (rows : List Receipt) : Bool :=
  (readEnriched packet.produced.slots rows).isSome

/-- Native meaning applies to the actual residual part even after such
enrichment. This projection does not re-execute any local primitive. -/
@[no_expose] def Materialized.enrichedResidual {p : Plan} (packet : Materialized p) (rows : List Receipt) :
    Option (List Receipt) :=
  readEnriched packet.produced.slots rows

/-- Native semantics for the intermediate compatibility schedule after state
production. Standalone JoinSplit rows still occupy these slots; external
providers use the wire projection in `LocalStateWire` instead. -/
def Plan.ResidualMeanings (p : Plan) (primitives : HistoricalPrimitives)
    (raw : ByteArray) (residual : List Receipt) : Prop :=
  ExactNativeMeanings primitives
    (nextNativeContext raw p.scope.prepared.before p.scope.prepared.block p.scope.prepared.era)
    p.scope.prepared p.residualJobs residual

end Zcash.Validation.Historical.LocalState
