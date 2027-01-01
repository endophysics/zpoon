module

public import Zcash.Experimental.NU8.Acceptance.Preparation

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel

open Acceptance Authorization
open Zcash.Encoding.Fields (Cursor)
open Zcash.Pools.Transparent.Script

inductive PQRealization where
  | native
  | localBonsai (build : PQ.Build)
  | local (build : PQ.Build)
  deriving DecidableEq

/-- The selected implementations, separately from the deployment and from worker
limits. For local Bonsai the native selection still identifies the SHA provider. -/
structure Realization where
  legacyExecutable : String
  pqExecutable : String
  pqLockFile : String
  pqNativeBuild : PQ.Build
  pqMode : PQRealization
  shieldedExecutable : String
  scriptMode : String := "native"
  deriving DecidableEq

def Realization.build (r : Realization) : PQ.Build :=
  match r.pqMode with
  | .native => r.pqNativeBuild
  | .localBonsai b | .local b => b

structure ShieldedLimits where
  requestBytes : Nat
  outputBytes : Nat
  stderrBytes : Nat
  deadlineMs : Nat
  itemBound : Nat
  deriving DecidableEq

/-- Immutable operational configuration for the authorization collector, not
normative limits. Bytes held in a transcript and bytes admitted at a transport
boundary are different quotas. -/
structure Limits where
  workers : Nat
  oldTranscriptBytes : Nat
  shielded : ShieldedLimits
  legacyTranscriptBytes : Nat := 16 * 1024 * 1024
  legacyFrameBytes : Nat := 40 * 1024 * 1024
  legacyBatchItems : Nat := 1024
  pqTranscriptBytes : Nat := 16 * 1024 * 1024
  pqRequestBytes : Nat := 32 * 1024 * 1024
  pqOutputBytes : Nat := 32 * 1024 * 1024
  pqDeadlineMs : Nat := 5000
  recoveryBytes : Nat := 64 * 1024 * 1024
  recoveryDeadlineMs : Nat := 60000
  deriving DecidableEq

/-- Use full structural ownership: the candidate shares the original block,
predecessor, and resolved backing buffers. No digest stands in for those data. -/
structure Owner where
  session : Nat
  candidate : Economics.Candidate
  realization : Realization
  limits : Limits

def Owner.scope (o : Owner) : Scope := o.candidate.original
def Owner.generation (o : Owner) : Nat := o.scope.input.job
def Owner.deployment (o : Owner) : Policy.Deployment := o.scope.before.deployment o.scope.stop
def Owner.parent (o : Owner) : State := o.scope.before
def Owner.source (o : Owner) : Cursor := o.scope.input.cursor

def Owner.binding (o : Owner) : Legacy.Binding :=
  let p := o.candidate.prepared
  Legacy.binding p.flight.context.profile p.request

def Owner.pqSession (o : Owner) : PQ.Session := ⟨o.binding, o.realization.build⟩

inductive Family where
  | legacy | pq | old | shielded | recovery
  deriving DecidableEq, Repr

def Family.Input : Family → Type
  | .legacy => Legacy.Job
  | .pq => PQ.Job
  | .old => OldScript.Job
  | .shielded => MixedShielded.Job
  | .recovery => Economics.RecoveryJob

structure JobId where
  owner : Owner
  family : Family
  position : Nat

/-- Position is the input's place in the family's logical replay order. Two
equal payloads do not collapse into one task. -/
structure Task (family : Family) where
  owner : Owner
  position : Nat
  input : family.Input

def Task.id {f : Family} (t : Task f) : JobId := ⟨t.owner, f, t.position⟩

def Task.occurrence {f : Family} (t : Task f) : Nat := match f, t.input with
  | .legacy, j => j.occurrence
  | .pq, j => j.occurrence
  | .old, j => j.occurrence
  | .shielded, .old r _ => r.ordinal
  | .shielded, .modern j => j.ordinal
  | .recovery, _ => 0

/-- The original bounded transaction, retaining the shared block backing array. -/
def Task.source {f : Family} (t : Task f) : Option Cursor :=
  t.owner.candidate.prepared.block.view.transactions[t.occurrence]?.map Block.Wire.Tx.source

def Task.legacyProgram (t : Task .legacy) : VM.Plan Unit := Legacy.program t.input

def Task.pqOpen (t : Task .pq) : Except PQ.VM.Failure PQ.VM.Input :=
  PQ.VM.parse t.input.script t.input.commitment

def Task.pqProgram (t : Task .pq) (opened : PQ.VM.Input) : PQ.VM.Plan := PQ.program t.input opened

def Task.pqHeader (t : Task .pq) (body : ByteArray) : PQ.Header :=
  PQ.header t.owner.pqSession t.input body

def Task.oldProgram (t : Task .old) : VM.Plan Unit := OldScript.program t.input

/-- The historical job also retains the resolved previous-output vector needed
for every dynamically reached signing trial, not only its initial script. -/
def Task.oldMessage (t : Task .old) :=
  Zcash.Validation.Historical.ScriptDigest.plan t.input.signing t.input.previous t.input.input

inductive ShieldedRevision where
  | sapling | postNu6_3
  deriving DecidableEq, Repr

def Task.shieldedRevision (t : Task .shielded) : ShieldedRevision :=
  match t.input.pool with
  | .sapling => .sapling
  | .orchard | .ironwood => .postNu6_3

/-- Circuit/key identities are independent of any receipt's claimed key bytes. -/
inductive ShieldedProofKey where
  | saplingSpend | saplingOutput | orchardPostNu6_3 | ironwoodPostNu6_3
  deriving DecidableEq, Repr

def Task.shieldedProofKey (t : Task .shielded) : Shielded.Role → Option ShieldedProofKey
  | .spendProof _ => if t.input.pool = .sapling then some .saplingSpend else none
  | .outputProof _ => if t.input.pool = .sapling then some .saplingOutput else none
  | .aggregateProof => match t.input.pool with
    | .sapling => none
    | .orchard => some .orchardPostNu6_3
    | .ironwood => some .ironwoodPostNu6_3
  | _ => none

/-- Roles in the existing bundle exchange. For modern jobs `bundle` also
retains each `SignedSite` (original authorization interval, role and exact V7
message); for old jobs the complete historical decoded view and its common
message are retained. The derived binding key is not a caller input. -/
def Task.shieldedRoles (t : Task .shielded) : List Shielded.Role :=
  match t.input with
  | .modern j => j.bundle.roles
  | .old row .sapling =>
    let c := Zcash.Validation.Historical.SaplingAuthorization.componentOf row.view
    c.spends.zipIdx.flatMap (fun (_, i) => [.spendProof i, .spendSignature i]) ++
      c.outputs.zipIdx.map (fun (_, i) => .outputProof i) ++
      c.bindingSig.toList.map (fun _ => .binding)
  | .old row pool =>
    let p : Zcash.Validation.Historical.ActionAuthorization.Pool :=
      if pool = .ironwood then .ironwood else .orchard
    match row.view.region p with
    | none => []
    | some c => match c.tail with
      | none => []
      | some _ => .aggregateProof :: (c.actions.zipIdx.map (fun (_, i) => .actionSignature i) ++ [.binding])

/-- A view of the inputs to the actual acceptance collector. Runtime receives
both arguments from `beginWithHeader`; the proof module states precisely the
preparation provenance required of this view. The old planner is deliberately
not evaluated here: an earlier family can still stop collection. -/
structure Plan where
  owner : Owner
  mixed : MixedShielded.Plan

def Plan.ofPrepared (session : Nat) (realization : Realization) (limits : Limits)
    (c : Economics.Candidate) (plan : MixedShielded.Plan) : Plan :=
  ⟨⟨session, c, realization, limits⟩, plan⟩

def Plan.legacy (p : Plan) : List Legacy.Job := Legacy.jobs p.owner.candidate.prepared.proposal

def Plan.pq (p : Plan) : List PQ.Job := PQ.jobs p.owner.candidate.prepared.proposal

def Plan.old (p : Plan) : Except OldScript.Error (List OldScript.Job) := OldScript.plan p.owner.candidate.prepared

def Plan.shielded (p : Plan) : List MixedShielded.Job := MixedShielded.jobs p.mixed

def Plan.recoveryJob (p : Plan) : Economics.RecoveryJob := p.owner.candidate.job

/-- No native work for an empty action inventory. The original job (including
its readiness and source) is still consumed by the ordinary recovery check. -/
def Plan.recovery (p : Plan) : List Economics.RecoveryJob :=
  let j := p.recoveryJob
  if j.ready && !j.actions.isEmpty then [j] else []

def Plan.inputs (p : Plan) : (f : Family) → Except OldScript.Error (List f.Input)
  | .legacy => .ok p.legacy
  | .pq => .ok p.pq
  | .old => p.old
  | .shielded => .ok p.shielded
  | .recovery => .ok p.recovery

/-- Inspect one owned occurrence without allocating a roster of task wrappers. -/
def Plan.at (p : Plan) (f : Family) (i : Nat) : Except OldScript.Error (Option (Task f)) :=
  (p.inputs f).map fun xs => xs[i]?.map (Task.mk p.owner i)

inductive Stage where
  | preflight
  | family (f : Family)
  | transparentCheck
  | authorize
  | construct
  | publish
  deriving DecidableEq, Repr

/-- Stage barriers of the bounded-wave individual route. `preflight` ends
after ordered resolution, header checks, candidate effects and mixed planning.
`authorize` is the existing consumer; construction and comparison remain
ordered and only then may the existing private publication path run. -/
def Stage.rank : Stage → Nat
  | .preflight => 0
  | .family .legacy => 1
  | .family .pq => 2
  | .family .old => 3
  | .transparentCheck => 4
  | .family .shielded => 5
  | .family .recovery => 6
  | .authorize => 7
  | .construct => 8
  | .publish => 9

/-- Transitive dependency, not an ordering of worker completions within a
family. An empty family keeps its barrier but dispatches no task. -/
def Stage.Before (a b : Stage) : Prop := a.rank < b.rank

def Task.stage {f : Family} (_ : Task f) : Stage := .family f

end Zcash.Experimental.NU8.Parallel
