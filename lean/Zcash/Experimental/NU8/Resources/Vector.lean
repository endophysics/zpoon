module

public import Zcash.Experimental.NU8.Resources.Sufficiency
public import Zcash.Experimental.NU8.Resources.Hash
public import Zcash.Experimental.NU8.Resources.PQ
public import Zcash.Experimental.NU8.Resources.Legacy
public import Zcash.Experimental.NU8.Resources.OldDigest
public import Zcash.Experimental.NU8.Resources.Bonsai
public import Zcash.Experimental.NU8.Resources.Shielded
public import Zcash.Experimental.NU8.Resources.Recovery
public import Zcash.Experimental.NU8.Resources.State
public import Zcash.Experimental.NU8.Resources.History

@[expose] public section

namespace Zcash.Experimental.NU8.Resources
open Acceptance Zcash.Encoding.Fields Zcash.Transaction.Digest

/-- Per original occurrence, not per unique identity. Extents are retained as
lists so a provider frame or one expensive signing site cannot hide in a sum. -/
structure Shape where
  version : Nat
  original : Nat
  inputs : Nat
  outputs : Nat
  spentScripts : List Nat
  deltas : Nat
  effects : List Nat
  auths : List Nat
  unlocks : List Nat
  pqScripts : List Nat

def shape (r : Coins.Resolved) : Shape :=
  let f := r.frame
  let base : Shape := ⟨f.version,f.request.source.remaining,f.inputs.length,f.outputs.length,
    (Coins.legacySpent r.spent).map (·.output.scriptPubKey.size),0,[],[],[],[]⟩
  match f.body with
  | .old b => {base with unlocks := b.inputs.map (·.scriptSig.size)}
  | .modern v _ =>
    let t := v.transparent.bind (·.body.auth)
    {base with
      deltas := v.envelope.deltas.length
      effects := v.envelope.effects.map (·.item.body.length)
      auths := v.envelope.auths.map (·.item.body.length)
      unlocks := t.elim [] fun a => a.legacy.map (·.scriptSig.length)
      pqScripts := t.elim [] fun a => a.pq.map (·.scriptSig.length)}

structure DeploymentSize where
  founders : Nat
  streams : Nat
  recipients : List Nat
  disbursements : Nat
  chainWorkBits : Nat
  parentScriptBytes : Nat
  deriving Repr

def deploymentSize (s : Acceptance.State) : DeploymentSize :=
  let subsidy := s.profile.consensus.subsidy
  ⟨subsidy.founders.size,subsidy.fundingStreams.size,
    subsidy.fundingStreams.toList.map (·.recipients.size),subsidy.lockboxDisbursements.size,
    s.chainWork.log2 + 1,(s.entries.map (fun x => match x.2.payload with
      | .legacy o => o.scriptPubKey.size | .pq _ => 0)).sum⟩

/-- Primitive demands, not a weighted sum. These counts do not price variable
precision work, persistent tree operations, or native implementations. -/
structure Work where
  blockBytes : Nat
  guard : Capacity.Budget
  transactions : List Shape
  state : State.Parameters
  deployment : DeploymentSize
  coinOps : Nat
  poolOps : Nat
  legacyEvents : Nat
  oldEvents : Nat
  pqEvents : Nat
  pqVerifies : Nat
  rootMessages : List (List Nat)
  signingMessages : List (List Nat)
  rootEdges : List Nat
  shielded : List (Nat × Nat)
  recoveryActions : Nat

/-- The selected sites are taken from the independent signing rows, never
from the number of receipts, the result trace, or an announced score. -/
def signingMessages (x : Option V7.Computed) : List Nat :=
  match x.bind (·.work) with
  | none => []
  | some (coins,sites) => Hash.signingLengths (V7.Build.sign coins sites)

def select (s : Acceptance.State) (plan : MixedShielded.Plan) : Work :=
  let p := plan.prepared
  let rows := p.proposal.rows
  let frames := rows.map Coins.Resolved.frame
  let state := State.parameters s (rows.map ShieldedState.events)
  let source := p.flight.context.source
  let pq := PQ.sourceWork source.remaining (Authorization.PQ.jobs p.proposal).length
  let roots := p.flight.plan.items.filterMap fun i => match i with
    | .old _ => none | .v7 _ _ plan => some plan
  ⟨source.remaining,Capacity.select source p.flight.plan.items,rows.map shape,state,deploymentSize s,
    State.coinMapOperations s.entries.length frames,State.inventoryOperations state,
    Legacy.jobsEventBudget (Authorization.Legacy.jobs p.proposal),
    OldScript.sourceBudget p.request.parameters.epoch rows,pq.1,pq.2,
    roots.map Hash.planLengths,p.proposal.signatures.map signingMessages,roots.map Hash.planEdges,
    (MixedShielded.jobs plan).map Shielded.budget,(Economics.recoveryJob p).actions.length⟩

/-- A raw byte proved to be in the source is paid again for every read. For
example the frame inspector and inventory walk both re-read all occurrences.
These are returned slice bytes, not a prediction of physical allocation. -/
def materialized (raw : ByteArray) (spans : List Span) := (spans.map fun s => (s.extract raw).size).sum

theorem materialized_bound (raw : ByteArray) (spans : List Span) :
    materialized raw spans ≤ spans.length * raw.size := by
  induction spans with
  | nil => simp [materialized]
  | cons s ss ih =>
    simp only [materialized,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Span.extract,
      ByteArray.size_extract] at ih ⊢
    omega

/-- Explicitly models the repeated append copies at the actual message
constructors, conservatively charging both operands even under sharing. -/
def appendVolume : V7.Message → Nat
  | .bytes _ => 0
  | .cat a b => appendVolume a + appendVolume b + (a.size + b.size)
  | .hash _ _ b => appendVolume b

def cats : V7.Message → Nat
  | .bytes _ => 0
  | .cat a b => cats a + cats b + 1
  | .hash _ _ b => cats b

theorem append_bound (m : V7.Message) : appendVolume m ≤ cats m * Capacity.space m := by
  induction m with
  | bytes => simp [appendVolume]
  | hash _ _ b ih => exact Nat.le_trans ih (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  | cat a b ha hb =>
    have left := Nat.mul_le_mul_left (cats a) (Nat.le_add_right (Capacity.space a) (Capacity.space b))
    have right := Nat.mul_le_mul_left (cats b) (Nat.le_add_left (Capacity.space b) (Capacity.space a))
    have x := (Capacity.space_enough a _ (Nat.le_refl _)).2
    have y := (Capacity.space_enough b _ (Nat.le_refl _)).2
    rw [appendVolume,cats,Capacity.space,Nat.succ_mul,Nat.add_mul]
    omega

/-- Lifting the site bounds onto the very calls associated with this source
plan. Legacy includes failed attempts preceding success, not just signatures. -/
theorem transparent_bound (s : Acceptance.State) (plan : MixedShielded.Plan) {build a}
    (modern : AuthorizationProgress.ModernInputs plan.prepared build a)
    (limits : AuthorizationProgress.Resources plan.prepared a) :
    (a.legacy.records.map (·.events.length)).sum ≤ (select s plan).legacyEvents ∧
    (a.pq.records.map (·.events.length)).sum ≤ (select s plan).pqEvents ∧
    (a.pq.records.map (fun r => Authorization.PQ.VM.verifyEvents r.events)).sum ≤
      (select s plan).pqVerifies := by
  have legacy := Legacy.records_length a.legacy.records (fun r hr => ⟨_,modern.legacyRun r hr⟩)
  rw [modern.legacyOrder] at legacy
  have count := congrArg List.length modern.pqOrder
  rw [List.length_map] at count
  have pq := PQ.resources_authorized modern limits
  rw [count] at pq
  exact ⟨legacy,pq⟩

theorem shielded_bound (s : Acceptance.State) (plan : MixedShielded.Plan) {es}
    (layout : Shielded.Layouts (MixedShielded.jobs plan) es) :
    (es.map (fun e => Shielded.proofs (e.receipts.map Authorization.Shielded.Receipt.call))).sum =
      ((select s plan).shielded.map Prod.fst).sum ∧
    (es.map (fun e => Shielded.signatures (e.receipts.map Authorization.Shielded.Receipt.call))).sum =
      ((select s plan).shielded.map Prod.snd).sum := by
  simpa only [select,List.map_map,Function.comp_def] using Shielded.scheduled_counts layout

open Zcash.Pools.Orchard.NoteTree in
/-- The actual generic plan components, with both root reads charged even
when the final root can be reused. A root of the empty frontier issues no
compression. The carry bound does not require the append to succeed. -/
theorem tree_bound {α ρ : Type} {d : Nat} (merge : Fin d → α → α → α) (role : ρ)
    (index : Nat → ρ) (unfilled : α) (empty : EmptyRoots α d)
    (before after : Frontier α d) (leaves : List α) :
    Plan.cost merge (EmptyRoots.build role unfilled d (Nat.le_refl d)) +
    Plan.cost merge (before.root role empty) + Plan.cost merge (appendMany index before leaves) +
    Plan.cost merge (after.root role empty) ≤ State.treeCompressions d leaves.length := by
  rw [EmptyRoots.build_cost,State.treeCompressions]
  have := Frontier.root_cost merge role empty before
  have := Frontier.root_cost merge role empty after
  have := State.append_compressions merge index before leaves
  omega

end Zcash.Experimental.NU8.Resources
