module

public import Zcash.Experimental.NU8.Resources.Vector

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.Attempt
open Acceptance Zcash.Primitives

/-- Reservation units are deliberately distinct from metered events. A primitive
and the wrapper containing it cannot be summed as two primitive operations. -/
inductive UnitOfWork where
  | stages | coinAndIdentity | poolOperations | saplingRequests | actionRequests | historyHashes
  | oldEvents | legacyEvents | pqEvents | pqVerifies | eventVisits | retainedEvents
  | oldSigningCalls | oldSigningBytes | oldSigningBlocks | shieldedProofs | shieldedSignatures
  | headerExchanges | collectionExchanges | compareExchanges | publications
  | sourceBytes | rootCallsReserved | rootBytesReserved | rootBlocksReserved
  | scriptStepsReserved | materializationReserved | comparisonBitsReserved | outputReserved
  | historicalChecks | pathComparisons | handleVisits | tickets | cleanup | publicationsObserved
  deriving DecidableEq, Repr

abbrev Cost := UnitOfWork → Nat

def add (a b : Cost) : Cost := fun i => a i + b i

def zero : Cost := fun _ => 0

def Below (a b : Cost) := ∀ i, a i ≤ b i

theorem plus {a b c d : Cost} (h : Below a b) (k : Below c d) : Below (add a c) (add b d) :=
  fun i => Nat.add_le_add (h i) (k i)

/-- One observed collection. The old prefix may end at a failed multisig
candidate; later jobs cannot be substituted for an earlier source job. -/
structure Aligned (p : MixedShielded.Plan) (a : Answers) : Prop where
  legacyOrder : ∃ rest, a.scripts.legacy.records.map Authorization.Legacy.Record.input ++ rest =
    Authorization.Legacy.jobs p.prepared.proposal
  legacy : ∀ r ∈ a.scripts.legacy.records, ∃ verdict, Authorization.Legacy.Execution r verdict
  pqOrder : ∃ rest, a.scripts.pq.records.map Authorization.PQ.Record.input ++ rest =
    Authorization.PQ.jobs p.prepared.proposal
  fence : Authorization.PQ.Within p.prepared.flight.context.source.position
    p.prepared.flight.context.source.limit (a.scripts.pq.records.map Authorization.PQ.Record.resource)
  pq : ∀ r ∈ a.scripts.pq.records, ∃ opened result,
    Authorization.PQ.VM.Runs (Authorization.PQ.program r.input opened) r.events result
  old : ∃ jobs, Acceptance.OldScript.plan p.prepared = .ok jobs ∧
    OldDigest.ReplayedPrefix jobs a.old.records
  shielded : Shielded.Layouts (MixedShielded.jobs p) a.shielded

/-- Count a verification on every attempted key, not once per input. The
alignment only needs a consumed prefix, not any successful future execution. -/
theorem old_prefix {jobs rs} (h : OldDigest.ReplayedPrefix jobs rs) :
    (rs.map (fun r => r.events.length)).sum ≤ OldScript.jobsEventBudget jobs := by
  induction h with
  | nil => simp
  | @cons j r result jobs records run rest ih =>
    have head := OldScript.replay_length j ⟨⟨Array.replicate 32 0⟩, by decide⟩ run
    simp only [OldScript.jobsEventBudget, List.map_cons, List.sum_cons] at *
    exact Nat.add_le_add head ih

def oldWork (m : Zcash.Transaction.Digest.V5.Node → Nat) (p : Policy.Prepared)
    (rs : List Acceptance.OldScript.Record) :=
  match Acceptance.OldScript.plan p with
  | .error _ => 0
  | .ok jobs => OldDigest.matchedWork m jobs rs

theorem old_work {p a} (h : Aligned p a) (m : Zcash.Transaction.Digest.V5.Node → Nat) :
    oldWork m p.prepared a.old.records ≤ OldDigest.sourceBudget m
      p.prepared.request.parameters.epoch p.prepared.proposal.rows := by
  obtain ⟨jobs, planned, ran⟩ := h.old
  rw [oldWork, planned, ← OldDigest.planRows_sourceBudget m planned]
  exact OldDigest.replayedPrefix_bound m ⟨⟨Array.replicate 32 0⟩, by decide⟩ ran

/-- Event visits are repeated at collection/pre-check and at authorization.
The receipt itself and the verify dispatch are not duplicated by replay. -/
def visits (first : Bool) (old legacy pq verifies calls bytes blocks proofs signatures : Nat) : Cost
  | .oldEvents => if first then old else 0
  | .legacyEvents => if first then legacy else 0
  | .pqEvents => if first then pq else 0
  | .pqVerifies => if first then verifies else 0
  | .eventVisits => if first then 2 * old + 2 * legacy + 4 * pq else old + legacy + pq
  | .retainedEvents => if first then old + legacy + pq else 0
  | .oldSigningCalls => if first then 2 * calls else calls
  | .oldSigningBytes => if first then 2 * bytes else bytes
  | .oldSigningBlocks => if first then 2 * blocks else blocks
  | .shieldedProofs => if first then proofs else 0
  | .shieldedSignatures => if first then signatures else 0
  | .collectionExchanges => if first then 1 else 0
  | .stages => 1
  | _ => 0

def collected (first : Bool) (p : MixedShielded.Plan) (a : Answers) : Cost :=
  visits first (a.old.records.map (·.events.length)).sum
    (a.scripts.legacy.records.map (·.events.length)).sum
    (a.scripts.pq.records.map (·.events.length)).sum
    (a.scripts.pq.records.map fun r => Authorization.PQ.VM.verifyEvents r.events).sum
    (oldWork OldDigest.calls p.prepared a.old.records)
    (oldWork OldDigest.bytes p.prepared a.old.records)
    (oldWork OldDigest.blocks p.prepared a.old.records)
    (a.shielded.map (fun e => Shielded.proofs (e.receipts.map Authorization.Shielded.Receipt.call))).sum
    (a.shielded.map (fun e => Shielded.signatures (e.receipts.map Authorization.Shielded.Receipt.call))).sum

def collectionBudget (first : Bool) (p : MixedShielded.Plan) : Cost :=
  let rows := p.prepared.proposal.rows
  let epoch := p.prepared.request.parameters.epoch
  let pq := PQ.sourceWork p.prepared.flight.context.source.remaining (Authorization.PQ.jobs p.prepared.proposal).length
  let jobs := (MixedShielded.jobs p).map Shielded.budget
  visits first (OldScript.sourceBudget epoch rows)
    (Legacy.jobsEventBudget (Authorization.Legacy.jobs p.prepared.proposal)) pq.1 pq.2
    (OldDigest.sourceBudget OldDigest.calls epoch rows) (OldDigest.sourceBudget OldDigest.bytes epoch rows)
    (OldDigest.sourceBudget OldDigest.blocks epoch rows) (jobs.map Prod.fst).sum (jobs.map Prod.snd).sum

theorem collected_bound {p a} (h : Aligned p a) (first : Bool) :
    Below (collected first p a) (collectionBudget first p) := by
  obtain ⟨jobs, plan, run⟩ := h.old
  have old := old_prefix run
  rw [OldScript.planRows_budget plan] at old
  have leg := Legacy.records_length _ h.legacy
  obtain ⟨back, order⟩ := h.legacyOrder
  have legacy : (a.scripts.legacy.records.map (·.events.length)).sum ≤
      Legacy.jobsEventBudget (Authorization.Legacy.jobs p.prepared.proposal) := by
    rw [← order, Legacy.jobsEventBudget, List.map_append, List.sum_append]
    exact Nat.le_trans leg (Nat.le_add_right ..)
  obtain ⟨rest, sites⟩ := h.pqOrder
  have count := congrArg List.length sites
  rw [List.length_append, List.length_map] at count
  obtain ⟨fence, events, trials⟩ := PQ.aggregate_runs h.fence h.pq
  have calls := old_work h OldDigest.calls
  have bytes := old_work h OldDigest.bytes
  have blocks := old_work h OldDigest.blocks
  obtain ⟨proofs, signatures⟩ := Shielded.scheduled_counts h.shielded
  intro i
  cases i <;> simp only [collected, collectionBudget, visits, PQ.sourceWork,
    Zcash.Encoding.Fields.Cursor.remaining, List.map_map, Function.comp_def] <;>
    first | exact Nat.le_refl _ | (cases first <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)

end Zcash.Experimental.NU8.Resources.Attempt
