module

public import Zcash.Experimental.NU8.Resources.RouteCapacity
public import Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.NU8BatchWire
public import Zcash.Runtime.NU8LocalSapling
public import Zcash.Runtime.NU8RedJubjub
import all Zcash.Runtime.NU8Framing
import all Zcash.Runtime.NU8MixedShieldedWire
import all Zcash.Runtime.NU8ParallelWire
import all Zcash.Runtime.NU8LocalSapling
import all Zcash.Runtime.NU8RedJubjub
import all Zcash.Runtime.NU8BatchWire

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Transport
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity

/-- The three actual individual collectors. Pooling does not change the
logical request encoder or the local authorization inventory. -/
inductive SelectedMixed where
  | ordinary
  | compare
  | selectedLocal (sapling action : Bool)

def mixedMode (p : NU8Acceptance.Providers) (localAction : Bool) : SelectedMixed :=
  if localAction || p.localSapling.isSome then .selectedLocal p.localSapling.isSome localAction
  else if p.localRedJubjub then .compare else .ordinary

abbrev MixedSlot := Option (Unit → Lean.Json)

def MixedSlot.packet (slot : MixedSlot) : Option Lean.Json := slot.map (· ())

open MixedSlot

def localCovers (action : Bool) (job : MixedShielded.Job) : Bool :=
  action && LocalActionCheck.covers job

/-- Local ownership follows the same branch tests as both individual and
batch request preparation, before invoking any native encoder. -/
def localSlot (sapling action : Bool) (job : MixedShielded.Job) : Bool :=
  localCovers action job || (sapling && job.pool == .sapling)

def residualJobs (sapling action : Bool) (jobs : List MixedShielded.Job) : List MixedShielded.Job :=
  jobs.filter fun job => !(localSlot sapling action job)

def selectedJobs (mode : SelectedMixed) (plan : MixedShielded.Plan) : List MixedShielded.Job :=
  match mode with
  | .ordinary | .compare => MixedShielded.jobs plan
  | .selectedLocal sapling action => residualJobs sapling action (MixedShielded.jobs plan)

/-- Each slot is the real producer's thunk, or an explicit local no-send
slot. Projecting the proof inventory does not change the runtime schedule. -/
def selectedSlots (mode : SelectedMixed) (session : Nat) (plan : MixedShielded.Plan)
    (limits : NU8MixedShieldedWire.Limits) : Except String (List MixedSlot) :=
  match mode with
  | .ordinary => (NU8ParallelWire.shieldedSends limits plan).map (List.map (some ∘ Prod.snd))
  | .compare =>
    ((MixedShielded.jobs plan).zipIdx.mapM (NU8RedJubjub.sendJob session plan limits)).map
      (List.map (some ∘ Prod.snd))
  | .selectedLocal sapling action =>
    ((NU8LocalSapling.schedule session plan limits sapling (localCovers action)).mapError
      (fun _ => "local shielded schedule")).map (List.map (·.emit))

def batchSlots (plan : Parallel.Plan) (localSapling localAction : Bool)
    (limits : NU8MixedShieldedWire.Limits) : Except String (List MixedSlot) :=
  (plan.shielded.zipIdx.mapM
    (if localAction then NU8BatchWire.requestLocalAction plan limits localSapling
      else NU8BatchWire.request plan limits localSapling)).map (List.map (·.emit))

/-- Both consumers use the same schema; the independent-process envelope
also has a parsed-input fallback which is included in the ceiling. -/
def replyBound (q : Lean.Json) : Nat :=
  max (NU8MixedShieldedWire.replyCapacity q)
    (NU8MixedShieldedWire.processCapacity NU8MixedShieldedWire.productionLimits (NU8Framing.line q))

/-- Encode, size, and drop each record in turn. Only numeric widths cross
the capacity selector's iteration boundary, never the serialized payload. -/
def slotSizes (slots : List MixedSlot) : List (Nat × Nat) :=
  slots.filterMap fun slot => slot.packet.map fun q =>
    let line := NU8Framing.line q
    (line.utf8ByteSize, max (NU8MixedShieldedWire.replyCapacity q)
      (NU8MixedShieldedWire.processCapacity NU8MixedShieldedWire.productionLimits line))

def requestSizes (slots : List MixedSlot) : List Nat := (slotSizes slots).map Prod.fst

def replySizes (slots : List MixedSlot) : List Nat := (slotSizes slots).map Prod.snd

theorem requestSizes_spec (slots : List MixedSlot) :
    requestSizes slots = (slots.filterMap packet).map (fun q => (NU8Framing.line q).utf8ByteSize) := by
  simp [requestSizes,slotSizes,List.map_filterMap,Function.comp_def,Option.map_map]

theorem replySizes_spec (slots : List MixedSlot) :
    replySizes slots = (slots.filterMap packet).map replyBound := by
  simp [replySizes,slotSizes,List.map_filterMap,Function.comp_def,Option.map_map] <;> rfl

/-- This is the logical retained verification record, independently of
the optional observation JSON. Widths include the position/tag and every
proof word or signature byte of the ordered typed primitive inventory. -/
def callRecordBytes (r : Authorization.Shielded.Receipt) : Nat :=
  let n := match r.call.role with
    | .spendProof i | .spendSignature i | .outputProof i | .actionSignature i => (toString i).utf8ByteSize
    | .aggregateProof | .binding => 0
  2 + n + match r.call.args with
    | .proof rows bytes => bytes.size + (rows.map (fun row => 1 + 32 * row.length)).sum
    | .signature key message bytes => key.toWireBytes.size + message.val.size + bytes.size

def evidenceRecordBytes (e : MixedShielded.Evidence) : Nat :=
  1 + e.derived.toWireBytes.size + (e.receipts.map callRecordBytes).sum

private def batchEntryBytes (e : Parallel.SpendBatch.OwnedEntry) : Nat :=
  let n := (toString e.row.sequence).utf8ByteSize
  let members := (e.row.members.map fun m => callRecordBytes ⟨m.call,true⟩).sum
  let memory := e.row.history.elim 0 ByteArray.size
  let allocated := match e.row.allocation with | .bytes bytes => bytes.size | _ => 0
  let individual := match e.row.individual with
    | .notRun => 0
    | .reply results => results.length
    | .failure reason => reason.utf8ByteSize
  n + members + memory + allocated + individual + e.row.gate.canonicalRequest.size +
    e.request.requestBytes.size + 16 * (e.request.opportunity.prior.size + e.request.opportunity.drawCount)

@[no_expose] def batchRecordBytes {p : Parallel.Plan} (r : Batch.Reply p) : Nat :=
  evidenceRecordBytes r.observed + (r.entries.map batchEntryBytes).sum + r.observations.length

/-- Serial native readers preserve typed evidence even when no transparent
verification row or optional observation is retained. The selected native
packets are reserved separately by their actual owning schedule. -/
def selectedMixedExtent (mode : SelectedMixed) (session : Nat) (plan : MixedShielded.Plan)
    (rows : List MixedShielded.Evidence) : ProviderExtent :=
  let slots := (selectedSlots mode session plan NU8MixedShieldedWire.productionLimits).toOption.getD []
  let bounds := slotSizes slots
  ⟨Extent.ofSizes (bounds.map Prod.fst), Extent.ofSizes (bounds.map Prod.snd),
    Extent.ofSizes (rows.map evidenceRecordBytes)⟩

/-- Local modes read native frames incrementally. The native-only batch
checks global completion before issuing any owner attempt and retains the
raw native inventory at that boundary, in addition to typed evidence. -/
def batchMixedExtent (plan : Parallel.Plan) (localSapling localAction : Bool)
    (rows : List (Batch.Reply plan)) : ProviderExtent :=
  let slots := (batchSlots plan localSapling localAction NU8MixedShieldedWire.productionLimits).toOption.getD []
  let bounds := slotSizes slots
  let replies := Extent.ofSizes (bounds.map Prod.snd)
  let records := Extent.ofSizes (rows.map batchRecordBytes)
  let packets := if localSapling || localAction then Extent.ofSizes [] else replies
  ⟨Extent.ofSizes (bounds.map Prod.fst), replies, records.serial packets⟩

/-- The joined wave files can coexist with the sequential readback spool;
neither reserve depends on how far ordered authorization eventually gets. -/
def selectedParallelRetention (e : ProviderExtent) : Vector
  | .recordBytes => 2 * e.replies.bytes
  | .recordEntries => 2 * e.replies.entries
  | _ => 0

private theorem debit_admit {quota : Nat} (positive : quota ≠ 0) (qs : List Lean.Json) (used : Nat)
    (before : used ≤ quota) :
    NU8ParallelWire.admit quota used qs = true ↔
      used + (qs.map fun q => (NU8Framing.line q).utf8ByteSize).sum ≤ quota := by
  induction qs generalizing used with
  | nil => simpa [NU8ParallelWire.admit] using before
  | cons q qs ih =>
    by_cases tooLarge : quota < used + (NU8Framing.line q).utf8ByteSize
    · simp [NU8ParallelWire.admit,NU8Framing.debit,positive,tooLarge]
      omega
    · let n := (NU8Framing.line q).utf8ByteSize
      have step : NU8Framing.debit quota used n = some (used + n) := by
        simp [NU8Framing.debit,n,positive,tooLarge]
      rw [NU8ParallelWire.admit,step]
      change NU8ParallelWire.admit quota (used + n) qs = true ↔ _
      rw [ih _ (by omega)]
      simp only [List.map_cons,List.sum_cons]
      omega

private theorem sizes_total (xs : List Nat) : (Extent.ofSizes xs).bytes = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Extent.ofSizes,ih]

private theorem sizes_entries (xs : List Nat) : (Extent.ofSizes xs).entries = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Extent.ofSizes,ih]

/-- Admission is exact for every configured positive quota. This theorem
also describes the zero/automatic production mode without treating it as
a physical zero-byte capacity. -/
theorem admits_iff {α : Type} (quota : Nat) (project : α → Option Lean.Json) (slots : List α) :
    NU8ParallelWire.admitFrom quota project slots = true ↔ quota = 0 ∨
      (Extent.ofSizes ((slots.filterMap project).map fun q =>
        (NU8Framing.line q).utf8ByteSize)).bytes ≤ quota := by
  by_cases z : quota = 0
  · simp [NU8ParallelWire.admitFrom,z]
  · rw [NU8ParallelWire.admitFrom_eq,debit_admit z _ 0 (Nat.zero_le _),sizes_total]
    simp [z]

theorem admits_exact {α : Type} (project : α → Option Lean.Json) (slots : List α) :
    NU8ParallelWire.admitFrom
      (Extent.ofSizes ((slots.filterMap project).map fun q => (NU8Framing.line q).utf8ByteSize)).bytes
      project slots = true :=
  (admits_iff ..).2 (.inr (Nat.le_refl _))

theorem admits_one_below {α : Type} (project : α → Option Lean.Json) (slots : List α)
    (n : 1 < (Extent.ofSizes ((slots.filterMap project).map fun q => (NU8Framing.line q).utf8ByteSize)).bytes) :
    NU8ParallelWire.admitFrom
      ((Extent.ofSizes ((slots.filterMap project).map fun q => (NU8Framing.line q).utf8ByteSize)).bytes - 1)
      project slots = false := by
  cases h : NU8ParallelWire.admitFrom _ _ _ with
  | false => rfl
  | true =>
    have valid := (admits_iff _ project slots).1 h
    rcases valid with z | le <;> omega

/-- Funding concerns the captured quota, not the value after resetting the
provider ref for future attempts. ABI coverage is supplied separately from
the validated source geometry. -/
structure MixedQuotas (limits : NU8MixedShieldedWire.Limits) (e : ProviderExtent) : Prop where
  requests : limits.requestBytes = 0 ∨ e.requests.bytes ≤ limits.requestBytes
  replies : limits.outputBytes = 0 ∨ e.replies.bytes ≤ limits.outputBytes

theorem MixedQuotas.automatic (e : ProviderExtent) :
    MixedQuotas NU8MixedShieldedWire.productionLimits e :=
  ⟨.inl rfl,.inl rfl⟩

theorem MixedQuotas.of_host {limits e host} (covers : Covers host e.vector)
    (request : limits.requestBytes = 0 ∨ host .requestBytes ≤ limits.requestBytes)
    (reply : limits.outputBytes = 0 ∨ host .replyBytes ≤ limits.outputBytes) :
    MixedQuotas limits e :=
  ⟨request.imp id ((covers .requestBytes).trans ·),
    reply.imp id ((covers .replyBytes).trans ·)⟩

private theorem reply_le_total {slots : List MixedSlot} {q : Lean.Json}
    (member : q ∈ slots.filterMap packet) :
    replyBound q ≤ (Extent.ofSizes (replySizes slots)).bytes := by
  rw [replySizes_spec]
  exact (Extent.member_peak (List.mem_map_of_mem member)).trans (Extent.peak_le_total _)

private theorem permits_of_or {cap n : Nat} (h : cap = 0 ∨ n ≤ cap) :
    NU8Framing.permits cap n = true := by
  rcases h with z | h
  · simp [NU8Framing.permits,z]
  · simp [NU8Framing.permits,h]

def MixedGuards (limits : NU8MixedShieldedWire.Limits) (e : ProviderExtent)
    (slots : List MixedSlot) : Prop :=
    NU8ParallelWire.admitFrom limits.requestBytes packet slots = true ∧
    NU8Framing.bounded limits.outputBytes e.replies.bytes = e.replies.bytes ∧
    ∀ q ∈ slots.filterMap packet,
      (NU8Framing.line q).utf8ByteSize ≤ e.requests.peakBytes ∧
      NU8Framing.permits limits.requestBytes (NU8Framing.line q).utf8ByteSize = true ∧
      NU8Framing.bounded limits.outputBytes (NU8MixedShieldedWire.replyCapacity q) =
        NU8MixedShieldedWire.replyCapacity q ∧
      NU8MixedShieldedWire.processCapacity limits (NU8Framing.line q) =
        NU8MixedShieldedWire.processCapacity NU8MixedShieldedWire.productionLimits (NU8Framing.line q)

/-- The per-slot receive guards and the enclosing spool are not inferred
from successful IO. Every native occurrence fits, and the sum fits the
shared supervisor's quota, even where an earlier row refuses. -/
theorem mixed_slot_guards {limits e slots}
    (requests : e.requests = Extent.ofSizes (requestSizes slots))
    (replies : e.replies = Extent.ofSizes (replySizes slots))
    (funded : MixedQuotas limits e) : MixedGuards limits e slots := by
  rw [requestSizes_spec] at requests
  refine ⟨(admits_iff ..).2 (requests ▸ funded.requests),
    NU8Framing.bounded_of_covers (permits_of_or funded.replies),?_⟩
  intro q member
  have sent : (NU8Framing.line q).utf8ByteSize ≤ e.requests.peakBytes :=
    requests ▸ Extent.member_peak (List.mem_map_of_mem member)
  have total : e.requests.peakBytes ≤ e.requests.bytes := requests ▸ Extent.peak_le_total _
  have bound : replyBound q ≤ e.replies.bytes := replies ▸ reply_le_total member
  have cap (n) (fit : n ≤ replyBound q) : NU8Framing.bounded limits.outputBytes n = n :=
    NU8Framing.bounded_of_covers (permits_of_or (funded.replies.imp id (fun h => fit.trans (bound.trans h))))
  refine ⟨sent,permits_of_or (funded.requests.imp id (fun h => sent.trans (total.trans h))),
    cap _ (Nat.le_max_left ..),?_⟩
  unfold NU8MixedShieldedWire.processCapacity
  rw [cap]
  · simp [NU8MixedShieldedWire.productionLimits,NU8Framing.bounded]
  · exact Nat.le_max_right ..

/-- Parsed source association for the owner augmentation. This names source
rows, not a successful owner encoder or any transport operation. -/
def MixedOwners (plan : MixedShielded.Plan) : Prop :=
  ∀ job ∈ MixedShielded.jobs plan,
    ∃ tx resolved,
      plan.prepared.block.view.transactions[(NU8RedJubjub.transaction job).1]? = some tx ∧
      plan.prepared.proposal.rows[(NU8RedJubjub.transaction job).1]? = some resolved

def MixedItems (plan : MixedShielded.Plan) (jobs : List MixedShielded.Job)
    (bound : Nat) : Prop :=
  ∀ job ∈ jobs, ∃ s, NU8MixedShieldedWire.schema plan.prepared job = .ok s ∧ s.items < bound

private theorem mapM_agrees {α β ε : Type} {jobs : List α} {f g : α → Except ε β}
    (point : ∀ a ∈ jobs, ∃ b, f a = .ok b ∧ g a = .ok b) :
    ∃ xs, jobs.mapM f = .ok xs ∧ jobs.mapM g = .ok xs := by
  induction jobs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons a jobs ih =>
    obtain ⟨b,hf,hg⟩ := point a List.mem_cons_self
    obtain ⟨xs,ff,gg⟩ := ih (fun x mem => point x (List.mem_cons_of_mem _ mem))
    exact ⟨b :: xs, by simp [List.mapM_cons,hf,ff,bind,Except.bind,pure,Except.pure],
      by simp [List.mapM_cons,hg,gg,bind,Except.bind,pure,Except.pure]⟩

private theorem prepared_twice {plan : MixedShielded.Plan} {job shape k l}
    (s : NU8MixedShieldedWire.schema plan.prepared job = .ok shape)
    (fits : shape.items < min k.itemBound l.itemBound) :
    ∃ emit, NU8MixedShieldedWire.prepareJob k plan.prepared job = .ok emit ∧
      NU8MixedShieldedWire.prepareJob l plan.prepared job = .ok emit := by
  have a : shape.items < k.itemBound := (lt_min_iff.mp fits).1
  have b : shape.items < l.itemBound := (lt_min_iff.mp fits).2
  refine ⟨fun _ => shape.payload none, ?_, ?_⟩ <;>
    simp [NU8MixedShieldedWire.prepareJob,s,Nat.not_le_of_lt a,Nat.not_le_of_lt b,bind,Except.bind,pure,Except.pure]

private theorem owned_twice {session plan job i shape k l}
    (shapeAt : NU8MixedShieldedWire.schema plan.prepared job = .ok shape)
    (fits : shape.items < min k.itemBound l.itemBound)
    (source : ∃ tx resolved,
      plan.prepared.block.view.transactions[(NU8RedJubjub.transaction job).1]? = some tx ∧
      plan.prepared.proposal.rows[(NU8RedJubjub.transaction job).1]? = some resolved) :
    ∃ emit, NU8RedJubjub.prepareRequest session plan k i job = .ok emit ∧
      NU8RedJubjub.prepareRequest session plan l i job = .ok emit := by
  obtain ⟨tx,resolved,txAt,resolvedAt⟩ := source
  have a : shape.items < k.itemBound := (lt_min_iff.mp fits).1
  have b : shape.items < l.itemBound := (lt_min_iff.mp fits).2
  refine ⟨fun _ => shape.payload (some (NU8RedJubjub.ownerContext session plan i
    (NU8RedJubjub.transaction job) tx resolved)),?_,?_⟩ <;>
    simp [NU8RedJubjub.prepareRequest,shapeAt,Nat.not_le_of_lt a,Nat.not_le_of_lt b,txAt,resolvedAt,
      bind,Except.bind,pure,Except.pure]

private theorem slot_ordinary {plan k l}
    (items : MixedItems plan (MixedShielded.jobs plan) (min k.itemBound l.itemBound)) :
    ∃ sends, NU8ParallelWire.shieldedSends k plan = .ok sends ∧
      NU8ParallelWire.shieldedSends l plan = .ok sends := by
  apply mapM_agrees
  intro job seen
  obtain ⟨shape,atShape,fits⟩ := items job seen
  obtain ⟨emit,a,b⟩ := prepared_twice atShape fits
  exact ⟨(job,emit), by simp [a,Except.map,Except.mapError],
    by simp [b,Except.map,Except.mapError]⟩

private theorem indexed_job {xs : List MixedShielded.Job} {job : MixedShielded.Job} {index : Nat}
    (seen : (job,index) ∈ xs.zipIdx) : job ∈ xs :=
  List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp seen)

private theorem slot_compare {session plan k l}
    (items : MixedItems plan (MixedShielded.jobs plan) (min k.itemBound l.itemBound))
    (owners : MixedOwners plan) :
    ∃ sends,
      (MixedShielded.jobs plan).zipIdx.mapM (NU8RedJubjub.sendJob session plan k) = .ok sends ∧
      (MixedShielded.jobs plan).zipIdx.mapM (NU8RedJubjub.sendJob session plan l) = .ok sends := by
  apply mapM_agrees
  rintro ⟨job,i⟩ seen
  have member := indexed_job seen
  obtain ⟨shape,atShape,fits⟩ := items job member
  obtain ⟨emit,a,b⟩ := owned_twice (session := session) (i := i) atShape fits (owners job member)
  exact ⟨(job,emit), by simp [NU8RedJubjub.sendJob,a,Except.map],
    by simp [NU8RedJubjub.sendJob,b,Except.map]⟩

private theorem slot_local {session plan k l sapling action}
    (items : MixedItems plan (residualJobs sapling action (MixedShielded.jobs plan)) (min k.itemBound l.itemBound))
    (owners : MixedOwners plan) :
    ∃ slots, NU8LocalSapling.schedule session plan k sapling (localCovers action) = .ok slots ∧
      NU8LocalSapling.schedule session plan l sapling (localCovers action) = .ok slots := by
  apply mapM_agrees
  rintro ⟨job,i⟩ seen
  by_cases skip : (localCovers action job || (sapling && job.pool == .sapling)) = true
  · exact ⟨⟨job,i,none⟩,by simp [NU8LocalSapling.makeSlot,skip,pure,Except.pure],
      by simp [NU8LocalSapling.makeSlot,skip,pure,Except.pure]⟩
  · have member := indexed_job seen
    have native : job ∈ residualJobs sapling action (MixedShielded.jobs plan) := by
      refine List.mem_filter.mpr ⟨member, ?_⟩
      change (!(localSlot sapling action job)) = true
      rw [show localSlot sapling action job = false from Bool.eq_false_of_not_eq_true skip]
      rfl
    obtain ⟨shape,atShape,fits⟩ := items job native
    obtain ⟨emit,a,b⟩ := owned_twice (session := session) (i := i) atShape fits (owners job member)
    exact ⟨⟨job,i,some emit⟩,by simp [NU8LocalSapling.makeSlot,skip,a,bind,Except.bind,
        Except.mapError,pure,Except.pure],
      by simp [NU8LocalSapling.makeSlot,skip,b,bind,Except.bind,Except.mapError,pure,Except.pure]⟩

private theorem slot_batch {p : Parallel.Plan} {k l} {sapling action : Bool}
    (items : MixedItems p.mixed (residualJobs sapling action p.shielded) (min k.itemBound l.itemBound))
    (owners : MixedOwners p.mixed) :
    ∃ slots,
      p.shielded.zipIdx.mapM (if action then NU8BatchWire.requestLocalAction p k sapling
        else NU8BatchWire.request p k sapling) = .ok slots ∧
      p.shielded.zipIdx.mapM (if action then NU8BatchWire.requestLocalAction p l sapling
        else NU8BatchWire.request p l sapling) = .ok slots := by
  apply mapM_agrees
  rintro ⟨job,i⟩ seen
  by_cases a : (action && LocalActionCheck.covers job) = true
  · have both : action = true ∧ LocalActionCheck.covers job = true := by simpa using a
    refine ⟨⟨job,i,none,(Parallel.SpendBatch.select p i).filter Batch.eligible⟩,?_,?_⟩ <;>
      simp [both.1,both.2,NU8BatchWire.requestLocalAction]
  · have skip_action (lim) :
        (if action then NU8BatchWire.requestLocalAction p lim sapling else NU8BatchWire.request p lim sapling)
          (job,i) = NU8BatchWire.request p lim sapling (job,i) := by
      cases h : action <;> simp [h] at a
      · rfl
      · simp [a,NU8BatchWire.requestLocalAction]
    rw [skip_action,skip_action]
    by_cases s : (sapling && job.pool == .sapling) = true
    · exact ⟨⟨job,i,none,none⟩,by simp [NU8BatchWire.request,s,pure,Except.pure],
        by simp [NU8BatchWire.request,s,pure,Except.pure]⟩
    · have member := indexed_job seen
      have native : job ∈ residualJobs sapling action p.shielded := by
        refine List.mem_filter.mpr ⟨member, ?_⟩
        change (!(localSlot sapling action job)) = true
        rw [show localSlot sapling action job = false from Bool.or_eq_false_iff.mpr
          ⟨Bool.eq_false_of_not_eq_true a, Bool.eq_false_of_not_eq_true s⟩]
        rfl
      obtain ⟨shape,atShape,fits⟩ := items job native
      obtain ⟨emit,first,second⟩ := owned_twice (session := p.owner.session) (i := i) atShape fits
        (owners job (show job ∈ MixedShielded.jobs p.mixed from member))
      let g := (Parallel.SpendBatch.select p i).filter Batch.eligible
      let body := if g.isSome then fun u => (emit u).setObjVal! "skipSpendAuth" (Lean.toJson true) else emit
      refine ⟨⟨job,i,some body,g⟩,?_,?_⟩ <;>
        simp [NU8BatchWire.request,s,first,second,g,body,bind,Except.bind,pure,Except.pure]

theorem selectedMixed_retains {mode session plan rows host}
    (covered : Covers host (selectedMixedExtent mode session plan rows).vector) :
    (rows.map evidenceRecordBytes).sum ≤ host .recordBytes ∧ rows.length ≤ host .recordEntries := by
  exact ⟨by simpa [selectedMixedExtent,ProviderExtent.vector,sizes_total] using covered .recordBytes,
    by simpa [selectedMixedExtent,ProviderExtent.vector,sizes_entries] using covered .recordEntries⟩

/-- On the actual selected source job inventory, the mutable operation quota
cannot change the authorized encoding. Every emitted frame, including a
batch residual, is guarded by the same selected cumulative extent. -/
structure MixedAdmission (limits : NU8MixedShieldedWire.Limits) (e : ProviderExtent)
    (slots : List MixedSlot) : Prop where
  requests : e.requests = Extent.ofSizes (requestSizes slots)
  replies : e.replies = Extent.ofSizes (replySizes slots)
  funded : MixedQuotas limits e

theorem MixedAdmission.guards {limits e slots} (admitted : MixedAdmission limits e slots) :
    MixedGuards limits e slots :=
  mixed_slot_guards admitted.requests admitted.replies admitted.funded

private theorem admit_map {α : Type} {limits : NU8MixedShieldedWire.Limits} {e : ProviderExtent}
    (slots : List α) (emit : α → MixedSlot)
    (admission : MixedAdmission limits e (slots.map emit)) :
    NU8ParallelWire.admitFrom limits.requestBytes (packet ∘ emit) slots = true := by
  have done := admission.guards.1
  rw [NU8ParallelWire.admitFrom_eq] at done ⊢
  simpa only [List.filterMap_map] using done

/-- The serial stage consumes exactly the same ordered packets used by
ordinary parallel and by its capacity selector. -/
theorem serialSelected_projection {session plan limits slots}
    (selected : selectedSlots .ordinary session plan limits = .ok slots) :
    (MixedShielded.jobs plan).mapM (NU8MixedShieldedWire.requestFor limits plan) =
      .ok (slots.filterMap packet) := by
  let send (j : MixedShielded.Job) := ((NU8MixedShieldedWire.prepareJob limits plan.prepared j).map
    (j,·)).mapError (fun e => if e == "unsupported" then e else "provider")
  have relate (jobs : List MixedShielded.Job) :
      jobs.mapM (NU8MixedShieldedWire.requestFor limits plan) =
        (jobs.mapM send).map (List.map NU8ParallelWire.LazySend.packet) := by
    induction jobs with
    | nil => rfl
    | cons j jobs ih =>
      cases h : NU8MixedShieldedWire.prepareJob limits plan.prepared j with
      | error err =>
        by_cases isUnsupported : err = "unsupported" <;>
          simp [List.mapM_cons,send,NU8MixedShieldedWire.requestFor,NU8MixedShieldedWire.requestJob,
            h,isUnsupported,Except.map,Except.mapError,bind,Except.bind]
      | ok emit =>
        rw [List.mapM_cons,List.mapM_cons,ih]
        cases rest : jobs.mapM send <;>
          simp [send,NU8MixedShieldedWire.requestFor,NU8MixedShieldedWire.requestJob,
            h,Except.map,Except.mapError,bind,Except.bind,pure,Except.pure,NU8ParallelWire.LazySend.packet]
  change ((MixedShielded.jobs plan).mapM send).map (List.map (some ∘ Prod.snd)) = _ at selected
  rw [relate]
  cases h : (MixedShielded.jobs plan).mapM send with
  | error err => simp [h,Except.map] at selected
  | ok sends =>
    simp only [h,Except.map,Except.ok.injEq] at selected
    subst slots
    simp [Except.map,List.filterMap_map,Function.comp_def,packet,NU8ParallelWire.LazySend.packet]

/-- The real producer guard, before dispatch. Ordinary serial uses the
same per-source debit in its streaming `stage`; the ordinary parallel,
comparison, and local paths use this exact admission call. -/
theorem selectedProducer_admits {mode limits e slots session plan}
    (selected : selectedSlots mode session plan limits = .ok slots)
    (admission : MixedAdmission limits e slots) :
    match mode with
    | .ordinary => ∃ sends, NU8ParallelWire.shieldedSends limits plan = .ok sends ∧
        NU8ParallelWire.admitFrom limits.requestBytes (some ∘ NU8ParallelWire.LazySend.packet) sends = true
    | .compare => ∃ sends,
        (MixedShielded.jobs plan).zipIdx.mapM (NU8RedJubjub.sendJob session plan limits) = .ok sends ∧
        NU8ParallelWire.admitFrom limits.requestBytes (some ∘ NU8ParallelWire.LazySend.packet) sends = true
    | .selectedLocal sapling action => ∃ nativeSlots,
        NU8LocalSapling.schedule session plan limits sapling (localCovers action) = .ok nativeSlots ∧
        NU8ParallelWire.admitFrom limits.requestBytes NU8LocalSapling.Slot.packet nativeSlots = true := by
  cases mode with
  | ordinary =>
    cases h : NU8ParallelWire.shieldedSends limits plan with
    | error err => simp [selectedSlots,h,Except.map] at selected
    | ok sends =>
      simp only [selectedSlots,h,Except.map,Except.ok.injEq] at selected
      subst slots
      exact ⟨sends,rfl,admit_map sends (some ∘ Prod.snd) admission⟩
  | compare =>
    cases h : (MixedShielded.jobs plan).zipIdx.mapM (NU8RedJubjub.sendJob session plan limits) with
    | error err => simp [selectedSlots,h,Except.map] at selected
    | ok sends =>
      simp only [selectedSlots,h,Except.map,Except.ok.injEq] at selected
      subst slots
      exact ⟨sends,rfl,admit_map sends (some ∘ Prod.snd) admission⟩
  | selectedLocal sapling action =>
    cases h : NU8LocalSapling.schedule session plan limits sapling (localCovers action) with
    | error err => simp [selectedSlots,h,Except.map,Except.mapError] at selected
    | ok slots' =>
      simp only [selectedSlots,h,Except.map,Except.mapError,Except.ok.injEq] at selected
      subst slots
      exact ⟨slots',h,admit_map slots' NU8LocalSapling.Slot.emit admission⟩

theorem batchProducer_admits {limits e slots plan sapling action}
    (selected : batchSlots plan sapling action limits = .ok slots)
    (admission : MixedAdmission limits e slots) :
    ∃ requests, plan.shielded.zipIdx.mapM
        (if action then NU8BatchWire.requestLocalAction plan limits sapling
          else NU8BatchWire.request plan limits sapling) = .ok requests ∧
      NU8ParallelWire.admitFrom limits.requestBytes NU8BatchWire.Request.packet requests = true := by
  cases h : plan.shielded.zipIdx.mapM
      (if action then NU8BatchWire.requestLocalAction plan limits sapling
        else NU8BatchWire.request plan limits sapling) with
  | error err => simp [batchSlots,h,Except.map] at selected
  | ok requests =>
    simp only [batchSlots,h,Except.map,Except.ok.injEq] at selected
    subst slots
    exact ⟨requests,rfl,admit_map requests NU8BatchWire.Request.emit admission⟩

/-- Both cumulative guards are covered at every reached occurrence and
remain covered with a short or refused answer. The stage writes exactly
the request prefix; replies may consume less than the selected record cap. -/
theorem MixedAdmission.cuts {limits e slots} (admission : MixedAdmission limits e slots)
    {pre tail : List Lean.Json} {q : Lean.Json} (atSlot : slots.filterMap packet = pre ++ q :: tail) :
    NU8Framing.permits limits.requestBytes
      (Extent.ofSizes ((pre ++ [q]).map fun j => (NU8Framing.line j).utf8ByteSize)).bytes = true ∧
    ∀ consumed ≤ (Extent.ofSizes ((pre ++ [q]).map replyBound)).bytes,
      NU8Framing.permits limits.outputBytes consumed = true := by
  constructor
  · apply permits_of_or
    refine admission.funded.requests.imp id fun room => ?_
    have fit := (Extent.append_prefix ((pre ++ [q]).map fun j => (NU8Framing.line j).utf8ByteSize)
      (tail.map fun j => (NU8Framing.line j).utf8ByteSize)).1
    rw [admission.requests,requestSizes_spec,atSlot] at room
    exact (by simpa only [← List.map_append,List.append_assoc,List.singleton_append] using fit :
      _ ≤ _).trans room
  · intro consumed width
    apply permits_of_or
    refine admission.funded.replies.imp id fun room => ?_
    have fit := (Extent.append_prefix ((pre ++ [q]).map replyBound) (tail.map replyBound)).1
    rw [admission.replies,replySizes_spec,atSlot] at room
    exact width.trans ((by simpa only [← List.map_append,List.append_assoc,List.singleton_append] using fit :
      _ ≤ _).trans room)

private theorem sum_below {α : Type} {xs : List α} {f g : α → Nat}
    (width : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (width x List.mem_cons_self)
      (ih fun y next => width y (List.mem_cons_of_mem _ next))

theorem canonicalReply_need {α : Type} (slots : List α) (emit : α → MixedSlot)
    {e : ProviderExtent} (selected : e.replies = Extent.ofSizes (replySizes (slots.map emit))) :
    NU8MixedShieldedWire.retainedNeed
      (fun slot => ((emit slot).packet).elim (.error "provider") .ok) slots ≤ e.replies.bytes := by
  rw [selected,sizes_total,replySizes_spec]
  clear selected
  unfold NU8MixedShieldedWire.retainedNeed
  induction slots with
  | nil => exact Nat.le_refl _
  | cons slot slots ih =>
    cases h : (emit slot).packet with
    | none => simpa [h,NU8MixedShieldedWire.replyNeedOf,Except.toOption] using ih
    | some q =>
      simp only [List.map_cons,List.filterMap_cons,h,List.sum_cons,
        Option.elim_some,NU8MixedShieldedWire.replyNeedOf,Except.toOption]
      exact Nat.add_le_add (Nat.le_max_left ..) ih

theorem batch_bulk_reserved (plan : Parallel.Plan) (rows : List (Batch.Reply plan)) :
    (batchMixedExtent plan false false rows).records.bytes =
      (rows.map batchRecordBytes).sum + (batchMixedExtent plan false false rows).replies.bytes := by
  simp [batchMixedExtent,Extent.serial,sizes_total]

/-- The selected parallel reserve applies to the actual emitted packets
and also to joined speculative packets after an earlier refusal. -/
theorem selectedParallel_spill {dir pool native} {sends : List NU8ParallelWire.LazySend}
    {result raw limits e slots host}
    (admission : MixedAdmission limits e slots)
    (wire : sends.map NU8ParallelWire.LazySend.packet = slots.filterMap packet)
    (issued : NU8ParallelPool.Produced pool "shielded" sends.zipIdx
      (NU8ParallelWire.store dir limits native) limits.outputBytes result raw)
    (funded : Covers host (selectedParallelRetention e)) :
    2 * (raw.map fun row => row.toOption.elim 0 (·.retainedBytes)).sum ≤ host .recordBytes ∧
      2 * raw.length ≤ host .recordEntries := by
  have fits := NU8ParallelWire.dispatch_extent issued
  have need : NU8ParallelWire.spoolNeed limits sends ≤ e.replies.bytes := by
    unfold NU8ParallelWire.spoolNeed
    rw [admission.replies,sizes_total,replySizes_spec,← wire,List.map_map]
    apply sum_below
    intro send mem
    have q := (admission.guards.2.2 _ (wire ▸ List.mem_map_of_mem mem)).2.2.2
    change NU8MixedShieldedWire.processCapacity limits (NU8Framing.line send.packet) ≤ replyBound send.packet
    rw [q]
    exact Nat.le_max_right ..
  have count : sends.length = e.replies.entries := by
    rw [admission.replies, sizes_entries, replySizes_spec, ← wire, List.length_map, List.length_map]
  have drained : raw.length ≤ e.replies.entries := by
    rw [← count]
    simpa only [List.length_zipIdx] using issued.size
  exact ⟨(Nat.mul_le_mul_left 2 (fits.trans need)).trans (funded .recordBytes),
    (Nat.mul_le_mul_left 2 drained).trans (funded .recordEntries)⟩

theorem selectedAdequate {mode session plan rows limits}
    (items : MixedItems plan (selectedJobs mode plan)
      (min NU8MixedShieldedWire.productionLimits.itemBound limits.itemBound))
    (owner : mode ≠ .ordinary → MixedOwners plan)
    (funded : MixedQuotas limits (selectedMixedExtent mode session plan rows)) :
    ∃ slots, selectedSlots mode session plan limits = .ok slots ∧
      MixedAdmission limits (selectedMixedExtent mode session plan rows) slots := by
  have stable : ∃ slots,
      selectedSlots mode session plan NU8MixedShieldedWire.productionLimits = .ok slots ∧
      selectedSlots mode session plan limits = .ok slots := by
    cases mode with
    | ordinary =>
      obtain ⟨sends,a,b⟩ := slot_ordinary items
      exact ⟨sends.map (some ∘ Prod.snd), by simp [selectedSlots,a,Except.map],
        by simp [selectedSlots,b,Except.map]⟩
    | compare =>
      obtain ⟨sends,a,b⟩ := slot_compare (session := session) items (owner (by intro h; cases h))
      exact ⟨sends.map (some ∘ Prod.snd), by simp [selectedSlots,a,Except.map],
        by simp [selectedSlots,b,Except.map]⟩
    | selectedLocal sapling action =>
      obtain ⟨slots,a,b⟩ := slot_local (session := session) (sapling := sapling)
        (action := action) items (owner (by intro h; cases h))
      exact ⟨slots.map (·.emit), by simp [selectedSlots,a,Except.map,Except.mapError],
        by simp [selectedSlots,b,Except.map,Except.mapError]⟩
  obtain ⟨slots,a,b⟩ := stable
  have eq : (selectedSlots mode session plan NU8MixedShieldedWire.productionLimits).toOption.getD [] = slots := by
    simp [a,Except.toOption]
  exact ⟨slots,b,⟨by simp [selectedMixedExtent,eq,requestSizes],
    by simp [selectedMixedExtent,eq,replySizes],funded⟩⟩

theorem batchAdequate {plan localSapling localAction rows limits}
    (items : MixedItems plan.mixed (residualJobs localSapling localAction plan.shielded)
      (min NU8MixedShieldedWire.productionLimits.itemBound limits.itemBound))
    (owner : MixedOwners plan.mixed)
    (funded : MixedQuotas limits (batchMixedExtent plan localSapling localAction rows)) :
    ∃ slots, batchSlots plan localSapling localAction limits = .ok slots ∧
      MixedAdmission limits (batchMixedExtent plan localSapling localAction rows) slots := by
  obtain ⟨slots,a,b⟩ := slot_batch (sapling := localSapling) (action := localAction) items owner
  refine ⟨slots.map (·.emit),by simp [batchSlots,b,Except.map],?_⟩
  have eq : (batchSlots plan localSapling localAction NU8MixedShieldedWire.productionLimits).toOption.getD [] =
      slots.map (·.emit) := by simp [batchSlots,a,Except.map,Except.toOption]
  exact ⟨by simp [batchMixedExtent,eq,requestSizes],by simp [batchMixedExtent,eq,replySizes],funded⟩

private theorem mapM_no_send {α β ε : Type} {xs : List α} {f : α → Except ε β} {emit : β → MixedSlot}
    (point : ∀ a ∈ xs, ∃ b, f a = .ok b ∧ emit b = none) :
    ∃ ys, xs.mapM f = .ok ys ∧ ys.map emit = List.replicate xs.length none := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨b,step,omitted⟩ := point a List.mem_cons_self
    obtain ⟨ys,rest,noSend⟩ := ih (fun x mem => point x (List.mem_cons_of_mem _ mem))
    exact ⟨b :: ys, by simp [List.mapM_cons,step,rest,bind,Except.bind,pure,Except.pure],
      by simp [omitted,noSend,List.replicate_succ]⟩

private theorem no_send_sizes (n : Nat) : slotSizes (List.replicate n none) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,slotSizes,List.filterMap_cons,packet,Option.map_none] using ih

/-- All-local individual authorization builds actual ordered slots without
using any native schema, quota or owner envelope. The same schedule also
feeds the parallel collector, whose native spill reserve is then zero. -/
theorem local_no_send {plan session limits sapling action rows}
    (localOnly : ∀ job ∈ MixedShielded.jobs plan, localSlot sapling action job = true) :
    let mode := SelectedMixed.selectedLocal sapling action
    let extent := selectedMixedExtent mode session plan rows
    selectedSlots mode session plan limits = .ok (List.replicate (MixedShielded.jobs plan).length none) ∧
      MixedAdmission limits extent (List.replicate (MixedShielded.jobs plan).length none) ∧
      extent.requests = Extent.ofSizes [] ∧ extent.replies = Extent.ofSizes [] ∧
      selectedParallelRetention extent = zero ∧
      extent.records = Extent.ofSizes (rows.map evidenceRecordBytes) := by
  have builds (lim : NU8MixedShieldedWire.Limits) :
      selectedSlots (.selectedLocal sapling action) session plan lim =
        .ok (List.replicate (MixedShielded.jobs plan).length none) := by
    obtain ⟨slots,built,omitted⟩ := mapM_no_send
      (xs := (MixedShielded.jobs plan).zipIdx)
      (f := NU8LocalSapling.makeSlot session plan lim sapling (localCovers action))
      (emit := NU8LocalSapling.Slot.emit) (by
        rintro ⟨job,i⟩ member
        have covered := localOnly job (indexed_job member)
        change (localCovers action job || (sapling && job.pool == .sapling)) = true at covered
        exact ⟨⟨job,i,none⟩,by simp [NU8LocalSapling.makeSlot,covered,pure,Except.pure],rfl⟩)
    simp [selectedSlots,NU8LocalSapling.schedule,built,Except.map,Except.mapError,omitted]
  have request0 : (selectedMixedExtent (.selectedLocal sapling action) session plan rows).requests = Extent.ofSizes [] := by
    simp [selectedMixedExtent,builds,Except.toOption,no_send_sizes]
  have reply0 : (selectedMixedExtent (.selectedLocal sapling action) session plan rows).replies = Extent.ofSizes [] := by
    simp [selectedMixedExtent,builds,Except.toOption,no_send_sizes]
  refine ⟨builds limits,⟨?_,?_,⟨.inr ?_,.inr ?_⟩⟩,request0,reply0,?_,rfl⟩
  · simp [request0,requestSizes,no_send_sizes]
  · simp [reply0,replySizes,no_send_sizes]
  · rw [request0]; exact Nat.zero_le _
  · rw [reply0]; exact Nat.zero_le _
  · funext axis; cases axis <;> simp [selectedParallelRetention,reply0,Extent.ofSizes,zero]

/-- A batch may have eligible local Action groups even when none of its
requests emits a packet. Keep the actual request list and its typed reply
storage; admit the empty native inventory at every configured quota. -/
theorem batch_no_send {plan limits sapling action rows}
    (localOnly : ∀ job ∈ plan.shielded, localSlot sapling action job = true) :
    let extent := batchMixedExtent plan sapling action rows
    ∃ requests, plan.shielded.zipIdx.mapM
      (if action then NU8BatchWire.requestLocalAction plan limits sapling
        else NU8BatchWire.request plan limits sapling) = .ok requests ∧
      requests.map NU8BatchWire.Request.emit = List.replicate plan.shielded.length none ∧
      NU8ParallelWire.admitFrom limits.requestBytes NU8BatchWire.Request.packet requests = true ∧
      extent.requests = Extent.ofSizes [] ∧ extent.replies = Extent.ofSizes [] ∧
      extent.records.bytes = (rows.map batchRecordBytes).sum ∧ extent.records.entries = rows.length := by
  have builds (lim : NU8MixedShieldedWire.Limits) := mapM_no_send
    (xs := plan.shielded.zipIdx)
    (f := if action then NU8BatchWire.requestLocalAction plan lim sapling else NU8BatchWire.request plan lim sapling)
    (emit := NU8BatchWire.Request.emit) (by
      rintro ⟨job,i⟩ member
      have covered := localOnly job (indexed_job member)
      by_cases picked : localCovers action job = true
      · have both : action = true ∧ LocalActionCheck.covers job = true := by simpa [localCovers] using picked
        exact ⟨⟨job,i,none,(Parallel.SpendBatch.select plan i).filter Batch.eligible⟩,
          by simp [both.1,both.2,NU8BatchWire.requestLocalAction],rfl⟩
      · have selected : (sapling && job.pool == .sapling) = true := by
          simpa [localSlot,Bool.eq_false_of_not_eq_true picked] using covered
        refine ⟨⟨job,i,none,none⟩,?_,rfl⟩
        cases chosen : action
        · simp [chosen,NU8BatchWire.request,selected,pure,Except.pure]
        · have h : LocalActionCheck.covers job = false := by
            simpa [localCovers,chosen] using Bool.eq_false_of_not_eq_true picked
          simp [chosen,NU8BatchWire.requestLocalAction,h,NU8BatchWire.request,selected,pure,Except.pure])
  obtain ⟨requests,built,omitted⟩ := builds limits
  obtain ⟨production,produced,absent⟩ := builds NU8MixedShieldedWire.productionLimits
  have noneSent :
      batchSlots plan sapling action NU8MixedShieldedWire.productionLimits =
        .ok (List.replicate plan.shielded.length none) := by
    simp [batchSlots,produced,Except.map,absent]
  have request0 : (batchMixedExtent plan sapling action rows).requests = Extent.ofSizes [] := by
    simp [batchMixedExtent,noneSent,Except.toOption,no_send_sizes]
  have reply0 : (batchMixedExtent plan sapling action rows).replies = Extent.ofSizes [] := by
    simp [batchMixedExtent,noneSent,Except.toOption,no_send_sizes]
  have admitted : MixedAdmission limits (batchMixedExtent plan sapling action rows)
      (requests.map NU8BatchWire.Request.emit) := by
    rw [omitted,List.length_zipIdx]
    refine ⟨?_,?_,⟨.inr ?_,.inr ?_⟩⟩
    · simp [request0,requestSizes,no_send_sizes]
    · simp [reply0,replySizes,no_send_sizes]
    · rw [request0]; exact Nat.zero_le _
    · rw [reply0]; exact Nat.zero_le _
  refine ⟨requests,built,by simpa only [List.length_zipIdx] using omitted,
    admit_map requests NU8BatchWire.Request.emit admitted,request0,reply0,?_,?_⟩ <;>
      simp [batchMixedExtent,noneSent,Except.toOption,no_send_sizes,Extent.serial,Extent.ofSizes,
        sizes_total,sizes_entries,apply_ite]

end Zcash.Runtime.NU8Capacity.Transport
