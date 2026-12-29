module

public import Zcash.Experimental.NU8.Parallel.PlanProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

open Acceptance Authorization.Shielded Zcash.Types
open Zcash.Primitives.Blake2b256 (Digest)

/-- One complete prepared job, not an inventory imported from a worker. The
index is the shielded-family slot; the task retains the complete candidate,
original backing data, realization, and operational generation. -/
structure Group (p : Parallel.Plan) where
  position : Nat
  task : Task .shielded
  original : p.at .shielded position = .ok (some task)
  modern : Authorization.Shielded.Job
  bundle : ActionPlan
  modernAt : task.input = .modern modern
  bundleAt : modern.bundle = .protocol bundle
  ironwood : bundle.pool = .ironwood

def select (p : Parallel.Plan) (position : Nat) : Option (Group p) :=
  match found : p.at .shielded position with
  | .ok (some t) =>
    match modernAt : t.input with
    | .modern j =>
      match bundleAt : j.bundle with
      | .protocol b =>
        if h : b.pool = .ironwood then
          some ⟨position, t, found, j, b, modernAt, bundleAt, h⟩
        else none
      | .sapling _ => none
    | .old .. => none
  | _ => none

def Group.id (g : Group p) : JobId := g.task.id
def Group.occurrence (g : Group p) : Nat := g.task.occurrence

theorem Group.owned (g : Group p) : g.id = ⟨p.owner, .shielded, g.position⟩ :=
  Parallel.Plan.at_id g.original

theorem Group.different_slots (a b : Group p) (h : a.position ≠ b.position) : a.id ≠ b.id :=
  Parallel.Plan.distinct_slots a.original b.original (.inr h)

theorem Group.different_generations (a : Group p) (b : Group p')
    (h : p.owner.generation ≠ p'.owner.generation) : a.id ≠ b.id := by
  intro same
  rw [a.owned, b.owned] at same
  exact h (congrArg (fun id : JobId => id.owner.generation) same)

theorem Group.revision (g : Group p) : g.task.shieldedRevision = .postNu6_3 := by
  simp [Task.shieldedRevision, MixedShielded.Job.pool, g.modernAt, g.bundleAt, g.ironwood]

/-- Invert successful original preparation, not a purported worker roster.
The resulting inventory still carries the original wire sites and messages. -/
theorem Group.v7_origin {sha q} (g : Group p) (source : p.Coverage sha q) :
    let prep := p.owner.candidate.prepared
    ∃ tx x r v roots s bs,
      prep.block.view.transactions[g.occurrence]? = some (.v7 tx) ∧
      g.task.source = some (Block.Wire.Tx.v7 tx).source ∧
      Authorization.Bound prep.flight.context.profile prep.request prep.proposal
        g.occurrence x r v roots s ∧
      Inventory (required v) (messages s) bs ∧ .protocol g.bundle ∈ bs ∧
      g.modern = job prep.request.parent.economics.cut s (.protocol g.bundle) := by
  obtain ⟨j, atJob, task⟩ := (Parallel.Plan.at_exact rfl).mp g.original
  have atJob' : (p.mixed.rows.flatMap shieldedRowJobs)[g.position]? = some j := atJob
  have member : j ∈ p.mixed.rows.flatMap shieldedRowJobs := List.mem_of_getElem? atJob'
  obtain ⟨row, inRows, member⟩ := List.mem_flatMap.mp member
  obtain ⟨i, lt, rowEq⟩ := List.mem_iff_getElem.mp inRows
  have atRow : p.mixed.rows[i]? = some row := List.getElem?_eq_some_iff.mpr ⟨lt, rowEq⟩
  have within := source.mixed_length ▸ lt
  obtain ⟨tx, atTx⟩ : ∃ tx, p.owner.candidate.prepared.block.view.transactions[i]? = some tx :=
    ⟨_, List.getElem?_eq_getElem within⟩
  obtain ⟨_, r, s, row', _, resolved, _, scheduled, _, _, request, _, _, _, dispatch⟩ :=
    source.original_at atTx
  rw [atRow] at scheduled
  cases scheduled
  have same : j = .modern g.modern := by rw [← g.modernAt, task]
  subst j
  cases tx with
  | old view =>
    cases view <;> cases body : r.frame.body <;> cases s <;>
      simp [MixedShielded.row, request, body] at dispatch <;>
      obtain ⟨_, _, _, _, rfl⟩ := MixedShielded.old_sound dispatch <;>
      simp only [shieldedRowJobs] at member <;>
      obtain ⟨_, _, impossible⟩ := List.mem_map.mp member <;> cases impossible
  | v7 view =>
    cases body : r.frame.body with
    | old b => cases s <;> simp [MixedShielded.row, request, body] at dispatch
    | modern v roots =>
      obtain ⟨x, signed, bs, bound, inv, planRow⟩ := source.modern_shielded_row atTx resolved body
      rw [atRow] at planRow
      cases planRow
      simp only [shieldedRowJobs, List.map_map] at member
      obtain ⟨b, inInv, same⟩ := List.mem_map.mp member
      have sameJob := MixedShielded.Job.modern.inj same
      have bundle : b = .protocol g.bundle :=
        (congrArg Authorization.Shielded.Job.bundle sameJob).trans g.bundleAt
      subst b
      have occurrence : g.occurrence = i := by
        simp [Group.occurrence, Task.occurrence, task, ← sameJob, job,
          bound.computation.query, Coins.signingQuery, bound.ordinal]
      have originalSource : g.task.source = some (Block.Wire.Tx.v7 view).source := by
        obtain ⟨tx, hit, readback⟩ := source.shielded_source g.original
        change _[g.occurrence]? = some tx at hit
        rw [occurrence, atTx] at hit
        cases hit
        exact readback
      exact ⟨view, x, r, v, roots, signed, bs, by simpa [occurrence] using atTx,
        originalSource, occurrence.symm ▸ bound, inv, inInv, sameJob.symm⟩

structure Member where
  index : Nat
  key : Hash32
  message : Digest
  signature : ByteArray
  deriving DecidableEq

def Member.ofAction (i : Nat) (a : Action) : Member := ⟨i, a.effect.rk, a.auth.message, a.auth.signature⟩

def Member.call (m : Member) : Call := ⟨.actionSignature m.index, .signature m.key m.message m.signature⟩

def Group.members (g : Group p) : List Member :=
  g.bundle.actions.zipIdx.map fun (a, i) => Member.ofAction i a

theorem Group.member_at (g : Group p) (i : Nat) :
    g.members[i]? = g.bundle.actions[i]?.map (Member.ofAction i) := by
  simp only [Group.members, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add, Option.map_map]
  rfl

theorem Group.member_indices (g : Group p) : g.members.map Member.index = List.range g.bundle.actions.length := by
  simpa only [Group.members, List.map_map, Function.comp_def, Member.ofAction, List.range_eq_range'] using
    List.zipIdx_map_snd 0 g.bundle.actions

theorem Group.members_distinct (g : Group p) : (g.members.map Member.index).Nodup := by
  rw [g.member_indices]
  exact List.nodup_range

/-- The non-batched proof and binding are exactly the flanking roles in
ordinary Action authorization. The pilot makes no claim about either. -/
theorem Group.calls (g : Group p) (rows : List (List Hash32)) (key : Hash32) :
    g.bundle.callsWith rows key =
      ⟨.aggregateProof, .proof rows
        (g.bundle.source.body.auth.proof.extract g.bundle.source.owner.authCursor.bytes)⟩ ::
      (g.members.map Member.call ++
        [⟨.binding, .signature key g.bundle.binding.message g.bundle.binding.signature⟩]) := by
  simp only [ActionPlan.callsWith, Group.members, List.map_map]
  rfl

abbrev Width := { n : Nat // 0 < n ∧ n ≤ 16 }
abbrev Quota := { n : Nat // n ≤ 16 }

/-- Full-size contiguous chunks, except possibly the last. No empty chunk. -/
def partition (width : Width) (xs : List α) : List (List α) :=
  match xs with
  | [] => []
  | x :: rest =>
    let cut := List.splitAt width.val (x :: rest)
    cut.1 :: partition width cut.2
termination_by xs.length
decreasing_by
  simp only [List.splitAt_eq, List.length_drop, List.length_cons]
  have := width.property.1
  omega

theorem partition_exact (width : Width) (xs : List α) : (partition width xs).flatten = xs := by
  cases xs with
  | nil => rw [partition.eq_def]; rfl
  | cons x rest =>
    rw [partition.eq_def]
    simp only [List.splitAt_eq, List.flatten_cons]
    rw [partition_exact, List.take_append_drop]
termination_by xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  have := width.property.1
  omega

theorem partition_chunk_size (width : Width) (xs : List α) {ys : List α}
    (h : ys ∈ partition width xs) : 0 < ys.length ∧ ys.length ≤ width.val := by
  cases xs with
  | nil => rw [partition.eq_def] at h; simp at h
  | cons x rest =>
    rw [partition.eq_def] at h
    simp only [List.splitAt_eq] at h
    rcases List.mem_cons.mp h with rfl | later
    · have := width.property.1
      simp only [List.length_take, List.length_cons]
      omega
    · exact partition_chunk_size width _ later
termination_by xs.length
decreasing_by
  subst_vars
  simp only [List.length_drop, List.length_cons]
  have := width.property.1
  omega

theorem partition_contiguous (width : Width) (xs : List α) {pre post : List (List α)} {ys}
    (h : partition width xs = pre ++ ys :: post) :
    (xs.drop pre.flatten.length).take ys.length = ys := by
  rw [← partition_exact width xs, h, List.flatten_append, List.flatten_cons]
  simp

def Group.chunks (g : Group p) (width : Width) := partition width g.members

inductive Mode where
  | strict | conditional
  deriving DecidableEq

def Mode.needsIndividuals : Mode → Bool → Prop
  | .strict, _ => True
  | .conditional, aggregate => aggregate = false

/-- Algorithm, pool, revision and role are fixed for every report of this
pilot. `randomBytes` is an observation, not an inferred randomness guarantee.
Group and chunk indices retain exact source ownership even for equal bytes. -/
structure Aggregate {p : Parallel.Plan} (g : Group p) (width : Width) (ordinal : Nat)
    (members : List Member) where
  accepted : Bool
  randomBytes : Nat

def Aggregate.algorithm (_ : Aggregate g width ordinal members) : String :=
  "reddsa-0.6.1/redpallas-spendauth"

def Aggregate.randomnessPolicy (_ : Aggregate g width ordinal members) : String := "os-after-freeze"

structure Certificate {p : Parallel.Plan} (g : Group p) (width : Width) (ordinal : Nat)
    (members : List Member) where
  report : Aggregate g width ordinal members
  positive : report.accepted = true

/-- Decide what the reported aggregate can authorize the collector to do.
This issues neither individual receipts nor a signature-validity judgment. -/
inductive Next (mode : Mode) (quota : Nat) (a : Aggregate g width i xs) where
  | certify (conditional : mode = .conditional) (positive : a.accepted = true)
  | verify (required : mode.needsIndividuals a.accepted) (room : xs.length ≤ quota)
  | refuse (required : mode.needsIndividuals a.accepted) (over : quota < xs.length)

def Aggregate.next (mode : Mode) (quota : Nat) (a : Aggregate g width i xs) : Next mode quota a :=
  if h : mode = .conditional ∧ a.accepted = true then .certify h.1 h.2
  else
    have required : mode.needsIndividuals a.accepted := by
      cases mode with
      | strict => trivial
      | conditional =>
        cases result : a.accepted
        · rfl
        · exact False.elim (h ⟨rfl, result⟩)
    if room : xs.length ≤ quota then .verify required room
    else .refuse required (Nat.lt_of_not_ge room)

/-- Native-reported individual receipts, with exact cardinality, arguments,
and canonical order. The conditional consumer does not convert an aggregate
bit to these receipts. `Run.IndividualsMatch` is the separate truth premise. -/
structure Individuals (members : List Member) where
  receipts : List Receipt
  exactCalls : receipts.map Receipt.call = members.map Member.call

def Member.receipt (m : Member) (accepted : Bool) : Receipt := ⟨m.call, accepted⟩

def Individuals.Matches (r : Individuals xs) (individual : Member → Bool) : Prop :=
  r.receipts = xs.map fun m => m.receipt (individual m)

/-- Runtime premises, separately indexed by the exact chunk. Equality of
standalone digests is not the successful-reader exchange premise. Freshness
is a property of the OS exchange, not implied by the provenance label. -/
structure NativeBoundary {p : Parallel.Plan} (g : Group p) (width : Width) where
  exactExchange : {i : Nat} → {xs : List Member} → Aggregate g width i xs → Prop
  freshAfterFreeze : {i : Nat} → {xs : List Member} → Aggregate g width i xs → Prop

def Certificate.Trusted (c : Certificate g width i xs) (native : NativeBoundary g width) : Prop :=
  native.exactExchange c.report ∧ native.freshAfterFreeze c.report

/-- Qualification is local to this positive aggregate and this exact chunk.
This is not a theorem about the native library or about every random draw. -/
def Certificate.NoBadEvent (c : Certificate g width i xs) (native : NativeBoundary g width)
    (individual : Member → Bool) : Prop :=
  c.Trusted native → xs.all individual = true

inductive ProviderFailure where
  | entropy | unavailable | transport | rngContract
  deriving DecidableEq, Repr

inductive Refusal where
  | quota (chunk needed remaining : Nat)
  | aggregate (chunk : Nat) (cause : ProviderFailure)
  | individuals (chunk : Nat) (cause : ProviderFailure)
  deriving DecidableEq, Repr

/-- The execution grammar. A strict chunk always needs its own full vector,
even when the aggregate is negative. A conditional negative chunk cannot
advance past the head without one exact individual vector. A refusal stops
this group. There is no retry or cross-chunk receipt reuse production. -/
inductive Run {p : Parallel.Plan} (g : Group p) (width : Width) (mode : Mode) :
    Nat → Nat → List (List Member) → Type where
  | done : Run g width mode i quota []
  | aggregateUnavailable (cause : ProviderFailure) : Run g width mode i quota (xs :: rest)
  | quotaRefusal (a : Aggregate g width i xs) (need : mode.needsIndividuals a.accepted)
      (over : quota < xs.length) : Run g width mode i quota (xs :: rest)
  | individualUnavailable (a : Aggregate g width i xs) (need : mode.needsIndividuals a.accepted)
      (room : xs.length ≤ quota) (cause : ProviderFailure) : Run g width mode i quota (xs :: rest)
  | individual (a : Aggregate g width i xs) (need : mode.needsIndividuals a.accepted)
      (room : xs.length ≤ quota) (answers : Individuals xs)
      (later : Run g width mode (i+1) (quota-xs.length) rest) : Run g width mode i quota (xs :: rest)
  | certified (conditional : mode = .conditional) (cert : Certificate g width i xs)
      (later : Run g width mode (i+1) quota rest) : Run g width mode i quota (xs :: rest)

abbrev Execution (g : Group p) (width : Width) (mode : Mode) (quota : Quota) :=
  Run g width mode 0 quota.val (g.chunks width)

/-- Leftmost failed original Action, not aggregate failure. An operational
interruption cannot be represented as an invalid signature. -/
def firstRejected (rs : List Receipt) : Option Nat := rs.findSome? fun r =>
  if r.accepted then none else match r.call.role with
  | .actionSignature i => some i
  | _ => none

def Run.verdict : Run g width mode i quota chunks → Except Refusal (Option Nat)
  | .done => .ok none
  | .aggregateUnavailable cause => .error (.aggregate i cause)
  | .quotaRefusal (xs := xs) _ _ _ => .error (.quota i xs.length quota)
  | .individualUnavailable _ _ _ cause => .error (.individuals i cause)
  | .individual _ _ _ answers tail => tail.verdict.map (firstRejected answers.receipts |>.or ·)
  | .certified _ _ tail => tail.verdict

/-- A discrepancy is diagnostic only; keep agreement and validity separate. -/
def Run.discrepancies : Run g width mode i quota chunks → List Nat
  | .individual a _ _ answers tail =>
    if a.accepted == answers.receipts.all Receipt.accepted then tail.discrepancies
    else i :: tail.discrepancies
  | .certified _ _ tail => tail.discrepancies
  | _ => []

/-- Aggregate attempts and upper bounds on the individual calls that may
have been launched. A failed provider exchange is charged at most one full
chunk; this is a bound, not a manufactured observation of actual counts. -/
def Run.aggregateAttempts : Run g width mode i quota chunks → Nat
  | .done => 0
  | .individual _ _ _ _ tail | .certified _ _ tail => tail.aggregateAttempts + 1
  | _ => 1

def Run.individualBound : Run g width mode i quota chunks → Nat
  | .individual (xs := xs) _ _ _ _ tail => xs.length + tail.individualBound
  | .individualUnavailable (xs := xs) _ _ _ _ => xs.length
  | .certified _ _ tail => tail.individualBound
  | _ => 0

/-- Granting a deduction about individual verification does not authenticate
an aggregate. Only actual individual exchanges are inspected by this premise. -/
def Run.IndividualsMatch (individual : Member → Bool) : Run g width mode i quota chunks → Prop
  | .individual _ _ _ answers tail => answers.Matches individual ∧ tail.IndividualsMatch individual
  | .certified _ _ tail => tail.IndividualsMatch individual
  | _ => True

def Run.CertificatesTrusted (native : NativeBoundary g width) : Run g width mode i quota chunks → Prop
  | .individual _ _ _ _ tail => tail.CertificatesTrusted native
  | .certified _ cert tail => cert.Trusted native ∧ tail.CertificatesTrusted native
  | _ => True

def Run.NoBadEvents (native : NativeBoundary g width) (individual : Member → Bool) :
    Run g width mode i quota chunks → Prop
  | .individual _ _ _ _ tail => tail.NoBadEvents native individual
  | .certified _ cert tail => cert.NoBadEvent native individual ∧ tail.NoBadEvents native individual
  | _ => True

def serialReceipts (individual : Member → Bool) (xs : List Member) : List Receipt :=
  xs.map fun m => m.receipt (individual m)

/-- Only genuinely returned individual vectors are collected. This is a
partial diagnostic inventory for a batch run, never a serial transcript. -/
def Run.observedIndividuals : Run g width mode i quota chunks → List Receipt
  | .individual _ _ _ answers tail => answers.receipts ++ tail.observedIndividuals
  | .certified _ _ tail => tail.observedIndividuals
  | _ => []

theorem Run.strict_equivalent {individual : Member → Bool} (r : Run g width .strict i quota chunks)
    (agrees : r.IndividualsMatch individual) (complete : ∃ v, r.verdict = .ok v) :
    r.observedIndividuals = serialReceipts individual chunks.flatten ∧
      r.verdict = .ok (firstRejected (serialReceipts individual chunks.flatten)) := by
  induction r with
  | done => exact ⟨rfl, rfl⟩
  | aggregateUnavailable | quotaRefusal | individualUnavailable =>
    simp [Run.verdict] at complete
  | certified mode => contradiction
  | individual _ _ _ answers tail ih =>
    change answers.Matches individual ∧ tail.IndividualsMatch individual at agrees
    obtain ⟨v, completed⟩ := complete
    cases t : tail.verdict with
    | error err => simp [Run.verdict, t, Except.map] at completed
    | ok v' =>
      obtain ⟨observed, verdict⟩ := ih agrees.2 ⟨v', t⟩
      have receipts : answers.receipts = serialReceipts individual _ := agrees.1
      constructor
      · simp [Run.observedIndividuals, observed, receipts, List.flatten_cons, serialReceipts]
      · simp [Run.verdict, verdict, Except.map, receipts, List.flatten_cons,
          serialReceipts, firstRejected, List.findSome?_append]

theorem Execution.strict_equivalent (r : Execution g width .strict quota)
    (agrees : r.IndividualsMatch individual) (complete : ∃ v, r.verdict = .ok v) :
    r.observedIndividuals = serialReceipts individual g.members ∧
      r.verdict = .ok (firstRejected (serialReceipts individual g.members)) := by
  simpa only [Group.chunks, partition_exact] using Run.strict_equivalent r agrees complete

theorem firstRejected_none (individual : Member → Bool) (xs : List Member) :
    firstRejected (serialReceipts individual xs) = none ↔ xs.all individual = true := by
  induction xs with
  | nil => simp [firstRejected, serialReceipts]
  | cons x xs ih =>
    cases result : individual x <;>
      simp [firstRejected, serialReceipts, Member.receipt, Member.call, result] at ih ⊢

theorem Run.accepted_members {individual : Member → Bool} (r : Run g width mode i quota chunks)
    (accepted : r.verdict = .ok none)
    (agrees : r.IndividualsMatch individual) (trusted : r.CertificatesTrusted native)
    (sound : r.NoBadEvents native individual) : chunks.flatten.all individual = true := by
  induction r with
  | done => rfl
  | aggregateUnavailable | quotaRefusal | individualUnavailable =>
    simp [Run.verdict] at accepted
  | individual _ _ _ answers tail ih =>
    change answers.Matches individual ∧ tail.IndividualsMatch individual at agrees
    have receipts : answers.receipts = serialReceipts individual _ := agrees.1
    cases t : tail.verdict with
    | error e => simp [Run.verdict, t, Except.map] at accepted
    | ok v =>
      simp only [Run.verdict, t, Except.map, Except.ok.injEq, Option.or_eq_none_iff] at accepted
      have head := (firstRejected_none individual _).mp (receipts ▸ accepted.1)
      have rest := ih (t.trans (congrArg Except.ok accepted.2)) agrees.2 trusted sound
      simp [List.flatten_cons, List.all_append, head, rest]
  | certified _ cert tail ih =>
    simp [List.flatten_cons, List.all_append, sound.1 trusted.1,
      ih accepted agrees trusted.2 sound.2]

theorem Execution.accepted_v7_member {sha q} {g : Group p} {alg : ActionAlgorithms}
    {width : Width} {quota : Quota} {individual : Member → Bool} {native : NativeBoundary g width}
    (r : Execution g width .conditional quota)
    (source : p.Coverage sha q) (accepted : r.verdict = .ok none)
    (agrees : r.IndividualsMatch individual) (trusted : r.CertificatesTrusted native)
    (sound : r.NoBadEvents native individual)
    (individualTruth : ∀ m ∈ g.members, individual m = true →
      alg.spendSignature .ironwood m.key m.message m.signature)
    {i : Nat} {a : Action} (selected : g.bundle.actions[i]? = some a) :
    ∃ tx, p.owner.candidate.prepared.block.view.transactions[g.occurrence]? = some (.v7 tx) ∧
      alg.spendSignature .ironwood a.effect.rk a.auth.message a.auth.signature := by
  have allPassed := r.accepted_members accepted agrees trusted sound
  have passed : g.members.all individual = true := by
    simpa only [Group.chunks, partition_exact] using allPassed
  have atMember : g.members[i]? = some (Member.ofAction i a) := by
    simp [g.member_at, selected]
  obtain ⟨tx, _, _, _, _, _, _, original, _⟩ := g.v7_origin source
  have member := List.mem_of_getElem? atMember
  exact ⟨tx, original, individualTruth _ member (List.all_eq_true.mp passed _ member)⟩

theorem Run.call_bounds (r : Run g width mode i quota chunks) :
    r.aggregateAttempts ≤ chunks.length ∧
      r.individualBound ≤ quota ∧ r.individualBound ≤ chunks.flatten.length := by
  induction r with
  | done => exact ⟨by simp [Run.aggregateAttempts], by simp [Run.individualBound], by simp [Run.individualBound]⟩
  | aggregateUnavailable | quotaRefusal =>
    simp [Run.aggregateAttempts, Run.individualBound]
  | individualUnavailable _ _ room =>
    simpa [Run.aggregateAttempts, Run.individualBound] using room
  | individual _ _ room _ tail ih =>
    simp only [Run.aggregateAttempts, Run.individualBound, List.length_cons,
      List.flatten_cons, List.length_append]
    omega
  | certified _ _ tail ih =>
    simp only [Run.aggregateAttempts, Run.individualBound, List.length_cons,
      List.flatten_cons, List.length_append]
    omega

private theorem partition_count_bound (width : Width) (xs : List α) :
    (partition width xs).length ≤ xs.length := by
  have bound (chunks : List (List α)) (nonempty : ∀ ys ∈ chunks, 0 < ys.length) :
      chunks.length ≤ chunks.flatten.length := by
    induction chunks with
    | nil => simp
    | cons ys rest ih =>
      have head := nonempty ys List.mem_cons_self
      have later := ih (fun zs h => nonempty zs (List.mem_cons_of_mem _ h))
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      omega
  simpa only [partition_exact] using
    bound (partition width xs) (fun _ h => (partition_chunk_size width xs h).1)

/-- At most one aggregate per nonempty source chunk and at most one
individual attempt per original member, inclusive of failure paths. These
are attempt bounds, not evidence that the attempts happened. -/
theorem Execution.source_call_bounds (r : Execution g width mode (quota : Quota)) :
    r.aggregateAttempts ≤ g.members.length ∧
      r.individualBound ≤ 16 ∧ r.individualBound ≤ g.members.length := by
  obtain ⟨agg, bound, perSource⟩ := r.call_bounds
  exact ⟨Nat.le_trans agg (partition_count_bound width g.members), Nat.le_trans bound quota.property,
    by simpa only [Group.chunks, partition_exact] using perSource⟩

def Run.headAggregate : Run g width mode i quota chunks → Option Bool
  | .individual a _ _ _ _ | .individualUnavailable a _ _ _ | .quotaRefusal a _ _ => some a.accepted
  | .certified _ c _ => some c.report.accepted
  | _ => none

def Run.headIndividualReceipts : Run g width mode i quota chunks → Option (List Receipt)
  | .individual _ _ _ answers _ => some answers.receipts
  | _ => none

theorem Run.conditional_negative_fallback (r : Run g width .conditional i quota (xs :: rest))
    (negative : r.headAggregate = some false) (complete : ∃ v, r.verdict = .ok v) :
    ∃ rs, r.headIndividualReceipts = some rs ∧ rs.map Receipt.call = xs.map Member.call := by
  cases r with
  | aggregateUnavailable | quotaRefusal | individualUnavailable => simp [Run.verdict] at complete
  | certified _ cert _ => simp [Run.headAggregate, cert.positive] at negative
  | individual _ _ _ answers _ => exact ⟨_, rfl, answers.exactCalls⟩

theorem Run.conditional_negative_quota (r : Run g width .conditional i quota (xs :: rest))
    (negative : r.headAggregate = some false) (insufficient : quota < xs.length) :
    r.verdict = .error (.quota i xs.length quota) ∧ r.individualBound = 0 := by
  cases r with
  | aggregateUnavailable => simp [Run.headAggregate] at negative
  | certified _ cert _ => simp [Run.headAggregate, cert.positive] at negative
  | quotaRefusal => exact ⟨rfl, rfl⟩
  | individualUnavailable _ _ room | individual _ _ room => omega

end Zcash.Experimental.NU8.Parallel.SpendBatch
