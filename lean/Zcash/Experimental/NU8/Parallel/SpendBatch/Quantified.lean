module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.Composition
public import Zcash.Experimental.NU8.Parallel.SpendBatch.PrefixAccounting
public import Zcash.Experimental.NU8.Parallel.SpendBatch.CountingAbort
public import Zcash.Experimental.NU8.Parallel.SpendBatch.CountingBytes

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

open Acceptance Authorization.Shielded Zcash.Types
open Zcash.Primitives

/-- The extra RNG failure detail is kept in the experiment. A worker panic
    has no reply; it is a transport failure from the collector's perspective. -/
def SamplerAbort.providerFailure : SamplerAbort → ProviderFailure
  | .fillFailure | .drawCheck => .entropy
  | .unavailable => .unavailable
  | .underread => .rngContract
  | .transport | .overread | .wrongCall => .transport

abbrev AggregateReply := Option (Except ProviderFailure (Bool × Nat))

def Observation.wireReply (o : Observation) : AggregateReply :=
  match o.sample.reply.verdict with
  | .ok verdict => o.sample.reply.randomBytes.map fun n => .ok (verdict, n)
  | .error cause => some (.error cause.providerFailure)

def Observation.wireExchange (o : Observation) : ChunkSite × AggregateReply :=
  (o.opportunity.site, o.wireReply)

/-- Exact aggregate exchange prefix of the actual collector grammar. The
    aggregate successful before quota or individual-provider exhaustion is
    still recorded. A terminal aggregate-provider failure occupies a slot. -/
def Run.aggregateExchanges : Run g width mode i quota chunks → List (ChunkSite × AggregateReply)
  | .done => []
  | .aggregateUnavailable (xs := xs) cause => [(g.chunkSite width i xs, some (.error cause))]
  | .quotaRefusal (xs := xs) a _ _ | .individualUnavailable (xs := xs) a _ _ _ =>
    [(g.chunkSite width i xs, some (.ok (a.accepted, a.randomBytes)))]
  | .individual (xs := xs) a _ _ _ tail =>
    (g.chunkSite width i xs, some (.ok (a.accepted, a.randomBytes))) :: tail.aggregateExchanges
  | .certified (xs := xs) _ c tail =>
    (g.chunkSite width i xs, some (.ok (c.report.accepted, c.report.randomBytes))) :: tail.aggregateExchanges

theorem Run.aggregateExchanges_length (r : Run g width mode i quota chunks) :
    r.aggregateExchanges.length = r.aggregateAttempts := by
  induction r <;> simp_all [Run.aggregateExchanges, Run.aggregateAttempts]

/-- A nonempty tail in this group retains *actual* admitted coefficients of
    the previous native allocation. A restart is a different observation
    segment and starts from `DrawHistory.empty`, never this tail history. -/
inductive GroupDraws : DrawHistory → List Observation → Prop where
  | stop : GroupDraws prior []
  | last (same : o.opportunity.prior = prior) : GroupDraws prior [o]
  | advance (same : o.opportunity.prior = prior)
      (admit : Admitted o.opportunity.prior.values o.sample.raw)
      (later : GroupDraws (o.opportunity.prior.append o.sample.raw admit) (next :: rest)) :
      GroupDraws prior (o :: next :: rest)

/-- A slice of a session realizes this execution only if it has exactly the
    aggregate provider exchanges of that execution in order, and actually
    uses group-global draw history. No individual receipt is manufactured. -/
structure Execution.Observed (r : Execution g width mode quota) (observations : List Observation) : Prop where
  nonempty : 0 < g.members.length
  withinWorker : g.members.length ≤ 16
  admittedKeys : ∀ m ∈ g.members, m.ActionKeyAdmitted
  /-- Strict quota rejection is a preflight failure, before the first aggregate. -/
  preflight : mode = .strict → g.members.length ≤ quota.val
  issued : ∀ o ∈ observations, o.sample.issued = o.opportunity.site
  exactExchanges : observations.map Observation.wireExchange = r.aggregateExchanges
  drawHistory : GroupDraws DrawHistory.empty observations

theorem Execution.Observed.length_eq {r : Execution g width mode quota} {obs : List Observation}
    (seen : r.Observed obs) : obs.length = r.aggregateAttempts := by
  have := congrArg List.length seen.exactExchanges
  simpa only [List.length_map, r.aggregateExchanges_length] using this

theorem Execution.Observed.worker_budget {r : Execution g width mode quota} {obs : List Observation}
    (seen : r.Observed obs) : obs.length ≤ 16 :=
  seen.length_eq.le.trans (r.source_call_bounds.1.trans seen.withinWorker)

/-- The original roster has passed the worker's request checks. The group
supplies exact indexed Actions, typed keys/messages and bounded width/quota;
preflight does not require the signature encodings or equations to pass. -/
structure Group.WorkerAdmitted (g : Group p) : Prop where
  nonempty : 0 < g.members.length
  withinWorker : g.members.length ≤ 16
  admittedKeys : ∀ m ∈ g.members, m.ActionKeyAdmitted
  signatureSize : ∀ m ∈ g.members, m.signature.size = 64

/-- The preflight branch has no aggregate exchanges to observe. Once entered,
the old correspondence (including group-global draw history) is unchanged. -/
inductive Evaluation.Observed {p : Parallel.Plan} {g : Group p} {width : Width} {mode : Mode}
    {quota : Quota} : Evaluation g width mode quota → List Observation → Prop where
  | quotaRefused {audit : mode = .strict} {short : quota.val < g.members.length}
      (admitted : g.WorkerAdmitted) : Observed (.quotaRefused audit short) []
  | entered {r : Execution g width mode quota} {obs : List Observation}
      (seen : r.Observed obs) : Observed (.entered seen.preflight r) obs

theorem Evaluation.Observed.length_eq {e : Evaluation g width mode quota} {obs : List Observation}
    (seen : e.Observed obs) : obs.length = e.attemptedChunks.length := by
  cases seen with
  | quotaRefused => rfl
  | entered seen => exact seen.length_eq.trans (Run.attemptedChunks_length _).symm

/-- An admitted, source-owned audit with insufficient group quota has one
outcome: operational quota refusal before the first slot. There is neither
an invalid-Action attribution nor a positive (even partial) chunk result. -/
theorem Evaluation.strict_quota_refusal {p : Parallel.Plan} {g : Group p} {width : Width}
    {quota : Quota} {sha q} (source : p.Coverage sha q) (admitted : g.WorkerAdmitted)
    (short : quota.val < g.members.length) :
    (∃ tx, p.owner.candidate.prepared.block.view.transactions[g.occurrence]? = some (.v7 tx)) ∧
    ∃ e : Evaluation g width .strict quota,
      (∀ other : Evaluation g width .strict quota, other = e) ∧ e.Observed [] ∧
      e.verdict = .error (.preflightQuota g.members.length quota.val) ∧
      e.invalidAction = none ∧ e.acceptedRanges = [] ∧
      e.attemptedChunks = [] ∧ e.observedIndividuals = [] ∧
      ∃ a : e.Accounting Member.canDecode, e.work a = ⟨0, [], 0, 0, 0⟩ ∧
        (e.work a).logicalCoefficientBytes = 0 := by
  obtain ⟨tx, _, _, _, _, _, _, original, _⟩ := g.v7_origin source
  exact ⟨⟨tx, original⟩, .quotaRefused rfl short, fun e => e.eq_quotaRefused rfl short,
    .quotaRefused admitted, rfl, rfl, rfl, rfl, rfl, (), rfl, rfl⟩

private theorem Run.exchange_job (r : Run g width mode i quota chunks)
    {entry} (mem : entry ∈ r.aggregateExchanges) : entry.1.job = g.id := by
  induction r with
  | done => contradiction
  | aggregateUnavailable | quotaRefusal | individualUnavailable =>
    simp only [Run.aggregateExchanges, List.mem_singleton] at mem
    subst entry
    rfl
  | individual _ _ _ _ _ ih | certified _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · rfl
    · exact ih later

/-- A stateless worker echo for another generation or shielded position
cannot be used here, even if its key, message and signature are identical. -/
theorem Execution.Observed.owned {p} {g : Group p} {r : Execution g width mode quota}
    {obs : List Observation} (seen : r.Observed obs) {o} (mem : o ∈ obs) :
    o.sample.issued.job = ⟨p.owner, .shielded, g.position⟩ := by
  have entry := List.mem_map_of_mem (f := Observation.wireExchange) mem
  rw [seen.exactExchanges] at entry
  rw [seen.issued o mem, ← g.owned]
  exact r.exchange_job entry

private theorem Observation.completed_of_wire {o : Observation} {b : Bool} {n : Nat}
    (reply : o.wireReply = some (.ok (b, n))) :
    o.sample.reply.verdict = .ok b ∧ o.sample.reply.randomBytes = some n := by
  cases v : o.sample.reply.verdict with
  | error cause => simp [Observation.wireReply, v] at reply
  | ok b => cases h : o.sample.reply.randomBytes <;> simp_all [Observation.wireReply]

/-- At the exact typed completed exchange, native agreement gives the
    accounting bridge and, when all members parsed, the pinned MSM bridge.
    A malformed suffix instead has `Opportunity.malformed_ne_positive`. -/
theorem Observation.completed_report {o : Observation} {a : Aggregate g width i xs}
    (observed : o.wireExchange = (g.chunkSite width i xs, some (.ok (a.accepted, a.randomBytes))))
    (native : o.sample.Matches) :
    a.Accounted Member.canDecode ∧
      ∀ full : o.opportunity.drawCount = xs.length,
        a.RedPallasMSM (fun j => o.sample.raw (Fin.cast full.symm j)) := by
  have members : o.opportunity.members = xs := congrArg ChunkSite.members (congrArg Prod.fst observed)
  subst xs
  have reply := Observation.completed_of_wire (congrArg Prod.snd observed)
  have yes := reply.1
  rw [native.2] at yes
  obtain ⟨_, agreement, bytes⟩ := o.opportunity.completed yes
  rw [← native.2] at bytes
  refine ⟨⟨Option.some.inj (reply.2.symm.trans bytes), ?_⟩, ?_⟩
  · intro accepted
    exact (agreement.mpr accepted).choose
  · intro full
    exact agreement.symm.trans ⟨fun ⟨_, eq⟩ => eq, fun eq => ⟨full, eq⟩⟩

private theorem Run.accepted_members_of_observed (r : Run g width mode i quota chunks)
    {observations : List Observation} (observed : observations.map Observation.wireExchange = r.aggregateExchanges)
    (safe : ¬ TranscriptBad observations) (accepted : r.verdict = .ok none)
    (agrees : r.IndividualsMatch Member.individual) : chunks.flatten.all Member.individual = true := by
  induction r generalizing observations with
  | done => rfl
  | aggregateUnavailable | quotaRefusal | individualUnavailable => simp [Run.verdict] at accepted
  | individual a _ _ answers tail ih =>
    cases observations with
    | nil => simp [Run.aggregateExchanges] at observed
    | cons o rest =>
      have later := (List.cons.inj observed).2
      have safeLater : ¬ TranscriptBad rest := fun ⟨entry, present, bad⟩ =>
        safe ⟨entry, List.mem_cons_of_mem _ present, bad⟩
      change answers.Matches Member.individual ∧ tail.IndividualsMatch Member.individual at agrees
      have exactReceipts : answers.receipts = serialReceipts Member.individual _ := agrees.1
      cases t : tail.verdict with
      | error e => simp [Run.verdict, t, Except.map] at accepted
      | ok v =>
        simp only [Run.verdict, t, Except.map, Except.ok.injEq, Option.or_eq_none_iff] at accepted
        have head := (firstRejected_none Member.individual _).mp (exactReceipts ▸ accepted.1)
        have endValid := ih later safeLater (t.trans (congrArg Except.ok accepted.2)) agrees.2
        simp [List.flatten_cons, List.all_append, head, endValid]
  | @certified _ xs _ _ _ cert tail ih =>
    cases observations with
    | nil => simp [Run.aggregateExchanges] at observed
    | cons o rest =>
      obtain ⟨head, later⟩ := List.cons.inj observed
      have reply : o.wireReply = some (.ok (true, cert.report.randomBytes)) :=
        (congrArg Prod.snd head).trans (by rw [cert.positive])
      have members := congrArg ChunkSite.members (congrArg Prod.fst head)
      change o.opportunity.members = xs at members
      have goodHead : o.opportunity.members.all Member.individual = true := by
        by_contra invalid
        exact safe ⟨o, List.mem_cons_self, (o.completed_of_wire reply).1, invalid⟩
      have safeLater : ¬ TranscriptBad rest := fun ⟨entry, present, bad⟩ =>
        safe ⟨entry, List.mem_cons_of_mem _ present, bad⟩
      have endValid := ih later safeLater accepted agrees
      simp only [List.flatten_cons, List.all_append]
      simp only [← members, goodHead, endValid, Bool.and_self]

/-- One observed conditional run, outside the explicitly defined concrete
    false-positive event, entails the original Ironwood Action's concrete
    RedPallas validity. This does not create an individual receipt or a
    consensus publication authorization. -/
theorem Execution.accepted_original_action {sha q} {g : Group p} {width : Width} {quota : Quota}
    (r : Execution g width .conditional quota) (source : p.Coverage sha q)
    {observations : List Observation} (seen : r.Observed observations)
    (safe : ¬ TranscriptBad observations) (accepted : r.verdict = .ok none)
    (individuals : r.IndividualsMatch Member.individual) {i : Nat} {a : Action}
    (selected : g.bundle.actions[i]? = some a) :
    ∃ tx, p.owner.candidate.prepared.block.view.transactions[g.occurrence]? = some (.v7 tx) ∧
      RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature := by
  have valid := r.accepted_members_of_observed seen.exactExchanges safe accepted individuals
  have allPassed : g.members.all Member.individual = true := by
    simpa only [Group.chunks, partition_exact] using valid
  have atMember : g.members[i]? = some (Member.ofAction i a) := by simp [g.member_at, selected]
  have passed := List.all_eq_true.mp allPassed _ (List.mem_of_getElem? atMember)
  obtain ⟨tx, _, _, _, _, _, _, original, _⟩ := g.v7_origin source
  exact ⟨tx, original, g.valid_action selected atMember ((Member.ofAction i a).individual_eq_true_iff.mp passed)⟩

/-- Error event for a selected original Action for which the conditional
    collector gave a complete positive. An execution is associated with a
    contiguous segment of the session, so repeats consume new opportunities. -/
def ActionError (g : Group p) (width : Width) (quota : Quota) (a : Action)
    (transcript : List Observation) : Prop :=
  ∃ (r : Execution g width .conditional quota) (segment before after : List Observation),
    transcript = before ++ segment ++ after ∧ r.Observed segment ∧ r.verdict = .ok none ∧
      r.IndividualsMatch Member.individual ∧
      ¬ RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature

/-- Budgeted bound for an actual conditional run's source-selected Action.
    `δ` charges coupling deviation; `μ` charges native/adapter mismatch.
    It is an unconditional verification-error bound, not a posterior bound
    after observing an aggregate positive or an unforgeability claim. -/
theorem Session.original_action_error_le {sha q} {p : Parallel.Plan} {g : Group p}
    {width : Width} {quota : Quota} {a : Action} {i : Nat} {δ μ : ℚ}
    (session : Session B) (source : p.Coverage sha q) (selected : g.bundle.actions[i]? = some a)
    (δnonneg : 0 ≤ δ) (μnonneg : 0 ≤ μ) (realizes : session.Realizes δ μ) :
    session.probability (ActionError g width quota a) ≤
      (B : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μ) := by
  refine (session.probability_mono ?_).trans (session.false_accept_le δnonneg μnonneg realizes)
  rintro transcript ⟨r, segment, before, after, rfl, seen, accepted, individual, invalid⟩
  by_contra safe
  have segmentSafe : ¬ TranscriptBad segment := by
    rintro ⟨o, existsIn, bad⟩
    exact safe ⟨o, by simp [List.mem_append, existsIn], bad⟩
  obtain ⟨_, _, valid⟩ := r.accepted_original_action source seen segmentSafe accepted individual selected
  exact invalid valid

/-- Allocation checks can abort even in the ideal experiment. A malformed
    suffix reduces the allocation to its exact prefix and does not erase it. -/
theorem Opportunity.raw_draw_abort_le (s : Opportunity) :
    rawProbability (fun x => (s.evaluate x ⟨.available, .exact⟩).verdict = .error .drawCheck) ≤
      ((s.drawCount * (s.prior.size + 1) + s.drawCount * (s.drawCount - 1) / 2 : Nat) : ℚ) /
        (coefficientSpace : ℚ) := by
  exact (rawProbability_mono fun x hit => (s.draw_check_iff x).mp hit).trans
    (raw_drawAbort_le s.prior.values (by decide))

/-- Conservative group bound: a source group has at most sixteen nonempty
    chunks, so its aggregate opportunity tree fits budget sixteen. -/
theorem Session.single_group_ideal_bound (session : Session 16) (ideal : session.Realizes 0 0) :
    session.probability TranscriptBad ≤ 1 / (2 ^ 124 : ℚ) := by
  convert session.false_accept_le (by norm_num : (0 : ℚ) ≤ 0) (by norm_num) ideal using 1
  norm_num [coefficientSpace]

/-- An example session cap: at most 1024 aggregate opportunities, e.g. at
    most 64 admitted/restarted groups at maximum width-one chunk count. -/
theorem Session.selected_budget_ideal_bound (session : Session 1024) (ideal : session.Realizes 0 0) :
    session.probability TranscriptBad ≤ 1 / (2 ^ 118 : ℚ) := by
  convert session.false_accept_le (by norm_num : (0 : ℚ) ≤ 0) (by norm_num) ideal using 1
  norm_num [coefficientSpace]

end Zcash.Experimental.NU8.Parallel.SpendBatch
