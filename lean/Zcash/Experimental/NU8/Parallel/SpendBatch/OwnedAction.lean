module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedSession

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

open Authorization.Shielded (Action)
open Zcash.Primitives

def Individuals.local (xs : List Member) : Individuals xs :=
  ⟨serialReceipts Member.individual xs, by simp [serialReceipts, Member.receipt, Function.comp_def]⟩

/-- Keep the collector's actual aggregate and interruption branches. Where
an individual vector was visited, compute it using the local verifier. No
vector is filled in for a certified chunk or an operational interruption. -/
def Run.localIndividuals : Run g width mode i quota chunks → Run g width mode i quota chunks
  | .done => .done
  | .aggregateUnavailable cause => .aggregateUnavailable cause
  | .quotaRefusal a need over => .quotaRefusal a need over
  | .individualUnavailable a need room cause => .individualUnavailable a need room cause
  | .individual (xs := xs) a need room _ tail =>
    .individual a need room (Individuals.local xs) tail.localIndividuals
  | .certified conditional cert tail => .certified conditional cert tail.localIndividuals

theorem Run.localIndividuals_matches (r : Run g width mode i quota chunks) :
    r.localIndividuals.IndividualsMatch Member.individual := by
  induction r <;> simp_all [localIndividuals, IndividualsMatch, Individuals.local, Individuals.Matches,
    serialReceipts]

theorem Run.localIndividuals_exchanges (r : Run g width mode i quota chunks) :
    r.localIndividuals.aggregateExchanges = r.aggregateExchanges := by
  induction r <;> simp_all [localIndividuals, aggregateExchanges]

/-- Only conditional short-circuits, not individually checked ranges.
Keep the exact owning site and the reported logical-coefficient byte count. -/
def Run.certifiedExchanges : Run g width mode i quota chunks → List (ChunkSite × Nat)
  | .certified (xs := xs) _ c tail => (g.chunkSite width i xs, c.report.randomBytes) :: tail.certifiedExchanges
  | .individual _ _ _ _ tail => tail.certifiedExchanges
  | _ => []

theorem Run.certified_exchange (r : Run g width mode i quota chunks) (h : (site, bytes) ∈ r.certifiedExchanges) :
    (site, some (.ok (true, bytes))) ∈ r.aggregateExchanges := by
  induction r with
  | done | aggregateUnavailable | quotaRefusal | individualUnavailable => simp [certifiedExchanges] at h
  | individual _ _ _ _ _ ih => exact List.mem_cons_of_mem _ (ih h)
  | certified _ cert _ ih =>
    rcases List.mem_cons.mp h with head | rest
    · have siteSame := congrArg Prod.fst head
      have bytesSame : bytes = cert.report.randomBytes := congrArg Prod.snd head
      simp only [aggregateExchanges, List.mem_cons]
      exact Or.inl (Prod.ext siteSame (by simp [cert.positive, bytesSame]))
    · exact List.mem_cons_of_mem _ (ih rest)

/-- Collector readback for one invocation of the selected group. Other
invocations can interleave and consume their own slots. The sublist keeps
this invocation's issue order; `GroupDraws` checks its group-global history.
`run` describes actual branches, not a premise that the signatures passed. -/
structure OwnedCollection {p : Parallel.Plan} (g : Group p) (width : Width) (mode : Mode) (quota : Quota)
    (entries : List OwnedEntry) where
  run : Execution g width mode quota
  chunkEntries : List OwnedEntry
  inOrder : List.Sublist chunkEntries entries
  requestBytes : ByteArray
  lane : Lane
  invocation : Nat
  exactContext : ∀ e ∈ chunkEntries, e.request.requestBytes = requestBytes ∧
    e.request.mode = mode ∧ e.request.quota = quota ∧ e.request.lane = lane ∧
      e.request.invocation = invocation
  admitted : g.WorkerAdmitted
  funded : mode = .strict → g.members.length ≤ quota.val
  association : ∀ e ∈ chunkEntries, ¬ e.trial.TransportMismatch
  exchanges : (chunkEntries.map OwnedEntry.observation).map Observation.wireExchange = run.aggregateExchanges
  drawHistory : GroupDraws DrawHistory.empty (chunkEntries.map OwnedEntry.observation)

def OwnedCollection.localRun (c : OwnedCollection g width mode quota entries) : Execution g width mode quota :=
  c.run.localIndividuals

theorem OwnedCollection.observed (c : OwnedCollection g width mode quota entries) :
    c.localRun.Observed (c.chunkEntries.map OwnedEntry.observation) := by
  refine ⟨c.admitted.nonempty, c.admitted.withinWorker, c.admitted.admittedKeys, c.funded, ?_, ?_, c.drawHistory⟩
  · intro o present
    obtain ⟨e, inGroup, rfl⟩ := List.mem_map.mp present
    exact (e.trial.sample_matches_iff.mpr (c.association e inGroup)).1
  · exact c.exchanges.trans c.run.localIndividuals_exchanges.symm

theorem OwnedCollection.accepted_original_action {p : Parallel.Plan} {g : Group p} {i : Nat} {a : Action}
    (c : OwnedCollection g width .conditional quota entries) (source : p.Coverage sha q)
    (selected : g.bundle.actions[i]? = some a) (accepted : c.localRun.verdict = .ok none)
    (safe : ¬ TranscriptBad (entries.map OwnedEntry.observation)) :
    ∃ tx, p.owner.candidate.prepared.block.view.transactions[g.occurrence]? = some (.v7 tx) ∧
      RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature := by
  refine c.localRun.accepted_original_action source c.observed ?_ accepted c.run.localIndividuals_matches selected
  rintro ⟨o, present, bad⟩
  exact safe ⟨o, (c.inOrder.map _).subset present, bad⟩

/-- The probability theorem consumes the same local verdict and the exact
original occurrence. Its event is unconditional over the whole session.
Use a sublist to support interleavings of independently entered groups. -/
def OwnedActionError {p : Parallel.Plan} (g : Group p) (width : Width) (quota : Quota) (a : Action)
    (entries : List OwnedEntry) : Prop :=
  ∃ c : OwnedCollection g width .conditional quota entries, c.localRun.verdict = .ok none ∧
    ¬ RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature

open scoped BigOperators

noncomputable def OwnedSession.probability : OwnedSession cap → (List OwnedEntry → Prop) → ℚ
  | .stop, event => eventIndicator (event [])
  | .issue a next, event => 𝔼 w, (next w).probability fun rest => event (a.entry w :: rest)

theorem OwnedSession.probability_projection (s : OwnedSession cap) (event : List Observation → Prop) :
    s.probability (fun entries => event (entries.map OwnedEntry.observation)) = s.toSession.probability event := by
  induction s generalizing event with
  | stop => rfl
  | issue a next ih =>
    simp only [probability, toSession, Session.probability]
    exact congrArg (fun f : a.World → ℚ => 𝔼 w, f w)
      (funext fun w => ih w (fun rest => event (a.coupled.observation w :: rest)))

theorem OwnedSession.probability_mono (s : OwnedSession cap) {event other : List OwnedEntry → Prop}
    (le : ∀ entries, event entries → other entries) : s.probability event ≤ s.probability other := by
  induction s generalizing event other with
  | stop =>
    change eventIndicator (event []) ≤ eventIndicator (other [])
    by_cases h : event []
    · simp [eventIndicator, h, le [] h]
    · simp only [eventIndicator, ite_eq_right h]
      split <;> norm_num
  | issue _ _ ih =>
    simp only [probability, Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ih w (fun t => le (_ :: t))) (by positivity)

theorem OwnedSession.original_action_error_le {p : Parallel.Plan} {g : Group p} {i : Nat}
    (s : OwnedSession cap) (source : p.Coverage sha q) (selected : g.bundle.actions[i]? = some a)
    (δnonneg : 0 ≤ δ) (μnonneg : 0 ≤ μtransport) (law : s.Law δ μtransport) :
    s.probability (OwnedActionError g width quota a) ≤
      (cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μtransport) := by
  refine (s.probability_mono (other := fun entries => TranscriptBad (entries.map OwnedEntry.observation)) ?_).trans ?_
  · intro entries h
    obtain ⟨c, accepted, invalid⟩ := h
    by_contra safe
    obtain ⟨_, _, valid⟩ := c.accepted_original_action source selected accepted safe
    exact invalid valid
  · rw [s.probability_projection]
    exact s.toSession.false_accept_le δnonneg μnonneg (s.realizes law)

/-- For a contiguous collector invocation, the public existing result
applies directly to the owned projection, with its local specialization. -/
theorem OwnedSession.original_action_contiguous_le {p : Parallel.Plan} {g : Group p} {i : Nat}
    (s : OwnedSession cap) (source : p.Coverage sha q) (selected : g.bundle.actions[i]? = some a)
    (δnonneg : 0 ≤ δ) (μnonneg : 0 ≤ μtransport) (law : s.Law δ μtransport) :
    s.probability (fun es => ActionError g width quota a (es.map OwnedEntry.observation)) ≤
      (cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μtransport) := by
  rw [s.probability_projection]
  exact s.toSession.original_action_error_le source selected δnonneg μnonneg (s.realizes law)

private theorem Observation.positive_wire {o : Observation}
    (reply : o.wireReply = some (.ok (true, randomBytes))) :
    o.sample.reply.verdict = .ok true ∧ o.sample.reply.randomBytes = some randomBytes := by
  cases v : o.sample.reply.verdict with
  | error err => simp [wireReply, v] at reply
  | ok b => cases n : o.sample.reply.randomBytes <;> simp_all [wireReply]

/-- Consume an exact reported conditional range even from an interrupted
group. Exhaustion can stop before the next dispatch with the owner already
full; this rule neither creates an opportunity for that refusal nor
requires an invented completed collector run. -/
theorem OwnerTranscript.reported_range_equation {i : Nat} {e : OwnedEntry}
    (transcript : OwnerTranscript owner s entries) (entry : entries[i]? = some e)
    (mode : e.request.mode = .conditional) (range : e.request.range = reported)
    (aggregate : e.observation.wireReply = some (.ok (true, bytes))) :
    owner.issued.toList[i]? = some e.request ∧ i ∈ owner.settled ∧
      e.request.mode = .conditional ∧ e.request.range = reported ∧
      (∃ allocation extent, e.trial.input = .allocation allocation extent) ∧
      bytes = 16 * e.request.opportunity.drawCount ∧
      e.request.opportunity.idealEquation e.trial.sample.raw := by
  have yes := Observation.positive_wire aggregate
  obtain ⟨_, _, _, _, _, _, authenticated⟩ := transcript.positiveReceipt i e entry yes.1
  obtain ⟨allocation, meaning⟩ := e.trial.positive_equation authenticated yes.1
  have correct := (e.trial.sample_matches_iff.mpr authenticated).2
  have extent := (e.request.opportunity.completed (correct ▸ yes.1)).2.2
  rw [← correct] at extent
  exact ⟨transcript.at_issue entry, transcript.positive_settled entry yes.1, mode, range,
    allocation, Option.some.inj (yes.2.symm.trans extent), meaning⟩

/-- Read back a positive conditional range through the same actual issued
slot and its byte allocation. The signed-MSM meaning is derived from the
local evaluator; no trust in the comparison lane's native bit is used. -/
theorem OwnedCollection.certified_issued_equation
    (c : OwnedCollection g width .conditional quota entries)
    (transcript : OwnerTranscript owner s entries)
    (certified : (site, randomBytes) ∈ c.localRun.certifiedExchanges) :
    ∃ i e, entries[i]? = some e ∧ owner.issued.toList[i]? = some e.request ∧ i ∈ owner.settled ∧
      e.request.opportunity.site = site ∧ e.request.range = (site.ordinal * site.width.val, site.members.length) ∧
      e.request.mode = .conditional ∧ randomBytes = 16 * e.request.opportunity.drawCount ∧
      (∃ bytes extent, e.trial.input = .allocation bytes extent) ∧
      (∃ (full : e.request.opportunity.drawCount = e.request.opportunity.members.length)
        (d : Fin e.request.opportunity.members.length → RedPallas.DecodedInputs),
        (∀ j : Fin e.request.opportunity.members.length, e.request.opportunity.members[j.val].decode = some (d j)) ∧
        signedMSM e.request.opportunity.members d (fun j => e.trial.sample.raw (Fin.cast full.symm j)) = .identity) := by
  have found := c.localRun.certified_exchange certified
  rw [← c.observed.exactExchanges, List.map_map] at found
  obtain ⟨e, inGroup, wire⟩ := List.mem_map.mp found
  obtain ⟨i, within, atI⟩ := List.mem_iff_getElem.mp (c.inOrder.subset inGroup)
  have getEntry : entries[i]? = some e := List.getElem?_eq_some_iff.mpr ⟨within, atI⟩
  have actualSite : e.request.opportunity.site = site := congrArg Prod.fst wire
  have reply : e.observation.wireReply = some (.ok (true, randomBytes)) := congrArg Prod.snd wire
  have actualRange : e.request.range = (site.ordinal * site.width.val, site.members.length) :=
    congrArg (fun c : ChunkSite => (c.ordinal * c.width.val, c.members.length)) actualSite
  obtain ⟨issue, settled, mode, range, allocation, extent, eq⟩ :=
    transcript.reported_range_equation getEntry (c.exactContext e inGroup).2.1 actualRange reply
  exact ⟨i, e, getEntry, issue, settled, actualSite, range, mode, extent, allocation,
    e.request.opportunity.idealEquation_iff_signedMSM _ |>.mp eq⟩

end Zcash.Experimental.NU8.Parallel.SpendBatch
