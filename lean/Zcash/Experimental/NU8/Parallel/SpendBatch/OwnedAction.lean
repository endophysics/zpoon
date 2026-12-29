module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedSession

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

open Authorization.Shielded (Action Receipt)
open Zcash.Primitives

/-- The selected original group supplies the canonical request. The epoch
is the freeze identity, not a way to identify a group by matching payloads. -/
structure CollectionContext where
  invocation : Nat
  requestBytes : ByteArray
  lane : Lane

private def CollectionContext.allows (c : CollectionContext) (mode : Mode) (quota : Quota)
    (r : ReservedChunk) : Prop :=
  r.invocation = c.invocation ∧ r.requestBytes = c.requestBytes ∧ r.lane = c.lane ∧
    r.mode = mode ∧ r.quota = quota

private instance (c : CollectionContext) (mode : Mode) (quota : Quota) (r : ReservedChunk) :
    Decidable (c.allows mode quota r) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

structure OwnedCollection (prior : DrawHistory) (chunks : List (List Member)) (entries : List OwnedEntry) where
  private mk ::
  verdict : Except Refusal (Option Nat)
  observedIndividuals : List Receipt
  certified : List OwnedEntry
  drawHistory : GroupDraws prior (entries.map OwnedEntry.observation)
  certifiedExact : ∀ e ∈ certified, e ∈ entries ∧ e.request.mode = .conditional ∧
    e.trial.sample.reply.verdict = .ok true
  accepted : verdict = .ok none → ¬ TranscriptBad (entries.map OwnedEntry.observation) →
    chunks.flatten.all Member.individual = true

private theorem prependDraws {e : OwnedEntry} (same : e.request.opportunity.prior = prior)
    (admit : Admitted e.request.opportunity.prior.values e.trial.sample.raw)
    (tail : GroupDraws (e.request.opportunity.prior.append e.trial.sample.raw admit)
      (entries.map OwnedEntry.observation)) :
    GroupDraws prior ((e :: entries).map OwnedEntry.observation) := by
  cases entries with
  | nil => exact .last same
  | cons next rest => exact .advance same admit tail

private theorem tailSafe {e : OwnedEntry} (safe : ¬ TranscriptBad ((e :: es).map OwnedEntry.observation)) :
    ¬ TranscriptBad (es.map OwnedEntry.observation) := by
  rintro ⟨o, present, bad⟩
  exact safe ⟨o, List.mem_cons_of_mem _ present, bad⟩

private def OwnedCollection.refused {e : OwnedEntry} (same : e.request.opportunity.prior = prior)
    (refusal : Refusal) (rest : List OwnedEntry) : Option (OwnedCollection prior chunks (e :: rest)) :=
  match rest with
  | [] => some ⟨.error refusal, [], [], .last same, by simp, fun impossible => by cases impossible⟩
  | _ :: _ => none

private def OwnedCollection.prependCertified {e : OwnedEntry} {xs : List Member}
    (same : e.request.opportunity.prior = prior) (members : e.request.opportunity.members = xs)
    (conditional : e.request.mode = .conditional) (yes : e.trial.sample.reply.verdict = .ok true)
    (admit : Admitted e.request.opportunity.prior.values e.trial.sample.raw)
    (tail : OwnedCollection (e.request.opportunity.prior.append e.trial.sample.raw admit) chunks entries) :
    OwnedCollection prior (xs :: chunks) (e :: entries) where
  verdict := tail.verdict
  observedIndividuals := tail.observedIndividuals
  certified := e :: tail.certified
  drawHistory := prependDraws same admit tail.drawHistory
  certifiedExact := by
    intro x found
    rcases List.mem_cons.mp found with rfl | found
    · exact ⟨List.mem_cons_self, conditional, yes⟩
    · exact ⟨List.mem_cons_of_mem _ (tail.certifiedExact x found).1, (tail.certifiedExact x found).2⟩
  accepted := by
    intro complete safe
    have head : xs.all Member.individual = true := by
      by_contra bad
      exact safe ⟨e.observation, List.mem_cons_self, yes, members ▸ bad⟩
    simpa [List.all_append, head] using tail.accepted complete (tailSafe safe)

private theorem zipReceipts (xs : List Member) :
    List.zipWith Member.receipt xs (xs.map Member.individual) = serialReceipts Member.individual xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [serialReceipts, ih]

private def OwnedCollection.prependIndividuals {e : OwnedEntry} {xs : List Member}
    (same : e.request.opportunity.prior = prior) (actual : List Bool)
    (agree : actual = xs.map Member.individual)
    (admit : Admitted e.request.opportunity.prior.values e.trial.sample.raw)
    (tail : OwnedCollection (e.request.opportunity.prior.append e.trial.sample.raw admit) chunks entries) :
    OwnedCollection prior (xs :: chunks) (e :: entries) :=
  let receipts := List.zipWith Member.receipt xs actual
  ⟨tail.verdict.map (firstRejected receipts |>.or ·), receipts ++ tail.observedIndividuals, tail.certified,
    prependDraws same admit tail.drawHistory,
    fun x found => ⟨List.mem_cons_of_mem _ (tail.certifiedExact x found).1, (tail.certifiedExact x found).2⟩, by
      intro complete safe
      cases done : tail.verdict with
      | error cause => simp [done, Except.map] at complete
      | ok failed =>
        simp only [done, Except.map, Except.ok.injEq, Option.or_eq_none_iff] at complete
        have head := (firstRejected_none Member.individual xs).mp (by
          simpa only [receipts, agree, zipReceipts] using complete.1)
        have endOk := done.trans (congrArg Except.ok complete.2)
        simpa [List.all_append, head] using tail.accepted endOk (tailSafe safe)⟩

private def collectSteps (g : Group p) (c : CollectionContext) (width : Width) (mode : Mode) (quota : Quota)
    (i remaining : Nat) (prior : DrawHistory) (chunks : List (List Member)) (entries : List OwnedEntry) :
    Option (OwnedCollection prior chunks entries) :=
  match chunks, entries with
  | [], [] => some ⟨.ok none, [], [], .stop, by simp, by simp⟩
  | xs :: chunks, e :: entries => do
    let issued := e.request.opportunity
    if context : c.allows mode quota e.request ∧ e.request.range = (i * width.val, xs.length) ∧
        issued.members = xs ∧ issued.prior = prior ∧ issued.width = width ∧
        issued.plan.owner.session = p.owner.session ∧ issued.plan.owner.generation = p.owner.generation ∧
        issued.group.position = g.position ∧ issued.group.occurrence = g.occurrence ∧
        issued.group.members = g.members ∧ issued.plan.owner.realization = p.owner.realization ∧
        issued.plan.owner.limits = p.owner.limits then
      if checked : e.row.check e.request = true then
        let trial := e.trial
        match verdict : trial.sample.reply.verdict with
        | .error cause => OwnedCollection.refused context.2.2.2.1 (.aggregate i cause.providerFailure) entries
        | .ok bit =>
          have exactReply := (TicketReadback.checked_matches checked e.latent).2
          have admit := (e.request.opportunity.completed (exactReply ▸ verdict)).1
          let history := e.request.opportunity.prior.append trial.sample.raw admit
          if positive : mode = .conditional ∧ bit = true then
            if e.row.individual = .notRun then
              let tail ← collectSteps g c width mode quota (i + 1) remaining history chunks entries
              some (tail.prependCertified context.2.2.2.1 context.2.2.1
                (context.1.2.2.2.1.trans positive.1) (verdict.trans (congrArg Except.ok positive.2)) admit)
            else none
          else if remaining < xs.length then
            if e.row.individual = .notRun then
              OwnedCollection.refused context.2.2.2.1 (.quota i xs.length remaining) entries
            else none
          else match observed : e.row.individual with
          | .notRun | .failure _ =>
            OwnedCollection.refused context.2.2.2.1 (.individuals i .transport) entries
          | .reply actual =>
            let tail ← collectSteps g c width mode quota (i + 1) (remaining - xs.length) history chunks entries
            have same : e.request.opportunity.members = xs := context.2.2.1
            some (tail.prependIndividuals context.2.2.2.1 actual
              (by simpa only [same] using TicketReadback.checked_individual checked observed) admit)
      else none
    else none
  | _, _ => none

abbrev OwnedGroupRun (g : Group p) (width : Width) (c : CollectionContext) (entries : List OwnedEntry) :=
  OwnedCollection DrawHistory.empty (g.chunks width) (entries.filter fun e => e.row.gate.epoch == c.invocation)

/-- Read the invocation's own tickets in issue order. An absent ticket at
budget exhaustion is not invented as a collector reply. Such a partial
prefix remains visible in the session readback and range theorem. -/
@[no_expose] def collect (g : Group p) (width : Width) (mode : Mode) (quota : Quota)
    (c : CollectionContext) (entries : List OwnedEntry) :
    Option (OwnedGroupRun g width c entries) :=
  if g.members.isEmpty || decide (16 < g.members.length ∨ (mode = .strict ∧ quota.val < g.members.length)) then none
  else collectSteps g c width mode quota 0 quota.val DrawHistory.empty (g.chunks width)
    (entries.filter fun e => e.row.gate.epoch == c.invocation)

/-- Work of a checked completed exchange. The actual individual vector,
when present, is counted separately from the completed aggregate. -/
def OwnedEntry.completedCharge (e : OwnedEntry) : ChunkWork Member.canDecode :=
  ⟨e.row.members, .completed (parsedCoefficientCount Member.canDecode e.row.members),
    match e.row.individual with
    | .reply actual => actual.length
    | _ => 0⟩

private theorem OwnedEntry.completedCharge_eq {e : OwnedEntry} {xs : List Member}
    (members : e.row.members = xs) (count : (match e.row.individual with
      | .reply actual => actual.length
      | _ => 0) = n) :
    e.completedCharge = ⟨xs, .completed (parsedCoefficientCount Member.canDecode xs), n⟩ := by
  subst xs n
  rfl

private theorem OwnedEntry.completed_readback {e : OwnedEntry} (checked : e.row.check e.request = true)
    (verdict : e.trial.sample.reply.verdict = .ok bit) :
    ∃ bytes, e.row.allocation = .bytes bytes ∧ e.row.aggregate = .reply e.trial.sample.reply ∧
      bytes.size = 16 * e.completedCharge.aggregate.requested := by
  have matched := TicketReadback.checked_matches checked e.latent
  have delivered := not_not.mp (not_or.mp (e.trial.sample_matches_iff.mp matched)).2
  have localVerdict : e.trial.expected.verdict = .ok bit := delivered ▸ verdict
  change (e.trial.input.execute e.trial.latent).verdict = .ok bit at localVerdict
  generalize inputEq : e.trial.input = input at localVerdict
  cases input with
  | allocation bytes extent =>
    obtain ⟨allocation, delivered⟩ := TicketReadback.allocation_readback inputEq
    exact ⟨bytes, allocation, delivered, by
      simpa only [completedCharge, AggregateWork.completed, AggregateWork.requested,
        TicketReadback.checked_members checked, Opportunity.drawCount, encodingPrefixLength,
        parsedCoefficientCount, parsedMembers] using extent.symm⟩
  | fillFailure needs =>
    simp [LocalInput.execute, Opportunity.evaluateLocal_eq_evaluate, LocalInput.operations,
      Opportunity.evaluate, needs] at localVerdict
  | lostAllocation | unavailable | timeout | cancelled | abandoned | transport =>
    simp [LocalInput.execute, Opportunity.evaluateLocal_eq_evaluate, LocalInput.operations,
      Opportunity.evaluate] at localVerdict

private structure StepsProjection {p : Parallel.Plan} (g : Group p) (width : Width)
    (mode : Mode) (i quota : Nat) {prior chunks entries} (collected : OwnedCollection prior chunks entries) where
  execution : Run g width mode i quota chunks
  accounting : execution.Accounting Member.canDecode
  individuals : execution.IndividualsMatch Member.individual
  verdictExact : execution.verdict = collected.verdict
  receiptsExact : execution.observedIndividuals = collected.observedIndividuals
  chargesExact : accounting.charges = entries.map OwnedEntry.completedCharge
  allocationExact : ∀ e ∈ entries,
    ∃ bytes, e.row.allocation = .bytes bytes ∧ e.row.aggregate = .reply e.trial.sample.reply ∧
      bytes.size = 16 * e.completedCharge.aggregate.requested
  issued : ∀ o ∈ entries.map OwnedEntry.observation, o.sample.issued = o.opportunity.site
  exchanges : (entries.map OwnedEntry.observation).map Observation.wireExchange = execution.aggregateExchanges
  admittedKeys : ∀ m ∈ chunks.flatten, m.ActionKeyAdmitted

private theorem OwnedEntry.site_eq {p : Parallel.Plan} {g : Group p} {e : OwnedEntry}
    (owner : e.request.opportunity.plan.owner = p.owner)
    (position : e.request.opportunity.group.position = g.position)
    (widthEq : e.request.opportunity.width = width) (members : e.request.opportunity.members = xs)
    (range : e.request.range = (i * width.val, xs.length)) :
    e.request.opportunity.site = g.chunkSite width i xs := by
  have ord : e.request.opportunity.before.length = i := by
    apply Nat.eq_of_mul_eq_mul_right width.property.1
    simpa only [ReservedChunk.range, widthEq] using congrArg Prod.fst range
  simp only [Opportunity.site, Group.chunkSite, Group.owned, widthEq, members, ord, owner, position]

private theorem OwnedEntry.completed_exchange {p : Parallel.Plan} {g : Group p} {e : OwnedEntry}
    (site : e.request.opportunity.site = g.chunkSite width i xs)
    (checked : e.row.check e.request = true) (verdict : e.trial.sample.reply.verdict = .ok bit) :
    e.observation.wireExchange = (g.chunkSite width i xs, some (.ok (bit, 16 * e.request.opportunity.drawCount))) := by
  have matched := TicketReadback.checked_matches checked e.latent
  have bytes := (e.request.opportunity.completed (matched.2 ▸ verdict)).2.2
  rw [← matched.2] at bytes
  change e.trial.sample.reply.randomBytes = _ at bytes
  simp only [Observation.wireExchange, Observation.wireReply, OwnedEntry.observation,
    site, verdict, bytes, Option.map_some]

private def observedAnswers (xs : List Member) (actual : List Bool) (agree : actual = xs.map Member.individual) :
    Individuals xs where
  receipts := List.zipWith Member.receipt xs actual
  exactCalls := by
    rw [agree, zipReceipts]
    induction xs with
    | nil => rfl
    | cons => simp [serialReceipts, Member.receipt]

private theorem prependAllocation {e : OwnedEntry} (checked : e.row.check e.request = true)
    (verdict : e.trial.sample.reply.verdict = .ok bit)
    (tail : ∀ x ∈ entries, ∃ bytes, x.row.allocation = .bytes bytes ∧
      x.row.aggregate = .reply x.trial.sample.reply ∧ bytes.size = 16 * x.completedCharge.aggregate.requested) :
    ∀ x ∈ e :: entries, ∃ bytes, x.row.allocation = .bytes bytes ∧
      x.row.aggregate = .reply x.trial.sample.reply ∧ bytes.size = 16 * x.completedCharge.aggregate.requested := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | later
  · exact OwnedEntry.completed_readback checked verdict
  · exact tail x later

private theorem prependIssued {e : OwnedEntry} (checked : e.row.check e.request = true)
    (tail : ∀ o ∈ entries.map OwnedEntry.observation, o.sample.issued = o.opportunity.site) :
    ∀ o ∈ (e :: entries).map OwnedEntry.observation, o.sample.issued = o.opportunity.site := by
  intro o h
  rcases List.mem_cons.mp h with rfl | later
  · exact (TicketReadback.checked_matches checked _).1
  · exact tail o later

private theorem prependKeys {e : OwnedEntry} (members : e.request.opportunity.members = xs)
    (tail : ∀ m ∈ chunks.flatten, m.ActionKeyAdmitted) :
    ∀ m ∈ (xs :: chunks).flatten, m.ActionKeyAdmitted := by
  intro m found
  rcases List.mem_append.mp found with head | later
  · have inPartition : m ∈ (e.request.opportunity.group.chunks e.request.opportunity.width).flatten := by
      rw [e.request.opportunity.exact, List.flatten_append, List.flatten_cons]
      exact List.mem_append_right _ (List.mem_append_left _ (members ▸ head))
    exact e.request.admitted.admittedKeys m (by
      simpa only [Group.chunks, partition_exact] using inPartition)
  · exact tail m later

private theorem collectedSteps_project {p : Parallel.Plan} {g : Group p} {width : Width}
    {c : CollectionContext} {mode : Mode} {quota : Quota} {i remaining : Nat}
    {prior : DrawHistory} {chunks : List (List Member)} {entries : List OwnedEntry}
    {run : OwnedCollection prior chunks entries}
    (collected : collectSteps g c width mode quota i remaining prior chunks entries = some run)
    (accepted : run.verdict = .ok none)
    (owner : ∀ e ∈ entries, e.request.opportunity.plan.owner = p.owner) :
    Nonempty (StepsProjection g width mode i remaining run) := by
  cases chunks with
  | nil =>
    cases entries with
    | nil =>
      cases collected
      exact ⟨⟨.done, .done, trivial, rfl, rfl, rfl, by simp, by simp, rfl, by simp⟩⟩
    | cons => contradiction
  | cons xs chunks =>
    cases entries with
    | nil => contradiction
    | cons e entries =>
      simp only [collectSteps] at collected
      split at collected
      · rename_i context
        obtain ⟨_, range, members, _, widthEq, _, _, position, _, _, _, _⟩ := context
        split at collected
        · rename_i checked
          split at collected
          · cases entries with
            | nil => cases collected; contradiction
            | cons => contradiction
          · rename_i bit verdict
            have matched := TicketReadback.checked_matches checked e.latent
            have admit := (e.request.opportunity.completed (matched.2 ▸ verdict)).1
            let history := e.request.opportunity.prior.append e.trial.sample.raw admit
            have site := OwnedEntry.site_eq (owner _ List.mem_cons_self) position widthEq members range
            have exchange := OwnedEntry.completed_exchange site checked verdict
            let a : Aggregate g width i xs := ⟨bit, 16 * e.request.opportunity.drawCount⟩
            have accounted := (Observation.completed_report (a := a) exchange matched).1
            have rowMembers := (TicketReadback.checked_members checked).trans members
            have ownerTail := fun x (mem : x ∈ entries) => owner x (List.mem_cons_of_mem _ mem)
            split at collected
            · rename_i positive
              split at collected
              · rename_i noIndividual
                cases next : collectSteps g c width mode quota (i + 1) remaining history chunks entries with
                | none => simp [history, next] at collected
                | some tail =>
                  simp only [history, next] at collected
                  cases collected
                  obtain ⟨seen⟩ := collectedSteps_project next accepted ownerTail
                  exact ⟨{
                    execution := .certified positive.1 ⟨a, positive.2⟩ seen.execution
                    accounting := .certified accounted seen.accounting
                    individuals := seen.individuals
                    verdictExact := seen.verdictExact
                    receiptsExact := seen.receiptsExact
                    chargesExact := by
                      simp only [Run.Accounting.charges, List.map_cons, seen.chargesExact,
                        OwnedEntry.completedCharge_eq (n := 0) rowMembers (by simp only [noIndividual])]
                    allocationExact := prependAllocation checked verdict seen.allocationExact
                    issued := prependIssued checked seen.issued
                    exchanges := by
                      simp only [List.map_cons, exchange, seen.exchanges, Run.aggregateExchanges, a]
                    admittedKeys := prependKeys members seen.admittedKeys }⟩
              · contradiction
            · rename_i notPositive
              split at collected
              · split at collected
                · cases entries with
                  | nil => cases collected; contradiction
                  | cons => contradiction
                · contradiction
              · rename_i enough
                split at collected
                · cases entries with
                  | nil => cases collected; contradiction
                  | cons => contradiction
                · cases entries with
                  | nil => cases collected; contradiction
                  | cons => contradiction
                · rename_i actual observed
                  have agree : actual = xs.map Member.individual := by
                    simpa only [members] using TicketReadback.checked_individual checked observed
                  have need : mode.needsIndividuals bit := by
                    cases mode with
                    | strict => trivial
                    | conditional =>
                      cases bit with
                      | false => rfl
                      | true => exact (notPositive ⟨rfl, rfl⟩).elim
                  cases next : collectSteps g c width mode quota (i + 1) (remaining - xs.length) history chunks entries with
                  | none => simp [history, next] at collected
                  | some tail =>
                    simp only [history, next] at collected
                    cases collected
                    have acceptedTail : tail.verdict = .ok none := by
                      cases done : tail.verdict with
                      | error => simp [OwnedCollection.prependIndividuals, done, Except.map] at accepted
                      | ok failed =>
                        simp only [OwnedCollection.prependIndividuals, done, Except.map,
                          Except.ok.injEq, Option.or_eq_none_iff] at accepted
                        rw [accepted.2]
                    obtain ⟨seen⟩ := collectedSteps_project next acceptedTail ownerTail
                    exact ⟨{
                      execution := .individual a need (Nat.le_of_not_gt enough) (observedAnswers xs actual agree) seen.execution
                      accounting := .individual accounted seen.accounting
                      individuals := ⟨by
                        change List.zipWith Member.receipt xs actual = serialReceipts Member.individual xs
                        rw [agree, zipReceipts], seen.individuals⟩
                      verdictExact := by simp only [Run.verdict, OwnedCollection.prependIndividuals,
                        observedAnswers, seen.verdictExact]
                      receiptsExact := by simp only [Run.observedIndividuals, OwnedCollection.prependIndividuals,
                        observedAnswers, seen.receiptsExact]
                      chargesExact := by
                        simp only [Run.Accounting.charges, List.map_cons, seen.chargesExact,
                          OwnedEntry.completedCharge_eq (n := xs.length) rowMembers (by
                            simp only [observed, agree, List.length_map])]
                      allocationExact := prependAllocation checked verdict seen.allocationExact
                      issued := prependIssued checked seen.issued
                      exchanges := by
                        simp only [List.map_cons, exchange, seen.exchanges, Run.aggregateExchanges, a]
                      admittedKeys := prependKeys members seen.admittedKeys }⟩
        · contradiction
      · contradiction
termination_by chunks.length

/-- A successful collector result is the existing execution on the same
source group and exact exchanges. The accounting follows the returned
individual vectors and the aggregate reports, not a second run. -/
structure OwnedGroupRun.Projection {p : Parallel.Plan} {g : Group p} {width : Width}
    {c : CollectionContext} {entries : List OwnedEntry} (run : OwnedGroupRun g width c entries)
    {mode : Mode} {quota : Quota} where
  execution : Execution g width mode quota
  observed : execution.Observed
    ((entries.filter fun e => e.row.gate.epoch == c.invocation).map OwnedEntry.observation)
  individuals : execution.IndividualsMatch Member.individual
  accounting : execution.Accounting Member.canDecode
  accepted : execution.verdict = .ok none
  receiptsExact : execution.observedIndividuals = run.observedIndividuals
  chargesExact : accounting.charges =
    (entries.filter fun e => e.row.gate.epoch == c.invocation).map OwnedEntry.completedCharge
  allocationExact : ∀ e ∈ entries.filter (fun e => e.row.gate.epoch == c.invocation),
    ∃ bytes, e.row.allocation = .bytes bytes ∧ e.row.aggregate = .reply e.trial.sample.reply ∧
      bytes.size = 16 * e.completedCharge.aggregate.requested

/-- The executable checks compare roster, scope coordinates, realization and
limits. Structural owner equality additionally attributes the backing
candidate; matching bytes or operational coordinates does not imply it. -/
theorem OwnedGroupRun.project {p : Parallel.Plan} {g : Group p} {width : Width}
    {c : CollectionContext} {entries : List OwnedEntry} {mode : Mode} {quota : Quota}
    {run : OwnedGroupRun g width c entries} (collected : collect g width mode quota c entries = some run)
    (accepted : run.verdict = .ok none)
    (owner : ∀ e ∈ entries.filter (fun e => e.row.gate.epoch == c.invocation),
      e.request.opportunity.plan.owner = p.owner) :
    Nonempty (run.Projection (mode := mode) (quota := quota)) := by
  unfold collect at collected
  split at collected
  · contradiction
  · rename_i preflight
    have checks := Bool.or_eq_false_iff.mp (Bool.eq_false_of_not_eq_true preflight)
    have within := not_or.mp (of_decide_eq_false checks.2)
    obtain ⟨seen⟩ := collectedSteps_project collected accepted owner
    exact ⟨⟨seen.execution, {
      nonempty := List.length_pos_iff.mpr (List.isEmpty_eq_false_iff.mp checks.1)
      withinWorker := Nat.le_of_not_gt within.1
      admittedKeys := by simpa only [Group.chunks, partition_exact] using seen.admittedKeys
      preflight := fun strict => Nat.le_of_not_gt fun short => within.2 ⟨strict, short⟩
      issued := seen.issued
      exactExchanges := seen.exchanges
      drawHistory := run.drawHistory }, seen.individuals, seen.accounting,
      seen.verdictExact.trans accepted, seen.receiptsExact, seen.chargesExact, seen.allocationExact⟩⟩

/-- An accepted projected execution for a contiguous invocation belongs to
the existing original-Action event if that Action is invalid. -/
theorem OwnedGroupRun.Projection.actionError {p : Parallel.Plan} {g : Group p} {width : Width}
    {c : CollectionContext} {entries : List OwnedEntry} {quota : Quota}
    {run : OwnedGroupRun g width c entries} (projection : run.Projection (mode := .conditional) (quota := quota))
    {before after : List OwnedEntry}
    (contiguous : entries = before ++ entries.filter (fun e => e.row.gate.epoch == c.invocation) ++ after)
    {a : Action} (invalid : ¬ RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature) :
    ActionError g width quota a (entries.map OwnedEntry.observation) :=
  ⟨projection.execution, _, before.map OwnedEntry.observation, after.map OwnedEntry.observation,
    by simpa only [List.map_append] using congrArg (List.map OwnedEntry.observation) contiguous,
    projection.observed, projection.accepted, projection.individuals, invalid⟩

private theorem collected_original_action {p : Parallel.Plan} {g : Group p} {i : Nat} {a : Action}
    {entries : List OwnedEntry} {c : CollectionContext} {width : Width}
    (source : p.Coverage sha q) (selected : g.bundle.actions[i]? = some a)
    (run : OwnedGroupRun g width c entries)
    (accepted : run.verdict = .ok none) (safe : ¬ TranscriptBad (entries.map OwnedEntry.observation)) :
    ∃ tx, p.owner.candidate.prepared.block.view.transactions[g.occurrence]? = some (.v7 tx) ∧
      RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature := by
  have passed : g.members.all Member.individual = true := by
    rw [← partition_exact width g.members]
    apply run.accepted accepted
    rintro ⟨o, present, bad⟩
    obtain ⟨e, inFilter, rfl⟩ := List.mem_map.mp present
    exact safe ⟨e.observation, List.mem_map_of_mem (List.mem_filter.mp inFilter).1, bad⟩
  have atMember : g.members[i]? = some (Member.ofAction i a) := by simp [g.member_at, selected]
  obtain ⟨tx, _, _, _, _, _, _, original, _⟩ := g.v7_origin source
  exact ⟨tx, original, g.valid_action selected atMember ((Member.individual_eq_true_iff _).mp
    (List.all_eq_true.mp passed _ (List.mem_of_getElem? atMember)))⟩

/-- The actual, checked conditional collector is the acceptance event (not
an independently selected execution or a posterior probability). -/
def OwnedActionError {p : Parallel.Plan} (g : Group p) (width : Width) (quota : Quota)
    (c : CollectionContext) (a : Action) (entries : List OwnedEntry) : Prop :=
  ∃ run, collect g width .conditional quota c entries = some run ∧ run.verdict = .ok none ∧
    ¬ RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature

open scoped BigOperators

noncomputable def OwnedSession.probability : OwnedSession cap → (List OwnedEntry → Prop) → ℚ
  | .stop, event => eventIndicator (event [])
  | .issue a next, event => 𝔼 w, (next w).probability fun rest => event (a.entry w :: rest)

private theorem OwnedSession.probability_projection (s : OwnedSession cap) (event : List Observation → Prop) :
    s.probability (fun entries => event (entries.map OwnedEntry.observation)) = s.toSession.probability event := by
  induction s generalizing event with
  | stop => rfl
  | issue a next ih =>
    simp only [probability, toSession, Session.probability]
    exact congrArg (fun f : a.World → ℚ => 𝔼 w, f w)
      (funext fun w => ih w (fun rest => event (a.coupled.observation w :: rest)))

private theorem OwnedSession.probability_mono (s : OwnedSession cap) {event other : List OwnedEntry → Prop}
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

/-- The public guarantee consumes the successful readback of the supplied
terminal ledger and the verdict of its executable collector. Source
coverage and the entropy/transport coupling law remain separate premises. -/
theorem OwnedSession.original_action_error_le {p : Parallel.Plan} {g : Group p} {i : Nat}
    {s : OwnedSession cap} {a : Action} {c : CollectionContext} {width : Width} {quota : Quota}
    {coordinates : s.Coordinates} {readback : s.Replay (Owner.start ReservedChunk session cap) rows}
    {run : OwnedGroupRun g width c readback.entries}
    (source : p.Coverage sha q) (selected : g.bundle.actions[i]? = some a)
    (replayed : s.readback session coordinates rows = some readback)
    (collected : collect g width .conditional quota c readback.entries = some run)
    (δnonneg : 0 ≤ δ) (μnonneg : 0 ≤ μtransport) (law : s.Law δ μtransport) :
    (s.readback session coordinates rows = some readback ∧
      collect g width .conditional quota c readback.entries = some run ∧
      s.toSession.Trace (readback.entries.map OwnedEntry.observation) ∧ rows.length ≤ cap ∧
      (run.verdict = .ok none → ¬ TranscriptBad (readback.entries.map OwnedEntry.observation) →
        ∃ tx, p.owner.candidate.prepared.block.view.transactions[g.occurrence]? = some (.v7 tx) ∧
          RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature)) ∧
    s.probability (OwnedActionError g width quota c a) ≤
      (cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μtransport) := by
  refine ⟨⟨replayed, collected, readback.trace, readback.length_le, ?_⟩, ?_⟩
  · exact collected_original_action (c := c) source selected run
  · refine (s.probability_mono (other := fun entries => TranscriptBad (entries.map OwnedEntry.observation)) ?_).trans ?_
    · intro entries h
      obtain ⟨run', _, success, invalid⟩ := h
      by_contra safe
      obtain ⟨_, _, valid⟩ := collected_original_action (c := c) source selected run' success safe
      exact invalid valid
    · rw [s.probability_projection]
      exact s.toSession.false_accept_le δnonneg μnonneg law

/-- Identify a certified collector range by its original ticket, not by
matching two aggregate Booleans or two equal chunk payloads. -/
theorem OwnedSession.Replay.certified_at_ticket {p : Parallel.Plan} {g : Group p}
    {s : OwnedSession cap} (readback : s.Replay (Owner.start ReservedChunk session cap) rows)
    {width : Width} {c : CollectionContext} {run : OwnedGroupRun g width c readback.entries}
    {e : OwnedEntry} (reported : e ∈ run.certified) :
    readback.entries[e.row.sequence]? = some e ∧ e.request.mode = .conditional ∧
      e.trial.sample.reply.verdict = .ok true := by
  obtain ⟨selected, conditional, verdict⟩ := run.certifiedExact e reported
  obtain ⟨i, within, found⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp selected).1
  have entry := List.getElem?_eq_some_iff.mpr ⟨within, found⟩
  exact ⟨(readback.sequence_eq entry).symm ▸ entry, conditional, verdict⟩

/-- A positive delivered for this exact row proves the equation even if a
later chunk was refused or the invocation was interrupted. -/
theorem OwnedSession.Replay.reported_range_equation {s : OwnedSession cap} {i : Nat} {e : OwnedEntry}
    (readback : s.Replay (Owner.start ReservedChunk session cap) rows)
    (entry : readback.entries[i]? = some e) (positive : e.trial.sample.reply.verdict = .ok true) :
    rows[i]? = some e.row ∧ readback.owner.issued.toList[i]? = some e.request ∧
      e.row.sequence = i ∧ i ∈ readback.owner.settled ∧ e.row.gate.Allows session e.request ∧
      e.row.aggregate = .reply ⟨.ok true, some (16 * e.request.opportunity.drawCount)⟩ ∧
      (∃ allocation extent, e.row.allocation = .bytes allocation ∧ e.trial.input = .allocation allocation extent) ∧
      ∃ (full : e.request.opportunity.drawCount = e.request.opportunity.members.length)
        (d : Fin e.request.opportunity.members.length → RedPallas.DecodedInputs),
        (∀ j : Fin e.request.opportunity.members.length, e.request.opportunity.members[j.val].decode = some (d j)) ∧
        signedMSM e.request.opportunity.members d (fun j => e.trial.sample.raw (Fin.cast full.symm j)) = .identity := by
  have present := List.mem_of_getElem? entry
  have exactTrial : e.trial.sample.Matches := TicketReadback.checked_matches (readback.checked e present) e.latent
  obtain ⟨⟨bytes, extent, used⟩, equation⟩ :=
    e.trial.positive_equation (e.trial.sample_matches_iff.mp exactTrial) positive
  obtain ⟨captured, delivered⟩ := TicketReadback.allocation_readback used
  have logical := (e.request.opportunity.completed (exactTrial.2 ▸ positive)).2.2
  rw [← exactTrial.2] at logical
  have reply : e.trial.sample.reply = ⟨.ok true, some (16 * e.request.opportunity.drawCount)⟩ := by
    cases fields : e.trial.sample.reply with
    | mk verdict amount =>
      rw [fields] at positive logical
      change verdict = .ok true at positive
      change amount = some (16 * e.request.opportunity.drawCount) at logical
      cases positive
      cases logical
      rfl
  have sequence := readback.sequence_eq entry
  exact ⟨by simp [← readback.rowsExact, entry], readback.at_issue entry, sequence,
    sequence ▸ readback.settled e present, readback.gates e present,
    delivered.trans (congrArg AggregateReadback.reply reply),
    ⟨bytes, extent, captured, used⟩, (e.request.opportunity.idealEquation_iff_signedMSM _).mp equation⟩

end Zcash.Experimental.NU8.Parallel.SpendBatch
