import Zcash.Validator.Historical.SessionAlternativesCore

namespace Zcash.Validator.Historical.Proofs.Session

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical
open LocalHistory WorkerReplay WorkerPublication

local macro "historical%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId)
local macro "facade%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical.FacadeSession 0) ++
    `Zcash.Validator.Historical.Proofs ++ n.getId)

/-- A saved slot was issued at coordinates no later than the current book.
If both coordinates are still current, it is the book's actual election.
An empty slot does not imply a failed election. -/
def ElectionDomain (i : Index) : Prop :=
  ∀ key, i.run.saved = some key →
    key.generation ≤ i.generation ∧ key.revision ≤ i.revision ∧
    (key.generation = i.generation → key.revision = i.revision →
      ∃ winner, Selection.nominate i.book = .ok winner ∧ key = Selection.ticket i.book winner)

/-- Public ticket measurements are bound to their issued book and rank.
This does not require the ticket to belong to this owner or invocation. -/
def TicketDomain (h : Handle) (i : Index) (token : Ticket) : Prop :=
  (historical% Ticket.key) token = (historical% Handle.key) h →
  (historical% Ticket.nomination) token = i.nomination →
  (historical% Ticket.generation) token = i.generation →
  (historical% Ticket.revision) token = i.revision →
  ∀ winner, Selection.nominate i.book = .ok winner → token.rank = winner.rank →
    token.commonHeight = Selection.cut i.book.current.active winner.path ∧
      token.required = (Selection.replacement i.book winner).length

/-- The actual `nominate` result certifies both pure domains for install on
the returned index. These proofs do not need another comparison or IO. -/
theorem electionDomain_of_nomination {h i token winner} (issued : NominatedAt h i token winner) :
    ElectionDomain i := by
  intro key found
  have eq := Option.some.inj (found.symm.trans issued.saved)
  subst key
  exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ => ⟨winner,issued.chosen,rfl⟩⟩

theorem ticketDomain_of_nomination {h i token winner} (issued : NominatedAt h i token winner) :
    TicketDomain h i token := by
  intro _ _ _ _ other chosen _
  cases Except.ok.inj (issued.chosen.symm.trans chosen)
  exact ⟨issued.cut,issued.suffix⟩

theorem ticketDomain_of_retired {h old i j token winner}
    (issued : NominatedAt old i token winner)
    (retired : SeparateOwners h old ∨ i.generation ≠ j.generation ∨ i.revision ≠ j.revision ∨
      i.nomination ≠ j.nomination) : TicketDomain h j token := by
  intro own invocation generation revision
  exact (retired.elim (fun apart => apart (own.symm.trans issued.owner))
    (fun coordinates => coordinates.elim (fun bad => bad (issued.generation.symm.trans generation))
      (fun moved => moved.elim (fun bad => bad (issued.revision.symm.trans revision))
        (fun bad => bad (issued.invocation.symm.trans invocation))))).elim

theorem electionDomain_of_empty {i : Index} (empty : i.run.saved = none) : ElectionDomain i := by
  intro key found
  rw [empty] at found
  cases found

theorem electionDomain_of_unchanged_book {i j : Index} (domain : ElectionDomain i)
    (book : j.book = i.book) (saved : j.run.saved = i.run.saved) : ElectionDomain j := by
  intro key found
  have previous := domain key (saved.symm.trans found)
  simpa only [Index.generation,Index.revision,book] using previous

/-- After a strictly advancing coordinate, a carried-over slot is stale
even if it was already stale before the operation. -/
theorem electionDomain_of_retired_slot {i j : Index}
    (domain : ElectionDomain i) (saved : j.run.saved = i.run.saved)
    (generation : i.generation ≤ j.generation) (revision : i.revision ≤ j.revision)
    (moved : i.generation < j.generation ∨ i.revision < j.revision) : ElectionDomain j := by
  intro key hit
  obtain ⟨gen,rev,_⟩ := domain key (saved.symm.trans hit)
  refine ⟨gen.trans generation,rev.trans revision,fun currentGen currentRev => ?_⟩
  rcases moved with advanced | advanced
  · exact (Nat.ne_of_lt (Nat.lt_of_le_of_lt gen advanced) currentGen).elim
  · exact (Nat.ne_of_lt (Nat.lt_of_le_of_lt rev advanced) currentRev).elim

private theorem nomination_of_coordinates {h i token}
    (slot : ElectionDomain i) (issued : TicketDomain h i token)
    (accepted : InstallCoordinates h i token) : ∃ winner, NominatedAt h i token winner := by
  obtain ⟨key,saved,owner,invocation,gen,rev,rank,currentGen,currentRev⟩ := accepted
  obtain ⟨winner,chosen,rfl⟩ := (slot key saved).2.2 currentGen currentRev
  have generation := gen.trans currentGen
  have revision := rev.trans currentRev
  have rankEq : token.rank = winner.rank := rank
  obtain ⟨cut,length⟩ := issued owner invocation generation revision winner chosen rankEq
  exact ⟨winner,(facade% NominatedAt.mk) chosen saved owner invocation generation revision rankEq cut length⟩

/-- At most one first private-attempt device failure in this sequential
model. Earlier occurrences have adequate source-measured service. The
separate final-append setting is still meaningful for an earlier quota
stop; a first attempt append failure never reaches a final append. -/
inductive ReplayFault where
  | none
  | attempt (ordinal : Nat)
  | allocator (ordinal : Nat) (problem : ReplayAllocatorFailure) (writes : InterruptionWrites)

private def ReplayFault.deniesAttempt (fault : ReplayFault) (ordinal : Nat) : Bool :=
  match fault with
  | .attempt n => n == ordinal
  | _ => false

/-- Dispatch index and metering derived from the exact replacement length,
the caller's budget, and the device fault schedule. Only the constructor
for a full replay can request successful final installation. -/
inductive ReplayPlan (length : Nat) (budget : Option Nat) where
  | interrupted (mode : InterruptionCase) (budget_eq : mode.budget = budget)
      (short : mode.ordinal < length) (allowed : mode.hasAllowance)
  | complete (adequate : length ≤ budget.getD length) (decisionSaved : Bool)

private def quotaOrReplay (length : Nat) (budget : Option Nat) (fault : ReplayFault) (saved : Bool) :
    ReplayPlan length budget :=
  match budget with
  | none => .complete (Nat.le_refl _) saved
  | some n =>
    if short : n < length then
      if fault.deniesAttempt n then .interrupted (.quotaRowDenied n) rfl short trivial
      else if saved then .interrupted (.ordinary (.quota n)) rfl short trivial
      else .interrupted (.quotaDecisionDenied n) rfl short trivial
    else .complete (Nat.le_of_not_gt short) saved

private theorem checkedRowAllowed {n : Nat} {budget : Option Nat} {length : Nat}
    (room : n < budget.getD length) : (InterruptionCase.checkedRowDenied n budget).hasAllowance := by
  cases budget with
  | none => trivial
  | some q => exact room

private theorem allocatorAllowed {n : Nat} {budget : Option Nat} {length : Nat}
    {problem : ReplayAllocatorFailure} {writes : InterruptionWrites}
    (room : n < budget.getD length) : (InterruptionCase.treeAllocator n budget problem writes).hasAllowance := by
  cases budget with
  | none => trivial
  | some q => exact room

/-- The same budget is passed to the public call in every branch, including
an attempt-row failure with an explicit positive allowance. -/
def replayPlan (length : Nat) (budget : Option Nat) (fault : ReplayFault) (saved : Bool) :
    ReplayPlan length budget :=
  match fault with
  | .none => quotaOrReplay length budget fault saved
  | .attempt n =>
    if short : n < length then
      if room : n < budget.getD length then .interrupted (.checkedRowDenied n budget) rfl short (checkedRowAllowed room)
      else quotaOrReplay length budget fault saved
    else quotaOrReplay length budget fault saved
  | .allocator n failure writes =>
    if short : n < length then
      if room : n < budget.getD length then
        .interrupted (.treeAllocator n budget failure writes) rfl short (allocatorAllowed room)
      else quotaOrReplay length budget fault saved
    else quotaOrReplay length budget fault saved

/-- At the allowance boundary an attempt-append failure masks quota,
even if the final-decision device would have acknowledged its write. -/
theorem replayPlan_quota_row_denied {length n : Nat} (short : n < length) (saved : Bool) :
    replayPlan length (some n) (.attempt n) saved =
      .interrupted (.quotaRowDenied n) rfl short trivial := by
  simp [replayPlan,quotaOrReplay,ReplayFault.deniesAttempt,short]

/-- With healthy writes, the very same short allowance yields its quota
alternative, not a successful replay or a storage refusal. -/
theorem replayPlan_quota {length n : Nat} (short : n < length) :
    replayPlan length (some n) .none true = .interrupted (.ordinary (.quota n)) rfl short trivial := by
  simp [replayPlan,quotaOrReplay,ReplayFault.deniesAttempt,short]

/-- The selected sequence of primitive replay and storage operations. -/
def ReplayServices (memory : Memory) (s : World) (sdk : Deployment) (root : State)
    (h : Handle) (i : Index) (winner : Selection.Tip) (budget : Option Nat)
    (history : Registry sdk root i) (chosen : Selection.nominate i.book = .ok winner) :
    ReplayPlan (Selection.replacement i.book winner).length budget → Prop
  | .interrupted mode .. => ReachedInterruptionHost memory s sdk root h i winner mode history chosen
  | .complete _ true => PublishHost memory s sdk root h i winner history chosen
  | .complete _ false => PublishDeniedHost memory s sdk root h i winner history chosen

/-- Device behavior and reached infrastructure for the nominal replay
itinerary. Physically failed append, exhausted budget, and tree allocator
failure are distinguished before selecting the public proof alternative.
All `services` alternatives describe only provider/storage primitives, not
an equation for the requested public action or a proposed postcondition. -/
structure PublishMedia (memory : Memory) (s : World) (sdk : Deployment) (root : State)
    (h : Handle) (i : Index) (winner : Selection.Tip) (budget : Option Nat) where
  fault : ReplayFault
  decisionSaved : Bool
  services : ∀ (history : Registry sdk root i) (chosen : Selection.nominate i.book = .ok winner),
    ReplayServices memory s sdk root h i winner budget history chosen
      (replayPlan (Selection.replacement i.book winner).length budget fault decisionSaved)
  finish : Finalize memory s h i (.publish (Selection.ticket i.book winner) budget)

/-- A mismatched or empty saved slot rejects before reporting. Only after
the coordinates agree do the ticket measurements and replay services matter. -/
def InstallServices (memory : Memory) (s : World) (sdk : Deployment) (root : State)
    (h : Handle) (i : Index) (ticket : Ticket) (budget : Option Nat) : Prop :=
  InstallCoordinates h i ticket →
    TicketDomain h i ticket ∧
      ∀ winner, NominatedAt h i ticket winner →
        Nonempty (PublishMedia memory s sdk root h i winner budget)

theorem InstallServices.of_ticket {memory s sdk root h i ticket budget}
    (issued : TicketDomain h i ticket)
    (publishes : ∀ winner, NominatedAt h i ticket winner →
      Nonempty (PublishMedia memory s sdk root h i winner budget)) :
    InstallServices memory s sdk root h i ticket budget :=
  fun _ => ⟨issued,publishes⟩

theorem InstallServices.stale {memory s sdk root h i ticket budget}
    (stale : ¬ InstallCoordinates h i ticket) : InstallServices memory s sdk root h i ticket budget :=
  fun coords => (stale coords).elim

theorem InstallServices.no_saved_ticket {memory s sdk root h i ticket budget}
    (empty : i.run.saved = none) : InstallServices memory s sdk root h i ticket budget :=
  .stale (by rintro ⟨key,saved,_⟩; rw [empty] at saved; cases saved)

/-- Sufficient surplus changes neither the reporting context nor the
sealed execution. The successful supply theorem uses the default allowance
as its representative; the external service is for the explicit call. -/
private theorem finalize_sufficient_budget {memory s sdk root h i winner} {n : Nat}
    (registry : Registry sdk root i) (chosen : Selection.nominate i.book = .ok winner)
    (room : (Selection.replacement i.book winner).length ≤ n)
    (actual : Finalize memory s h i (.publish (Selection.ticket i.book winner) (some n))) :
    Finalize memory s h i (publicationCommand i winner) := by
  intro live start spool failed ctx t locked started result u ran
  have best := Selection.choose_best (work := Selection.score) (rank := Selection.Tip.rank)
    (xs := Selection.eligible i.book) (Selection.nomination chosen).1
  have known := (Selection.eligible_iff.mp best.1).1
  have unique : ∀ a ∈ i.book.tips, a.rank = winner.rank → a = winner :=
    fun a mem same => registry.unique a mem winner known same
  let key := Selection.ticket i.book winner
  have execute : TypedSelection.execute i.provider ctx spool failed i.run (.publish key (some n)) =
      TypedSelection.execute i.provider ctx spool failed i.run (publicationCommand i winner) := by
    change TypedSelection.execute i.provider ctx spool failed i.run (.publish key (some n)) =
      TypedSelection.execute i.provider ctx spool failed i.run (.publish key none)
    rw [TypedSelection.execute_publish,TypedSelection.execute_publish,
      publishAllowance_default (book := i.book) unique chosen,
      SelectionProbe.publishAllowance,chooseRetained_budget_eq chosen room]
  apply actual start spool failed ctx t ⟨locked.reached,locked.held,locked.selected⟩
    ⟨started.allocated⟩ result u
  unfold TypedSelection.runSealed at ran ⊢
  rw [execute]
  exact ran

set_option maxHeartbeats 800000 in
theorem install_supply {memory sdk s root h i ticket budget}
    (live : LiveAt memory sdk root h i s)
    (slot : ElectionDomain i) (host : InstallServices memory s sdk root h i ticket budget) :
    HasSupply memory sdk s (.live root h i) (install h ticket budget) := by
  classical
  by_cases coords : InstallCoordinates h i ticket
  · obtain ⟨issued,publishes⟩ := host coords
    obtain ⟨winner,nomination⟩ := nomination_of_coordinates slot issued coords
    obtain ⟨media⟩ := publishes winner nomination
    cases plan : replayPlan (Selection.replacement i.book winner).length budget media.fault media.decisionSaved with
    | interrupted mode same short allowed =>
      have services : ∀ registry, ReachedInterruptionHost memory s sdk root h i winner mode registry nomination.chosen := by
        intro registry
        simpa only [plan,ReplayServices] using media.services registry nomination.chosen
      have finish : Finalize memory s h i (reachedInterruptionCommand i winner mode) := by
        change Finalize memory s h i (.publish (Selection.ticket i.book winner) mode.budget)
        rw [same]
        exact media.finish
      rw [← same]
      exact ⟨_,.install_reached_interruption nomination short allowed services finish⟩
    | complete adequate saved =>
      have room : ticket.required ≤ budget.getD ticket.required := nomination.suffix.symm ▸ adequate
      cases saved with
      | false =>
        exact ⟨_,.install_decision_denied_with_allowance nomination room
          (fun registry => by simpa only [plan,ReplayServices] using media.services registry nomination.chosen)
          media.finish⟩
      | true =>
        have services : ∀ registry, PublishHost memory s sdk root h i winner registry nomination.chosen :=
          fun registry => by simpa only [plan,ReplayServices] using media.services registry nomination.chosen
        cases budget with
        | none => exact ⟨_,.install_complete nomination services media.finish⟩
        | some n => exact ⟨_,.install_sufficient_allowance nomination room services
            (finalize_sufficient_budget live.registry nomination.chosen adequate media.finish)⟩
  · exact ⟨_,.install_guard coords⟩

end Zcash.Validator.Historical.Proofs.Session
