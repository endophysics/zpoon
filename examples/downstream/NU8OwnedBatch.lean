module

public import Zcash.Runtime.NU8SpendReadback

@[expose] public section

namespace Downstream.NU8OwnedBatch

open Zcash.Experimental.NU8.Parallel
open Zcash.Experimental.NU8.Parallel.SpendBatch hiding Group
open Zcash.Experimental.NU8.Authorization.Shielded (Action)
open Zcash.Primitives
open Zcash.Runtime.NU8SpendBatch

/-- Put an original prepared Ironwood group through the same admission
boundary as the worker, without checking its signature equations. -/
def admittedMember (m : Member) : Bool :=
  match Pallas.decodeBytes m.key.toWireBytes with
  | none => false
  | some vk => decide (vk ≠ .identity) && decide (m.signature.size = 64)

theorem admittedMember_iff (m : Member) : admittedMember m = true ↔
    m.ActionKeyAdmitted ∧ m.signature.size = 64 := by
  cases key : Pallas.decodeBytes m.key.toWireBytes <;>
    simp [admittedMember, Member.ActionKeyAdmitted, key]

structure OriginalRequest (plan : Plan) (position : Nat) where
  request : ReservedChunk
  planExact : request.opportunity.plan = plan
  selected : select plan position = some (planExact ▸ request.opportunity.group)

/-- Select the real original job at `position`; no worker roster is used
for this projection. The original-cursor/plan coverage stays with `plan`. -/
def originalRequest (plan : Plan) (position : Nat) (width : Width) (quota : Quota)
    (lane : Lane) (epoch : Nat) (canonical : ByteArray) : Option (OriginalRequest plan position) :=
  match selected : select plan position with
  | none => none
  | some g =>
    if h : 0 < g.members.length ∧ g.members.length ≤ 16 ∧ g.members.all admittedMember = true then
      have all := fun m (mem : m ∈ g.members) => (admittedMember_iff m).mp (List.all_eq_true.mp h.2.2 m mem)
      match parts : g.chunks width with
      | [] => none
      | xs :: tail =>
        let s : Opportunity := ⟨plan, g, width, [], xs, tail, parts, h.2.1, fun m mem => (all m mem).1,
          DrawHistory.empty, Nat.le_refl 0⟩
        some ⟨⟨s, .conditional, quota, lane, epoch, canonical,
          ⟨h.1, h.2.1, fun m mem => (all m mem).1, fun m mem => (all m mem).2⟩,
          fun impossible => by cases impossible⟩, rfl, by simpa only [s] using selected⟩
    else none

/-- Ask the owner for a slot. `EntryGate` is supplied by the active runtime
epoch, not by an untrusted requester. `canonical` is the runtime
serialization to be read back. -/
def beginOriginal (owner : BatchOwner session cap) (plan : Plan) (position : Nat)
    (width : Width) (quota : Quota) (lane : Lane) (epoch : Nat) (canonical : ByteArray)
    (gate : Option EntryGate) : Option (Ticket × BatchOwner session cap) :=
  owner.reserveEntered gate ((originalRequest plan position width quota lane epoch canonical).map
    OriginalRequest.request)

theorem beginOriginal_source {plan : Plan} {owner next : BatchOwner session cap}
    (source : plan.Coverage sha q)
    (issued : beginOriginal owner plan position width quota lane epoch canonical (some gate) =
      some (ticket, next)) :
    ∃ r : OriginalRequest plan position, next.issued[ticket.sequence]? = some r.request ∧
      ∃ tx, plan.owner.candidate.prepared.block.view.transactions[r.request.opportunity.group.occurrence]? =
        some (.v7 tx) := by
  cases h : originalRequest plan position width quota lane epoch canonical with
  | none => simp [beginOriginal, h, Owner.reserveEntered, Owner.refused] at issued
  | some r =>
    have ok := (Owner.entered owner next gate r.request (by simpa [beginOriginal, h] using issued)).2
    have readback := (Owner.reserved ok).2.2.2.2
    obtain ⟨tx, _, _, _, _, _, _, occurrence, _⟩ :=
      r.request.opportunity.group.v7_origin (r.planExact.symm ▸ source)
    exact ⟨r, readback, tx, by simpa only [r.planExact] using occurrence⟩

/-- The runtime owns the terminal rows, and separately authenticates the
selected Plan and its canonical request. Callers must establish that the
decoded rows came from this execution and that the compiled adapter ran
this check; neither result follows from a JSON packet or compiler seal.
`coordinates` and `law` are the separate per-opportunity entropy and
transport coupling assumptions. No callback supplies an aggregate or
individual result other than through the captured ticket row. -/
def finishOriginal (tree : OwnedSession cap) (coordinates : tree.Coordinates)
    (session : Nat) (rows : List TicketReadback) :=
  tree.readback session coordinates rows

/-- A restore cannot replace a timeout before acquisition with a timeout
after acquisition on the same retirement. Both wire rows are well formed,
bind the same request and report no result, but only one owns these bytes. -/
example (r : ReservedChunk) (session : Nat) :
    let timeout : TicketReadback :=
      ⟨0, ⟨session, r.invocation, r.requestBytes, r.lane, r.range, r.mode, r.quota, r.opportunity.width⟩, r.opportunity.members,
        none, none, .missing .timeout, .missing .timeout, .notRun⟩
    let substituted := { timeout with
      «prefix» := some r.opportunity.drawCount
      history := some ByteArray.empty
      allocation := .bytes ⟨Array.replicate (16 * r.opportunity.drawCount) 0⟩ }
    let a : OwnedAttempt := ⟨r, 0, fun _ => timeout⟩
    let next : a.World → OwnedSession 0 := fun _ => .stop
    let tree := OwnedSession.issue a next
    timeout.checkWire r.opportunity.members = true ∧ substituted.checkWire r.opportunity.members = true ∧
      (finishOriginal tree (.issue (fun _ => 0, 0) .stop) session [timeout]).isSome = true ∧
      finishOriginal tree (.issue (fun _ => 0, 0) .stop) session [substituted] = none := by
  dsimp only
  constructor
  · simp [TicketReadback.checkWire, TicketReadback.checkRoster, ReservedChunk.range, TicketReadback.checkInput]
  constructor
  · have empty := decodeLocalHistory_eq_some ByteArray.empty DrawHistory.empty rfl (funext fun i => Fin.elim0 i)
    simp [TicketReadback.checkWire, TicketReadback.checkRoster, ReservedChunk.range, TicketReadback.checkInput, empty,
      ByteArray.size, Opportunity.drawCount]
  constructor
  · apply OwnedSession.readback_single
    · simp [EntryGate.Allows]
    · rfl
    · simp [TicketReadback.check, TicketReadback.checkRoster, TicketReadback.checkInput,
        EntryGate.Allows, ReservedChunk.range]
  · apply OwnedSession.readback_rejects_substitution
    intro same
    have different := congrArg TicketReadback.allocation same
    cases different

/-- Assurance for the original Action, from the actual checked rows and
the collector they produce. Replay is a terminal issue-order view; it
does not authenticate the recorder, implement OS entropy, prove compiler
correctness, or grant publication. -/
theorem originalConditional {p : Plan} {g : SpendBatch.Group p} {a : Action} {i : Nat}
    {ledger : ClosedLedger} {s : OwnedSession ledger.cap} {path : s.Coordinates}
    {width : Width} {quota : Quota} {c : CollectionContext}
    {checked : CheckedGroup ledger s path g width quota c}
    (source : p.Coverage sha q) (selected : g.bundle.actions[i]? = some a)
    (decoded : readClosedLedger raw = .ok ledger)
    (accepted : ledger.accept s path g width quota c = some checked)
    (δnonneg : 0 ≤ δ) (μnonneg : 0 ≤ μtransport) (law : s.Law δ μtransport) :
    s.toSession.Trace (checked.back.entries.map OwnedEntry.observation) ∧ ledger.issued.length ≤ ledger.cap ∧
    (c.invocation, checked.run.certified.map (·.row.sequence)) ∈ ledger.acceptedGroups ∧
    s.probability (OwnedActionError g width quota c a) ≤
      (ledger.cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μtransport) ∧
    (¬ TranscriptBad (checked.back.entries.map OwnedEntry.observation) →
      ∃ tx, p.owner.candidate.prepared.block.view.transactions[g.occurrence]? = some (.v7 tx) ∧
        RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature) := by
  exact ClosedLedger.original_action_error_le source selected decoded accepted δnonneg μnonneg law

end Downstream.NU8OwnedBatch
