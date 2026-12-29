module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedAction

@[expose] public section

namespace Downstream.NU8OwnedBatch

open Zcash.Experimental.NU8.Parallel
open Zcash.Experimental.NU8.Parallel.SpendBatch hiding Group
open Zcash.Experimental.NU8.Authorization.Shielded (Action)
open Zcash.Primitives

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

/-- The embedding's source adapter supplies the allocation or a terminal
failure, never a caller's aggregate bit. The owner returns the exact frozen
request for this ticket and retires it before any result is reported. This
pure client is not an OS entropy implementation. -/
def finishOriginal (owner : BatchOwner session cap) (ticket : Ticket)
    (source : (r : ReservedChunk) → LocalInput r.opportunity) : Option (OwnedEntry × BatchOwner session cap) := do
  let (r, updated) ← owner.retire ticket
  return (⟨r, ⟨source r, fun _ => 0, .local⟩⟩, updated)

theorem finishOriginal_exact {owner next : BatchOwner session cap} {source}
    (done : finishOriginal owner ticket source = some (entry, next)) :
    owner.retire ticket = some (entry.request, next) ∧ entry.trial.sample.Matches := by
  cases retired : owner.retire ticket with
  | none => simp [finishOriginal, retired] at done
  | some out =>
    obtain ⟨r, after⟩ := out
    simp [finishOriginal, retired] at done
    obtain ⟨rfl, rfl⟩ := done
    exact ⟨rfl, LocalTrial.local_exact (source r) _⟩

/-- Explicit byte execution for a scoped experiment. `none` on a wrong
allocation extent is an adapter refusal, not a signature failure. -/
def evaluateIssued (r : ReservedChunk) (allocation : ByteArray) : Option SamplerReply :=
  r.opportunity.evaluateLocalBytes allocation ⟨.available, .exact⟩

theorem evaluateIssued_equation (r : ReservedChunk) (allocation : ByteArray)
    (extent : 16 * r.opportunity.drawCount = allocation.size)
    (yes : evaluateIssued r allocation = some ⟨.ok true, some allocation.size⟩) :
    r.opportunity.idealEquation (r.opportunity.rawOfAllocation allocation extent) := by
  unfold evaluateIssued at yes
  rw [Opportunity.evaluateLocalBytes_matches _ _ extent] at yes
  exact ((r.opportunity.completed (congrArg SamplerReply.verdict (Option.some.inj yes))).2.1).mpr rfl

/-- Assurance for the very same selected Action whose range was certified:
source occurrence, complete local acceptance outside the declared bad
event, issued signed-MSM meaning, and the unconditional session bound are
all separate conclusions. There is intentionally no publication result. -/
theorem originalConditional {p : Plan} {g : SpendBatch.Group p} {a : Action} {i : Nat}
    {owner : BatchOwner session cap} {tree : OwnedSession cap}
    (source : p.Coverage sha q) (selected : g.bundle.actions[i]? = some a)
    (collection : OwnedCollection g width .conditional quota entries)
    (ledger : OwnerTranscript owner tree entries)
    (memberOfRange : Member.ofAction i a ∈ site.members)
    (range : (site, bytes) ∈ collection.localRun.certifiedExchanges)
    (accepted : collection.localRun.verdict = .ok none)
    (δnonneg : 0 ≤ δ) (μnonneg : 0 ≤ μtransport) (law : tree.Law δ μtransport) :
    tree.toSession.Trace (entries.map OwnedEntry.observation) ∧ entries.length ≤ cap ∧
    tree.probability (OwnedActionError g width quota a) ≤
      (cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μtransport) ∧
    (∃ j entry, entries[j]? = some entry ∧ owner.issued.toList[j]? = some entry.request ∧
      j ∈ owner.settled ∧ Member.ofAction i a ∈ entry.request.opportunity.members ∧
      entry.request.range = (site.ordinal * site.width.val, site.members.length) ∧
      (∃ allocation extent, entry.trial.input = .allocation allocation extent) ∧
      ∃ (full : entry.request.opportunity.drawCount = entry.request.opportunity.members.length)
        (d : Fin entry.request.opportunity.members.length → RedPallas.DecodedInputs),
        (∀ k : Fin entry.request.opportunity.members.length,
          entry.request.opportunity.members[k.val].decode = some (d k)) ∧
        signedMSM entry.request.opportunity.members d
          (fun k => entry.trial.sample.raw (Fin.cast full.symm k)) = .identity) ∧
    (¬ TranscriptBad (entries.map OwnedEntry.observation) →
      ∃ tx, p.owner.candidate.prepared.block.view.transactions[g.occurrence]? = some (.v7 tx) ∧
        RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature) := by
  obtain ⟨seen, budget⟩ := ledger.embed
  refine ⟨seen, budget, tree.original_action_error_le source selected δnonneg μnonneg law, ?_, ?_⟩
  · obtain ⟨j, entry, recorded, issue, settled, owningSite, actualRange, _, _, allocation, msm⟩ :=
      collection.certified_issued_equation ledger range
    have members : entry.request.opportunity.members = site.members := congrArg ChunkSite.members owningSite
    exact ⟨j, entry, recorded, issue, settled, members ▸ memberOfRange, actualRange, allocation, msm⟩
  · exact collection.accepted_original_action source selected accepted

end Downstream.NU8OwnedBatch
