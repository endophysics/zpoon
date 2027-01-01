module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchOwner
import all Zcash.Runtime.NU8BatchOwnerProofs
import all Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedLedger
public import Zcash.Runtime.NU8BatchOwnerProofs
public import Zcash.Runtime.NU8CapacityIO

public section
namespace Zcash.Runtime.NU8BatchOwner
open Zcash.Experimental.NU8 Parallel.SpendBatch Acceptance NU8Capacity

/-- The selected token is current and settled at this position. These are
synchronization facts, not a result of any authorization call. -/
def Idle {h : Handle} (lock : LockModel h) (t : Token p) (mode : Mode) (s : World) : Prop :=
  (lock.state s).mode = some mode ∧
  ∃ l, (lock.state s).live = some l ∧ l.key = t.key ∧ l.busy = false ∧ l.pending = none

/-- Availability for the selected token's mutex and entropy source. A
linearized callback runs against the same projected state, with no competing
owner mutation until its write. Entropy is supplied at the real outstanding
ticket and must pass screening against that group's reached draw history.
Neither service supplies a signature, an equation verdict or an owner return. -/
structure LocalOperations (live : World → Prop) {h : Handle} (lock : LockModel h) (t : Token p) where
  private mutex : ∀ {α : Type} (refused : α) (step : State h.session h.cap → Live → Update h.session h.cap α),
    (∀ (st : State h.session h.cap) (current : Live),
      st.live = some current → st.Step ((step st current).2.getD st)) →
    ∀ s l, live s → (lock.state s).live = some l → l.key = t.key →
    At (withLive h t refused step) s (fun a z => live z ∧ a = (step (lock.state s) l).1 ∧
      lock.state z = (step (lock.state s) l).2.getD (lock.state s))
  private entropy : ∀ (request : ReservedChunk) s l ticket pending, live s →
    (lock.state s).live = some l → l.key = t.key → l.atTicket ticket = some pending →
    (lock.state s).owner.issued[ticket.sequence]? = some request →
    At (acquire h request.opportunity.drawCount) s (fun a z => live z ∧ lock.state z = lock.state s ∧
      ∃ (bytes : ByteArray) (extent : 16 * request.opportunity.drawCount = bytes.size),
        a = .ok bytes ∧ Admitted request.opportunity.prior.values (request.opportunity.rawOfAllocation bytes extent))

private theorem reserve_room {s : State session cap} {l : Live} {r : ReservedChunk}
    (valid : s.Valid) (empty : l.pending = none) (room : s.owner.issued.size < cap)
    (audit : ¬ s.auditShort r) :
    ∃ ticket next, s.reserve l r = (.ok ticket,some next) := by
  have allowed : (⟨session, r.invocation, r.requestBytes, r.lane, r.range, r.mode, r.quota,
    r.opportunity.width⟩ : EntryGate).Allows session r := by simp [EntryGate.Allows]
  simp [State.reserve, empty, audit, Owner.reserveEntered, Owner.reserve, valid.openOwner, room, allowed]

private theorem without_handler {a : IO α} {s t : World} {out : α}
    (ran : a s = .ok out t) (handle : IO.Error → IO α) :
    (try a catch e => handle e) s = .ok out t := by
  change EST.tryCatch a handle s = _
  simp [EST.tryCatch, ran]

private def OpenGroup {h : Handle} (lock : LockModel h) (t : Token p) (mode : Mode) (s : World) : Prop :=
  (lock.state s).mode = some mode ∧
  ∃ l, (lock.state s).live = some l ∧ l.key = t.key ∧ l.busy = true ∧ l.pending = none

private structure ChunkInput (r : ReservedChunk) (history : ByteArray) (sequence : Nat) where
  bytes : ByteArray
  extent : 16 * r.opportunity.drawCount = bytes.size
  screen : Admitted r.opportunity.prior.values (r.opportunity.rawOfAllocation bytes extent)
  row : TicketReadback
  number : row.sequence = sequence
  members : row.members = r.opportunity.members
  canonical : row.gate.canonicalRequest = r.requestBytes
  notRun : row.individual = .notRun
  checkpoint : row.history = some history

private def ChunkInput.compute {r history sequence} (i : ChunkInput r history sequence) (left : Nat) :=
  complete r left r.opportunity.drawCount rfl history (.ok i.bytes) i.row

set_option maxHeartbeats 2000000 in
private theorem LocalOperations.chunkResolved {live : World → Prop} {h : Handle} {lock : LockModel h}
    {t : Token p} (io : LocalOperations live lock t) {r : ReservedChunk}
    (opened : OpenGroup lock t r.mode s) (hs : live s) (room : (lock.state s).owner.issued.size < h.cap)
    (audit : ¬ (lock.state s).auditShort r)
    (resolve : ∀ i : ChunkInput r history (lock.state s).owner.issued.size,
      ∃ done, (i.compute left).2 = .ok done) :
    At (runChunk h t r left history) s (fun a z => live z ∧ OpenGroup lock t r.mode z ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + 1 ∧
      ∃ (i : ChunkInput r history (lock.state s).owner.issued.size) (done : Completed r.opportunity r.mode),
        a = .ok done ∧ (i.compute left).2 = .ok done ∧
        (lock.state z).trace[i.row.sequence]? = some (r, (i.compute left).1)) := by
  obtain ⟨selected,l,active,key,busy,empty⟩ := opened
  have invariant := (lock.rooted s).valid State.valid_initial
  obtain ⟨ticket,next,reserved⟩ := reserve_room invariant empty room audit
  obtain ⟨issued,owner,gate,_,ok,allowed,issuedAt,shape⟩ :=
    State.reserve_value (show ((lock.state s).reserve l r).2 = some next from congrArg Prod.snd reserved)
  have sameTicket : issued = ticket := Except.ok.inj (ok.symm.trans (congrArg Prod.fst reserved))
  subst issued
  obtain ⟨_,sequence,count,_,onLedger⟩ := Owner.reserved issuedAt
  let pending : Pending := ⟨ticket,⟨ticket.sequence,gate,r.opportunity.members,none,none,
      .missing .notDispatched,.missing .notDispatched,.notRun⟩⟩
  let running := {l with pending := some pending}
  unfold runChunk reserve
  apply (io.mutex (.error stale) (fun s l => s.reserve l r) (fun _ _ h => reserve_step h) s l hs active key).bind
  intro answer u ⟨hu,answerEq,atReserve⟩
  rw [reserved] at answerEq atReserve
  subst answer
  change lock.state u = next at atReserve
  rw [shape] at atReserve
  have activeU : (lock.state u).live = some running := by rw [atReserve]
  have atTicket : running.atTicket ticket = some pending := by simp [Live.atTicket,running,pending]
  let saved := {pending with row := {pending.row with
    «prefix» := some r.opportunity.drawCount, history := some history}}
  let staged := {l with pending := some saved}
  have stageEq : (lock.state u).checkpoint running ticket r.opportunity.drawCount history =
      (true, some {lock.state u with live := some staged}) := by
    simp [State.checkpoint, atTicket, running, staged, saved]
  unfold checkpoint
  have checkpointStep : ∀ (st : State h.session h.cap) current, st.live = some current →
      st.Step ((st.checkpoint current ticket r.opportunity.drawCount history).2.getD st) := by
    intro st current active
    cases wrote : (st.checkpoint current ticket r.opportunity.drawCount history).2 with
    | none => exact State.Transition.same
    | some next => exact State.Transition.checkpoint active wrote
  apply (io.mutex false (fun s l => s.checkpoint l ticket r.opportunity.drawCount history)
    checkpointStep u running hu activeU key).bind
  intro answer v ⟨hv,answerEq,stateV⟩
  rw [stageEq] at answerEq stateV
  subst answer
  change lock.state v = {lock.state u with live := some staged} at stateV
  have activeV : (lock.state v).live = some staged := by rw [stateV]
  have savedTicket : staged.atTicket ticket = some saved := by simp [Live.atTicket,staged,saved,pending]
  have issued : (lock.state v).owner.issued[ticket.sequence]? = some r := by
    rw [stateV,atReserve]
    exact onLedger
  apply (io.entropy r v staged ticket saved hv activeV key savedTicket issued).bind
  intro allocation w ⟨hw,stateW,bytes,extent,allocationEq,screen⟩
  subst allocation
  have activeW : (lock.state w).live = some staged := stateW ▸ activeV
  have invariantW := (lock.rooted w).valid State.valid_initial
  let input : ChunkInput r history (lock.state s).owner.issued.size :=
    ⟨bytes,extent,screen,saved.row,sequence,rfl,allowed.2.2.1,rfl,rfl⟩
  obtain ⟨done,completed⟩ := resolve input
  obtain ⟨after,finished⟩ := State.canFinish invariantW activeW
    (show staged.pending = some saved from rfl)
    (complete r left r.opportunity.drawCount rfl history (.ok bytes) saved.row).1
  have delivered : (lock.state w).deliver staged ticket r left r.opportunity.drawCount rfl history (.ok bytes) =
      (.ok done,some after) := by
    simp [State.deliver, savedTicket, finished, show
      (complete r left r.opportunity.drawCount rfl history (.ok bytes) saved.row).2 = .ok done from completed]
  obtain ⟨_,afterOwner,afterRows⟩ := State.finish_ledger finished
  obtain ⟨_,_,_,afterShape⟩ := State.finish_value finished
  refine (io.mutex (.error stale) (fun s l => s.deliver l ticket r left r.opportunity.drawCount rfl history (.ok bytes))
    (fun _ _ h => deliver_step h) w staged hw activeW key).weaken ?_
  intro a z ⟨hz,answerEq,stateZ⟩
  rw [delivered] at answerEq stateZ
  change lock.state z = after at stateZ
  refine ⟨hz,⟨?_,l,?_,key,busy,empty⟩,?_,input,done,answerEq,completed,?_⟩
  · rw [stateZ,afterShape,stateW,stateV,atReserve]
    exact selected
  · rw [stateZ,afterShape]
    simp only [staged]
    have eq : {l with pending := none} = l := by cases l; simp_all
    rw [eq]
  · rw [stateZ,afterOwner,stateW,stateV,atReserve]
    simp only [count,Array.size_push]
  · have rowAt := (State.pending_of invariantW activeW
      (show staged.pending = some saved from rfl)).2.1
    apply List.getElem?_zip_eq_some.mpr
    rw [stateZ,afterOwner,afterRows,Array.getElem?_toList,Array.getElem?_toList]
    refine ⟨?_,?_⟩
    · change (lock.state w).owner.issued[ticket.sequence]? = some r
      rw [stateW]
      exact issued
    · change ((lock.state w).rows.push _)[ticket.sequence]? = _
      rw [rowAt,Array.getElem?_push_size]
      rfl

def Handle.groupQuota (h : Handle) : Nat := h.config.quota.val

set_option maxHeartbeats 600000 in
private theorem LocalOperations.start {live : World → Prop} {h : Handle} {lock : LockModel h} {mode : Mode}
    {t : Token p} (io : LocalOperations live lock t)
    (session : p.owner.session = h.session) (opened : Idle lock t mode s) (hs : live s) :
    At (startGroup h t) s (fun a z => live z ∧ OpenGroup lock t mode z ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size ∧
      ∃ invocation, a = .ok (mode,invocation)) := by
  obtain ⟨selected,l,active,key,idle,empty⟩ := opened
  let invocation := (lock.state s).invocation
  let busy := {l with busy := true}
  have startEq : (lock.state s).startGroup l p.owner.session =
      (.ok (mode,invocation), some {lock.state s with invocation := invocation + 1, live := some busy}) := by
    simp [State.startGroup,session,selected,idle,busy,invocation]
  unfold startGroup
  have startStep : ∀ (st : State h.session h.cap) current, st.live = some current →
      st.Step ((st.startGroup current p.owner.session).2.getD st) := by
    intro st current active
    cases wrote : (st.startGroup current p.owner.session).2 with
    | none => exact State.Transition.same
    | some next => exact State.Transition.startGroup active wrote
  refine (io.mutex (.error stale) (fun s l => s.startGroup l p.owner.session)
    startStep s l hs active key).weaken ?_
  intro a u ⟨hu,value,started⟩
  rw [startEq] at value started
  change lock.state u = {lock.state s with invocation := invocation + 1, live := some busy} at started
  exact ⟨hu,⟨by rw [started]; exact selected,busy,by rw [started],key,rfl,empty⟩,by rw [started],invocation,value⟩

end Zcash.Runtime.NU8BatchOwner
