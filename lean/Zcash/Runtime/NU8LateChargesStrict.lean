module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchOwner
import all Zcash.Runtime.NU8BatchOwnerProofs
import all Zcash.Runtime.NU8LateChargesPrimitives
import all Zcash.Runtime.NU8LateChargesOwner
import all Zcash.Runtime.NU8BatchWire
import all Zcash.Runtime.NU8BatchWireTrace
import all Zcash.Runtime.NU8LocalAction
import all Zcash.Runtime.NU8LocalBatchSlots
import all Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedLedger
import all Zcash.Experimental.NU8.Acceptance.LocalActionCheck
public import Zcash.Runtime.NU8LateChargesWire

@[expose] public section
namespace Zcash.Runtime.NU8BatchOwner
open Zcash.Experimental.NU8 Parallel.SpendBatch Acceptance NU8Capacity

/-- The selected strict reservation preflights the entire partition. A
conditional group at an exhausted owner refuses its first reservation. -/
def LifetimeShort (h : Handle) (g : Parallel.SpendBatch.Group p) (mode : Mode) (issued : Nat) : Prop :=
  match mode with
  | .strict => h.cap < issued + h.auditAttempts g
  | .conditional => h.cap ≤ issued

def lifetimeRefusal (h : Handle) (g : Parallel.SpendBatch.Group p) (mode : Mode) (issued : Nat) : Failure :=
  .quota ⟨.spendAuthLifetime, some (if mode = .strict then h.auditAttempts g else 1),
    some (h.cap - issued), some issued⟩

private theorem LocalOperations.collect_lifetime_refusal {live : World → Prop} {h : Handle} {lock : LockModel h}
    {mode : Mode}
    {t : Token p} (io : LocalOperations live lock t) {g : Parallel.SpendBatch.Group p}
    (opened : OpenGroup lock t mode s) (hs : live s) (admitted : g.WorkerAdmitted)
    (funded : mode = .strict → g.members.length ≤ h.groupQuota)
    (short : LifetimeShort h g mode (lock.state s).owner.issued.size) :
    At (collectWithResult h t g id mode invocation) s (fun a z =>
      live z ∧ lock.state z = lock.state s ∧
      a = .error (lifetimeRefusal h g mode (lock.state s).owner.issued.size)) := by
  have keys : g.members.all NU8SpendBatch.keyAdmitted = true :=
    List.all_eq_true.mpr fun m hm => (NU8SpendBatch.keyAdmitted_iff m).mpr (admitted.admittedKeys m hm)
  have sizes : g.members.all (fun m => decide (m.signature.size = 64)) = true :=
    List.all_eq_true.mpr fun m hm => decide_eq_true (admitted.signatureSize m hm)
  have enough : mode = .strict → g.members.length ≤ h.config.quota.val := funded
  have walkShort (chunks : List (List Member)) (exact : g.chunks h.config.width = [] ++ chunks) :
      At (NU8BatchOwner.walk h t g admitted mode invocation enough [] chunks exact DrawHistory.empty (Nat.le_refl 0)
        ByteArray.empty h.config.quota.val) s (fun a z =>
          live z ∧ lock.state z = lock.state s ∧ a = .error (lifetimeRefusal h g mode (lock.state s).owner.issued.size)) := by
    cases chunks with
    | nil =>
      have eq := congrArg List.flatten exact
      simp only [List.nil_append,List.flatten_nil,Group.chunks,partition_exact] at eq
      exact (Nat.not_lt_zero 0 (by simpa only [eq,List.length_nil] using admitted.nonempty)).elim
    | cons hd tl =>
      let o : Opportunity := ⟨p,g,h.config.width,[],hd,tl,exact,admitted.withinWorker,
        admitted.admittedKeys,DrawHistory.empty,Nat.le_refl 0⟩
      let r : ReservedChunk := ⟨o,mode,h.config.quota,.local,invocation,ByteArray.empty,admitted,enough⟩
      obtain ⟨_,current,active,key,_,empty⟩ := opened
      have attempts : h.auditAttempts g = tl.length + 1 := congrArg List.length exact
      have denied : (lock.state s).reserve current r =
          (.error (lifetimeRefusal h g mode (lock.state s).owner.issued.size),none) := by
        cases choice : mode with
        | strict =>
          have noRoom : h.cap < (lock.state s).owner.issued.size + (tl.length + 1) := by
            simpa only [LifetimeShort,choice,attempts] using short
          have preflight : (lock.state s).auditShort r := ⟨choice,rfl,noRoom⟩
          rw [State.reserve_audit_short empty preflight]
          simp [lifetimeRefusal,choice,attempts,lifetimeQuota,r,o]
        | conditional =>
          have noRoom : ¬ (lock.state s).owner.issued.size < h.cap :=
            Nat.not_lt_of_ge (by simpa only [LifetimeShort,choice] using short)
          have notAudit : ¬ (lock.state s).auditShort r := fun actual => by
            have eq : mode = .strict := actual.1
            rw [choice] at eq
            cases eq
          simp [State.reserve,empty,notAudit,Owner.reserveEntered,Owner.reserve,EntryGate.Allows,noRoom,
            lifetimeRefusal,choice,lifetimeQuota,Id.run,pure]
      have refused : At (runChunk h t r h.config.quota.val ByteArray.empty) s (fun a z =>
          live z ∧ lock.state z = lock.state s ∧
          a = .error (lifetimeRefusal h g mode (lock.state s).owner.issued.size)) := by
        unfold runChunk reserve
        apply (io.mutex (.error stale) (fun s l => s.reserve l r)
          (fun _ _ h => reserve_step h) s current hs active key).bind
        intro answer u ⟨hu,value,stayed⟩
        rw [denied] at value stayed
        change answer = .error _ at value
        subst answer
        exact At.pure ⟨hu,stayed,rfl⟩
      simp only [NU8BatchOwner.walk]
      apply refused.bind
      rintro a z ⟨hz,same,rfl⟩
      exact At.pure ⟨hz,same,rfl⟩
  unfold collectWithResult
  simp only [admitted.nonempty,admitted.withinWorker,keys,sizes,dite_eq_left enough,↓reduceDIte]
  apply (walkShort _ rfl).bind
  rintro a z ⟨hz,same,rfl⟩
  exact At.pure ⟨hz,same,rfl⟩

/-- The actual selected owner starts the group and reaches its reservation
lock, where the typed lifetime quota refusal is derived from its live cap
and already-issued attempts. It retires this token without a new debit. -/
theorem LocalOperations.lifetime_quota {live : World → Prop} {h : Handle} {lock : LockModel h} {mode : Mode}
    {t : Token p} (io : LocalOperations live lock t) {g : Parallel.SpendBatch.Group p}
    (session : p.owner.session = h.session) (opened : Idle lock t mode s) (hs : live s)
    (admitted : g.WorkerAdmitted) (funded : mode = .strict → g.members.length ≤ h.groupQuota)
    (short : LifetimeShort h g mode (lock.state s).owner.issued.size) :
    At (runChecked h t g) s (fun a z => live z ∧ Retired lock z ∧
      a = .error (lifetimeRefusal h g mode (lock.state s).owner.issued.size) ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size ∧
      ReachedCharges h t g s [] ∧ (lock.state s).Charges (lock.state z) []) := by
  obtain ⟨_,u,started,hu,active,count,invocation,rfl⟩ := io.start session opened hs
  have shortAt : LifetimeShort h g mode (lock.state u).owner.issued.size := by rwa [count]
  obtain ⟨_,v,collected,hv,same,rfl⟩ := io.collect_lifetime_refusal (invocation := invocation) active hu admitted funded shortAt
  obtain ⟨_,current,isLive,key,_,settled⟩ := active
  have liveV : (lock.state v).live = some current := by rwa [same]
  have countV : (lock.state v).owner.issued.size = (lock.state s).owner.issued.size := by rw [same,count]
  obtain ⟨⟨⟩,z,finished,hz,_,ended⟩ :=
    io.mutex () (fun s _ => ((),some (s.retire .cancelled))) (fun _ _ _ => State.Transition.cancel) v current hv liveV key
  change lock.state z = (lock.state v).retire .cancelled at ended
  have noPending : lock.state z = {lock.state v with live := none} := by
    simp [ended,State.retire,liveV,settled]
  have countZ : (lock.state z).owner.issued.size = (lock.state s).owner.issued.size := by rw [noPending]; exact countV
  have refused : runChecked h t g s = .ok (.error (lifetimeRefusal h g mode (lock.state s).owner.issued.size)) z := by
    unfold runChecked runWith
    apply bind_run started
    apply bind_run
    · apply without_handler
      have sourceCount : lifetimeRefusal h g mode (lock.state u).owner.issued.size =
          lifetimeRefusal h g mode (lock.state s).owner.issued.size := congrArg _ count
      rw [sourceCount] at collected
      exact bind_run collected (bind_run finished rfl)
    · rfl
  obtain ⟨cs,reached,charged,_⟩ := lock.runChecked_charges refused
  have empty : cs = [] := by
    cases cs with
    | nil => rfl
    | cons hd tl =>
      have lo := charged.lower hd List.mem_cons_self
      have hi := (List.getElem?_eq_some_iff.mp (charged.issued hd List.mem_cons_self).2).choose
      have hi' : hd.ticket.sequence < (lock.state s).owner.issued.size := by simpa [countZ] using hi
      omega
  subst cs
  exact ⟨_,z,refused,hz,by simp [Retired,noPending],rfl,countZ,reached,charged⟩

end Zcash.Runtime.NU8BatchOwner

namespace Zcash.Runtime.NU8LocalBatch
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity NU8BatchWire NU8BatchOwner Parallel.SpendBatch
open Authorization.Shielded (Receipt)

/-- The first genuinely invalid signature, at its own original index; a
later false decision need not agree with anything about the suffix. -/
inductive FirstInvalid : List Member → Nat → Prop where
  | here (invalid : member.individual = false) : FirstInvalid (member :: rest) member.index
  | later (ok : member.individual = true) (next : FirstInvalid rest site) : FirstInvalid (member :: rest) site

theorem FirstInvalid.serial {members : List Member} (h : FirstInvalid members site) :
    firstRejected (serialReceipts Member.individual members) = some site := by
  induction h with
  | here invalid => simp [firstRejected,serialReceipts,Member.receipt,Member.call,invalid]
  | later ok _ ih => simpa [firstRejected,serialReceipts,Member.receipt,Member.call,ok] using ih

/-- The exact prepared V7 residual, proof and Binding for the selected
slot. The SpendAuth roster is tied to those same original calls but no
SpendAuth decision is assumed. -/
structure StrictResidualSlot (check : LocalActionCheck.Checker) {bp : Parallel.Plan} (g : Batch.Group bp) where
  prepared : LocalActionCheck.Prepared (.v7 g.modern)
  selected : LocalActionCheck.select (.modern g.modern) = .ok (some (.v7 g.modern))
  opened : LocalActionCheck.prepare (.v7 g.modern) = .ok prepared
  proof : check prepared.input = .accepted
  binding : LocalActionCheck.ValidBinding (prepared.wire.bindingCall prepared.bindingPoint.representation)
  calls : prepared.wire.spendCalls = g.members.map Member.call
  admitted : g.WorkerAdmitted

def StrictResidualSlot.residual {check bp} {g : Batch.Group bp} (x : StrictResidualSlot check g) :
    LocalActionCheck.Residual := ⟨actionOwner bp g.position,.v7 g.modern,x.prepared,check,x.proof,x.binding⟩

private theorem StrictResidualSlot.runResidual {check bp} {g : Batch.Group bp}
    (x : StrictResidualSlot check g) :
    LocalActionCheck.runResidual check (actionOwner bp g.position) (.modern g.modern) = .ok (some x.residual) :=
  modern_residual_of_prepared x.prepared x.selected x.opened x.proof x.binding

private theorem StrictResidualSlot.join_refusal {check bp} {g : Batch.Group bp} {r : Request bp}
    (x : StrictResidualSlot check g) (negative : FirstInvalid g.members i) (rs : AuditSpends g) :
    localJoined r g x.residual (.inl rs) = .error (.rejected (.actionSpend g.occurrence .ironwood i)) := by
  have rejected : firstRejected rs.val = some i := by rw [rs.property]; exact negative.serial
  have no : rs.val.all Receipt.accepted ≠ true := by
    intro yes
    have valid : g.members.all Member.individual = true := by
      simpa [rs.property,serialReceipts,List.all_map,Function.comp_def,Member.receipt] using yes
    rw [rs.property,(firstRejected_none Member.individual _).mpr valid] at rejected
    cases rejected
  have owned : x.residual.owner = actionOwner bp g.position := rfl
  have calls : x.residual.spendCalls = g.members.map Member.call := x.calls
  change ((Batch.localOwnerReply g x.residual (.inl rs)).mapError mixedError).bind (checkedReply r) = _
  simp [Batch.localOwnerReply,owned,actionOwner,calls,no,rejected,Except.mapError,Except.bind,mixedError]

/-- The actual strict audit collects every ordered individual receipt, then
checks residual proof and Binding before reporting the original first false
SpendAuth. No failed worker or residual computation is a premise. -/
theorem strict_negative_visit {live : NU8Capacity.World → Prop} {h : Handle} {token : Token bp} {lock : LockModel h}
    {check observe sapling log} {r : Request bp} {g : Batch.Group bp}
    (io : Diagnostics live lock observe log) (owner : LocalOperations live lock token)
    (slot : r.group = some g) (position : r.position = g.position) (job : r.job = .modern g.modern)
    (covered : LocalActionCheck.covers r.job = true) (source : StrictResidualSlot check g)
    (opened : Idle lock token .strict s) (hs : live s) (session : bp.owner.session = h.session)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) (negative : FirstInvalid g.members i) :
    At (selectedVisit h token check observe sapling r) s (fun out z => live z ∧ Idle lock token .strict z ∧
      out = .error (.rejected (.actionSpend g.occurrence .ironwood i)) ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ∃ (rs : AuditSpends g) (call : CheckedOwnerCall h token) (charges : List Charge),
        call.group = g ∧ call.atWorld = s ∧ firstRejected rs.val = some i ∧
        runChecked h token g s = .ok (.ok (.inl rs)) call.afterWorld ∧
        LocalRowTrace h token check observe sapling r s z out [.inr call] ∧
        ReachedCharges h token g s charges ∧ (lock.state s).Charges (lock.state z) charges) := by
  obtain ⟨_,u,checked,hu,idle,spent,rs,rfl⟩ := owner.strict_group session opened hs room quota source.admitted
  obtain ⟨cs,reached,paid,_⟩ := lock.runChecked_charges checked
  have residual : LocalActionCheck.runResidual check (actionOwner bp r.position) r.job = .ok (some source.residual) := by
    rw [position,job]; exact source.runResidual
  have residualAt : NU8LocalAction.checkResidual check bp.owner.session bp.mixed observe r.position r.job u =
      .ok (.ok source.residual) u := by simp only [NU8LocalAction.checkResidual,residual]; rfl
  have refused := source.join_refusal (r := r) negative rs
  obtain ⟨⟨⟩,z,logged,hz,still⟩ := io.action _ u hu
  let call : CheckedOwnerCall h token := ⟨g,s,u,_,checked⟩
  refine ⟨_,z,?_,hz,idle_frame idle still,rfl,by rw [still]; exact spent,rs,call,cs,rfl,rfl,
    by rw [rs.property]; exact negative.serial,checked,.owned call covered slot (.joinRefused residualAt refused logged),reached,
      by rw [still]; exact paid⟩
  simp only [selectedVisit,visitLocalAction,covered,↓reduceIte,slot]
  apply bind_run checked
  apply bind_run residualAt
  change (match localJoined r g source.residual (.inl rs) with
    | .error f => do NU8LocalAction.ownerRefused observe r.position r.job; return .error f
    | .ok row => do NU8LocalAction.accept observe r.position r.job .audit source.residual; return .ok row :
      IO (Except Failure (Batch.Reply bp))) u = _
  rw [refused]
  exact bind_run logged rfl

/-- The real selected local visit propagates the reached lifetime quota and
logs its owner refusal. This one group adds no charge, even if earlier
visited groups or private replacement blocks have already spent the cap. -/
theorem lifetime_quota_visit {live : NU8Capacity.World → Prop} {h : Handle} {token : Token bp} {lock : LockModel h}
    {mode : Mode}
    {check observe sapling log} {r : Request bp} {g : Batch.Group bp}
    (io : Diagnostics live lock observe log) (owner : LocalOperations live lock token)
    (slot : r.group = some g) (covered : LocalActionCheck.covers r.job = true)
    (opened : Idle lock token mode s) (hs : live s) (session : bp.owner.session = h.session)
    (admitted : g.WorkerAdmitted) (quota : mode = .strict → g.members.length ≤ h.groupQuota)
    (short : LifetimeShort h g mode (lock.state s).owner.issued.size) :
    At (selectedVisit h token check observe sapling r) s (fun out z => live z ∧ Retired lock z ∧
      out = .error (lifetimeRefusal h g mode (lock.state s).owner.issued.size) ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size ∧
      ∃ call : CheckedOwnerCall h token, call.group = g ∧ call.atWorld = s ∧
        call.result = .error (lifetimeRefusal h g mode (lock.state s).owner.issued.size) ∧
        LocalRowTrace h token check observe sapling r s z out [.inr call] ∧
        ReachedCharges h token g s [] ∧ (lock.state s).Charges (lock.state z) []) := by
  obtain ⟨_,u,ran,hu,retired,rfl,issued,reached,charges⟩ :=
    owner.lifetime_quota session opened hs admitted quota short
  obtain ⟨⟨⟩,z,logged,hz,still⟩ := io.action _ u hu
  let call : CheckedOwnerCall h token := ⟨g,s,u,_,ran⟩
  refine ⟨_,z,?_,hz,retired.frame still,rfl,by rw [still]; exact issued,call,rfl,rfl,rfl,
    .owned call covered slot (.ownerRefused logged),reached,by rw [still]; exact charges⟩
  simp only [selectedVisit,visitLocalAction,covered,↓reduceIte,slot]
  exact bind_run ran (bind_run logged rfl)

end Zcash.Runtime.NU8LocalBatch
