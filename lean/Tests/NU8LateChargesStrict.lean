module

import all Init.System.IO
import all Init.System.ST
import Zcash.Runtime.NU8LateChargesStrict

namespace Tests.NU8LateChargesStrict
open Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch
open Zcash.Runtime Zcash.Runtime.NU8BatchOwner Zcash.Runtime.NU8LocalBatch Zcash.Runtime.NU8BatchWire
open NU8Capacity (At)
open Authorization.Shielded (Receipt)

/-- The selected strict slot runs both original individuals, accepts the
first, and reports the second at its physical Action index after the gated
residual. The lower-level owner returned receipts, not an owner error. -/
example {live : NU8Capacity.World → Prop} {h : Handle} {token : Token bp} {lock : LockModel h}
    {check observe sapling log} {r : Request bp} {g : Batch.Group bp}
    (io : Diagnostics live lock observe log) (owner : LocalOperations live lock token)
    (slot : r.group = some g) (position : r.position = g.position) (job : r.job = .modern g.modern)
    (covered : LocalActionCheck.covers r.job = true) (source : StrictResidualSlot check g)
    (opened : Idle lock token .strict s) (hs : live s) (session : bp.owner.session = h.session)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota)
    (members : g.members = [first,second]) (index : second.index = 1)
    (yes : first.individual = true) (no : second.individual = false) :
    At (selectedVisit h token check observe sapling r) s (fun out z =>
      out = .error (.rejected (.actionSpend g.occurrence .ironwood 1)) ∧
      ∃ (rs : AuditSpends g) (call : CheckedOwnerCall h token),
        rs.val.map Receipt.accepted = [true,false] ∧
        runChecked h token g s = .ok (.ok (.inl rs)) call.afterWorld ∧
        LocalRowTrace h token check observe sapling r s z out [.inr call]) := by
  have failed : FirstInvalid g.members 1 := by
    rw [members,← index]; exact .later yes (.here no)
  apply (strict_negative_visit io owner slot position job covered source opened hs session room quota failed).weaken
  rintro a z ⟨_,_,rejected,_,rs,call,_,_,_,_,checked,witness,_,_⟩
  refine ⟨rejected,rs,call,?_,checked,witness⟩
  simp [rs.property,members,serialReceipts,Member.receipt,yes,no]

/-- A reached H602-shaped strict slot cannot dispatch its one chunk when
nine previous debits already fill a cap of nine. This is a typed quota
refusal, with no pending reservation and unchanged cumulative debit. -/
example {live : NU8Capacity.World → Prop} {h : Handle} {token : Token bp} {lock : LockModel h}
    {check observe sapling log} {r : Request bp} {g : Batch.Group bp}
    (io : Diagnostics live lock observe log) (owner : LocalOperations live lock token)
    (slot : r.group = some g) (covered : LocalActionCheck.covers r.job = true)
    (opened : Idle lock token .strict s) (hs : live s) (session : bp.owner.session = h.session)
    (admitted : g.WorkerAdmitted) (quota : g.members.length ≤ h.groupQuota)
    (cap : h.cap = 9) (spent : (lock.state s).owner.issued.size = 9) (one : h.auditAttempts g = 1) :
    At (selectedVisit h token check observe sapling r) s (fun out z =>
      out = .error (.quota ⟨.spendAuthLifetime,some 1,some 0,some 9⟩) ∧
      Retired lock z ∧ (lock.state z).owner.issued.size = 9 ∧ ReachedCharges h token g s []) := by
  have short : LifetimeShort h g .strict (lock.state s).owner.issued.size := by
    simp [LifetimeShort,cap,spent,one]
  apply (lifetime_quota_visit io owner slot covered opened hs session admitted (fun _ => quota) short).weaken
  rintro a z ⟨_,retired,returned,count,_,_,_,_,_,reached,_⟩
  exact ⟨by simpa [lifetimeRefusal,cap,spent,one] using returned,retired,count.trans spent,reached⟩

#print axioms Zcash.Runtime.NU8LocalBatch.strict_negative_visit
#print axioms Zcash.Runtime.NU8LocalBatch.lifetime_quota_visit

end Tests.NU8LateChargesStrict
