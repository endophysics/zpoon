module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchOwner
import all Zcash.Runtime.NU8BatchOwnerProofs
import all Zcash.Runtime.NU8LateChargesPrimitives
import all Zcash.Runtime.NU8LateChargesOwner
import all Zcash.Runtime.NU8BatchWire
import all Zcash.Runtime.NU8LocalAction
import all Zcash.Runtime.NU8LocalBatchSlots
public import Zcash.Experimental.NU8.Acceptance.LateActionKey
public import Zcash.Runtime.NU8LateChargesOwner
public import Zcash.Runtime.NU8LocalBatchSlots
public import Zcash.Runtime.NU8BatchWireTrace

public section

namespace Zcash.Runtime.NU8BatchOwner

open Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch NU8Capacity

/-- The concrete preflight test fails exactly when an original Action
    randomized key is invalid. No transport or decoder return is assumed. -/
theorem invalidOriginalKey_iff_preflight (g : Parallel.SpendBatch.Group p) :
    g.members.all NU8SpendBatch.keyAdmitted = false ↔ ∃ i, g.InvalidOriginalKey i := by
  constructor
  · intro no
    classical
    by_contra absent
    have yes : g.members.all NU8SpendBatch.keyAdmitted = true := List.all_eq_true.mpr (fun m mem => by
      obtain ⟨i, atMember⟩ := List.mem_iff_getElem?.mp mem
      apply (NU8SpendBatch.keyAdmitted_iff m).mpr
      by_contra invalid
      exact absent ⟨i,(g.invalidOriginalKey_iff_member i).mpr ⟨m,atMember,invalid⟩⟩)
    cases no.symm.trans yes
  · rintro ⟨i,bad⟩
    obtain ⟨m, atMember, invalid⟩ := bad.member
    exact Bool.eq_false_iff.mpr fun all => invalid ((NU8SpendBatch.keyAdmitted_iff m).mp
      (List.all_eq_true.mp all m (List.mem_of_getElem? atMember)))

/-- The selected active owner starts the real invocation, refuses the
    original randomized key before any reservation and retires its token.
    No result from a proof checker, signature checker, or entropy service
    is required. This precedence is shared by strict and conditional modes. -/
theorem LocalOperations.invalidOriginalKey {live : NU8Capacity.World → Prop} {h : Handle} {lock : LockModel h}
    {t : Token p} (io : LocalOperations live lock t) {g : Parallel.SpendBatch.Group p} {i : Nat} {mode : Mode}
    (session : p.owner.session = h.session) (opened : Idle lock t mode s) (hs : live s)
    (small : g.members.length ≤ 16) (bad : g.InvalidOriginalKey i) :
    At (runChecked h t g) s (fun a z => live z ∧
      a = .error (.rejected (.actionKey g.occurrence .ironwood)) ∧ Retired lock z ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size ∧
      ReachedCharges h t g s [] ∧ (lock.state s).Charges (lock.state z) []) := by
  obtain ⟨_,u,started,hu,⟨_,current,isLive,key,_,settled⟩,count,invocation,rfl⟩ := io.start session opened hs
  have nonempty : 0 < g.members.length := by
    obtain ⟨_, found, _⟩ := bad.member
    exact Nat.zero_lt_of_lt (List.getElem?_eq_some_iff.mp found).1
  have collect : collectWithResult h t g id mode invocation u =
      .ok (.error (.rejected (.actionKey g.occurrence .ironwood))) u := by
    have keys := (invalidOriginalKey_iff_preflight g).mpr ⟨i,bad⟩
    simp only [collectWithResult, nonempty, small, keys, ↓reduceDIte, Bool.false_eq_true] <;> rfl
  obtain ⟨⟨⟩,z,finished,hz,_,ended⟩ :=
    io.mutex () (fun s _ => ((),some (s.retire .cancelled))) (fun _ _ _ => State.Transition.cancel)
      u current hu isLive key
  change lock.state z = (lock.state u).retire .cancelled at ended
  have noPending : lock.state z = {lock.state u with live := none} := by
    simp [ended, State.retire, isLive, settled]
  have ran : runChecked h t g s = .ok (.error (.rejected (.actionKey g.occurrence .ironwood))) z := by
    unfold runChecked runWith
    apply bind_run started
    apply bind_run
    · apply without_handler
      exact bind_run collect (bind_run finished rfl)
    · rfl
  obtain ⟨charges,paid⟩ := lock.runChecked_preflight (fun _ _ _ _ ⟨admitted,_⟩ => by
    obtain ⟨m, found, invalid⟩ := bad.member
    exact invalid (admitted.admittedKeys m (List.mem_of_getElem? found))) ran
  exact ⟨_,z,ran,hz,rfl,by simp [Retired,noPending],by rw [noPending]; exact count,charges,paid⟩

end Zcash.Runtime.NU8BatchOwner

namespace Zcash.Runtime.NU8LocalBatch

open Zcash.Experimental.NU8 Acceptance NU8Capacity NU8BatchWire NU8BatchOwner
open NU8Capacity.Transport

/-- The actual ordered batch visit reaches the key gate before the residual
    checker and keeps the failed owner call in its trace. -/
theorem invalidOriginalKey_visit {live : NU8Capacity.World → Prop} {h : Handle} {token : Token bp} {lock : LockModel h}
    {check observe sapling log} {r : Request bp} {g : Batch.Group bp} {i : Nat} {mode : Parallel.SpendBatch.Mode}
    (io : Diagnostics live lock observe log) (owner : LocalOperations live lock token)
    (slot : r.group = some g) (covered : LocalActionCheck.covers r.job = true)
    (opened : Idle lock token mode s) (hs : live s) (session : bp.owner.session = h.session)
    (small : g.members.length ≤ 16) (bad : g.InvalidOriginalKey i) :
    At (selectedVisit h token check observe sapling r) s (fun out z => live z ∧
      out = .error (.rejected (.actionKey g.occurrence .ironwood)) ∧ Retired lock z ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size ∧
      ReachedCharges h token g s [] ∧ (lock.state s).Charges (lock.state z) [] ∧
      ∃ (call : CheckedOwnerCall h token), call.group = g ∧ call.atWorld = s ∧
        call.result = .error (.rejected (.actionKey g.occurrence .ironwood)) ∧
        LocalRowTrace h token check observe sapling r s z out [.inr call]) := by
  obtain ⟨out,u,checked,hu,rfl,retired,count,reached,charged⟩ :=
    owner.invalidOriginalKey session opened hs small bad
  obtain ⟨⟨⟩,z,logged,hz,still⟩ := io.action _ u hu
  let call : CheckedOwnerCall h token := ⟨g,s,u,_,checked⟩
  refine ⟨_,z,?_,hz,rfl,retired.frame still,by rw [still]; exact count,reached,by rw [still]; exact charged,
    call,rfl,rfl,rfl,.owned call covered slot (.ownerRefused logged)⟩
  simp only [selectedVisit,visitLocalAction,covered,↓reduceIte,slot]
  exact bind_run checked (bind_run logged rfl)

end Zcash.Runtime.NU8LocalBatch
