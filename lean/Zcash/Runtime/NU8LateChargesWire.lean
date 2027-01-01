module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchWire
import all Zcash.Runtime.NU8BatchWireTrace
import all Zcash.Runtime.NU8LocalAction
import all Zcash.Runtime.NU8LocalBatchSlots
public import Zcash.Runtime.NU8LateChargesOwner
public import Zcash.Runtime.NU8LocalBatchSlots

public section
namespace Zcash.Runtime.NU8LocalBatch
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity NU8BatchWire NU8BatchOwner
open NU8Capacity.Transport

/-- The selected wire calls the funded owner before residual proof and Binding
work. Its refusal is passed through the real diagnostic operation, with
no synthesized reply or residual check. -/
theorem funded_fallback_visit {live : NU8Capacity.World → Prop} {h : Handle} {token : Token bp} {lock : LockModel h}
    {check observe sapling log} {r : Request bp} {g : Batch.Group bp}
    (io : Diagnostics live lock observe log) (owner : LocalOperations live lock token)
    (slot : r.group = some g) (covered : LocalActionCheck.covers r.job = true)
    (opened : Idle lock token .conditional s) (hs : live s) (session : bp.owner.session = h.session)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) (admitted : g.WorkerAdmitted)
    (negative : ∃ members ∈ h.groupChunks g, ForcesFallback members) :
    At (selectedVisit h token check observe sapling r) s (fun out z => live z ∧ Retired lock z ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ∃ (site : Nat) (call : CheckedOwnerCall h token),
        out = .error (.rejected (.actionSpend g.occurrence .ironwood site)) ∧
        call.group = g ∧ call.atWorld = s ∧
        call.result = .error (.rejected (.actionSpend g.occurrence .ironwood site)) ∧
        LocalRowTrace h token check observe sapling r s z out [.inr call] ∧
        ConditionalRows (lock.state z).trace (lock.state s).owner.issued.size (h.groupChunks g) (some site)) := by
  obtain ⟨out,u,checked,hu,retired,spent,site,rfl,rows⟩ :=
    owner.conditional_fallback session opened hs room quota admitted negative
  obtain ⟨⟨⟩,z,logged,hz,still⟩ := io.action _ u hu
  let call : CheckedOwnerCall h token := ⟨g,s,u,_,checked⟩
  refine ⟨_,z,?_,hz,retired.frame still,by rw [still]; exact spent,site,call,rfl,rfl,rfl,rfl,
    .owned call covered slot (.ownerRefused logged),?_⟩
  · simp only [selectedVisit,visitLocalAction,covered,↓reduceIte,slot]
    exact bind_run checked (bind_run logged rfl)
  · rw [still]; exact rows

end Zcash.Runtime.NU8LocalBatch

namespace Zcash.Runtime.NU8BatchWire
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity NU8BatchOwner
open NU8Capacity.Transport

/-- The selected native slot uses the same reply/check operation as the
incremental wire; the wrapper exposes it without exposing the whole loop. -/
def nativeVisit := @visit

/-- Successful visits before one designated local request of the real mixed
wire. Native visits use the actual receive/check calls and carry their
byte counters; local visits do not change those counters. Neither case
requires a final validation result or any suffix to have been visited. -/
inductive BeforeLocal (h : Handle) (token : Token p) (limits : NU8MixedShieldedWire.Limits) (native : String)
    (trace : IO.Ref (List Json)) (full residual : ExtraCheck) (sapling : Option NU8LocalSapling.Gate)
    (check : LocalActionCheck.Checker) (observe : NU8LocalAction.Observer) (target : Request p) :
    List (Request p) → Nat → Array Json → Array (Batch.Reply p) → NU8Capacity.World → NU8Capacity.World → Prop where
  | here {log : Array Json} : BeforeLocal h token limits native trace full residual sapling check observe target
      (target :: rest) used log acc s s
  | localRow {log : Array Json} (slot : r.packet = none)
      (checked : NU8LocalBatch.selectedVisit h token check observe sapling r s = .ok (.ok row) u)
      (tail : BeforeLocal h token limits native trace full residual sapling check observe target
        rest used log (acc.push row) u t) :
      BeforeLocal h token limits native trace full residual sapling check observe target
        (r :: rest) used log acc s t
  | nativeRow {log : Array Json} (slot : r.packet = some q)
      (received : receiveNative limits native trace q used log s = .ok (.ok (packet,used',log')) u)
      (checked : nativeVisit h token full residual r packet u = .ok (.ok row) v)
      (tail : BeforeLocal h token limits native trace full residual sapling check observe target
        rest used' log' (acc.push row) v t) :
      BeforeLocal h token limits native trace full residual sapling check observe target
        (r :: rest) used log acc s t

private theorem BeforeLocal.refuses {h : Handle} {token : Token p}
    {limits native trace full residual sapling check observe target reqs used log acc start u z f reached}
    (earlier : BeforeLocal h token limits native trace full residual sapling check observe target reqs used log acc start u)
    (localSlot : target.packet = none)
    (refused : NU8LocalBatch.selectedVisit h token check observe sapling target u = .ok (.error f) z)
    (localTrace : LocalRowTrace h token check observe sapling target u z (.error f) reached) :
    incremental h token limits native trace full residual (visitLocalAction h token check observe sapling)
        reqs used log acc start = .ok (.error f) z ∧
      ∃ calls, LocalVisits h token limits native trace full residual sapling check observe reqs used log
        start z (.error f) calls ∧ reached ⊆ calls := by
  induction earlier with
  | here =>
    refine ⟨?_,reached,.stopLocal localSlot localTrace,List.Subset.refl _⟩
    simp only [incremental,localSlot]
    exact bind_run refused rfl
  | localRow slot checked _ ih =>
    obtain ⟨tail,calls,traced,includes⟩ := ih refused localTrace
    obtain ⟨first,read⟩ := localRow_returned checked
    refine ⟨?_,first ++ calls,.nextLocal slot read traced,fun _ seen => List.mem_append_right _ (includes seen)⟩
    simp only [incremental,slot]
    exact bind_run checked tail
  | nativeRow slot received checked _ ih =>
    obtain ⟨tail,calls,traced,includes⟩ := ih refused localTrace
    obtain ⟨first,read⟩ := visit_returned checked
    refine ⟨?_,first.map Sum.inl ++ calls,.nextNative slot received read traced,
      fun _ seen => List.mem_append_right _ (includes seen)⟩
    simp only [incremental,slot]
    exact bind_run received (bind_run checked tail)

/-- A reached local refusal after the actual source-associated wire prefix is
the whole wire's refusal. Every reached owner call remains in the exact
trace, including the owner call from the failed slot. -/
theorem BeforeLocal.run_refuses {h : Handle} {token : Token p}
    {limits native trace full residual sapling check observe target reqs start u z f reached}
    (built : localRequestsFor p limits sapling.isSome = .ok reqs)
    (admission : NU8ParallelWire.admit limits.requestBytes 0 (reqs.filterMap (·.packet)) = true)
    (earlier : BeforeLocal h token limits native trace full residual sapling check observe target reqs 0 #[] #[] start u)
    (localSlot : target.packet = none)
    (refused : NU8LocalBatch.selectedVisit h token check observe sapling target u = .ok (.error f) z)
    (localTrace : LocalRowTrace h token check observe sapling target u z (.error f) reached) :
    runLocalAction h token limits native trace full residual sapling check observe start = .ok (.error f) z ∧
      ∃ calls, LocalRunTrace h token limits native trace full residual sapling check observe start z (.error f) calls ∧
        reached ⊆ calls := by
  obtain ⟨run,calls,visited,includes⟩ := earlier.refuses localSlot refused localTrace
  refine ⟨?_,calls,.visited built admission visited,includes⟩
  simpa only [runLocalAction,show p.shielded.zipIdx.mapM (requestLocalAction p limits sapling.isSome) =
    .ok reqs from built,NU8ParallelWire.admitFrom_eq,admission,↓reduceIte] using run

end Zcash.Runtime.NU8BatchWire
