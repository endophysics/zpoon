module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchWire
import all Zcash.Runtime.NU8LocalAction
import all Zcash.Runtime.NU8LocalBatchSlots
public import Zcash.Experimental.NU8.Acceptance.LateAction
public import Zcash.Runtime.NU8CapacityIO
public import Zcash.Runtime.NU8LocalBatchSlots
public import Zcash.Runtime.NU8BatchWireTrace

public section

namespace Zcash.Runtime.NU8LocalAction

open Zcash.Experimental.NU8 Acceptance NU8Capacity

/-- The selected individual gate emits its actual diagnostic, with the
    failure derived before its proof or signature checker can be called. -/
theorem actionFieldsGateRefuses {live : World → Prop} {verify session plan observe i j site}
    (selected : LocalActionCheck.select j = .ok (some site)) (bad : LocalActionCheck.InvalidFields site)
    (logged : ∀ row s, live s → At (observe row) s (fun _ z => live z)) :
    Service live (check verify session plan observe i j) (.error (failure j .fields)) := by
  have failed := bad.individual (verify := verify) (who := LocalActionCheck.owner session plan.prepared i) selected
  simp only [check, failed, reject]
  intro s hs
  exact (logged _ s hs).bind fun _ _ alive => At.pure ⟨rfl,alive⟩

/-- A successful owner invocation does not certify the fields used by the
    residual proof and Binding checker. -/
theorem actionFieldsResidualRefuses {live : World → Prop} {verify session plan observe i j site}
    (selected : LocalActionCheck.select j = .ok (some site)) (bad : LocalActionCheck.InvalidFields site)
    (logged : ∀ row s, live s → At (observe row) s (fun _ z => live z)) :
    Service live (checkResidual verify session plan observe i j) (.error (failure j .fields)) := by
  have failed := bad.residual (verify := verify) (who := LocalActionCheck.owner session plan.prepared i) selected
  simp only [checkResidual, failed, reject]
  intro s hs
  exact (logged _ s hs).bind fun _ _ alive => At.pure ⟨rfl,alive⟩

end Zcash.Runtime.NU8LocalAction

namespace Zcash.Runtime.NU8LocalBatch

open Zcash.Experimental.NU8 Acceptance NU8Capacity NU8BatchWire NU8BatchOwner

/-- A field failure in an ungrouped Action visit incurs no owner call. -/
theorem invalidFields_individualVisit {live : NU8Capacity.World → Prop} {h : Handle} {token : Token bp}
    {verify observe sapling} {r : Request bp} {site}
    (slot : r.group = none) (selected : LocalActionCheck.select r.job = .ok (some site))
    (bad : LocalActionCheck.InvalidFields site)
    (logged : ∀ row s, live s → At (observe row) s (fun _ z => live z)) (hs : live s) :
    At (selectedVisit h token verify observe sapling r) s (fun out z => live z ∧
      out = .error (NU8LocalAction.failure r.job .fields) ∧
      LocalRowTrace h token verify observe sapling r s z out []) := by
  have covered := (LocalActionCheck.covers_iff r.job).mpr ⟨site, selected⟩
  obtain ⟨out,z,checked,rfl,hz⟩ :=
    NU8LocalAction.actionFieldsGateRefuses (verify := verify) (session := bp.owner.session) (plan := bp.mixed)
      (i := r.position) selected bad logged s hs
  refine ⟨_,z,?_,hz,rfl,.individual covered slot checked⟩
  simp only [selectedVisit,visitLocalAction,covered,↓reduceIte,slot,localVisit]
  exact bind_run checked rfl

/-- Grouped Action fields are checked after the actual owner's successful
    return. Keep that invocation in the trace rather than replacing it with
    an empty visit or a fabricated rejection. -/
theorem invalidFields_residualVisit {live : NU8Capacity.World → Prop} {h : Handle} {token : Token bp}
    {verify observe sapling} {r : Request bp} {g : Batch.Group bp} {site} {owned : CheckedSpends g}
    (slot : r.group = some g) (selected : LocalActionCheck.select r.job = .ok (some site))
    (bad : LocalActionCheck.InvalidFields site) (delivered : runChecked h token g s = .ok (.ok owned) u)
    (logged : ∀ row s, live s → At (observe row) s (fun _ z => live z)) (hu : live u) :
    At (selectedVisit h token verify observe sapling r) s (fun out z => live z ∧
      out = .error (NU8LocalAction.failure r.job .fields) ∧
      ∃ (call : CheckedOwnerCall h token), call.group = g ∧ call.atWorld = s ∧
        LocalRowTrace h token verify observe sapling r s z out [.inr call]) := by
  have covered := (LocalActionCheck.covers_iff r.job).mpr ⟨site, selected⟩
  obtain ⟨out,z,checked,rfl,hz⟩ :=
    NU8LocalAction.actionFieldsResidualRefuses (verify := verify) (session := bp.owner.session) (plan := bp.mixed)
      (i := r.position) selected bad logged u hu
  let call : CheckedOwnerCall h token := ⟨g,s,u,.ok owned,delivered⟩
  refine ⟨_,z,?_,hz,rfl,call,rfl,rfl,.owned call covered slot (.rejected checked)⟩
  simp only [selectedVisit,visitLocalAction,covered,↓reduceIte,slot]
  exact bind_run delivered (bind_run checked rfl)

end Zcash.Runtime.NU8LocalBatch
