module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Runtime.NU8LateHost
public import Zcash.Runtime.NU8LateActionFields
public import Zcash.Runtime.NU8LateActionKey

public section

namespace Zcash.Runtime.NU8AcceptanceSession

open Zcash.Experimental.NU8 Acceptance NU8Capacity

/-- Lower the invalid original key through the reached batch owner and the
    real mixed collector. This uses the mode's key preflight, not a
    negative proof/signature verdict or a demanded worker result. -/
theorem BatchGroupWindow.invalidOriginalKey {live config p h verify mode bp entry token target u lock g i}
    (turn : BatchGroupWindow live config p h verify mode bp entry token target u lock g)
    (eligible : Batch.eligible g = true) (bad : g.InvalidOriginalKey i) :
    BatchCollectorRefusal live config p h verify mode bp entry (.rejected (.actionKey g.occurrence .ironwood)) := by
  obtain ⟨_,⟨io⟩⟩ := turn.diagnostic
  obtain ⟨owner⟩ := turn.operations
  have small : g.members.length ≤ 16 := by
    simp only [Batch.eligible, Bool.and_eq_true, decide_eq_true_eq] at eligible
    exact eligible.2
  obtain ⟨out,z,_,alive,rfl,_,_,_,_,call,_,_,_,trace⟩ :=
    NU8LocalBatch.invalidOriginalKey_visit (check := verify)
      (sapling := selectedSaplingGate config.toSetup p bp.owner.session bp.mixed)
      io owner turn.group turn.covered turn.idle turn.window.alive turn.session small bad
  exact turn.window.collectRefused trace alive

/-- With no owned group at the actual request, the ordinary field checker
    stops the batch collector without adding a group call. -/
theorem BatchLocalWindow.invalidFieldsIndividual {live config p h verify mode bp entry token target u site}
    (window : BatchLocalWindow live config p h verify mode bp entry token target u)
    (slot : target.group = none) (selected : LocalActionCheck.select target.job = .ok (some site))
    (bad : LocalActionCheck.InvalidFields site)
    (logged : ∀ row s, live s → At (batchActionObserver config row) s (fun _ z => live z)) :
    BatchCollectorRefusal live config p h verify mode bp entry (NU8LocalAction.failure target.job .fields) := by
  obtain ⟨out,z,_,alive,rfl,trace⟩ :=
    NU8LocalBatch.invalidFields_individualVisit (verify := verify) (token := token)
      (sapling := selectedSaplingGate config.toSetup p bp.owner.session bp.mixed)
      slot selected bad logged window.alive
  exact window.collectRefused trace alive

/-- After a positive owner return, the original field defect is detected by
    the residual checker. The successful owner prefix (and its issued work)
    remains in the collector's actual trace. -/
theorem BatchLocalWindow.invalidFieldsResidual {live config p h verify mode bp entry token target u site}
    {g : Batch.Group bp} {owned : NU8BatchOwner.CheckedSpends g}
    (window : BatchLocalWindow live config p h verify mode bp entry token target u)
    (slot : target.group = some g) (selected : LocalActionCheck.select target.job = .ok (some site))
    (bad : LocalActionCheck.InvalidFields site)
    (returned : NU8BatchOwner.runChecked h token g u = .ok (.ok owned) v) (alive : live v)
    (logged : ∀ row s, live s → At (batchActionObserver config row) s (fun _ z => live z)) :
    BatchCollectorRefusal live config p h verify mode bp entry (NU8LocalAction.failure target.job .fields) := by
  obtain ⟨out,z,_,alive,rfl,call,_,_,trace⟩ :=
    NU8LocalBatch.invalidFields_residualVisit (verify := verify)
      (sapling := selectedSaplingGate config.toSetup p bp.owner.session bp.mixed)
      slot selected bad returned logged alive
  exact window.collectRefused trace alive

end Zcash.Runtime.NU8AcceptanceSession
