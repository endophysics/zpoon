module

public import Zcash.Runtime.NU8SourceHistoricalRows
public import Zcash.Runtime.NU8HistoricalFinishAuthorizationSource
public import Zcash.Validation.Historical.LocalStateSchedule
import all Zcash.Validation.Historical.LocalTrees

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.SourceHistorical

open Zcash.Primitives.Historical Zcash.Validation.Historical LocalState
open Zcash.Runtime.Historical.BranchProbe.LocalOriginalRows

/-- The selected residual contains only original JoinSplit compatibility
rows. Neither a proof row nor a signature row carries a Sapling attachment. -/
theorem residualAuthorizationAbsent (inventory : JoinSplitPlan.Inventory) :
    ∀ row ∈ inventory.calls.map callReceipt,
      row.saplingAuthorization = none ∧ row.saplingV4Authorization = none := by
  intro row listed
  obtain ⟨call, _, rfl⟩ := List.mem_map.mp listed
  cases call <;> exact ⟨rfl, rfl⟩

private theorem ownedAuthorizationAbsent {p : Plan} {trees job slot value}
    (source : Slot.Source p trees job slot) (owned : slot.localResult = some value) :
    value.receipt.saplingAuthorization = none ∧ value.receipt.saplingV4Authorization = none := by
  have found := source.2
  cases owner : p.mode.owner job.kind <;> rw [owner] at found
  · cases found.symm.trans owned
  · obtain ⟨tree, row, _, rowAt, eq⟩ := found
    cases Option.some.inj (owned.symm.trans eq)
    cases kind : job.kind <;> simp [LocalTrees.Result.receipt, kind] at rowAt <;>
      try (subst row; exact ⟨rfl, rfl⟩)
    cases history : tree.history <;> simp [history] at rowAt
    subst row
    exact ⟨rfl, rfl⟩
  all_goals
    obtain ⟨_, _, eq⟩ := found
    cases Option.some.inj (owned.symm.trans eq)
    exact ⟨rfl, rfl⟩

private theorem packetAuthorizationAbsent {p : Plan} {trees jobs slots rows residual}
    (source : Slots p trees jobs slots) (aligned : Aligned slots residual rows)
    (clean : ∀ row ∈ residual, row.saplingAuthorization = none ∧ row.saplingV4Authorization = none) :
    ∀ row ∈ rows, row.saplingAuthorization = none ∧ row.saplingV4Authorization = none := by
  induction aligned generalizing jobs with
  | nil => simp
  | owned owned _ ih =>
    cases source with
    | cons h tail =>
      intro row listed
      rcases List.mem_cons.mp listed with rfl | later
      · exact ownedAuthorizationAbsent h owned
      · exact ih tail clean row later
  | native _ _ ih =>
    cases source with
    | cons _ tail =>
      intro row listed
      rcases List.mem_cons.mp listed with rfl | later
      · exact clean _ List.mem_cons_self
      · exact ih tail (fun r mem => clean r (List.mem_cons_of_mem _ mem)) row later

/-- Full-local verification owns the Sapling authorization independently of
native attachments. The exact woven packet has neither native Sapling batch,
by constructor provenance of every inserted state row and residual row. -/
theorem finishAuthorizationOfAligned {scope trees jobs slots rows residual}
    (source : Slots (coveredPlan scope) trees jobs slots) (aligned : Aligned slots residual rows)
    (clean : ∀ row ∈ residual, row.saplingAuthorization = none ∧ row.saplingV4Authorization = none) :
    HistoricalFinish.AuthorizationSource (.actionFull true) scope rows := by
  have absent := packetAuthorizationAbsent source aligned clean
  exact ⟨fun _ r listed => (absent r listed).1, fun _ r listed => (absent r listed).2,
    fun impossible => Bool.noConfusion impossible, fun impossible => Bool.noConfusion impossible⟩

end Zcash.Runtime.NU8Capacity.SourceHistorical
