module

public import Zcash.Runtime.NU8HistoricalFinishDigests
public import Zcash.Validation.Historical.ConcreteBlakeProofs
public import Zcash.Validation.Historical.LocalStateVerdicts
import all Zcash.Validation.Historical.LocalTrees

@[expose] public section

namespace Zcash.Runtime.NU8Capacity

open Zcash.Validation.Historical Zcash.Primitives Zcash.Primitives.Historical LocalState

private def ScriptRow (scope : MixedBlockValidation.Prepared) (row : Receipt) : Prop :=
  ScriptLocal.combined.check [row] = true ∧ ∃ work,
    ScriptExecution.inspect scope.commitments.projection scope.prepared row = .ok work ∧
    ScriptExecution.messages Blake2b256.Model.hash work = .ok ()

private theorem quietRow {scope row} (kind : row.job.kind ≠ .scripts)
    (empty : row.scriptExecution = none) : ScriptRow scope row := by
  refine ⟨by simp [ScriptLocal.Profile.check, empty], [], ?_, rfl⟩
  simp [ScriptExecution.inspect, ScriptExecution.selected, kind, empty]

private theorem treeQuiet {scope} {tree : LocalTrees.Result scope} {job row}
    (found : tree.receipt job = some row) : row.scriptExecution = none := by
  cases kind : job.kind <;> simp [LocalTrees.Result.receipt, kind] at found
  any_goals
    subst row
    rfl
  case historyAppend =>
    cases h : tree.history <;> simp [h] at found
    subst row
    rfl

set_option maxHeartbeats 800000 in
private theorem localRow {p : Plan} {trees job slot value sha blake parent cursor time}
    (source : MixedBlockValidation.PreparedSource sha blake parent cursor time p.scope)
    (verdicts : p.mode.verdicts = true)
    (origin : Slot.Source p trees job slot) (owned : slot.localResult = some value) :
    ScriptRow p.scope value.receipt := by
  have same := (origin.receipt_shape source owned).1.1
  have quiet (owner : p.mode.owner job.kind ≠ .scripts) : value.receipt.job.kind ≠ .scripts := by
    rw [same]
    intro kind
    apply owner
    simp [kind, Mode.owner, verdicts]
  rcases origin with ⟨_, origin⟩
  cases owner : p.mode.owner job.kind <;> rw [owner] at origin
  case native => cases origin.symm.trans owned
  case tree =>
    obtain ⟨tree, row, _, found, agrees⟩ := origin
    have noScript := quiet (by rw [owner]; decide)
    cases Option.some.inj (owned.symm.trans agrees)
    exact quietRow noScript (treeQuiet found)
  case scripts =>
    obtain ⟨w, made, agrees⟩ := origin
    cases Option.some.inj (owned.symm.trans agrees)
    have checked := LocalScript.produce_sound made
    obtain ⟨_, inspected, replay⟩ := checked.inspect
    exact ⟨checked.combined_check, _, inspected, ConcreteBlake.hash_model ▸ replay⟩
  all_goals
    obtain ⟨w, _, agrees⟩ := origin
    have noScript := quiet (by rw [owner]; decide)
    cases Option.some.inj (owned.symm.trans agrees)
    exact quietRow noScript rfl

private theorem slotScripts {p : Plan} {trees jobs slots sha blake parent cursor time}
    (source : MixedBlockValidation.PreparedSource sha blake parent cursor time p.scope)
    (verdicts : p.mode.verdicts = true) (sites : Slots p trees jobs slots)
    {residual rows} (aligned : Aligned slots residual rows)
    (shaped : ExactNativeReceiptShapes p.scope.prepared ((slots.filter Slot.native).map Slot.job) residual)
    (clean : ∀ row ∈ residual, row.scriptExecution = none) : ∀ row ∈ rows, ScriptRow p.scope row := by
  induction sites generalizing residual rows with
  | nil => cases aligned; simp
  | @cons job slot jobs slots head _ ih =>
    cases aligned with
    | owned owned next =>
      have tail : ExactNativeReceiptShapes p.scope.prepared ((slots.filter Slot.native).map Slot.job) residual := by
        simpa [Slot.native, owned] using shaped
      intro row mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact localRow source verdicts head owned
      · exact ih next tail clean row rest
    | native vacant next =>
      rename_i residual rows row
      have native := head.native
      simp [Slot.native, vacant, Mode.external] at native
      have relevant : job.kind ≠ .scripts := fun eq => by
        simp [eq, Mode.owner, verdicts] at native
      have facts : SourceReceiptShape p.scope.prepared job row ∧
          ExactNativeReceiptShapes p.scope.prepared ((slots.filter Slot.native).map Slot.job) residual := by
        simpa [Slot.native, vacant, head.1, ExactNativeReceiptShapes] using shaped
      intro r mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact quietRow (facts.1.1.1.symm ▸ relevant) (clean _ List.mem_cons_self)
      · exact ih next facts.2 (fun r mem => clean r (List.mem_cons_of_mem _ mem)) r rest

private theorem checkedScriptRows {scope rows} (each : ∀ row ∈ rows, ScriptRow scope row) :
    ScriptLocal.combined.check rows = true ∧ ∃ work,
    ScriptExecution.collect scope.commitments.projection scope.prepared rows = .ok work ∧
    ScriptExecution.messages Blake2b256.Model.hash work = .ok () := by
  have append {a b : List ScriptExecution.Work}
      (first : ScriptExecution.messages Blake2b256.Model.hash a = .ok ())
      (rest : ScriptExecution.messages Blake2b256.Model.hash b = .ok ()) :
      ScriptExecution.messages Blake2b256.Model.hash (a ++ b) = .ok () := by
    induction a with
    | nil => exact rest
    | cons w ws ih =>
      simp only [ScriptExecution.messages, bind, Except.bind] at first ⊢
      split at first <;> simp_all [ScriptExecution.messages, bind, Except.bind]
  induction rows with
  | nil => exact ⟨rfl, [], rfl, rfl⟩
  | cons row rest ih =>
    obtain ⟨first, a, inspected, messages⟩ := each row List.mem_cons_self
    obtain ⟨tail, b, collected, checked⟩ := ih (fun r mem => each r (List.mem_cons_of_mem _ mem))
    have one : ScriptLocal.combined.enabled = true := rfl
    simp only [ScriptLocal.Profile.check, one, Bool.not_true, Bool.false_or, List.all_cons, List.all_nil,
      Bool.and_true] at first tail ⊢
    exact ⟨by rw [first,tail]; rfl, a ++ b,
      by simp [ScriptExecution.collect, inspected, collected, bind, Except.bind, pure, Except.pure],
      append messages checked⟩

/-- The selected Script producer supplies both the profile preflight and
    signing/VM replay from the same woven rows. Residual attachments are
    prohibited; no Script provider, cache or replay-success premise is used. -/
theorem local_packet_scripts {p : LocalState.Plan} {out : Produced p} {residual packet sha blake parent cursor time}
    (source : MixedBlockValidation.PreparedSource sha blake parent cursor time p.scope)
    (verdicts : p.mode.verdicts = true) (produced : p.produce = .ok out)
    (woven : p.materialize out residual = .ok packet)
    (shapes : ExactNativeReceiptShapes p.scope.prepared p.residualJobs residual)
    (clean : ∀ row ∈ residual, row.scriptExecution = none) (job : Nat) :
    ScriptLocal.combined.check packet.receipts = true ∧
      ScriptExecution.checkM (m := Id) ConcreteBlake.exchange job p.scope.commitments.projection p.scope.prepared
        packet.receipts = .ok () := by
  have sites := (Plan.produce_source produced).slots
  obtain ⟨aligned, _⟩ := Plan.materialize_source_shapes source produced woven shapes
  have selected := slotScripts source verdicts sites aligned
    (by simpa only [sites.native_schedule, Plan.residualJobs, Plan.jobs] using shapes) clean
  obtain ⟨gate, work, collect, run⟩ := checkedScriptRows selected
  refine ⟨gate, ?_⟩
  rw [ScriptExecution.checkM_eq_pure _ _ ConcreteBlake.exchange_truth]
  simp [ScriptExecution.check, collect, run]

end Zcash.Runtime.NU8Capacity
