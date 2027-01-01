module

public import Zcash.Runtime.Historical.LocalOriginalRowsSchedule
public import Zcash.Runtime.Historical.WorkerCompletionOwnedScript
public import Zcash.Runtime.Historical.RetainedReplay
public import Zcash.Validation.Historical.LocalStateVerdicts
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Validation.Historical.LocalTrees

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalOriginalRows

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Upgrades.Historical JoinSplitPlan WorkerAuthorization
open MixedBlockValidation (PreparedSource ReceiptMode)
open Zcash.Validation.Historical.LocalState
open Zcash.Chain.Historical.Branch (Interpreters)

def saplingVersion (scope : MixedBlockValidation.Prepared) : Zcash.Pools.Sapling.Recovery.Local.Version :=
  if scope.prepared.effective.sapling.plaintextVersion = 2 then .v2 else .v1

/-- The selected original coinbase and exact plaintext recovery relations,
without an executable selector or recovery success premise. -/
def SaplingSource (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  ∃ (view : LocalSaplingRecovery.TransactionView),
    let source : LocalSaplingRecovery.Occurrence := ⟨view, saplingVersion scope, branchId scope.prepared.era⟩
    LocalSaplingRecovery.SelectedSource scope.commitments.projection scope.prepared job source ∧
    ∀ out ∈ view.outputs, LocalSaplingRecovery.InTransaction source out ∧
      ∃ note calls, (Zcash.Pools.Sapling.Recovery.Local.program source.version
        (out.input view.original.cursor.bytes)).ExactTrace Zcash.Pools.Sapling.Recovery.localPrimitives note calls

private theorem saplingSelect {scope job} (source : SaplingSource scope job) : LocalState.SaplingInput scope job := by
  obtain ⟨view, selected, outputs⟩ := source
  let occurrence : LocalSaplingRecovery.Occurrence := ⟨view, saplingVersion scope, branchId scope.prepared.era⟩
  change LocalSaplingRecovery.SelectedSource scope.commitments.projection scope.prepared job occurrence at selected
  have selectable : LocalSaplingRecovery.TransactionView.select view.original = some view := by
    cases view with
    | v4 => rfl
    | modern view => cases view <;> rfl
  obtain ⟨tx, projected, bound⟩ := selected.projected
  have original : scope.commitments.projection.view.transactions.head? = some view.original := selected.original
  refine ⟨⟨occurrence, selected⟩, ?_, outputs⟩
  unfold LocalSaplingRecovery.select
  split
  · rename_i v t head dto
    cases Option.some.inj (head.symm.trans original)
    cases Option.some.inj (dto.symm.trans projected)
    split
    · rename_i absent
      rw [selectable] at absent
      cases absent
    · rename_i v present
      cases Option.some.inj (present.symm.trans selectable)
      exact dite_eq_left bound
  · rename_i exclude
    exact (exclude _ _ original projected).elim

/-- Original V6 Ironwood coinbase notes under the V3 recovery relation. -/
def IronwoodSource (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  ∃ view : Zcash.Transaction.V6.View,
    scope.commitments.projection.view.transactions.head? = some (.v6 view) ∧ view.ironwood.actions ≠ [] ∧
    LocalIronwoodRecovery.Bound scope job view ∧
    ∀ action ∈ view.ironwood.actions, LocalIronwoodRecovery.InCoinbase view action ∧
      ∃ note, Zcash.Pools.Orchard.Recovery.Related Zcash.Pools.Orchard.Recovery.LocalExec.primitives
        (action.materialize view.bytes) note

private theorem ironwoodSelect {scope job} (source : IronwoodSource scope job) : LocalState.IronwoodInput scope job := by
  obtain ⟨v, head, active, bound, outputs⟩ := source
  exact ⟨v, IronwoodRecovery.selected_some.mpr ⟨head, active⟩, bound, outputs⟩

/-- Original V5 Orchard coinbase notes under the V2 recovery relation. -/
def OrchardSource (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  ∃ view : Zcash.Transaction.V5.View,
    scope.commitments.projection.view.transactions.head? = some (.v5 view) ∧
    view.orchard.actions ≠ [] ∧ view.orchard.tail.isSome = true ∧
    LocalOrchardRecovery.Bound scope job view ∧
    ∀ action ∈ view.orchard.actions, LocalOrchardRecovery.InCoinbase view action ∧
      ∃ note, Zcash.Pools.Orchard.Recovery.V2.Related Zcash.Pools.Orchard.Recovery.V2.primitives
        (action.materialize view.bytes) note

private theorem orchardSelect {scope job} (source : OrchardSource scope job) :
    LocalOrchardRecovery.InputSource scope job := by
  obtain ⟨v, head, active, tail, bound, outputs⟩ := source
  refine ⟨v, ?_, bound, outputs⟩
  cases txs : scope.commitments.projection.view.transactions with
  | nil => simp [txs] at head
  | cons first rest =>
    have same : first = .v5 v := by simpa [txs] using head
    subst first
    obtain ⟨bundle, present⟩ := Option.isSome_iff_exists.mp tail
    simp [LocalOrchardRecovery.selected, txs, active, present]

/-- Independent source meaning for each locally selected slot. The tree
operator domain is supplied separately from original append/history facts. -/
structure StatePrimitiveSource (scope : MixedBlockValidation.Prepared) : Prop where
  slot : ∀ job ∈ (coveredPlan scope).jobs, match (coveredPlan scope).mode.owner job.kind with
    | .native | .tree => True
    | .saplingRecovery => SaplingSource scope job
    | .ironwoodRecovery => IronwoodSource scope job
    | .orchardRecovery => OrchardSource scope job
    | .header => LocalHeader.InputSource scope job
    | .scripts => LocalScript.InputSource scope job
    | .commitment => LocalCommitment.InputSource scope job

structure Source (deployment : Ed25519Deployment) (phgr : PHGR.SelectedKey)
    (groth : Groth16.SelectedSproutKey) (scope : MixedBlockValidation.Prepared) : Prop where
  joinSplit : JoinSplitSource deployment phgr groth scope
  state : StatePrimitiveSource scope

theorem StatePrimitiveSource.input {scope} (canonical : CanonicalPlan scope.prepared)
    (trees : LocalTrees.InputSource scope) (source : StatePrimitiveSource scope) : (coveredPlan scope).InputSource := by
  refine ⟨canonical, fun _ => trees, ?_⟩
  intro job listed
  have primitive := source.slot job listed
  cases h : (coveredPlan scope).mode.owner job.kind <;> rw [h] at primitive
  · trivial
  · trivial
  · exact saplingSelect primitive
  · exact ironwoodSelect primitive
  · exact orchardSelect primitive
  · exact primitive
  · exact primitive
  · exact primitive

private theorem treeQuiet {scope : MixedBlockValidation.Prepared} {tree : LocalTrees.Result scope} {job row}
    (found : tree.receipt job = some row) : row.sproutProof = none ∧ row.sproutSignature = none := by
  cases kind : job.kind <;> simp [LocalTrees.Result.receipt, kind] at found <;> try (subst row; exact ⟨rfl, rfl⟩)
  cases history : tree.history <;> simp [history] at found
  subst row
  exact ⟨rfl, rfl⟩

private theorem quietSelection {row : Receipt} (kind : joinSplitKind row.job.kind = false)
    (proof : row.sproutProof = none) (signature : row.sproutSignature = none) : receiptSelected row = false := by
  cases h : row.job.kind <;> simp_all [receiptSelected, joinSplitKind]

private theorem ownedQuiet {p : Plan} {trees job slot value}
    (source : Slot.Source p trees job slot) (owned : slot.localResult = some value)
    (shape : SourceReceiptShape p.scope.prepared job value.receipt) : receiptSelected value.receipt = false := by
  have owner : p.mode.owner job.kind ≠ .native := by
    intro native
    have none := source.2
    rw [native] at none
    cases none.symm.trans owned
  have kind : joinSplitKind value.receipt.job.kind = false := by
    rw [shape.1.1]
    cases h : job.kind <;> simp_all [joinSplitKind, Mode.owner]
  have made := source.2
  cases h : p.mode.owner job.kind <;> rw [h] at made
  · exact (owner h).elim
  · obtain ⟨tree, row, _, found, same⟩ := made
    cases Option.some.inj (owned.symm.trans same)
    exact quietSelection kind (treeQuiet found).1 (treeQuiet found).2
  all_goals
    obtain ⟨w, _, same⟩ := made
    cases Option.some.inj (owned.symm.trans same)
    exact quietSelection kind rfl rfl

theorem alignedJoinSplits {p : Plan} {trees jobs slots rows residual}
    (slotsSource : Slots p trees jobs slots) (aligned : Aligned slots residual rows)
    (shapes : ExactNativeReceiptShapes p.scope.prepared jobs rows) :
    rows.filter receiptSelected = residual.filter receiptSelected := by
  induction aligned generalizing jobs with
  | nil => rfl
  | owned owned _ ih =>
    cases slotsSource with
    | cons h tail =>
      simp only [List.filter_cons, ownedQuiet h owned shapes.1, Bool.false_eq_true, ↓reduceIte, ih tail shapes.2]
  | native _ _ ih =>
    cases slotsSource with
    | cons _ rest => simp only [List.filter_cons, ih rest shapes.2]

theorem inventoryMatches {inventory : Inventory} (known : ∀ call ∈ inventory.calls, CallKind call) :
    JoinSplitPlan.Matches inventory.calls ((inventory.calls.map callReceipt).filter receiptSelected) := by
  generalize eq : inventory.calls = calls at *
  clear eq inventory
  induction calls with
  | nil => exact .nil
  | cons c cs ih =>
    have k := known c List.mem_cons_self
    have keep : receiptSelected (callReceipt c) = true := by
      cases c with
      | signature auth =>
        change auth.job.kind = .joinSplitSignature at k
        simp [callReceipt, receiptSelected, AuthorizationCall.receipt, k]
      | proof p =>
        rcases k with h | h <;> simp [callReceipt, receiptSelected, ProofCall.localReceipt, h]
    simp only [List.map_cons, List.filter_cons, keep, ↓reduceIte]
    exact .cons (callReceipt_matches c) (ih (fun c hit => known c (List.mem_cons_of_mem _ hit)))

/-- Receipt generation for the dedicated full local route. Every row is in
one exact ordered schedule; none is a native consensus verdict. -/
structure Realization (providers : Providers) (scope : MixedBlockValidation.Prepared) extends Schedules providers scope where
  produced : Produced (selectedPlan providers scope)
  packet : Materialized (selectedPlan providers scope)
  produce : (selectedPlan providers scope).produce = .ok produced
  materialize : (selectedPlan providers scope).materialize produced signedRows = .ok packet
  aligned : Aligned produced.slots signedRows packet.receipts
  captureSchedule : CaptureRows providers scope signedRows signedRows
  stateSchedule : StateRows providers scope signedRows packet.receipts
  shapes : ExactNativeReceiptShapes scope.prepared (providers.receiptMode.jobs scope) packet.receipts
  scriptCheck : providers.script.check packet.receipts = true
  scripts : WorkerCompletion.ScriptChecks Blake2b256.hash scope packet.receipts
  joinSplitMatches : JoinSplitPlan.Matches inventory.calls (packet.receipts.filter receiptSelected)
  fold : Completion
  folded : SourceReceiptCompletion scope.prepared (providers.receiptMode.jobs scope) packet.receipts 0 fold

abbrev Realization.finishedRows {providers scope} (r : Realization providers scope) : List Receipt := r.packet.receipts

theorem Realization.jobs {providers scope} (r : Realization providers scope) :
    r.finishedRows.map Receipt.job = providers.receiptMode.jobs scope := receipt_jobs_eq r.shapes

theorem Realization.finishedPositive {providers scope} (r : Realization providers scope) :
    r.finishedRows.all (·.ok) = true := rowsPositive r.shapes

theorem Realization.selectedSprout {providers scope} (r : Realization providers scope)
    (trees : providers.state.trees = true) :
    ∃ ready, MixedBlockValidation.prepareSprout scope = .ok ready ∧ r.produced.sprout = some ready := by
  have source := (Plan.produce_source r.produce).trees
  simp only [selectedPlan, trees, ↓reduceIte] at source
  obtain ⟨tree, made, found⟩ := source
  have selected := (LocalTrees.produce_steps made).sprout
  exact ⟨tree.sproutReady, by simp [MixedBlockValidation.prepareSprout, selected, Except.mapError],
    by simp [Produced.sprout, found]⟩

theorem Realization.joinSplit {providers scope m cursor} (r : Realization providers scope)
    (blake : m.blake = Blake2b256.hash)
    (original : MixedBlockProjection.Source m.sha m.blake cursor scope.commitments.projection) :
    WorkerCompletion.JoinSplitSource m scope r.finishedRows := by
  refine ⟨⟨cursor, original⟩, ?_⟩
  intro inventory planned
  rw [blake] at planned
  cases Except.ok.inj (r.planned.symm.trans planned)
  exact r.joinSplitMatches

/-- The independent original sources produce the exact vectors used by the
existing normalizers and local state worker. Tree stages use their own
source-derived lower-level domain. -/
theorem realize {check providers deployment phgr groth scope parent cursor time}
    (configured : LocalSelection check (.local deployment) providers)
    (script : providers.script = ScriptLocal.combined)
    (original : PreparedSource Sha256.hash Blake2b256.hash parent cursor time scope)
    (supported : deployment.supports scope.prepared.era = true)
    (formats : ∀ tx ∈ scope.prepared.block.transactions,
      SourceTransactionFormat scope.prepared.era tx ∧ SourceBranchAuthorization scope.prepared.era tx)
    (trees : LocalTrees.InputSource scope) (source : Source deployment phgr groth scope) :
    Nonempty (Realization providers scope) := by
  obtain ⟨s⟩ := schedules configured original supported formats source.joinSplit
  have input : (selectedPlan providers scope).InputSource := by
    rw [selectedPlan_eq configured]
    exact source.state.input original.binding.2.2.2 trees
  obtain ⟨out, packet, fold, made, woven, aligned, _, folded⟩ :=
    (selectedPlan providers scope).complete_from_source original input s.residualShapes
  have shapes := ((selectedPlan providers scope).materialize_source_shapes original made woven s.residualShapes).2
  have verdicts : providers.state.verdicts = true := by rw [configured.state]; rfl
  have enabled : providers.state.enabled = true := by rw [configured.state]; rfl
  obtain ⟨scripts, checked⟩ := WorkerCompletion.materializedScripts verdicts made woven s.residualShapes
    (Slot.Source.receipt_shape original) s.clean
  have matching : JoinSplitPlan.Matches s.inventory.calls (packet.receipts.filter receiptSelected) := by
    rw [alignedJoinSplits (Plan.produce_source made).slots aligned shapes, s.signed_eq]
    exact inventoryMatches (fun _ => callKind_of_plan s.planned)
  exact ⟨⟨s, out, packet, made, woven, aligned, .ofLocalVerdicts verdicts s.clean,
    .assembled enabled made woven, shapes, script.symm ▸ checked, scripts, matching, fold, folded⟩⟩

/-- A retained row vector with the exact finished schedule projects to the
same empty external vector as an ordinary raw candidate. -/
theorem suppliedRows_replay {providers scope rows} (s : Schedules providers scope)
    (jobs : rows.map Receipt.job = providers.receiptMode.jobs scope) : suppliedRows providers true rows = [] := by
  have projected := replayReceipts_jobs providers rows
  rw [jobs, s.wire] at projected
  exact List.map_eq_nil_iff.mp projected

end Zcash.Runtime.Historical.BranchProbe.LocalOriginalRows
