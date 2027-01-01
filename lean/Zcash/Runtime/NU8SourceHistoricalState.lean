module

public import Zcash.Runtime.NU8SourceHistoricalRows
public import Zcash.Runtime.Historical.LocalSourceRecovery
public import Zcash.Validation.Historical.LocalScriptSource
public import Zcash.Validation.Historical.LocalStateVerdicts
import all Zcash.Validation.Historical.LocalTrees

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.SourceHistorical

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Upgrades.Historical LocalState JoinSplitPlan
open Zcash.Runtime.Historical.BranchProbe
open Zcash.Runtime.Historical.BranchProbe.LocalOriginalRows

/-- Original V6 coinbase notes under the V3 recovery relation. -/
def IronwoodRecoverySource (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  ∃ view : Zcash.Transaction.V6.View,
    scope.commitments.projection.view.transactions.head? = some (.v6 view) ∧ view.ironwood.actions ≠ [] ∧
    LocalIronwoodRecovery.Bound scope job view ∧
    ∀ action ∈ view.ironwood.actions, LocalIronwoodRecovery.InCoinbase view action ∧
      ∃ note, Zcash.Pools.Orchard.Recovery.Related Zcash.Pools.Orchard.Recovery.LocalExec.primitives
        (action.materialize view.bytes) note

private theorem ironwoodSelect {scope job} (source : IronwoodRecoverySource scope job) : LocalState.IronwoodInput scope job := by
  obtain ⟨v, head, active, bound, outputs⟩ := source
  exact ⟨v, IronwoodRecovery.selected_some.mpr ⟨head, active⟩, bound, outputs⟩

/-- Original V5 coinbase notes under the V2 recovery relation. -/
def OrchardRecoverySource (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  ∃ view : Zcash.Transaction.V5.View,
    scope.commitments.projection.view.transactions.head? = some (.v5 view) ∧
    view.orchard.actions ≠ [] ∧ view.orchard.tail.isSome = true ∧
    LocalOrchardRecovery.Bound scope job view ∧
    ∀ action ∈ view.orchard.actions, LocalOrchardRecovery.InCoinbase view action ∧
      ∃ note, Zcash.Pools.Orchard.Recovery.V2.Related Zcash.Pools.Orchard.Recovery.V2.primitives
        (action.materialize view.bytes) note

private theorem orchardSelect {scope job} (source : OrchardRecoverySource scope job) :
    LocalOrchardRecovery.InputSource scope job := by
  obtain ⟨v, head, active, tail, bound, outputs⟩ := source
  refine ⟨v, ?_, bound, outputs⟩
  cases txs : scope.commitments.projection.view.transactions with
  | nil => simp [txs] at head
  | cons first rest =>
    have same : first = .v5 v := by simpa [txs] using head
    subst first
    have present : v.orchard.tail ≠ none := fun h => by simp [h] at tail
    simp [LocalOrchardRecovery.selected, txs, active, present]

/-- Independent facts for the original selected state-production jobs. -/
structure StateSource (scope : MixedBlockValidation.Prepared) : Prop where
  slot : ∀ job ∈ (coveredPlan scope).jobs, match (coveredPlan scope).mode.owner job.kind with
    | .native | .tree => True
    | .saplingRecovery => WorkerCompletion.LocalSourceRecovery.SaplingInputSource scope job
    | .ironwoodRecovery => IronwoodRecoverySource scope job
    | .orchardRecovery => OrchardRecoverySource scope job
    | .header => LocalHeader.InputSource scope job
    | .scripts => LocalScript.ContextualSpend scope job
    | .commitment => LocalCommitment.InputSource scope job

theorem StateSource.input {scope} (canonical : CanonicalPlan scope.prepared)
    (source : StateSource scope) (trees : LocalTrees.InputSource scope) : (coveredPlan scope).InputSource := by
  refine ⟨canonical, fun _ => trees, ?_⟩
  intro job listed
  have primitive := source.slot job listed
  cases h : (coveredPlan scope).mode.owner job.kind <;> rw [h] at primitive
  · trivial
  · trivial
  · exact primitive.input
  · exact ironwoodSelect primitive
  · exact orchardSelect primitive
  · exact primitive
  · exact primitive.input
  · exact primitive

private theorem treeQuiet {scope : MixedBlockValidation.Prepared} {tree : LocalTrees.Result scope} {job row}
    (found : tree.receipt job = some row) : row.sproutProof = none ∧ row.sproutSignature = none := by
  cases kind : job.kind <;> simp [LocalTrees.Result.receipt, kind] at found <;> try (subst row; exact ⟨rfl, rfl⟩)
  cases history : tree.history <;> simp [history] at found
  subst row
  exact ⟨rfl, rfl⟩

private theorem ownedQuiet {p : Plan} {trees job slot value}
    (source : Slot.Source p trees job slot) (owned : slot.localResult = some value) :
    joinSplitKind value.receipt.job.kind = false ∧
      value.receipt.sproutProof = none ∧ value.receipt.sproutSignature = none := by
  have slot := source.2
  cases h : p.mode.owner job.kind <;> rw [h] at slot
  · cases slot.symm.trans owned
  · obtain ⟨tree, row, _, found, same⟩ := slot
    cases Option.some.inj (owned.symm.trans same)
    have jobEq := (successful_receipt_shape _ _ _ (tree.receipt_shape found).2.1).1.1
    have noSprout : joinSplitKind job.kind = false := by cases kind : job.kind <;> simp_all [joinSplitKind, Mode.owner]
    exact ⟨by change joinSplitKind row.job.kind = false; rwa [jobEq], treeQuiet found⟩
  all_goals
    obtain ⟨w, made, same⟩ := slot
    cases Option.some.inj (owned.symm.trans same)
    have noSprout : joinSplitKind job.kind = false := by cases kind : job.kind <;> simp_all [joinSplitKind, Mode.owner]
    refine ⟨?_, rfl, rfl⟩
    change joinSplitKind w.receipt.job.kind = false
    first
    | change joinSplitKind w.job.kind = false
      rwa [(LocalSaplingRecovery.produce_sound made).job_eq]
    | rwa [(LocalIronwoodRecovery.produce_sound made).receipt_job]
    | rwa [(LocalOrchardRecovery.produce_sound made).receipt_job]
    | change joinSplitKind w.job.kind = false
      rwa [(LocalHeader.produce_sound made).job_eq]
    | obtain ⟨_, _, _, _, execution, _⟩ := LocalScript.produce_sound made
      change joinSplitKind w.execution.job.kind = false
      rw [execution]
      exact noSprout
    | change joinSplitKind w.job.kind = false
      rwa [(LocalCommitment.produce_sound made).job_eq]

private theorem quietReceipt {row : Receipt} (kind : joinSplitKind row.job.kind = false)
    (proof : row.sproutProof = none) (signature : row.sproutSignature = none) :
    receiptSelected row = false := by
  cases h : row.job.kind <;> simp_all [receiptSelected, joinSplitKind]

/-- Materialization inserts only locally owned state rows, none of which
can change or spoof an original JoinSplit reply. -/
theorem alignedJoinSplits {p : Plan} {trees jobs slots rows residual}
    (slotsSource : Slots p trees jobs slots) (aligned : Aligned slots residual rows) :
    rows.filter receiptSelected = residual.filter receiptSelected := by
  induction aligned generalizing jobs with
  | nil => rfl
  | owned owned _ ih =>
    cases slotsSource with
    | cons h tail =>
      obtain ⟨kind, proof, signature⟩ := ownedQuiet h owned
      simp only [List.filter_cons, quietReceipt kind proof signature, Bool.false_eq_true, ↓reduceIte, ih tail]
  | native _ _ ih =>
    cases slotsSource with
    | cons _ rest => simp only [List.filter_cons, ih rest]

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

end Zcash.Runtime.NU8Capacity.SourceHistorical
