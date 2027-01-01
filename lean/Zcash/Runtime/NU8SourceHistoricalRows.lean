module

public import Zcash.Runtime.Historical.LocalOriginalRowsJoinSplit
public import Zcash.Runtime.NU8HistoricalAttemptAuthorize
public import Zcash.Runtime.Historical.WorkerInventory
import all Zcash.Runtime.Historical.WorkerInventory

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.SourceHistorical

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Runtime.Historical JoinSplitPlan BranchProbe.LocalOriginalRows
open MixedBlockValidation (PreparedSource ReceiptMode coveredActionJob)

abbrev coveredPlan (scope : MixedBlockValidation.Prepared) : LocalState.Plan :=
  ⟨AuthorizationMode.covered.state, .actionFull true, scope⟩

/-- The selected Sapling and Action owners remove the original authorization
jobs, and the local state workers leave exactly the Sprout slots. -/
theorem covered_residual {scope : MixedBlockValidation.Prepared} {before receivedAt}
    (canonical : CanonicalPlan scope.prepared)
    (ready : prepareBlock before scope.commitments.projection.block receivedAt = .ok scope.prepared) :
    (coveredPlan scope).residualJobs = scope.prepared.jobs.filter (joinSplitKind ∘ Job.kind) := by
  simp only [coveredPlan, LocalState.Plan.residualJobs, LocalState.Plan.jobs, ReceiptMode.jobs_actionFull,
    List.filter_filter, Bool.not_true, Bool.false_or]
  apply List.filter_congr
  intro job listed
  obtain ⟨orchard, ironwood⟩ := RedPallas.canonicalJob_notSignature canonical listed
  have active := BranchProbe.WorkerInventory.ownedAction ready job listed
  cases kind : job.kind <;> simp_all [joinSplitKind, Function.comp_def, ActionAuthorization.isActionVerify,
    coveredActionJob, AuthorizationMode.covered, LocalState.Mode.external, LocalState.Mode.owner] <;> decide

private theorem filterShapes {prepared jobs rows} (shapes : ExactNativeReceiptShapes prepared jobs rows)
    (keep : Job → Bool) :
    ExactNativeReceiptShapes prepared (jobs.filter keep) (rows.filter (keep ∘ Receipt.job)) := by
  induction jobs generalizing rows with
  | nil => cases rows with | nil => trivial | cons => exact shapes.elim
  | cons j js ih =>
    cases rows with
    | nil => exact shapes.elim
    | cons r rs =>
      have tail := ih shapes.2
      have job := shapes.1.1.1
      cases h : keep j with
      | false => simpa only [List.filter_cons, Function.comp_apply, job, h, Bool.false_eq_true, ↓reduceIte] using tail
      | true => simpa only [List.filter_cons, Function.comp_apply, job, h, ↓reduceIte, ExactNativeReceiptShapes]
          using And.intro shapes.1 tail

private theorem allKinds {inventory : Inventory} (known : ∀ call ∈ inventory.calls, CallKind call) :
    (∀ row ∈ inventory.calls.map callReceipt, joinSplitKind row.job.kind = true) ∧
    ((inventory.calls.map callReceipt).filter (fun row => row.job.kind == .joinSplitSignature) =
      inventory.map (fun tx => tx.authorization.receipt true)) ∧
    ((inventory.calls.map callReceipt).filter (fun row => proofSlot row.job.kind) =
      inventory.flatMap (fun tx => tx.proofs.map ProofCall.localReceipt)) := by
  induction inventory with
  | nil => exact ⟨by simp [Inventory.calls], rfl, rfl⟩
  | cons tx rest ih =>
    have auth : tx.authorization.job.kind = .joinSplitSignature := known (.signature tx.authorization)
      (by simp [Inventory.calls])
    have proof (row : ProofCall) (mem : row ∈ tx.proofs) : row.job.kind = .phgr ∨ row.job.kind = .sproutGroth16 :=
      known (.proof row) (by simp [Inventory.calls, mem])
    obtain ⟨tailKinds, tailSigs, tailProofs⟩ := ih (fun c hit => known c (by exact List.mem_append_right _ hit))
    have noSig : (tx.proofs.map ProofCall.localReceipt).filter (fun row => row.job.kind == .joinSplitSignature) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro row hit
      obtain ⟨p, mem, rfl⟩ := List.mem_map.mp hit
      rcases proof p mem with h | h <;> simp [ProofCall.localReceipt, h] <;> decide
    have allProof : (tx.proofs.map ProofCall.localReceipt).filter (fun row => proofSlot row.job.kind) =
        tx.proofs.map ProofCall.localReceipt := by
      apply List.filter_eq_self.mpr
      intro row hit
      obtain ⟨p, mem, rfl⟩ := List.mem_map.mp hit
      rcases proof p mem with h | h <;> simp [ProofCall.localReceipt, Function.comp_def, h, proofSlot]
    have front : ((Inventory.calls (tx :: rest)).map callReceipt) = tx.authorization.receipt true ::
        tx.proofs.map ProofCall.localReceipt ++ (Inventory.calls rest).map callReceipt := by
      simp only [Inventory.calls, List.flatMap_cons, List.cons_append, List.map_cons, List.map_append, List.map_map]
      rfl
    rw [front]
    refine ⟨?_, ?_, ?_⟩
    · intro r mem
      rcases List.mem_cons.mp mem with rfl | tail
      · simp [AuthorizationCall.receipt, auth, joinSplitKind]
      · rcases List.mem_append.mp tail with hit | hit
        · obtain ⟨p, listed, rfl⟩ := List.mem_map.mp hit
          rcases proof p listed with h | h <;> simp [ProofCall.localReceipt, h, joinSplitKind]
        · exact tailKinds _ hit
    · have keep : ((tx.authorization.receipt true).job.kind == .joinSplitSignature) = true := by
        change (tx.authorization.job.kind == .joinSplitSignature) = true
        rw [auth]; decide
      simp only [List.filter_cons, keep, ↓reduceIte, List.filter_append, noSig, tailSigs, List.map_cons]
      rfl
    · have skip : proofSlot (tx.authorization.receipt true).job.kind = false := by
        change proofSlot tx.authorization.job.kind = false
        rw [auth]; rfl
      simp only [List.filter_cons, skip, Bool.false_eq_true, ↓reduceIte, List.filter_append,
        allProof, tailProofs, List.flatMap_cons]

private theorem proofSelected {route : ProofRoute} (groth : route.groth16.mode = .standalone)
    (phgr : route.phgr.mode = .standalone) (kind : JobKind) :
    decide (route.owner kind ≠ .native) = proofSlot kind := by
  cases kind <;> simp [ProofRoute.owner, groth, phgr, proofSlot]

/-- The scheduled residual is synthesized from the original calls in their
canonical order. The empty physical vector is a consequence of standalone
ownership, not a bypass of local verification. -/
theorem scheduledRows {p : BranchProbe.Providers} {deployment phgr groth scope parent cursor time}
    (planEq : BranchProbe.localPlan p .fullLocal scope = coveredPlan scope)
    (state : p.state = AuthorizationMode.covered.state)
    (routeGroth : p.sproutGroth16 = .standalone groth) (routePhgr : p.sproutPhgr = .standalone phgr)
    (signatures : p.joinSplitSignatures = some (.standalone deployment))
    (original : PreparedSource Sha256.hash Blake2b256.hash parent cursor time scope)
    (ready : prepareBlock parent scope.commitments.projection.block time = .ok scope.prepared)
    (supported : deployment.supports scope.prepared.era = true)
    (source : JoinSplitSource deployment phgr groth scope) :
    ∃ inventory, (plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory) ∧
      let rows := inventory.calls.map callReceipt
      HistoricalNormalizationSource p .fullLocal scope [] rows ∧
      ExactNativeReceiptShapes scope.prepared (BranchProbe.localPlan p .fullLocal scope).residualJobs rows ∧
      ∀ row ∈ rows, row.scriptExecution = none := by
  obtain ⟨inventory, planned⟩ := plan_complete scope.prepared original.commitments.projection
  let signed := inventory.calls.map callReceipt
  let mode := LocalSignatureMode.standalone deployment
  let intermediate := mode.wireReceipts signed
  have callKinds {call : Call} (mem : call ∈ inventory.calls) : CallKind call := callKind_of_plan planned mem
  have kinds := allKinds (fun _ mem => callKinds mem)
  have g : p.proofs.groth16.mode = .standalone := by simp [BranchProbe.Providers.proofs, routeGroth, Groth16Route.mode]
  have h : p.proofs.phgr.mode = .standalone := by simp [BranchProbe.Providers.proofs, routePhgr, PhgrRoute.mode]
  have enabled : p.state.enabled = true := by rw [state]; rfl
  have jobsEq : historicalJobs p .fullLocal scope = (BranchProbe.localPlan p .fullLocal scope).residualJobs := by
    simp only [historicalJobs, BranchProbe.externalJobs, enabled, ↓reduceIte]
    rfl
  have scheduled : (BranchProbe.localPlan p .fullLocal scope).residualJobs = signed.map Receipt.job := by
    rw [planEq, covered_residual original.binding.2.2.2 ready]
    exact (source.jobs original planned).symm
  have residualShapes : ExactNativeReceiptShapes scope.prepared (BranchProbe.localPlan p .fullLocal scope).residualJobs signed := by
    rw [scheduled]
    exact callReceipt_shapes _ _ (fun _ mem => callKinds mem)
  have proofShapes : ExactNativeReceiptShapes scope.prepared
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures (historicalJobs p .fullLocal scope)) intermediate := by
    rw [signatures, jobsEq]
    exact filterShapes residualShapes (fun job => job.kind != .joinSplitSignature)
  have proofEq : intermediate = inventory.flatMap (fun tx => tx.proofs.map ProofCall.localReceipt) := by
    rw [← kinds.2.2]
    apply List.filter_congr
    intro row hit
    have kind := kinds.1 row hit
    cases eq : row.job.kind <;> simp_all [joinSplitKind, proofSlot] <;> decide
  have allProofs (tx : TransactionCalls) (listed : tx ∈ inventory) :
      tx.proofs.filter (fun row => decide (p.proofs.owner row.job.kind ≠ .native)) = tx.proofs := by
    apply List.filter_eq_self.mpr
    intro row hit
    have kind := callKinds (call := .proof row) (List.mem_flatMap.mpr
      ⟨tx, listed, List.mem_cons_of_mem _ (List.mem_map_of_mem hit)⟩)
    rw [proofSelected g h]
    rcases kind with eq | eq <;> simp [eq, proofSlot]
  have selected : inventory.selectedProofCalls p.proofs = inventory.flatMap TransactionCalls.proofs := by
    clear kinds proofEq proofShapes residualShapes scheduled jobsEq planned callKinds
    unfold Inventory.selectedProofCalls
    induction inventory with
    | nil => rfl
    | cons tx rest ih =>
      rw [List.flatMap_cons, List.flatMap_cons, allProofs tx List.mem_cons_self,
        ih (fun row hit => allProofs row (List.mem_cons_of_mem _ hit))]
  have standalone : ∀ row ∈ intermediate, p.proofs.owner row.job.kind = .standalone := by
    rw [proofEq]
    intro row hit
    obtain ⟨tx, found, hit⟩ := List.mem_flatMap.mp hit
    obtain ⟨pRow, atTx, rfl⟩ := List.mem_map.mp hit
    have kind := callKinds (call := .proof pRow) (List.mem_flatMap.mpr
      ⟨tx, found, List.mem_cons_of_mem _ (List.mem_map_of_mem atTx)⟩)
    rcases kind with eq | eq <;> simp [ProofCall.localReceipt, ProofRoute.owner, eq, g, h]
  have empty : p.proofs.wireReceipts intermediate = [] := by
    rw [p.proofs.wireReceipts_exact]
    apply List.filter_eq_nil_iff.mpr
    intro row hit
    simp [ProofRoute.external, standalone row hit]
  have proofs : ProofRoute.Source scope (JoinSplitSignatures.wireJobs p.joinSplitSignatures
      (historicalJobs p .fullLocal scope)) p.proofs (p.proofs.wireReceipts intermediate) intermediate := by
    refine .selected (p.proofs.enabled_of_phgr (by rw [h]; decide)) planned ⟨proofShapes, ?_, ?_⟩
    · rw [List.filter_eq_self.mpr (fun row hit => by simp [standalone row hit]), proofEq, selected, List.map_flatMap]
    · rw [selected]
      intro row hit
      obtain ⟨tx, listed, atTx⟩ := List.mem_flatMap.mp hit
      exact source.selectedEquation planned listed atTx
  have signature : HistoricalSignatureSource scope (historicalJobs p .fullLocal scope) p.joinSplitSignatures intermediate signed := by
    rw [signatures]
    refine .selected planned ⟨jobsEq ▸ residualShapes, kinds.2.1, ?_, ?_⟩
    · intro row hit other
      obtain ⟨call, listed, rfl⟩ := List.mem_map.mp hit
      cases call with
      | signature auth => exact (other (callKinds listed)).elim
      | proof => rfl
    · exact fun tx listed => ⟨supported, source.originalSignature original.commitments.projection planned listed⟩
  refine ⟨inventory, planned, ⟨intermediate, empty ▸ proofs, signature⟩, residualShapes, ?_⟩
  intro row hit
  obtain ⟨call, _, rfl⟩ := List.mem_map.mp hit
  cases call <;> rfl

end Zcash.Runtime.NU8Capacity.SourceHistorical
