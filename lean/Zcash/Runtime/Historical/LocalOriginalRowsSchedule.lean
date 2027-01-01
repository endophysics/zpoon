module

public import Zcash.Runtime.Historical.LocalOriginalRowsJoinSplit
public import Zcash.Runtime.Historical.WorkerInventory
public import Zcash.Runtime.Historical.WorkerAuthorization
import all Zcash.Runtime.Historical.WorkerInventory
import all Zcash.Runtime.Historical.JoinSplitSignatures
import all Zcash.Runtime.Historical.BranchRuntime

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalOriginalRows

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Upgrades.Historical JoinSplitPlan WorkerAuthorization
open MixedBlockValidation (PreparedSource ReceiptMode coveredActionJob)

def coveredPlan (scope : MixedBlockValidation.Prepared) : LocalState.Plan :=
  ⟨AuthorizationMode.covered.state, .actionFull true, scope⟩

abbrev selectedPlan (providers : Providers) (scope : MixedBlockValidation.Prepared) : LocalState.Plan :=
  ⟨providers.state, providers.receiptMode, scope⟩

theorem selectedPlan_eq {check deployment providers scope}
    (configured : LocalSelection check (.local deployment) providers) :
    selectedPlan providers scope = coveredPlan scope := by
  simp [selectedPlan, coveredPlan, configured.state, configured.receiptMode]

/-- The source equations name the same pinned keys as both standalone
providers. Selection fixes the route; the selected-key types fix the values. -/
theorem selectedKeys {check providers deployment}
    (configured : LocalSelection check (.local deployment) providers)
    (phgr : PHGR.SelectedKey) (groth : Groth16.SelectedSproutKey) :
    providers.proofRoute = ⟨.standalone groth, .standalone phgr⟩ := by
  have g : providers.sproutGroth16.mode = .standalone := configured.groth16
  have p : providers.sproutPhgr.mode = .standalone := configured.phgr
  have hg : providers.sproutGroth16 = .standalone groth := by
    cases h : providers.sproutGroth16 with
    | native => simp [h, Groth16Route.mode] at g
    | compare => simp [h, Groth16Route.mode] at g
    | standalone key => exact congrArg Groth16Route.standalone (key.unique groth)
  have hp : providers.sproutPhgr = .standalone phgr := by
    cases h : providers.sproutPhgr with
    | native => simp [h, PhgrRoute.mode] at p
    | compare => simp [h, PhgrRoute.mode] at p
    | standalone key => exact congrArg PhgrRoute.standalone (key.unique phgr)
  simp [Providers.proofRoute, hg, hp]

theorem checkEra {check providers deployment scope}
    (configured : LocalSelection check (.local deployment) providers)
    (supported : deployment.supports scope.prepared.era = true) : providers.checkEra scope = .ok () := by
  simp [Providers.checkEra, configured.selected, ExecutionConfig.supportsEra, ExecutionConfig.deployment, supported]
  rfl

/-- The selected Sapling and Action owners remove every original job of
those kinds. The other local producers leave exactly the Sprout occurrences. -/
theorem covered_residual {scope : MixedBlockValidation.Prepared} (canonical : CanonicalPlan scope.prepared)
    (supported : scope.prepared.era ≠ .unsupportedNu7)
    (formats : ∀ tx ∈ scope.prepared.block.transactions,
      SourceTransactionFormat scope.prepared.era tx ∧ SourceBranchAuthorization scope.prepared.era tx) :
    (coveredPlan scope).residualJobs = scope.prepared.jobs.filter (joinSplitKind ∘ Job.kind) := by
  open ActionAuthorization in
  have covered := WorkerInventory.verifyCovered (state := scope.prepared.before) (block := scope.prepared.block)
    (era := scope.prepared.era) scope.prepared.block.transactions scope.prepared.scriptContexts 0
    (fun tx hit => WorkerInventory.bundleEra supported (formats tx hit).1 (formats tx hit).2)
  simp only [coveredPlan, LocalState.Plan.residualJobs, LocalState.Plan.jobs, ReceiptMode.jobs_actionFull,
    List.filter_filter, Bool.not_true, Bool.false_or]
  apply List.filter_congr
  intro job listed
  obtain ⟨orchard, ironwood⟩ := RedPallas.canonicalJob_notSignature canonical listed
  have active : ActionAuthorization.isActionVerify job = true → coveredActionJob scope.prepared.era job = true :=
    fun action => List.all_eq_true.mp covered job
      (ActionAuthorization.canonical_verify_jobs canonical ▸ List.mem_filter.mpr ⟨listed, action⟩)
  cases kind : job.kind <;> simp_all [joinSplitKind, ActionAuthorization.isActionVerify,
    coveredActionJob, AuthorizationMode.covered, LocalState.Mode.external, LocalState.Mode.owner] <;> rfl

theorem rowsPositive {prepared jobs rows} (shapes : ExactNativeReceiptShapes prepared jobs rows) :
    rows.all (·.ok) = true := by
  induction jobs generalizing rows with
  | nil => cases rows with | nil => rfl | cons => exact shapes.elim
  | cons j js ih =>
    cases rows with
    | nil => exact shapes.elim
    | cons r rs => simp only [List.all_cons, shapes.1.1.2.1, ih shapes.2, Bool.and_self]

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
    obtain ⟨tailKinds, tailSigs, tailProofs⟩ := ih (fun c hit => known c (by
      exact List.mem_append_right _ hit))
    have h1 : (tx.proofs.map ProofCall.localReceipt).filter (fun row => row.job.kind == .joinSplitSignature) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro row hit
      obtain ⟨p, mem, rfl⟩ := List.mem_map.mp hit
      rcases proof p mem with h | h <;> simp only [ProofCall.localReceipt, h] <;> decide
    have h2 : (tx.proofs.map ProofCall.localReceipt).filter (fun row => proofSlot row.job.kind) =
        tx.proofs.map ProofCall.localReceipt := by
      apply List.filter_eq_self.mpr
      intro row hit
      obtain ⟨p, mem, rfl⟩ := List.mem_map.mp hit
      rcases proof p mem with h | h <;> simp [ProofCall.localReceipt, h, proofSlot]
    have front : (Inventory.calls (tx :: rest)).map callReceipt = tx.authorization.receipt true ::
        tx.proofs.map ProofCall.localReceipt ++ (Inventory.calls rest).map callReceipt := by
      simp only [Inventory.calls, List.flatMap_cons, List.cons_append, List.map_cons, List.map_append, List.map_map]
      rfl
    rw [front]
    refine ⟨?_, ?_, ?_⟩
    · intro r mem
      simp only [List.mem_cons, List.mem_append] at mem
      rcases mem with (rfl | hit) | hit
      · simp [AuthorizationCall.receipt, auth, joinSplitKind]
      · obtain ⟨p, listed, rfl⟩ := List.mem_map.mp hit
        rcases proof p listed with h | h <;> simp [ProofCall.localReceipt, h, joinSplitKind]
      · exact tailKinds _ hit
    · simp [List.filter_append, h1, tailSigs, AuthorizationCall.receipt, auth,
        show (JobKind.joinSplitSignature == .joinSplitSignature) = true from rfl]
    · have off : proofSlot (tx.authorization.receipt true).job.kind = false := by
        change proofSlot tx.authorization.job.kind = false
        rw [auth]
        rfl
      simp only [List.flatMap_cons, List.cons_append, List.filter_cons, off, Bool.false_eq_true, ↓reduceIte,
        List.filter_append, h2, tailProofs]

private theorem proofSelected {route : ProofRoute} (groth : route.groth16.mode = .standalone)
    (phgr : route.phgr.mode = .standalone) (kind : JobKind) :
    decide (route.owner kind ≠ .native) = proofSlot kind := by
  cases kind <;> simp [ProofRoute.owner, groth, phgr, proofSlot]

private theorem flatMapEq (xs : List α) {f g : α → List β} (each : ∀ x ∈ xs, f x = g x) :
    xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, each x List.mem_cons_self]
    exact congrArg (g x ++ ·) (ih (fun u hit => each u (List.mem_cons_of_mem _ hit)))

structure Schedules (providers : Providers) (scope : MixedBlockValidation.Prepared) where
  inventory : Inventory
  planned : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory
  proofRows : List Receipt
  signedRows : List Receipt
  signed_eq : signedRows = inventory.calls.map callReceipt
  proofSchedule : ProofRoute.Source scope
    (JoinSplitSignatures.wireJobs providers.joinSplitSignatures
      (externalJobs providers.state (providers.receiptMode.jobs scope))) providers.proofRoute [] proofRows
  positive : proofRows.all (·.ok) = true
  signatureSchedule : SignatureSource providers scope proofRows signedRows
  residualShapes : ExactNativeReceiptShapes scope.prepared (selectedPlan providers scope).residualJobs signedRows
  clean : ∀ row ∈ signedRows, row.scriptExecution = none
  zeroSigops : ∀ row ∈ signedRows, row.sigops = 0
  wire : providers.wireJobs (providers.receiptMode.jobs scope) = []

theorem Schedules.cleanRecovery {providers scope} (s : Schedules providers scope) {row : Receipt}
    (member : row ∈ s.signedRows) : row.saplingRecovery = [] ∧ row.ironwoodRecovery = [] := by
  rw [s.signed_eq] at member
  obtain ⟨call, _, rfl⟩ := List.mem_map.mp member
  cases call <;> exact ⟨rfl, rfl⟩

theorem Schedules.cleanAuthorization {providers scope} (s : Schedules providers scope) {row : Receipt}
    (member : row ∈ s.signedRows) :
    row.saplingAuthorization = none ∧ row.saplingV4Authorization = none := by
  rw [s.signed_eq] at member
  obtain ⟨call, _, rfl⟩ := List.mem_map.mp member
  cases call <;> exact ⟨rfl, rfl⟩

theorem schedules {check providers deployment phgr groth scope parent cursor time}
    (configured : LocalSelection check (.local deployment) providers)
    (original : PreparedSource Sha256.hash Blake2b256.hash parent cursor time scope)
    (supported : deployment.supports scope.prepared.era = true)
    (formats : ∀ tx ∈ scope.prepared.block.transactions,
      SourceTransactionFormat scope.prepared.era tx ∧ SourceBranchAuthorization scope.prepared.era tx)
    (source : JoinSplitSource deployment phgr groth scope) : Nonempty (Schedules providers scope) := by
  obtain ⟨inventory, planned⟩ := plan_complete scope.prepared original.commitments.projection
  let signed := inventory.calls.map callReceipt
  let mode := LocalSignatureMode.standalone deployment
  let proof := mode.wireReceipts signed
  have known : ∀ call ∈ inventory.calls, CallKind call := fun _ => callKind_of_plan planned
  have kinds := allKinds known
  have keys := selectedKeys configured phgr groth
  have grothMode : providers.proofRoute.groth16.mode = .standalone := by rw [keys]; rfl
  have phgrMode : providers.proofRoute.phgr.mode = .standalone := by rw [keys]; rfl
  have signatures : providers.joinSplitSignatures = some mode := configured.signatures
  have on : providers.state.enabled = true := by rw [configured.state]; rfl
  have residual : externalJobs providers.state (providers.receiptMode.jobs scope) =
      (selectedPlan providers scope).residualJobs := by simp [externalJobs, on, LocalState.Plan.residualJobs, LocalState.Plan.jobs]
  have jobs := source.jobs original planned
  have residualJobs : (selectedPlan providers scope).residualJobs = signed.map Receipt.job := by
    rw [selectedPlan_eq configured, covered_residual original.binding.2.2.2 original.admission.supportedNext.1 formats]
    exact jobs.symm
  have residualShapes : ExactNativeReceiptShapes scope.prepared (selectedPlan providers scope).residualJobs signed := by
    rw [residualJobs]
    exact callReceipt_shapes _ _ known
  have proofShapes : ExactNativeReceiptShapes scope.prepared
      (JoinSplitSignatures.wireJobs providers.joinSplitSignatures
        (externalJobs providers.state (providers.receiptMode.jobs scope))) proof := by
    rw [signatures, residual]
    exact filterShapes residualShapes (fun job => job.kind != .joinSplitSignature)
  have proof_eq : proof = inventory.flatMap (fun tx => tx.proofs.map ProofCall.localReceipt) := by
    rw [← kinds.2.2]
    apply List.filter_congr
    intro row hit
    have kind := kinds.1 row hit
    cases h : row.job.kind <;> simp_all [joinSplitKind, proofSlot] <;> rfl
  have routeProofs : inventory.selectedProofCalls providers.proofRoute = inventory.flatMap TransactionCalls.proofs := by
    apply flatMapEq
    intro tx listed
    apply List.filter_eq_self.mpr
    intro row hit
    have kind := callKind_of_plan planned (call := .proof row) (List.mem_flatMap.mpr
      ⟨tx, listed, List.mem_cons_of_mem _ (List.mem_map_of_mem hit)⟩)
    rw [proofSelected grothMode phgrMode]
    rcases kind with h | h <;> simp [h, proofSlot]
  have each : ∀ row ∈ proof, providers.proofRoute.owner row.job.kind = .standalone := by
    rw [proof_eq]
    intro row hit
    obtain ⟨tx, found, hit⟩ := List.mem_flatMap.mp hit
    obtain ⟨p, atTx, rfl⟩ := List.mem_map.mp hit
    have kind := callKind_of_plan planned (call := .proof p) (List.mem_flatMap.mpr
      ⟨tx, found, List.mem_cons_of_mem _ (List.mem_map_of_mem atTx)⟩)
    rcases kind with h | h <;> simp [ProofCall.localReceipt, ProofRoute.owner, h, grothMode, phgrMode]
  have empty : providers.proofRoute.wireReceipts proof = [] := by
    rw [providers.proofRoute.wireReceipts_exact]
    apply List.filter_eq_nil_iff.mpr
    intro row hit
    simp [ProofRoute.external, each row hit]
  have proofSchedule : ProofRoute.Source scope
      (JoinSplitSignatures.wireJobs providers.joinSplitSignatures
        (externalJobs providers.state (providers.receiptMode.jobs scope))) providers.proofRoute
      (providers.proofRoute.wireReceipts proof) proof := by
    refine .selected (providers.proofRoute.enabled_of_phgr (by rw [phgrMode]; decide)) planned ⟨proofShapes, ?_, ?_⟩
    · rw [List.filter_eq_self.mpr (fun row hit => by simp [each row hit]), proof_eq, routeProofs, List.map_flatMap]
    · rw [routeProofs]
      intro row hit
      obtain ⟨tx, listed, atTx⟩ := List.mem_flatMap.mp hit
      exact source.selectedEquation planned listed atTx
  have signatureSchedule : SignatureSource providers scope proof signed := by
    refine .selectedLocal signatures planned ⟨residual.symm ▸ residualShapes, kinds.2.1, ?_, ?_⟩
    · intro row hit other
      obtain ⟨call, listed, rfl⟩ := List.mem_map.mp hit
      cases call with
      | signature auth =>
        have kind := callKind_of_plan planned listed
        exact (other kind).elim
      | proof => rfl
    · exact fun tx listed => ⟨supported, source.originalSignature original.commitments.projection planned listed⟩
  refine ⟨⟨inventory, planned, proof, signed, rfl, empty ▸ proofSchedule, rowsPositive proofShapes,
    signatureSchedule, residualShapes, ?_, ?_, ?_⟩⟩
  · intro row hit
    obtain ⟨call, _, rfl⟩ := List.mem_map.mp hit
    cases call <;> rfl
  · intro row hit
    obtain ⟨call, _, rfl⟩ := List.mem_map.mp hit
    cases call <;> rfl
  · have mapped : proof.map Receipt.job = JoinSplitSignatures.wireJobs providers.joinSplitSignatures
        (externalJobs providers.state (providers.receiptMode.jobs scope)) := by
      simp [proof, mode, LocalSignatureMode.wireReceipts, JoinSplitSignatures.wireJobs, signatures, residual,
        residualJobs, List.filter_map, Function.comp_def]
    rw [Providers.wireJobs, ← mapped, ← ProofRoute.wireReceipts_jobs, empty]
    rfl

end Zcash.Runtime.Historical.BranchProbe.LocalOriginalRows
