module

public import Zcash.Runtime.Historical.BranchIO
public import Zcash.Runtime.Historical.BranchReplay
public import Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8Selection
public import Zcash.Validation.Historical.RedPallas.ConfiguredCoverage
public import Zcash.Validation.Historical.JoinSplitPlan.ProofSchedule
public import Zcash.Validation.Historical.MixedBlockValidationProofs
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Runtime.Historical.JoinSplitSignatures

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerInventory

open Zcash.Primitives.Historical Zcash.Validation.Historical Zcash.Upgrades.Historical
open MixedBlockValidation ActionAuthorization

private theorem bundleEra {era : Era} {tx : Transaction}
    (supported : era ≠ .unsupportedNu7)
    (format : SourceTransactionFormat era tx) (branch : SourceBranchAuthorization era tx) :
    (tx.orchard.isSome = true → era.hasOrchard = true) ∧
      (tx.ironwood.isSome = true → era.hasIronwood = true) := by
  by_cases modern : SourceModernAuthorization tx
  · simp only [SourceBranchAuthorization, ite_eq_left modern] at branch
    have revision := branch.1
    constructor
    · intro _
      cases era <;> simp [Era.hasOrchard, SourceTransactionFormat] at format ⊢ <;>
        first | contradiction | (obtain ⟨flag, version | version⟩ := modern <;> simp_all)
    · intro present
      have version : tx.version = 6 := revision.resolve_right (fun absent => by simp [absent] at present)
      cases era <;> simp [Era.hasIronwood, SourceTransactionFormat] at format ⊢ <;>
        first | contradiction | (have flag := modern.1; simp_all)
  · simp only [SourceBranchAuthorization, ite_eq_right modern] at branch
    obtain ⟨_, _, orchard, ironwood⟩ := branch
    simp [orchard, ironwood]

private theorem verifyCovered {state block era} (txs : List Transaction) (contexts : List (List Output))
    (index : Nat)
    (allowed : ∀ tx ∈ txs, (tx.orchard.isSome = true → era.hasOrchard = true) ∧
      (tx.ironwood.isSome = true → era.hasIronwood = true)) :
    (sourceVerifyJobs state block contexts index txs).all (coveredActionJob era) = true := by
  induction txs generalizing contexts index with
  | nil => rfl
  | cons tx rest ih =>
    obtain ⟨orchard, ironwood⟩ := allowed tx (List.mem_cons_self ..)
    have tail := ih (contexts.drop 1) (index + 1) (fun u hit => allowed u (List.mem_cons_of_mem _ hit))
    simp only [sourceVerifyJobs, List.all_append, tail, Bool.and_true]
    cases o : tx.orchard.isSome <;> cases i : tx.ironwood.isSome <;>
      simp [o, i, coveredActionJob, verifyJob, Pool.jobKind,
        semanticBaseJob, orchard, ironwood]

private theorem ownedAction {scope : MixedBlockValidation.Prepared} {before receivedAt}
    (ready : prepareBlock before scope.commitments.projection.block receivedAt = .ok scope.prepared)
    (job : Job) (listed : job ∈ scope.prepared.jobs) (action : isActionVerify job = true) :
    coveredActionJob scope.prepared.era job = true := by
  have binding := prepareBlock_success_binding before _ receivedAt scope.prepared ready
  have supported : scope.prepared.era ≠ .unsupportedNu7 := by
    rw [binding.2.2.1]
    cases active : eraAt before.profile.consensus (before.height + 1) with
    | none => decide
    | some era =>
      intro unsupported
      change era = .unsupportedNu7 at unsupported
      subst era
      simp [prepareBlock, selectAt_next, active] at ready
  have canonical := binding.2.2.2
  have accepted := prepareBlock_success_transactions before _ receivedAt scope.prepared ready
  have all := verifyCovered (state := scope.prepared.before) (block := scope.prepared.block)
    (era := scope.prepared.era) scope.prepared.block.transactions scope.prepared.scriptContexts 0
    (fun tx hit => bundleEra supported (accepted tx hit).2.1 (accepted tx hit).2.2.1)
  exact List.all_eq_true.mp all job (canonical_verify_jobs canonical ▸ List.mem_filter.mpr ⟨listed, action⟩)

/-- After local authorization, state and signatures, just the two original
JoinSplit proof revisions remain. In particular signature-only Action jobs
are not original jobs, and an Action verify in a prepared block cannot belong
to an inactive pool. -/
theorem residualProofKinds {scope : MixedBlockValidation.Prepared} {before receivedAt}
    (ready : prepareBlock before scope.commitments.projection.block receivedAt = .ok scope.prepared)
    (deployment : JoinSplitPlan.Ed25519Deployment) (job : Job)
    (listed : job ∈ JoinSplitSignatures.wireJobs (some (.standalone deployment))
      (externalJobs AuthorizationMode.covered.state ((ReceiptMode.actionFull true).jobs scope))) :
    job.kind = .phgr ∨ job.kind = .sproutGroth16 := by
  have canonical := (prepareBlock_success_binding before _ receivedAt scope.prepared ready).2.2.2
  change job ∈ (externalJobs AuthorizationMode.covered.state ((ReceiptMode.actionFull true).jobs scope)).filter
    (fun j => j.kind != .joinSplitSignature) at listed
  obtain ⟨native, signature⟩ := List.mem_filter.mp listed
  have signed : job.kind ≠ .joinSplitSignature := by
    intro h
    rw [h] at signature
    cases signature
  change job ∈ ((ReceiptMode.actionFull true).jobs scope).filter
    (fun j => AuthorizationMode.covered.state.external j.kind) at native
  obtain ⟨mode, state⟩ := List.mem_filter.mp native
  obtain ⟨original, sapling, auth⟩ := ReceiptMode.mem_jobs_actionFull.mp mode
  have ⟨notOrchard, notIronwood⟩ := RedPallas.canonicalJob_notSignature canonical original
  have inactive : isActionVerify job ≠ true := fun action =>
    Bool.noConfusion (auth.symm.trans (ownedAction ready job original action))
  have allowed := sapling rfl
  cases kind : job.kind <;>
    simp_all [isActionVerify, AuthorizationMode.covered, LocalState.Mode.external, LocalState.Mode.owner]

private theorem sameMode (a b : JoinSplitPlan.Groth16Mode) (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

private theorem sameState (s : LocalState.Mode) (h : (s == AuthorizationMode.covered.state) = true) :
    s = AuthorizationMode.covered.state := by
  rcases s with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction

private theorem sameAction (a : Ironwood.ProofMode) (h : (a == Ironwood.ProofMode.fullLocal) = true) :
    a = .fullLocal := by
  cases a <;> first | rfl | contradiction

/-- The actual selector inventories the original, freshly prepared jobs.
The successful local authorizer supplies the mode and key equalities; the
caller need not separately claim that a native job was absent. -/
theorem selected_wire {providers : Providers} {scope : MixedBlockValidation.Prepared}
    {before receivedAt config rows result} {actions : Option ActionPolicy}
    (selected : providers.execution = some config)
    (normalized : localRows providers ((actions.map ActionPolicy.mode).getD .native) scope rows = .ok result)
    (ready : prepareBlock before scope.commitments.projection.block receivedAt = .ok scope.prepared) :
    NU8Selection.historicalResidual providers actions scope =
      match config with
      | .local _ => []
      | .hybrid _ => scope.prepared.jobs.filter (fun job => job.kind == .phgr) := by
  have enabled := ((localRows_iff selected).mp normalized).2.1
  unfold Providers.readyFor at enabled
  simp only [Bool.and_eq_true] at enabled
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,keys⟩,action⟩,_⟩,_⟩,_⟩,state⟩,groth⟩,phgr⟩,sign⟩ := enabled
  have signatures : providers.joinSplitSignatures = some (.standalone config.deployment) := by
    split at sign
    · rename_i sdk hp
      exact (of_decide_eq_true sign) ▸ hp
    · contradiction
  have localState := sameState providers.state (by cases config <;> exact state)
  have full := sameAction ((actions.map ActionPolicy.mode).getD .native) (by cases config <;> exact action)
  have hG : providers.proofs.groth16.mode = .standalone :=
    sameMode _ _ (by cases config <;> exact groth)
  have hP : providers.proofs.phgr.mode = config.authorization.sproutPhgr := sameMode _ _ phgr
  unfold NU8Selection.historicalResidual
  dsimp only
  rw [full, keys, Providers.wireJobs, localState, signatures]
  change providers.proofs.wireJobs (JoinSplitSignatures.wireJobs (some (.standalone config.deployment))
    (externalJobs AuthorizationMode.covered.state ((ReceiptMode.actionFull true).jobs scope))) = _
  cases config with
  | «local» sdk =>
    change providers.proofs.phgr.mode = .standalone at hP
    apply JoinSplitPlan.ProofRoute.wireJobs_eq_nil_iff.mpr
    intro job listed
    rcases residualProofKinds ready sdk job listed with h | h <;>
      simp [JoinSplitPlan.ProofRoute.owner, h, hG, hP]
  | hybrid sdk =>
    change providers.proofs.phgr.mode = .native at hP
    simp only [ExecutionConfig.deployment]
    rw [JoinSplitPlan.ProofRoute.wireJobs_hybrid hG (by rw [hP]; decide) (residualProofKinds ready sdk)]
    simp only [JoinSplitSignatures.wireJobs, externalJobs, AuthorizationMode.covered,
      LocalState.Mode.enabled, Bool.true_or, ↓reduceIte, ReceiptMode.jobs_actionFull, List.filter_filter]
    apply List.filter_congr
    intro job _
    have phgrSlot : (job.kind == .phgr) = decide (job.kind = .phgr) := by cases job.kind <;> rfl
    by_cases kind : job.kind = .phgr
    · simp [kind, coveredActionJob, LocalState.Mode.external, LocalState.Mode.owner]
      decide
    · simp [phgrSlot, kind]

end Zcash.Runtime.Historical.BranchProbe.WorkerInventory
