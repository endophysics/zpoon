module
public import Zcash.Runtime.Historical.LocalOriginalRowsSchedule
public import Zcash.Runtime.Historical.LocalLateDispatch
public import Zcash.Runtime.Historical.LocalSourcePreparation
import all Zcash.Runtime.Historical.LocalOriginalRowsSchedule
import all Zcash.Runtime.Historical.LocalOriginalRowsJoinSplit
import all Zcash.Runtime.Historical.LocalOriginalFailuresJoinSplit
import all Zcash.Validation.Historical.JoinSplitPlan.ProofSchedule
import all Zcash.Validation.Historical.JoinSplitPlan.SourceProofs
import all Zcash.Validation.Historical.JoinSplitPlan.LocalAuthorization

@[expose] public section

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Upgrades.Historical
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe Zcash.Validation.Historical
open JoinSplitPlan WorkerAuthorization LocalOriginalRows LocalOriginalFailuresJoinSplit

private def ViewEra (era : Era) : TransactionView → Prop
  | .effectiveV2 _ => era = .sprout
  | .v3 _ => era = .overwinter
  | .v4 _ => era ≠ .sprout ∧ era ≠ .overwinter

private theorem originalViewEra {parent input scope} {ordinal : Nat} {view : TransactionView}
    (prep : LocalSource.Preparation parent input scope)
    (atView : scope.commitments.projection.view.transactions[ordinal]? = some view.supported) :
    ViewEra scope.prepared.era view := by
  have original := prep.original.commitments.projection
  have wire := ((SproutSource.mixed_wire original).transaction_at atView).1
  obtain ⟨_, tx, selected, atTx, role⟩ := original.transaction_at_role atView
  have format := (prep.transactions tx (List.mem_of_getElem? atTx)).2.1
  cases role with
  | @preV5 index body domain bounded transaction plans transactions identity fields rest =>
    change body = view.supported at selected
    subst body
    cases view with
    | effectiveV2 v =>
      change Zcash.Transaction.EffectiveV2.ViewWireSpec v.cursor v v.next at wire
      have flag : tx.overwintered = false := by
        rw [fields]
        exact wire.selected.1
      cases era : scope.prepared.era <;> first | rfl | simp [era, SourceTransactionFormat, flag] at format
    | v3 v =>
      change Zcash.Transaction.V3.ViewWireSpec v.cursor v v.next at wire
      have flag : tx.overwintered = true := by
        rw [fields]
        exact wire.selected.1
      have version : tx.version = 3 := by
        rw [fields]
        change Int.ofNat v.version.raw = 3
        rw [wire.selected.2.1]; rfl
      cases era : scope.prepared.era <;> first | rfl | simp [era, SourceTransactionFormat, flag, version] at format
    | v4 v =>
      change Zcash.Transaction.V4.ViewWireSpec v.cursor v v.next at wire
      have flag : tx.overwintered = true := by
        rw [fields]
        exact wire.selected.1
      have version : tx.version = 4 := by
        rw [fields]
        change Int.ofNat v.version.raw = 4
        rw [wire.selected.2.1]; rfl
      constructor <;> intro era <;> simp [era, SourceTransactionFormat, flag, version] at format
  | v5 => cases view <;> cases selected
  | v6 => cases view <;> cases selected

private inductive ProofRepresentation (era : Era) (row : ProofCall) : Prop where
  | phgr : row.job.kind = .phgr → row.PhgrProfile → row.input.keySha256 = keySha256 .phgr →
      row.hSig = Blake2b256.hash hSigPersonalization row.hSigMessage →
      row.input.packed.length = PHGR.phgrArity → (∀ n ∈ row.input.packed, n < PHGR.r) →
      eraProofKind era = .phgr → ProofRepresentation era row
  | groth16 : row.job.kind = .sproutGroth16 → row.format = 4 → row.input.revision = .groth16 →
      row.input.keySha256 = keySha256 .groth16 → row.hSig = Blake2b256.hash hSigPersonalization row.hSigMessage →
      eraProofKind era = .sproutGroth16 → ProofRepresentation era row

private theorem originalProofRepresentation {parent input scope inventory tx row}
    (prep : LocalSource.Preparation parent input scope)
    (planned : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory)
    (listed : tx ∈ inventory) (member : row ∈ tx.proofs) : ProofRepresentation scope.prepared.era row := by
  obtain ⟨target, _, ⟨_, _, atView, _, _⟩, _, _, proofs⟩ := transaction_source planned listed
  have era := originalViewEra prep atView
  rw [proofs] at member
  obtain ⟨kind, branch, key, digest⟩ := exactProofs_fields member
  have format : row.format = target.view.format := by
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp member
    rfl
  have packing : row.input.packed = pack row.input.revision row.input.inputs.packingBytes := by
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp member
    rfl
  have revision : row.input.revision = (match target.view with
      | .effectiveV2 _ | .v3 _ => .phgr
      | .v4 _ => .groth16) := by
    obtain ⟨⟨desc, index⟩, mem, rfl⟩ := List.mem_map.mp member
    have indexed : target.view.descriptions[index]? = some desc := List.mem_zipIdx_iff_getElem?.mp mem
    have descAt := List.mem_of_getElem? indexed
    cases v : target.view <;> rw [v] at descAt <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp descAt <;> rfl
  have phgr (rev : row.input.revision = .phgr) (profile : row.PhgrProfile)
      (owner : eraProofKind scope.prepared.era = .phgr) : ProofRepresentation scope.prepared.era row := by
    refine .phgr (kind.trans (congrArg proofKind rev)) profile (key.trans (congrArg keySha256 rev)) digest ?_ ?_ owner
    · rw [packing, rev]
      exact packed_arity .phgr _
    · rw [packing, rev]
      exact fun _ h => (phgr_pack_bound _ h).trans (by decide)
  cases v : target.view with
  | effectiveV2 body =>
    rw [v] at era revision
    exact phgr revision ⟨revision, .inl ⟨format.trans (congrArg TransactionView.format v), branch.trans
      (congrArg branchId era)⟩⟩ (congrArg eraProofKind era)
  | v3 body =>
    rw [v] at era revision
    exact phgr revision ⟨revision, .inr ⟨format.trans (congrArg TransactionView.format v), branch.trans
      (congrArg branchId era)⟩⟩ (congrArg eraProofKind era)
  | v4 body =>
    rw [v] at era revision
    have owner : eraProofKind scope.prepared.era = .sproutGroth16 := by
      change scope.prepared.era ≠ .sprout ∧ scope.prepared.era ≠ .overwinter at era
      cases h : scope.prepared.era <;> first | exact (era.1 h).elim | exact (era.2 h).elim | rfl
    exact .groth16 (kind.trans (congrArg proofKind revision)) (format.trans (congrArg TransactionView.format v))
      revision (key.trans (congrArg keySha256 revision)) digest owner

private theorem ProofRepresentation.kind {era row} (represented : ProofRepresentation era row) :
    row.job.kind = eraProofKind era := by
  cases represented with
  | phgr kind _ _ _ _ _ eraKind => exact kind.trans eraKind.symm
  | groth16 kind _ _ _ _ eraKind => exact kind.trans eraKind.symm

private theorem ProofRepresentation.owner {era row phgr groth} (represented : ProofRepresentation era row) :
    (ProofRoute.mk (.standalone groth) (.standalone phgr)).owner row.job.kind = .standalone := by
  cases represented with
  | phgr kind => simp [kind, ProofRoute.owner, PhgrRoute.mode]
  | groth16 kind => simp [kind, ProofRoute.owner, Groth16Route.mode]

private theorem ProofRepresentation.proofError {era row phgr groth e}
    (represented : ProofRepresentation era row)
    (failed : (ProofRoute.mk (.standalone groth) (.standalone phgr)).check row none = .error e) :
    LocalSource.joinSplitProofFault e = true := by
  cases represented with
  | phgr kind profile key digest arity canonical _ =>
    cases h : PHGR.checkProof phgr row.input.packed row.input.proof with
    | ok u =>
      cases u
      simp [ProofRoute.check, kind, ProofCall.checkPhgr, profile, key, digest, Except.mapError, h,
        finishProof] at failed
    | error err =>
      have same : Error.localPhgrInvalid row.job.txIndex row.job.joinSplitIndex (.verifier err) = e := by
        simpa [ProofRoute.check, kind, ProofCall.checkPhgr, profile, key, digest, Except.mapError, h,
          finishProof] using failed
      rw [← same]
      exact phgr_reason arity canonical h
  | groth16 kind format revision key digest _ =>
    cases h : Groth16.checkSproutProof groth (groth16Scalars row.input.packed) row.input.proof with
    | ok u =>
      cases u
      simp [ProofRoute.check, kind, ProofCall.checkGroth16, format, revision, key, digest, Except.mapError,
        h, finishProof] at failed
    | error err =>
      have same : Error.localGroth16Invalid row.job.txIndex row.job.joinSplitIndex (.verifier err) = e := by
        simpa [ProofRoute.check, kind, ProofCall.checkGroth16, format, revision, key, digest, Except.mapError,
          h, finishProof] using failed
      rw [← same]
      exact groth_reason h

private abbrev residualJobs (p : Providers) (scope : MixedBlockValidation.Prepared) :=
  externalJobs p.state (p.receiptMode.jobs scope)

private abbrev proofJobs (p : Providers) (scope : MixedBlockValidation.Prepared) :=
  JoinSplitSignatures.wireJobs p.joinSplitSignatures (residualJobs p scope)

private theorem localKeys {check sdk p}
    (configured : LocalSelection check (.local sdk) p) :
    ∃ (phgr : PHGR.SelectedKey) (groth : Groth16.SelectedSproutKey),
      p.proofRoute = ⟨.standalone groth, .standalone phgr⟩ := by
  have g : p.proofRoute.groth16.mode = .standalone := configured.groth16
  have f : p.proofRoute.phgr.mode = .standalone := configured.phgr
  cases hg : p.proofRoute.groth16 with
  | native => simp [hg, Groth16Route.mode] at g
  | compare => simp [hg, Groth16Route.mode] at g
  | standalone groth =>
    cases hf : p.proofRoute.phgr with
    | native => simp [hf, PhgrRoute.mode] at f
    | compare => simp [hf, PhgrRoute.mode] at f
    | standalone phgr =>
      exact ⟨phgr, groth, by rw [← hg, ← hf]⟩

private structure JoinSplitLayout (sdk : Ed25519Deployment) (p : Providers)
    (scope : MixedBlockValidation.Prepared) where
  inventory : Inventory
  planned : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory
  phgr : PHGR.SelectedKey
  groth : Groth16.SelectedSproutKey
  route : p.proofRoute = ⟨.standalone groth, .standalone phgr⟩
  signatures : p.joinSplitSignatures = some (.standalone sdk)
  jobs : residualJobs p scope = (inventory.calls.map callReceipt).map Receipt.job
  residual : residualJobs p scope = (selectedPlan p scope).residualJobs
  represented : ∀ row ∈ inventory.flatMap TransactionCalls.proofs, ProofRepresentation scope.prepared.era row

private theorem joinSplitLayout {check sdk p parent input scope}
    (configured : LocalSelection check (.local sdk) p)
    (prep : LocalSource.Preparation parent input scope) : Nonempty (JoinSplitLayout sdk p scope) := by
  obtain ⟨inventory, planned⟩ := plan_complete scope.prepared prep.original.commitments.projection
  obtain ⟨phgr, groth, route⟩ := localKeys configured
  have represented (row : ProofCall) (mem : row ∈ inventory.flatMap TransactionCalls.proofs) :=
    let ⟨_, listed, proof⟩ := List.mem_flatMap.mp mem
    originalProofRepresentation prep planned listed proof
  have profile : ∀ tx ∈ inventory, ∀ row ∈ tx.proofs, row.job.kind = eraProofKind scope.prepared.era :=
    fun tx listed row mem => (represented row (List.mem_flatMap.mpr ⟨tx, listed, mem⟩)).kind
  have formats : ∀ tx ∈ scope.prepared.block.transactions,
      SourceTransactionFormat scope.prepared.era tx ∧ SourceBranchAuthorization scope.prepared.era tx := by
    intro tx member
    rw [prep.original.binding.2.1] at member
    exact ⟨(prep.transactions tx member).2.1, (prep.transactions tx member).2.2.1⟩
  have on : p.state.enabled = true := by rw [configured.state]; rfl
  have residual : residualJobs p scope = (selectedPlan p scope).residualJobs := by
    simp [residualJobs, externalJobs, on, LocalState.Plan.residualJobs, LocalState.Plan.jobs]
  have atJobs : (inventory.calls.map callReceipt).map Receipt.job =
      scope.prepared.jobs.filter (joinSplitKind ∘ Job.kind) := by
    rw [List.map_map, canonical_filter _ prep.original.binding.2.2.2]
    have collected := planned
    rw [plan_eq_collect] at collected
    cases t : targets scope.commitments.projection with
    | error e => simp [t, Except.bind] at collected
    | ok ts =>
      rw [t] at collected
      have fields := SproutSource.mixed_fieldsAgree prep.original.commitments.projection
      rw [← prep.original.binding.2.1] at fields
      exact collectJobs fields t collected profile
  have jobs : residualJobs p scope = (inventory.calls.map callReceipt).map Receipt.job := by
    rw [residual, selectedPlan_eq configured, covered_residual prep.original.binding.2.2.2
      prep.original.admission.supportedNext.1 formats, atJobs]
  exact ⟨⟨inventory, planned, phgr, groth, route, configured.signatures, jobs, residual, represented⟩⟩

private abbrev JoinSplitLayout.signed {sdk p scope} (layout : JoinSplitLayout sdk p scope) :=
  layout.inventory.calls.map callReceipt

private abbrev JoinSplitLayout.proofs {sdk p scope} (layout : JoinSplitLayout sdk p scope) :=
  layout.inventory.flatMap TransactionCalls.proofs

private abbrev JoinSplitLayout.proofRows {sdk p scope} (layout : JoinSplitLayout sdk p scope) :=
  layout.proofs.map ProofCall.localReceipt

private theorem JoinSplitLayout.callKind {sdk p scope} (layout : JoinSplitLayout sdk p scope) :
    ∀ call ∈ layout.inventory.calls, CallKind call := fun _ => callKind_of_plan layout.planned

private theorem JoinSplitLayout.owners {sdk p scope} (layout : JoinSplitLayout sdk p scope) :
    ∀ row ∈ layout.proofs, p.proofRoute.owner row.job.kind = .standalone := by
  intro row mem
  rw [layout.route]
  exact (layout.represented row mem).owner

private theorem JoinSplitLayout.proofCalls {sdk p scope} (layout : JoinSplitLayout sdk p scope) :
    layout.inventory.selectedProofCalls p.proofRoute = layout.proofs := by
  apply flatMapEq
  intro tx listed
  apply List.filter_eq_self.mpr
  intro row mem
  simp [layout.owners row (List.mem_flatMap.mpr ⟨tx, listed, mem⟩)]

private theorem JoinSplitLayout.wireSignatures {sdk p scope} (layout : JoinSplitLayout sdk p scope) :
    (LocalSignatureMode.standalone sdk).wireReceipts layout.signed = layout.proofRows := by
  rw [JoinSplitLayout.proofRows, JoinSplitLayout.proofs, List.map_flatMap, ← (allKinds layout.callKind).2.2]
  apply List.filter_congr
  intro row mem
  have kind := (allKinds layout.callKind).1 row mem
  cases h : row.job.kind <;> simp_all [joinSplitKind, proofSlot] <;> rfl

private theorem JoinSplitLayout.proofJobEq {sdk p scope} (layout : JoinSplitLayout sdk p scope) :
    proofJobs p scope = layout.proofs.map ProofCall.job := by
  rw [proofJobs, layout.jobs, layout.signatures, ← JoinSplitSignatures.wireJobs_map]
  change ((LocalSignatureMode.standalone sdk).wireReceipts layout.signed).map Receipt.job = _
  rw [layout.wireSignatures, List.map_map]
  rfl

private theorem JoinSplitLayout.normalize {sdk p scope} (layout : JoinSplitLayout sdk p scope) :
    p.proofRoute.normalize scope (proofJobs p scope) [] =
      layout.proofs.mapM (fun call => p.proofRoute.check call none) := by
  have enabled : p.proofRoute.enabled = true := by rw [layout.route]; rfl
  simp only [ProofRoute.normalize, enabled, ↓reduceIte, layout.planned, bind, Except.bind,
    ProofRoute.normalizeCalls, layout.proofCalls, layout.proofJobEq, standalone_bind layout.owners,
    List.mapM_map, Function.comp_def, ProofStep.check]

/-- Every residual standalone verifier error is a negative proof decision.
The original schedule and both primitive input representations are derived
before inspecting any verdict, independently of successful earlier gates. -/
theorem joinSplitProofDomain {check sdk p parent input scope}
    (configured : LocalSelection check (.local sdk) p)
    (prep : LocalSource.Preparation parent input scope)
    (e : JoinSplitPlan.Error)
    (failed : p.proofRoute.normalize scope
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope))) [] =
      .error e) : LocalSource.joinSplitProofFault e = true := by
  obtain ⟨layout⟩ := joinSplitLayout configured prep
  change p.proofRoute.normalize scope (proofJobs p scope) [] = .error e at failed
  rw [layout.normalize] at failed
  obtain ⟨row, before, after, ordered, _, stopped⟩ := SourceFailureOrder.of_mapM_error
    (positive := fun _ => True) (negative := fun row reason => p.proofRoute.check row none = .error reason)
    (fun _ _ _ => trivial) (fun _ h => h) failed
  have mem : row ∈ layout.proofs := by rw [ordered]; simp
  rw [layout.route] at stopped
  exact (layout.represented row mem).proofError stopped

private theorem proofSuccess {route : ProofRoute} {calls : List ProofCall} {rows : List Receipt}
    (computed : calls.mapM (fun call => route.check call none) = .ok rows) :
    rows = calls.map ProofCall.localReceipt ∧ ∀ row ∈ calls, row.SelectedEquation := by
  induction calls generalizing rows with
  | nil => exact ⟨(Except.ok.inj computed).symm, by simp⟩
  | cons row calls ih =>
    cases head : route.check row none with
    | error e => simp [List.mapM_cons, head, bind, Except.bind] at computed
    | ok first =>
      cases tail : calls.mapM (fun call => route.check call none) with
      | error e => simp [List.mapM_cons, head, tail, bind, Except.bind] at computed
      | ok rest =>
        have same : first :: rest = rows := by
          simpa [List.mapM_cons, head, tail, bind, Except.bind, pure, Except.pure] using computed
        obtain ⟨_, actual, equation⟩ := route.check_success head
        obtain ⟨remaining, equations⟩ := ih tail
        refine ⟨by rw [← same, actual, remaining, List.map_cons], ?_⟩
        intro call mem
        exact (List.mem_cons.mp mem).elim (fun h => h.symm ▸ equation) (equations call)

private def StandaloneBound : BoundReceipt era → Prop
  | .other .. => True
  | .signature _ native _ => native = none

private theorem bindStandaloneSignatures {prepared sdk jobs calls rows}
    (shapes : ExactNativeReceiptShapes prepared jobs rows)
    (slots : rows.filter (fun row => row.job.kind == .joinSplitSignature) = calls.map (·.receipt true))
    (unsigned : ∀ row ∈ rows, row.job.kind ≠ .joinSplitSignature → row.sproutSignature = none)
    (revisions : ∀ call ∈ calls, call.input.revision = signatureRevision prepared.era) :
    ∃ bound, bindReceipts prepared (.standalone sdk) jobs calls
        ((LocalSignatureMode.standalone sdk).wireReceipts rows) = .ok bound ∧
      bound.map BoundReceipt.receipt = rows ∧
      ∀ row ∈ bound, StandaloneBound row := by
  induction jobs generalizing calls rows with
  | nil =>
    cases rows with
    | cons => exact shapes.elim
    | nil =>
      cases calls with
      | cons => simp at slots
      | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons job jobs ih =>
    cases rows with
    | nil => exact shapes.elim
    | cons row rest =>
      obtain ⟨shape, tailShapes⟩ := shapes
      have atJob := shape.1.1
      have tailUnsigned r mem := unsigned r (List.mem_cons_of_mem _ mem)
      by_cases covered : job.kind = .joinSplitSignature
      · cases calls with
        | nil => simp [signatureSlot, atJob, covered] at slots
        | cons call calls =>
          have aligned :
              row :: rest.filter (fun r => r.job.kind == .joinSplitSignature) =
                call.receipt true :: calls.map (·.receipt true) := by
            simpa only [List.filter_cons, signatureSlot, atJob, covered, decide_true, ↓reduceIte,
              List.map_cons] using slots
          obtain ⟨head, tailSlots⟩ := List.cons.inj aligned
          have localJob : call.job = job := (congrArg Receipt.job head).symm.trans atJob
          have revision := revisions call List.mem_cons_self
          obtain ⟨bound, binding, mapped, owned⟩ :=
            ih tailShapes tailSlots tailUnsigned (fun r mem => revisions r (List.mem_cons_of_mem _ mem))
          simp only [LocalSignatureMode.wireReceipts, bne, signatureSlot] at binding
          refine ⟨.signature call none revision :: bound, ?_, ?_, ?_⟩
          · simp [bindReceipts, LocalSignatureMode.wireReceipts, bne, signatureSlot,
              atJob, covered, localJob, revision, binding, Except.map]
          · simp [BoundReceipt.receipt, mapped, head]
          · intro r mem
            exact (List.mem_cons.mp mem).elim (fun h => h.symm ▸ rfl) (owned r)
      · have tailSlots : rest.filter (fun r => r.job.kind == .joinSplitSignature) =
            calls.map (·.receipt true) := by
          simpa only [List.filter_cons, signatureSlot, atJob, covered, decide_false, Bool.false_eq_true,
            ↓reduceIte] using slots
        have clean := unsigned row List.mem_cons_self (atJob ▸ covered)
        obtain ⟨bound, binding, mapped, owned⟩ := ih tailShapes tailSlots tailUnsigned revisions
        simp only [LocalSignatureMode.wireReceipts, bne, signatureSlot] at binding
        refine ⟨.other row clean :: bound, ?_, ?_, ?_⟩
        · simp [bindReceipts, LocalSignatureMode.wireReceipts, bne, signatureSlot, atJob, covered,
            clean, shape.successful, binding, Except.map]
        · simp [BoundReceipt.receipt, mapped]
        · intro r mem
          exact (List.mem_cons.mp mem).elim (fun h => h.symm ▸ trivial) (owned r)

private theorem JoinSplitLayout.shapes {sdk p scope} (layout : JoinSplitLayout sdk p scope) :
    ExactNativeReceiptShapes scope.prepared (residualJobs p scope) layout.signed := by
  rw [layout.jobs]
  exact callReceipt_shapes _ _ layout.callKind

private theorem JoinSplitLayout.unsigned {sdk p scope} (layout : JoinSplitLayout sdk p scope) :
    ∀ row ∈ layout.signed, row.job.kind ≠ .joinSplitSignature → row.sproutSignature = none := by
  intro row hit other
  obtain ⟨call, listed, rfl⟩ := List.mem_map.mp hit
  cases call with
  | signature auth => exact (other (layout.callKind _ listed)).elim
  | proof => rfl

private theorem JoinSplitLayout.bindSignatures {sdk p scope} (layout : JoinSplitLayout sdk p scope) :
    ∃ bound, bindReceipts scope.prepared (.standalone sdk) (residualJobs p scope)
        (layout.inventory.map TransactionCalls.authorization) layout.proofRows = .ok bound ∧
      bound.map BoundReceipt.receipt = layout.signed ∧
      ∀ row ∈ bound, StandaloneBound row := by
  rw [← layout.wireSignatures]
  refine bindStandaloneSignatures (sdk := sdk) (calls := layout.inventory.map TransactionCalls.authorization)
    layout.shapes ?_ layout.unsigned ?_
  · simpa only [List.map_map, Function.comp_def] using (allKinds layout.callKind).2.1
  · intro call member
    obtain ⟨tx, found, rfl⟩ := List.mem_map.mp member
    exact plan_signatureRevision layout.planned found

private theorem signatureError {sdk era} {bound : List (BoundReceipt era)} {e : JoinSplitPlan.Error}
    (supported : Ed25519Deployment.supports sdk era = true)
    (owned : ∀ row ∈ bound, StandaloneBound row)
    (failed : bound.findSome? (BoundReceipt.signatureError Ed25519Adapter.verify sdk era) = some e) :
    ∃ tx label input, e = .localSignatureInvalid tx label input := by
  induction bound with
  | nil => cases failed
  | cons row rest ih =>
    have later (off : BoundReceipt.signatureError Ed25519Adapter.verify sdk era row = none) :=
      ih (fun r mem => owned r (List.mem_cons_of_mem _ mem))
        (by simpa only [List.findSome?, off] using failed)
    cases row with
    | other => exact later rfl
    | signature call native rev =>
      have h : native = none := owned _ List.mem_cons_self
      subst native
      cases checked : (sdk.adapter era).verify call.input with
      | true => exact later (by simp [BoundReceipt.signatureError, supported, checked])
      | false =>
        exact ⟨_, _, _, (Option.some.inj (by
          simpa [List.findSome?, BoundReceipt.signatureError, supported, checked] using failed :
            some _ = some e)).symm⟩

private theorem JoinSplitLayout.signatureOutcome {sdk p scope mode proofs}
    (layout : JoinSplitLayout sdk p scope)
    (selected : p.joinSplitSignatures = some mode)
    (supported : Ed25519Deployment.supports sdk scope.prepared.era = true)
    (normalized : p.proofRoute.normalize scope (proofJobs p scope) [] = .ok proofs) :
    (∃ tx label input, MixedBlockValidation.localSignatureReceipts mode scope proofs (residualJobs p scope) =
      .error (.joinSplitInputs (.localSignatureInvalid tx label input))) ∨
    (MixedBlockValidation.localSignatureReceipts mode scope proofs (residualJobs p scope) = .ok layout.signed) := by
  cases Option.some.inj (selected.symm.trans layout.signatures)
  rw [layout.normalize] at normalized
  obtain ⟨same, _⟩ := proofSuccess normalized
  change proofs = layout.proofRows at same
  subst proofs
  obtain ⟨bound, binding, mapped, owned⟩ := layout.bindSignatures
  cases answer : bound.findSome? (BoundReceipt.signatureError Ed25519Adapter.verify sdk scope.prepared.era) with
  | none =>
    exact .inr (by simp [MixedBlockValidation.localSignatureReceipts, normalizeSignatures,
      authorizations_of_plan layout.planned, binding, mapped, answer, LocalSignatureMode.deployment,
      bind, pure, Except.bind, Except.pure, Except.mapError])
  | some e =>
    obtain ⟨tx, label, input, rfl⟩ := signatureError supported owned answer
    exact .inl ⟨tx, label, input, by
      simp [MixedBlockValidation.localSignatureReceipts, normalizeSignatures, authorizations_of_plan layout.planned,
        binding, answer, LocalSignatureMode.deployment, bind, Except.bind, Except.mapError,
        throw, throwThe, MonadExceptOf.throw]⟩

/-- After proof normalization succeeds, the independent original plan and the
selected deployment exclude signature association and support errors, not an
invalid Ed25519 signature. -/
theorem joinSplitSignatureDomain {check sdk p parent input scope}
    (configured : LocalSelection check (.local sdk) p)
    (prep : LocalSource.Preparation parent input scope)
    (supported : Ed25519Deployment.supports sdk scope.prepared.era = true)
    (mode : LocalSignatureMode) (proofs : List Receipt) (e : JoinSplitPlan.Error)
    (selected : p.joinSplitSignatures = some mode)
    (normalized : p.proofRoute.normalize scope
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope))) [] =
      .ok proofs)
    (failed : MixedBlockValidation.localSignatureReceipts mode scope proofs
      (externalJobs p.state (p.receiptMode.jobs scope)) = .error (.joinSplitInputs e)) :
    ∃ tx label input, e = .localSignatureInvalid tx label input := by
  obtain ⟨layout⟩ := joinSplitLayout configured prep
  rcases layout.signatureOutcome selected supported normalized with ⟨tx, label, input, bad⟩ | good
  · exact ⟨tx, label, input, by cases Except.error.inj (failed.symm.trans bad); rfl⟩
  · cases failed.symm.trans good

/-- Conditional row realization at the actual capture gate. The pair of
normalizer results comes from the reached prefix, not from the source
domain. All representation and deployment premises are shared with the
negative proof and signature alternatives. -/
theorem joinSplitSchedules {check sdk p parent input scope}
    (configured : LocalSelection check (.local sdk) p)
    (prep : LocalSource.Preparation parent input scope)
    (supported : Ed25519Deployment.supports sdk scope.prepared.era = true)
    (reached : ∃ proofs mode signed,
      p.proofRoute.normalize scope
        (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope))) [] =
        .ok proofs ∧ p.joinSplitSignatures = some mode ∧
      MixedBlockValidation.localSignatureReceipts mode scope proofs
        (externalJobs p.state (p.receiptMode.jobs scope)) = .ok signed) :
    Nonempty (LocalOriginalRows.Schedules p scope) := by
  obtain ⟨layout⟩ := joinSplitLayout configured prep
  obtain ⟨proofs, mode, signed, normalized, selected, signature⟩ := reached
  cases Option.some.inj (selected.symm.trans layout.signatures)
  change p.proofRoute.normalize scope (proofJobs p scope) [] = .ok proofs at normalized
  have computed := layout.normalize.symm.trans normalized
  obtain ⟨sameProofs, equations⟩ := proofSuccess computed
  change proofs = layout.proofRows at sameProofs
  subst proofs
  have sameSigned : signed = layout.signed := by
    rcases layout.signatureOutcome layout.signatures supported normalized with ⟨tx, label, input, bad⟩ | done
    · cases signature.symm.trans bad
    · exact Except.ok.inj (signature.symm.trans done)
  subst signed
  have proofShapes : ExactNativeReceiptShapes scope.prepared (proofJobs p scope) layout.proofRows := by
    rw [proofJobs, layout.jobs, layout.signatures, ← JoinSplitSignatures.wireJobs_map]
    change ExactNativeReceiptShapes scope.prepared
      (((LocalSignatureMode.standalone sdk).wireReceipts layout.signed).map Receipt.job) layout.proofRows
    rw [← layout.wireSignatures]
    have filtered := filterShapes layout.shapes (fun job => job.kind != .joinSplitSignature)
    rw [layout.jobs] at filtered
    simpa [LocalSignatureMode.wireReceipts, List.filter_map, Function.comp_def] using filtered
  have wire : p.proofRoute.wireReceipts layout.proofRows = [] := by
    rw [ProofRoute.wireReceipts_exact]
    apply List.filter_eq_nil_iff.mpr
    intro receipt hit
    obtain ⟨row, member, rfl⟩ := List.mem_map.mp hit
    exact fun keep => (p.proofRoute.external_iff row.job).mp keep (layout.owners row member)
  have proofSchedule : ProofRoute.Source scope (proofJobs p scope) p.proofRoute [] layout.proofRows := by
    rw [← wire]
    refine .selected (by rw [layout.route]; rfl) layout.planned ⟨proofShapes, ?_, ?_⟩
    · rw [layout.proofCalls]
      apply List.filter_eq_self.mpr
      intro receipt hit
      obtain ⟨row, member, rfl⟩ := List.mem_map.mp hit
      change decide (p.proofRoute.owner row.job.kind ≠ .native) = true
      simp [layout.owners row member]
    · rw [layout.proofCalls]
      exact equations
  have sigSchedule : SignatureSource p scope layout.proofRows layout.signed := by
    rw [← layout.wireSignatures]
    refine .selectedLocal layout.signatures layout.planned
      ⟨layout.shapes, (allKinds layout.callKind).2.1, layout.unsigned, ?_⟩
    intro tx member
    have rowAt : tx.authorization.receipt true ∈ layout.signed :=
      List.mem_map.mpr ⟨.signature tx.authorization, List.mem_flatMap.mpr ⟨tx, member, List.mem_cons_self⟩, rfl⟩
    have norm : normalizeSignatures Ed25519Adapter.verify (.standalone sdk) scope.prepared scope.commitments.projection
        layout.proofRows (residualJobs p scope) = .ok layout.signed := by
      unfold MixedBlockValidation.localSignatureReceipts at signature
      cases h : normalizeSignatures Ed25519Adapter.verify (.standalone sdk) scope.prepared scope.commitments.projection
          layout.proofRows (residualJobs p scope) with
      | ok rows => simpa [Except.mapError, h] using signature
      | error e => simp [Except.mapError, h] at signature
    have valid := (normalizeSignatures_verified norm rowAt (observation := tx.authorization.observation) rfl).2
    have revision := plan_signatureRevision layout.planned member
    refine ⟨supported, (Ed25519Adapter.verify_eq_true_iff _ _).mp ?_⟩
    simpa only [LocalSignatureMode.deployment, AuthorizationCall.observation, ← revision] using valid
  refine ⟨⟨layout.inventory, layout.planned, layout.proofRows, layout.signed, rfl, proofSchedule,
    rowsPositive proofShapes, sigSchedule, layout.residual ▸ layout.shapes, ?_, ?_, ?_⟩⟩
  · intro row hit
    obtain ⟨call, _, rfl⟩ := List.mem_map.mp hit
    cases call <;> rfl
  · intro row hit
    obtain ⟨call, _, rfl⟩ := List.mem_map.mp hit
    cases call <;> rfl
  · have jobs : layout.proofRows.map Receipt.job = proofJobs p scope := by
      rw [layout.proofJobEq, List.map_map]
      rfl
    change p.proofRoute.wireJobs (proofJobs p scope) = []
    rw [← jobs, ← ProofRoute.wireReceipts_jobs, wire]
    rfl

end Zcash.Validator.Historical.Proofs
