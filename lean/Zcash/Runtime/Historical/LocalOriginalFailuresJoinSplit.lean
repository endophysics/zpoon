module

public import Zcash.Runtime.Historical.LocalOriginalRowsJoinSplit
public import Zcash.Validation.Historical.SourceFailureOrder
public import Zcash.Validation.Historical.LocalJoinSplit
import all Zcash.Validation.Historical.JoinSplitPlan.ProofSchedule
import all Zcash.Validation.Historical.JoinSplitPlan.SourceProofs
import all Zcash.Primitives.PHGR.Verifier

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalOriginalFailuresJoinSplit

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical JoinSplitPlan

/-- Negative equations on the selected proof call's actual statement and
original proof bytes. Domain and key association are not proof verdicts. -/
inductive FailsProof (phgr : PHGR.SelectedKey) (groth : Groth16.SelectedSproutKey) (call : ProofCall) : Prop where
  | phgr : call.job.kind = .phgr → call.PhgrProfile → call.input.keySha256 = keySha256 .phgr →
      call.hSig = Blake2b256.hash hSigPersonalization call.hSigMessage →
      call.input.packed.length = PHGR.phgrArity → (∀ n ∈ call.input.packed, n < PHGR.r) →
      ¬ PHGR.ProofEquation phgr call.input.packed call.input.proof → FailsProof phgr groth call
  | groth16 : call.job.kind = .sproutGroth16 → call.format = 4 → call.input.revision = .groth16 →
      call.input.keySha256 = keySha256 .groth16 → call.hSig = Blake2b256.hash hSigPersonalization call.hSigMessage →
      ¬ Groth16.SproutProofEquation groth (groth16Scalars call.input.packed) call.input.proof →
      FailsProof phgr groth call

/-- A proof schedule for the standalone historical owner. The planning
relation can fail on unrelated formatting, but does not check any proof.
Only earlier selected equations are required, not the suffix or signatures. -/
def ReachedProof (phgr : PHGR.SelectedKey) (groth : Groth16.SelectedSproutKey)
    (scope : MixedBlockValidation.Prepared) (jobs : List Job) (call : ProofCall) : Prop :=
  ∃ inventory, plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory ∧
    let route : ProofRoute := ⟨.standalone groth, .standalone phgr⟩
    let calls := inventory.selectedProofCalls route
    jobs = calls.map ProofCall.job ∧ (∀ row ∈ calls, route.owner row.job.kind = .standalone) ∧
    SourceFailureOrder.Reached ProofCall.SelectedEquation (fun row (_ : Unit) => FailsProof phgr groth row) calls call ()

def ProofFailure (phgr : PHGR.SelectedKey) (groth : Groth16.SelectedSproutKey)
    (scope : MixedBlockValidation.Prepared) (jobs : List Job) : Prop :=
  ∃ call, ReachedProof phgr groth scope jobs call

/-- The consensus failure tag records physical transaction and JoinSplit
ordinals; detailed primitive diagnostics are returned by the verifier. -/
def ProofCause (call : ProofCall) : JoinSplitPlan.Error → Prop
  | .localPhgrInvalid tx js reason => call.job.kind = .phgr ∧ tx = call.job.txIndex ∧
      js = call.job.joinSplitIndex ∧ reason.isInvalidProof = true
  | .localGroth16Invalid tx js reason => call.job.kind = .sproutGroth16 ∧ tx = call.job.txIndex ∧
      js = call.job.joinSplitIndex ∧ reason.isInvalidProof = true
  | _ => False

private theorem phgr_reason {key : PHGR.SelectedKey} {inputs original error}
    (arity : inputs.length = PHGR.phgrArity) (canonical : ∀ n ∈ inputs, n < PHGR.r)
    (failed : PHGR.checkProof key inputs original = .error error) :
    (LocalPhgrError.verifier error).isInvalidProof = true := by
  have all : inputs.all (fun n => decide (n < PHGR.r)) = true := by simpa [List.all_eq_true] using canonical
  simp only [PHGR.checkProof, PHGR.checkProofWith, key.arity, arity, ↓reduceIte, all] at failed
  split at failed
  · cases failed; rfl
  · rename_i admitted _
    let proof := admitted.point
    let aPlus := proof.a.add (PHGR.inputCommitment key.key inputs)
    by_cases a : PHGR.pairingProductCheck (PHGR.commitmentAPairs key.key proof) = true
    · by_cases b : PHGR.pairingProductCheck (PHGR.commitmentBPairs key.key proof) = true
      · by_cases c : PHGR.pairingProductCheck (PHGR.commitmentCPairs key.key proof) = true
        · by_cases d : PHGR.pairingProductCheck (PHGR.divisibilityPairs key.key proof aPlus) = true
          · by_cases e : PHGR.pairingProductCheck (PHGR.consistencyPairs key.key proof aPlus) = true
            all_goals simp [PHGR.checkEquations, PHGR.checkEquationsWith, PHGR.checkPairWith,
              EthLib.Base.ensure, bind, Except.bind, proof, aPlus, a, b, c, d, e] at failed <;> (cases failed; rfl)
          · simp [PHGR.checkEquations, PHGR.checkEquationsWith, PHGR.checkPairWith, EthLib.Base.ensure,
              bind, Except.bind, proof, aPlus, a, b, c, d] at failed
            cases failed
            rfl
        · simp [PHGR.checkEquations, PHGR.checkEquationsWith, PHGR.checkPairWith, EthLib.Base.ensure,
            bind, Except.bind, proof, a, b, c] at failed
          cases failed
          rfl
      · simp [PHGR.checkEquations, PHGR.checkEquationsWith, PHGR.checkPairWith, EthLib.Base.ensure,
          bind, Except.bind, proof, a, b] at failed
        cases failed
        rfl
    · simp [PHGR.checkEquations, PHGR.checkEquationsWith, PHGR.checkPairWith, EthLib.Base.ensure,
        bind, Except.bind, proof, a] at failed
      cases failed
      rfl

private theorem groth_reason {key : Groth16.SelectedSproutKey} {inputs original error}
    (failed : Groth16.checkSproutProof key inputs original = .error error) :
    (LocalGroth16Error.verifier error).isInvalidProof = true := by
  unfold Groth16.checkSproutProof at failed
  split at failed
  · cases failed; rfl
  · split at failed
    · contradiction
    · cases failed; rfl

private theorem FailsProof.check {phgr groth call} (source : FailsProof phgr groth call) :
    ∃ reason, ProofRoute.check ⟨.standalone groth, .standalone phgr⟩ call none = .error reason ∧ ProofCause call reason := by
  cases source with
  | phgr kind profile key digest arity canonical invalid =>
    cases computed : PHGR.checkProof phgr call.input.packed call.input.proof with
    | ok u => cases u; exact (invalid (PHGR.checkProof_iff.mp computed)).elim
    | error reason =>
      exact ⟨.localPhgrInvalid call.job.txIndex call.job.joinSplitIndex (.verifier reason), by
        simp [ProofRoute.check, kind, ProofCall.checkPhgr, profile, key, digest, Except.mapError, computed, finishProof],
        kind, rfl, rfl, phgr_reason arity canonical computed⟩
  | groth16 kind format revision key digest invalid =>
    cases computed : Groth16.checkSproutProof groth (groth16Scalars call.input.packed) call.input.proof with
    | ok u => cases u; exact (invalid (Groth16.checkSproutProof_iff.mp computed)).elim
    | error reason =>
      exact ⟨.localGroth16Invalid call.job.txIndex call.job.joinSplitIndex (.verifier reason), by
        simp [ProofRoute.check, kind, ProofCall.checkGroth16, format, revision, key, digest, Except.mapError,
          computed, finishProof], kind, rfl, rfl, groth_reason computed⟩

private theorem standalone_bind {prepared : Prepared} {route : ProofRoute} {calls : List ProofCall}
    (owned : ∀ row ∈ calls, route.owner row.job.kind = .standalone) :
    bindProofs prepared route (calls.map ProofCall.job) calls [] = .ok (calls.map (fun call => .local call none)) := by
  induction calls with
  | nil => rfl
  | cons row calls ih =>
    have head := owned row List.mem_cons_self
    have tail := ih (fun row mem => owned row (List.mem_cons_of_mem _ mem))
    simp [bindProofs, head, tail, Except.map]

/-- Refusal at the actual normalizer. The original source plan orders both
proof kinds together; no native receipt or downstream check is supplied. -/
theorem ProofFailure.normalize {phgr groth scope jobs} (source : ProofFailure phgr groth scope jobs) :
    ∃ call reason, ReachedProof phgr groth scope jobs call ∧ ProofCause call reason ∧
      (ProofRoute.mk (.standalone groth) (.standalone phgr)).normalize scope jobs [] = .error reason := by
  obtain ⟨call, original⟩ := source
  have details := original
  obtain ⟨inventory, planned, jobsAt, owned, reached⟩ := details
  let route : ProofRoute := ⟨.standalone groth, .standalone phgr⟩
  let calls := inventory.selectedProofCalls route
  change jobs = calls.map ProofCall.job at jobsAt
  obtain ⟨before, after, ordered, earlier, bad⟩ := reached
  change calls = before ++ call :: after at ordered
  obtain ⟨reason, failed, cause⟩ := bad.check
  have levels : SourceFailureOrder.Reached
      (fun slot => ∃ c, slot = ProofStep.local c none ∧ (route.owner c.job.kind ≠ .native ∧ c.SelectedEquation))
      (fun slot e => ProofStep.check route slot = .error e) (calls.map (fun c => .local c none))
      (.local call none) reason := by
    refine ⟨before.map (fun c => .local c none), after.map (fun c => .local c none), ?_, ?_, failed⟩
    · rw [ordered, List.map_append]
      rfl
    · intro step member
      obtain ⟨c, mem, rfl⟩ := List.mem_map.mp member
      have inCalls : c ∈ calls := by rw [ordered]; exact List.mem_append_left _ mem
      refine ⟨c, rfl, ?_, earlier c mem⟩
      rw [owned c inCalls]
      decide
  have checked := SourceFailureOrder.mapM_error (check := ProofStep.check route) (by
    intro slot source
    obtain ⟨c, same, active, equation⟩ := source
    subst slot
    exact ⟨_, route.check_complete active equation (by simp)⟩) (fun _ _ h => h) levels
  have bound := standalone_bind (prepared := scope.prepared) (route := route) (calls := calls) owned
  refine ⟨call,reason,original,cause,?_⟩
  change route.normalize scope jobs [] = _
  rw [jobsAt]
  simp [ProofRoute.normalize, show route.enabled = true from rfl, planned,
    ProofRoute.normalizeCalls, show inventory.selectedProofCalls route = calls from rfl, bound,
    checked, bind, Except.bind]

/-- The selected standalone signature check uses the exact normalized
message and key from this original authorization slot. -/
def SignatureValid (deployment : Ed25519Deployment) (era : Zcash.Upgrades.Historical.Era) (call : AuthorizationCall) :
    Prop := (deployment.adapter era).Valid Zcash.Pools.Sprout.Statement.Ed25519.concreteSha512 call.input

private theorem signature_false {deployment era call}
    (invalid : ¬ SignatureValid deployment era call) : (deployment.adapter era).verify call.input = false :=
  Bool.eq_false_iff.mpr (fun ok => invalid ((Ed25519Adapter.verify_eq_true_iff _ _).mp ok))

/-- The signature inventory has already been associated, but has not yet
been checked. The prefix contains no negative signature and imposes no
condition on any source signature after this occurrence. -/
def SignatureFailure (deployment : Ed25519Deployment) (scope : MixedBlockValidation.Prepared) (jobs : List Job)
    (proofs : List Receipt) (call : AuthorizationCall) : Prop :=
  ∃ (inventory : Inventory) (before after : List (BoundReceipt scope.prepared.era))
    (revision : call.input.revision = signatureRevision scope.prepared.era),
    plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory ∧
    (∃ tx ∈ inventory, tx.authorization = call) ∧ deployment.supports scope.prepared.era = true ∧
    bindReceipts scope.prepared (.standalone deployment) jobs (inventory.map TransactionCalls.authorization) proofs =
      .ok (before ++ .signature call none revision :: after) ∧
    (∀ row ∈ before, match row with
      | .other .. => True
      | .signature auth native _ => native = none ∧ SignatureValid deployment scope.prepared.era auth) ∧
    ¬ SignatureValid deployment scope.prepared.era call

theorem SignatureFailure.normalize {deployment scope jobs proofs call}
    (failure : SignatureFailure deployment scope jobs proofs call) :
    MixedBlockValidation.localSignatureReceipts (.standalone deployment) scope proofs jobs =
      .error (.joinSplitInputs (.localSignatureInvalid call.job.txIndex
        (deployment.adapter scope.prepared.era).label call.input)) := by
  obtain ⟨inventory, before, after, revision, planned, _, support, bound, earlier, invalid⟩ := failure
  let check := BoundReceipt.signatureError Ed25519Adapter.verify deployment scope.prepared.era
  let reason := JoinSplitPlan.Error.localSignatureInvalid call.job.txIndex
    (deployment.adapter scope.prepared.era).label call.input
  have refuse : check (.signature call none revision) = some reason := by
    simp [check, reason, BoundReceipt.signatureError, support, signature_false invalid]
  have first (rows : List (BoundReceipt scope.prepared.era))
      (positive : ∀ row ∈ rows, match row with
        | .other .. => True
        | .signature auth native _ => native = none ∧ SignatureValid deployment scope.prepared.era auth) :
      (rows ++ .signature call none revision :: after).findSome? check = some reason := by
    induction rows with
    | nil => simp [List.findSome?, refuse]
    | cons row rest ih =>
      have valid := positive row List.mem_cons_self
      have step : check row = none := by
        cases row with
        | other => rfl
        | signature auth native revision =>
          obtain ⟨rfl, equation⟩ := valid
          have ok := (Ed25519Adapter.verify_eq_true_iff _ _).mpr equation
          simp [check, BoundReceipt.signatureError, support, ok]
      simp [List.findSome?, step, ih (fun row mem => positive row (List.mem_cons_of_mem _ mem))]
  have reached := first before earlier
  dsimp only [check, reason] at reached
  simp only [MixedBlockValidation.localSignatureReceipts, normalizeSignatures, authorizations_of_plan planned, bound,
    bind, Except.bind, LocalSignatureMode.deployment, reached, throw, throwThe, MonadExceptOf.throw, Except.mapError]

end Zcash.Runtime.Historical.BranchProbe.LocalOriginalFailuresJoinSplit
