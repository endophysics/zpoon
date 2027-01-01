module

public import Zcash.Validation.Historical.JoinSplitPlan.ProofSchedule
public import Zcash.Validation.Historical.JoinSplitPlan.ReceiptProofs
public import Zcash.Validation.Historical.JoinSplitPlan.Ed25519
public import Zcash.Validation.Historical.JoinSplitPlan.LocalAuthorization
public import Zcash.Validation.Historical.MixedBlockValidationSpec
import all Zcash.Validation.Historical.JoinSplitPlan.SourceProofs

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalOriginalRows

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Upgrades.Historical
open JoinSplitPlan

/-- The selected original proof encoding, and the mathematical verifier
relation for the actual key and losslessly packed original statement. -/
def ProofEquation (phgr : PHGR.SelectedKey) (groth : Groth16.SelectedSproutKey)
    (era : Era) (row : ProofCall) : Prop :=
  match row.input.revision with
  | .phgr => ((row.format = 2 ∧ era = .sprout) ∨ (row.format = 3 ∧ era = .overwinter)) ∧
      PHGR.ProofEquation phgr row.input.packed row.input.proof
  | .groth16 => row.format = 4 ∧ era ≠ .sprout ∧ era ≠ .overwinter ∧
      Groth16.SproutProofEquation groth (groth16Scalars row.input.packed) row.input.proof

/-- No collector, decoder, signature checker, or receipt is a source premise.
Each target is named by its original transaction ordinal and authorization
interval; `exactProofs` enumerates the original descriptions and constructs
only their statements and original proof bytes. -/
structure JoinSplitSource (deployment : Ed25519Deployment) (phgr : PHGR.SelectedKey)
    (groth : Groth16.SelectedSproutKey) (scope : MixedBlockValidation.Prepared) : Prop where
  proofs : ∀ target : Target, target.At scope.commitments.projection.view.transactions 0 →
    ∀ row ∈ exactProofs Blake2b256.hash scope.prepared target,
      ProofEquation phgr groth scope.prepared.era row
  signature : ∀ (target : Target) (digest : ByteArray),
    target.At scope.commitments.projection.view.transactions 0 →
    SigningSource Sha256.hash Blake2b256.hash scope.prepared.era target.view digest →
    (deployment.adapter scope.prepared.era).Valid
      Zcash.Pools.Sprout.Statement.Ed25519.concreteSha512
      (makeAuthorization scope.prepared target
        (target.authorization.materialize target.view.bytes) digest).input

def joinSplitKind : JobKind → Bool
  | .joinSplitSignature | .phgr | .sproutGroth16 => true
  | _ => false

def proofSlot : JobKind → Bool
  | .phgr | .sproutGroth16 => true
  | _ => false

private def eraProofKind : Era → JobKind
  | .sprout | .overwinter => .phgr
  | _ => .sproutGroth16

def callReceipt : Call → Receipt
  | .signature auth => auth.receipt true
  | .proof row => row.localReceipt

private theorem exactProofs_fields {prepared target row}
    (member : row ∈ exactProofs Blake2b256.hash prepared target) :
    row.job.kind = proofKind row.input.revision ∧ row.branchId = branchId prepared.era ∧
    row.input.keySha256 = keySha256 row.input.revision ∧
    row.hSig = Blake2b256.hash hSigPersonalization row.hSigMessage := by
  obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp member
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem originalEquation {phgr groth prepared target row}
    (member : row ∈ exactProofs Blake2b256.hash prepared target)
    (source : ProofEquation phgr groth prepared.era row) :
    row.job.kind = eraProofKind prepared.era ∧ row.SelectedEquation := by
  obtain ⟨kind, branch, key, digest⟩ := exactProofs_fields member
  cases rev : row.input.revision with
  | phgr =>
    have hp : row.job.kind = .phgr := by rw [kind, rev]; rfl
    obtain ⟨phase, equation⟩ := (show _ from by simpa only [ProofEquation, rev] using source :
      ((row.format = 2 ∧ prepared.era = .sprout) ∨ (row.format = 3 ∧ prepared.era = .overwinter)) ∧ _)
    constructor
    · rcases phase with ⟨_, h⟩ | ⟨_, h⟩ <;> simpa only [h, eraProofKind] using hp
    · refine ⟨fun _ => ⟨⟨rev, ?_⟩, rev ▸ key, digest, phgr, equation⟩, fun h => ?_⟩
      · rw [branch]
        exact phase.elim (fun ⟨f, h⟩ => .inl ⟨f, congrArg branchId h⟩)
          (fun ⟨f, h⟩ => .inr ⟨f, congrArg branchId h⟩)
      · rw [hp] at h; cases h
  | groth16 =>
    have hg : row.job.kind = .sproutGroth16 := by rw [kind, rev]; rfl
    have src : row.format = 4 ∧ prepared.era ≠ .sprout ∧ prepared.era ≠ .overwinter ∧
        Groth16.SproutProofEquation groth (groth16Scalars row.input.packed) row.input.proof := by
      simpa only [ProofEquation, rev] using source
    obtain ⟨format, sprout, overwinter, equation⟩ := src
    constructor
    · cases h : prepared.era <;> first | exact (sprout h).elim | exact (overwinter h).elim |
        simpa only [h, eraProofKind] using hg
    · refine ⟨fun h => ?_, fun _ => ⟨format, rev, rev ▸ key, digest, groth, equation⟩⟩
      rw [hg] at h; cases h

private theorem originalFields {scope deployment phgr groth inventory}
    (source : JoinSplitSource deployment phgr groth scope)
    (planned : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory)
    {tx : TransactionCalls} (listed : tx ∈ inventory) {row : ProofCall} (atTx : row ∈ tx.proofs) :
    row.job.kind = eraProofKind scope.prepared.era ∧ row.SelectedEquation := by
  obtain ⟨target, _, selected, _, _, proofs⟩ := transaction_source planned listed
  rw [proofs] at atTx
  exact originalEquation atTx (source.proofs target selected row atTx)

theorem JoinSplitSource.originalSignature {scope deployment phgr groth cursor inventory}
    (original : MixedBlockProjection.Source Sha256.hash Blake2b256.hash cursor scope.commitments.projection)
    (source : JoinSplitSource deployment phgr groth scope)
    (planned : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory)
    {tx : TransactionCalls} (listed : tx ∈ inventory) :
    (deployment.adapter scope.prepared.era).Valid
      Zcash.Pools.Sprout.Statement.Ed25519.concreteSha512 tx.authorization.input := by
  obtain ⟨target, msg, selected, digest, auth, _⟩ := transaction_source planned listed
  obtain ⟨i, offset, atTx, nonempty, authorized⟩ := selected
  have wire := ((SproutSource.mixed_wire original).transaction_at atTx).1
  rw [auth]
  exact source.signature target msg ⟨i, offset, atTx, nonempty, authorized⟩
    ((signingMessage_source _ _ _ _ wire _).mp digest)

theorem JoinSplitSource.selectedEquation {scope deployment phgr groth inventory}
    (source : JoinSplitSource deployment phgr groth scope)
    (planned : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory)
    {tx : TransactionCalls} (listed : tx ∈ inventory) {row : ProofCall} (atTx : row ∈ tx.proofs) :
    row.SelectedEquation :=
  (originalFields source planned listed atTx).2

theorem callReceipt_matches (call : Call) : call.matches (callReceipt call) := by cases call <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def CallKind : Call → Prop
  | .signature auth => auth.job.kind = .joinSplitSignature
  | .proof row => row.job.kind = .phgr ∨ row.job.kind = .sproutGroth16

theorem callKind_of_plan {prepared projection inventory} {sha blake}
    (planned : plan sha blake prepared projection = .ok inventory)
    {call : Call} (member : call ∈ inventory.calls) : CallKind call := by
  obtain ⟨tx, listed, found⟩ := List.mem_flatMap.mp member
  rcases List.mem_cons.mp found with rfl | proof
  · obtain ⟨_, _, _, _, auth, _⟩ := transaction_source planned listed
    change tx.authorization.job.kind = .joinSplitSignature
    rw [auth]
    rfl
  · obtain ⟨row, atTx, rfl⟩ := List.mem_map.mp proof
    have kind := (proof_source planned listed atTx).2.2.1
    change row.job.kind = .phgr ∨ row.job.kind = .sproutGroth16
    rw [kind]
    cases row.input.revision <;> first | exact .inl rfl | exact .inr rfl

theorem callReceipt_shapes (prepared : Prepared) (calls : List Call)
    (aligned : ∀ call ∈ calls, CallKind call) :
    ExactNativeReceiptShapes prepared ((calls.map callReceipt).map Receipt.job) (calls.map callReceipt) := by
  induction calls with
  | nil => trivial
  | cons call calls ih =>
    refine ⟨?_, ih (fun c hit => aligned c (List.mem_cons_of_mem _ hit))⟩
    have kind := aligned call List.mem_cons_self
    cases call with
    | signature auth =>
      change auth.job.kind = .joinSplitSignature at kind
      change SourceReceiptShape prepared auth.job (auth.receipt true)
      simp [SourceReceiptShape, kind, AuthorizationCall.receipt, SourceNoTreeResult, SourceZeroCryptoCounts,
        SourceNoModernResult, SuccessfulNativeReceipt]
    | proof row =>
      change row.job.kind = .phgr ∨ row.job.kind = .sproutGroth16 at kind
      change SourceReceiptShape prepared row.job row.localReceipt
      rcases kind with h | h <;> simp [SourceReceiptShape, h, ProofCall.localReceipt, SourceNoTreeResult,
        SourceNoModernResult, SuccessfulNativeReceipt]

private theorem proofJobs {prepared : Prepared} {target : Target}
    {descriptions : List SproutSource.Description} {splits : List Zcash.Pools.Sprout.JoinSplit}
    (len : descriptions.length = splits.length) (start : Nat)
    (kind : ∀ p ∈ (descriptions.zipIdx start).map (fun (d, i) =>
      makeProof prepared target i d (messageFor (target.authorization.publicKey.extract target.view.bytes) d)
        (Blake2b256.hash hSigPersonalization (messageFor (target.authorization.publicKey.extract target.view.bytes) d))),
        p.job.kind = eraProofKind prepared.era) :
    ((descriptions.zipIdx start).map (fun (d, i) =>
      makeProof prepared target i d (messageFor (target.authorization.publicKey.extract target.view.bytes) d)
        (Blake2b256.hash hSigPersonalization (messageFor (target.authorization.publicKey.extract target.view.bytes) d)))).map
        ProofCall.job = semanticJoinSplitProofJobs prepared.before prepared.block prepared.era target.txIndex start splits := by
  induction descriptions generalizing splits start with
  | nil => cases splits <;> simp_all [semanticJoinSplitProofJobs]
  | cons d ds ih =>
    cases splits with
    | nil => simp at len
    | cons split splits =>
      simp only [List.zipIdx_cons, List.map_cons, semanticJoinSplitProofJobs]
      have first := kind (makeProof prepared target start d
        (messageFor (target.authorization.publicKey.extract target.view.bytes) d)
        (Blake2b256.hash hSigPersonalization (messageFor (target.authorization.publicKey.extract target.view.bytes) d)))
        (by simp only [List.zipIdx_cons, List.map_cons]; exact List.mem_cons_self)
      have tail := ih (by simpa using len) (start + 1)
        (fun p hit => kind p (by simp only [List.zipIdx_cons, List.map_cons]; exact List.mem_cons_of_mem _ hit))
      rw [tail]
      congr 1
      change makeJob prepared (proofKind (Description.revision d)) target.txIndex start = _
      change proofKind (Description.revision d) = eraProofKind prepared.era at first
      rw [first]
      cases prepared.era <;> rfl

private theorem view_parts (view : Zcash.Transaction.Supported.View) :
    match TransactionView.select view with
    | none => SupportedProjection.nativeJoinSplits view = []
    | some v => v.descriptions.length = (SupportedProjection.nativeJoinSplits view).length ∧
        (v.isEmpty = true ↔ SupportedProjection.nativeJoinSplits view = []) := by
  cases view with
  | legacy v => cases v <;> simp [TransactionView.select, TransactionView.descriptions, TransactionView.isEmpty,
      SupportedProjection.nativeJoinSplits, LegacyProjection.nativeJoinSplits]
  | v3 | v4 | v5 | v6 => simp [TransactionView.select, TransactionView.descriptions,
      TransactionView.isEmpty, SupportedProjection.nativeJoinSplits]

private theorem beqLength [BEq α] {xs ys : List α} (same : (xs == ys) = true) :
    xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases same
  | cons x xs ih =>
    cases ys with
    | nil => cases same
    | cons y ys =>
      change ((x == y) && (xs == ys)) = true at same
      simp only [Bool.and_eq_true] at same
      exact congrArg Nat.succ (ih same.2)

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

private theorem collectJobs {prepared : Prepared} {views : List Zcash.Transaction.Supported.View}
    {txs : List Transaction} {targets : List Target} {inventory : Inventory} {index : Nat}
    (fields : SproutSource.fieldsAgree views txs = true)
    (selected : targetsFrom index views = .ok targets)
    (planned : collectM (m := Id) (derive Sha256.hash Blake2b256.hash prepared) targets = .ok inventory)
    (profile : ∀ tx ∈ inventory, ∀ row ∈ tx.proofs, row.job.kind = eraProofKind prepared.era) :
    (inventory.calls.map (Receipt.job ∘ callReceipt)) =
      (txs.zipIdx index).flatMap (fun (tx, i) => semanticJoinSplitJobs prepared.before prepared.block prepared.era i tx) := by
  induction views generalizing txs targets inventory index with
  | nil =>
    cases txs with
    | nil => cases selected; cases planned; rfl
    | cons => simp [SproutSource.fieldsAgree] at fields
  | cons v vs ih =>
    cases txs with
    | nil => simp [SproutSource.fieldsAgree] at fields
    | cons tx txs =>
      have both : (SupportedProjection.nativeJoinSplits v == tx.joinSplits) = true ∧
          SproutSource.fieldsAgree vs txs = true := by simpa [SproutSource.fieldsAgree] using fields
      have dtoLen := beqLength both.1
      have dtoEmpty : tx.joinSplits = [] ↔ SupportedProjection.nativeJoinSplits v = [] := by
        rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, dtoLen]
      have parts := view_parts v
      cases view : TransactionView.select v with
      | none =>
        have empty := dtoEmpty.mpr (by simpa only [view] using parts)
        simpa only [List.zipIdx_cons, List.flatMap_cons, semanticJoinSplitJobs, empty, List.nil_append] using
          ih both.2 (by simpa only [targetsFrom, view] using selected) planned profile
      | some shape =>
        rw [view] at parts
        by_cases empty : shape.isEmpty = true
        · have empty := dtoEmpty.mpr (parts.2.mp empty)
          simpa only [List.zipIdx_cons, List.flatMap_cons, semanticJoinSplitJobs, empty, List.nil_append] using
            ih both.2 (by simpa only [targetsFrom, view, ‹shape.isEmpty = true›, ↓reduceIte] using selected)
              planned profile
        · cases auth : shape.authorization with
          | none => simp [targetsFrom, view, empty, auth] at selected
          | some a =>
            cases next : targetsFrom (index + 1) vs with
            | error e => simp [targetsFrom, view, empty, auth, next, Except.map] at selected
            | ok more =>
              let target : Target := ⟨index, shape, a⟩
              have same : target :: more = targets := by
                simpa [targetsFrom, view, empty, auth, next, Except.map, target] using selected
              subst targets
              cases digest : signingMessage Sha256.hash Blake2b256.hash prepared.era target with
              | error e => simp [collectM, derive, digest, Except.map] at planned
              | ok msg =>
                cases tail : collectM (m := Id) (derive Sha256.hash Blake2b256.hash prepared) more with
                | error e => simp [collectM, derive, digest, tail, Except.map] at planned
                | ok rest =>
                  let head : TransactionCalls := ⟨makeAuthorization prepared target
                    (target.authorization.materialize target.view.bytes) msg, exactProofs Blake2b256.hash prepared target⟩
                  have done : (Except.ok (head :: rest) : Except Error Inventory) = .ok inventory := by
                    simpa only [collectM, derive, digest, tail, Except.map, head, bind, pure,
                      Functor.map, Except.pure] using planned
                  cases Except.ok.inj done
                  have restJobs := ih both.2 next tail (fun tx hit => profile tx (List.mem_cons_of_mem _ hit))
                  have len := parts.1.trans dtoLen
                  have first : (exactProofs Blake2b256.hash prepared target).map ProofCall.job =
                      semanticJoinSplitProofJobs prepared.before prepared.block prepared.era index 0 tx.joinSplits :=
                    proofJobs (prepared := prepared) (target := target) len 0
                      (fun p hit => profile head List.mem_cons_self p hit)
                  have present : tx.joinSplits ≠ [] := fun h => empty (parts.2.mpr (dtoEmpty.mp h))
                  have front : semanticJoinSplitJobs prepared.before prepared.block prepared.era index tx =
                      head.authorization.job :: (head.proofs.map ProofCall.job) := by
                    change semanticJoinSplitJobs _ _ _ index tx =
                      (makeAuthorization prepared target
                        (target.authorization.materialize target.view.bytes) msg).job ::
                        (exactProofs Blake2b256.hash prepared target).map ProofCall.job
                    rw [first]
                    cases h : tx.joinSplits with
                    | nil => exact (present h).elim
                    | cons => rw [semanticJoinSplitJobs, h]; rfl
                  simp only [List.zipIdx_cons, List.flatMap_cons]
                  change _ = semanticJoinSplitJobs _ _ _ index tx ++ _
                  rw [front]
                  change ((List.map (Receipt.job ∘ callReceipt)
                    ((.signature head.authorization :: head.proofs.map .proof) ++ Inventory.calls rest))) = _
                  simp only [List.cons_append, List.map_cons, List.map_append, List.map_map, restJobs]
                  rfl

private theorem semanticProofs_filter (before : State) (block : Block) (era : Era) (i j : Nat)
    (splits : List Zcash.Pools.Sprout.JoinSplit) :
    (semanticJoinSplitProofJobs before block era i j splits).filter (joinSplitKind ∘ Job.kind) =
      semanticJoinSplitProofJobs before block era i j splits := by
  induction splits generalizing j with
  | nil => rfl
  | cons s ss ih =>
    simp only [semanticJoinSplitProofJobs, List.filter_cons, ih]
    cases era <;> rfl

private theorem semanticJoin_filter (before : State) (block : Block) (era : Era) (i : Nat) (tx : Transaction) :
    (semanticJoinSplitJobs before block era i tx).filter (joinSplitKind ∘ Job.kind) =
      semanticJoinSplitJobs before block era i tx := by
  cases h : tx.joinSplits with
  | nil => simp only [semanticJoinSplitJobs, h, List.filter_nil]
  | cons =>
    simp only [semanticJoinSplitJobs, h, List.filter_cons, semanticProofs_filter]
    rfl

private theorem filterIf (flag : Prop) [Decidable flag] (xs ys : List Job) :
    (if flag then xs else ys).filter (joinSplitKind ∘ Job.kind) =
      if flag then xs.filter (joinSplitKind ∘ Job.kind) else ys.filter (joinSplitKind ∘ Job.kind) := by
  split <;> rfl

private theorem semanticTransactions_filter (before : State) (block : Block) (era : Era)
    (contexts : List (List Output)) (i : Nat) (txs : List Transaction) :
    (semanticTransactionJobs before block era contexts i txs).filter (joinSplitKind ∘ Job.kind) =
      (txs.zipIdx i).flatMap (fun (tx, j) => semanticJoinSplitJobs before block era j tx) := by
  induction txs generalizing contexts i with
  | nil => rfl
  | cons tx txs ih =>
    simp only [semanticTransactionJobs, List.filter_append, List.zipIdx_cons, List.flatMap_cons,
      semanticJoin_filter, ih, filterIf, List.filter_cons, List.filter_nil, Function.comp_apply,
      semanticBaseJob, joinSplitKind, Bool.false_eq_true, ↓reduceIte, ite_self, List.append_nil]

private theorem canonical_filter (prepared : Prepared) (canonical : CanonicalPlan prepared) :
    prepared.jobs.filter (joinSplitKind ∘ Job.kind) = (prepared.block.transactions.zipIdx).flatMap
      (fun (tx, i) => semanticJoinSplitJobs prepared.before prepared.block prepared.era i tx) := by
  rw [canonical]
  simp only [CanonicalNativePlan, List.filter_append, semanticTransactions_filter, filterIf, List.filter_cons,
    List.filter_nil, Function.comp_apply, semanticBaseJob, joinSplitKind, Bool.false_eq_true, ↓reduceIte,
    ite_self, List.append_nil]

/-- Original transaction order and multiplicity, at the exact parent- and
candidate-bound jobs that preparation derives. -/
theorem JoinSplitSource.jobs {scope parent cursor time deployment phgr groth inventory}
    (source : JoinSplitSource deployment phgr groth scope)
    (original : MixedBlockValidation.PreparedSource Sha256.hash Blake2b256.hash parent cursor time scope)
    (planned : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory) :
    (inventory.calls.map callReceipt).map Receipt.job = scope.prepared.jobs.filter (joinSplitKind ∘ Job.kind) := by
  have profile : ∀ tx ∈ inventory, ∀ row ∈ tx.proofs, row.job.kind = eraProofKind scope.prepared.era :=
    fun _ listed _ member => (originalFields source planned listed member).1
  rw [List.map_map, canonical_filter _ original.binding.2.2.2]
  rw [plan_eq_collect] at planned
  cases targetsEq : targets scope.commitments.projection with
  | error e => simp [targetsEq, Except.bind] at planned
  | ok targets =>
    rw [targetsEq] at planned
    have fields := SproutSource.mixed_fieldsAgree original.commitments.projection
    rw [← original.binding.2.1] at fields
    exact collectJobs fields targetsEq planned profile

end Zcash.Runtime.Historical.BranchProbe.LocalOriginalRows
