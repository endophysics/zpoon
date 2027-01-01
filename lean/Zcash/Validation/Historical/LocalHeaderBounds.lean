module

public import Zcash.Validation.Historical.LocalHeaderProofs
public import Zcash.Validation.Historical.MixedBlockCommitmentsProofs
public import Zcash.Validation.Historical.BlockProjectionProofs
public import Zcash.Validation.Historical.SigopsProofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalHeader

open Zcash.Encoding.Fields
open Zcash.Primitives.Historical
open Zcash.Types (maxBlockBytes maxBlockSigops)

/-- The framing minimum is ten bytes, so the two-million-byte source cap
    implies at most 200,000 transactions, below the padded-tree capacity. -/
theorem constructionDomain_of_wire {raw} {plan : MixedBlockProjection.Plan}
    (wire : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ plan.view ⟨raw, raw.size, raw.size⟩)
    (framed : plan.Framed) (nonempty : plan.view.transactions ≠ []) (size : raw.size ≤ maxBlockBytes) :
    MixedBlockCommitments.ConstructionDomain ⟨raw, 0, raw.size⟩ := by
  obtain ⟨afterHeader, header, counted, _⟩ := wire.2.2.2
  have room := countedSpec_minimum_le_remaining Zcash.Transaction.Supported.elementMinimum counted
  have limit : afterHeader.limit = raw.size := header.consumes.limit_eq
  have bound : plan.view.transactions.length * 10 ≤ raw.size := by
    change plan.view.transactions.length * 10 ≤ afterHeader.limit - afterHeader.position at room
    omega
  refine ⟨plan, wire, framed, List.length_pos_iff.mpr nonempty, ?_⟩
  unfold maxBlockBytes at size
  unfold MixedBlockCommitments.maxPaddedLeaves
  omega

/-- Derive the exact whole-block framing and padded-tree domain from source
    preparation. No additional operational leaf assumption is required. -/
theorem prepared_constructionDomain {sha blake state raw time scope}
    (source : MixedBlockValidation.PreparedSource sha blake state ⟨raw, 0, raw.size⟩ time scope) :
    MixedBlockCommitments.ConstructionDomain ⟨raw, 0, raw.size⟩ := by
  obtain ⟨plan, txs, wire, framed, _, assembled⟩ := source.commitments.projection
  have nonempty : plan.view.transactions ≠ [] := by
    intro empty
    have lengths := source.commitments.projection.occurrence_lengths
    rw [assembled] at lengths
    change plan.view.transactions.length = txs.length at lengths
    have noTransactions : txs = [] := by simpa [empty, eq_comm] using lengths
    have shape := source.admission.shape.2.1
    rw [assembled] at shape
    exact shape noTransactions
  have size := source.admission.shape.1
  rw [assembled] at size
  change (BlockProjection.originalBlockBytes plan.view).size ≤ maxBlockBytes at size
  rw [BlockProjection.originalBlockBytes_eq wire] at size
  simpa using constructionDomain_of_wire wire framed nonempty (by simpa using size)

/-- Supported deployments select a fixed-capacity verifier; neither the
    serialized solution length nor a caller-set budget selects its parameters. -/
theorem selected_of_deployment {profile : Zcash.Network.Historical.Profile}
    (deployment : Zcash.Network.Historical.validDeployment profile = true) :
    ∃ p, ConcreteEquihash.selected profile = some p ∧ p.count ≤ 512 ∧ p.solutionBytes ≤ 1344 := by
  simp only [Zcash.Network.Historical.validDeployment, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at deployment
  have params :
      (profile.consensus.pow.equihashN = 48 ∧ profile.consensus.pow.equihashK = 5) ∨
      (profile.consensus.pow.equihashN = 200 ∧ profile.consensus.pow.equihashK = 9) := by tauto
  rcases params with small | large
  · exact ⟨.n48k5, (Zcash.Primitives.Equihash.Profile.select_iff _ _ _).mpr small, by decide, by decide⟩
  · exact ⟨.n200k9, (Zcash.Primitives.Equihash.Profile.select_iff _ _ _).mpr large, by decide, by decide⟩

private theorem foldl_count_eq_sum {α : Type} (f : α → Nat) (xs : List α) (initial : Nat) :
    xs.foldl (fun n x => n + f x) initial = initial + (xs.map f).sum := by
  induction xs generalizing initial with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem indexed_project {α β γ : Type} (xs : List α) (f : Nat → α → β) (g : β → γ)
    (value : α → γ) (same : ∀ i x, g (f i x) = value x) :
    (xs.mapIdx f).map g = xs.map value := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapIdx_cons, List.map_cons, same]
    rw [ih _ (fun i a => same (i + 1) a)]

private theorem transactionLegacy_eq (raw : ByteArray) (i : Nat) (view : Zcash.Transaction.Supported.View)
    (previous : List Output) :
    (Sigops.transaction raw i view previous).legacy = transactionLegacy raw view := by
  unfold transactionLegacy Sigops.TransactionCount.legacy Sigops.transaction
  simp only [foldl_count_eq_sum, Nat.zero_add, List.map_map, Function.comp_def]
  rw [indexed_project]
  intro j input
  rfl

/-- The leaf traversal computes exactly the existing legacy inventory, while
    avoiding a second P2SH scan or allocation of count rows for the header. -/
theorem legacyCount_eq_plan {view : Zcash.Block.Supported.View} {contexts plan}
    (built : Sigops.build view.cursor.bytes view.transactions contexts = some plan) :
    legacyCount view = plan.legacy := by
  unfold Sigops.build at built
  split at built <;> try contradiction
  rename_i length
  dsimp only at built
  split at built <;> try contradiction
  cases built
  unfold legacyCount Sigops.Plan.legacy
  simp only [foldl_count_eq_sum, Nat.zero_add]
  rw [indexed_project _ _ _ (fun p => transactionLegacy view.cursor.bytes p.1)
    (fun i p => transactionLegacy_eq _ i p.1 p.2)]
  have keys : (view.transactions.zip contexts).map Prod.fst = view.transactions :=
    List.map_fst_zip (by omega)
  simpa only [List.map_map, Function.comp_def] using
    (congrArg (fun views => (views.map (transactionLegacy view.cursor.bytes)).sum) keys).symm

theorem Source.sigops_readback {scope job w plan} (source : Source scope job w)
    (built : Sigops.fromOriginal scope.commitments.projection scope.prepared = some plan) :
    w.receipt.sigops = plan.legacy :=
  source.observation.legacy.trans (legacyCount_eq_plan built)

/-- Normal successful completion adds one header legacy count and exactly
    the ordered additional Script counts. All other slots contribute zero. -/
theorem Source.blockSigops {scope job w plan rest completion} (source : Source scope job w)
    (built : Sigops.fromOriginal scope.commitments.projection scope.prepared = some plan)
    (scriptRows : Sigops.ReplyRows plan.transactions rest)
    (completed : SourceReceiptCompletion scope.prepared scope.prepared.jobs (w.receipt :: rest) 0 completion) :
    completion.sigops = plan.total ∧
      (completion.sigops ≤ maxBlockSigops ↔ plan.total ≤ maxBlockSigops) := by
  have headerKind : w.receipt.job.kind = .header :=
    congrArg Job.kind (source.job_eq.trans source.bound.1)
  have agreement : Sigops.Replies plan (w.receipt :: rest) :=
    ⟨_, _, rfl, headerKind, source.sigops_readback built, scriptRows⟩
  have total : completion.sigops = plan.total := by
    rw [(Sigops.receipt_fold completed).1, Nat.zero_add, agreement.sum]
  exact ⟨total, total ▸ Iff.rfl⟩

/-- Canonical preparation supplies the original first job and root equality.
    Only the independently valid proof-of-work solution, target filter and
    nonmutation facts are needed to invoke the local producer. -/
theorem InputSource.of_prepared {sha blake state raw time scope}
    (prepared : MixedBlockValidation.PreparedSource sha blake state ⟨raw, 0, raw.size⟩ time scope)
    (solution : ViewSolution state.profile scope.commitments.projection.view.header)
    (target : ∃ t, TargetSource state.profile.consensus.pow.powLimit
      scope.commitments.projection.block.nBits scope.commitments.projection.block.hash t)
    (unmutated : scope.commitments.transactionTree.mutated = false) : InputSource scope (expected scope) := by
  refine ⟨⟨rfl, ?_⟩, ?_, ?_, ?_, unmutated⟩
  · rw [prepared.binding.2.2.2]
    rfl
  · simpa only [prepared.binding.1] using solution
  · simpa only [prepared.binding.1, prepared.binding.2.1] using target
  · simpa only [prepared.binding.2.1] using prepared.transactionRoot

end Zcash.Validation.Historical.LocalHeader
