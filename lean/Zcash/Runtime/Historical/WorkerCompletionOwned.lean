module

public import Zcash.Runtime.Historical.WorkerCompletionSource
public import Zcash.Runtime.Historical.WorkerCompletionOwnedScript
public import Zcash.Runtime.Historical.WorkerCompletionOwnedCommitment
public import Zcash.Validation.Historical.LocalStateSigops

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

open Zcash.Chain.Historical.Branch (Interpreters)
open Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open Zcash.Primitives Zcash.Primitives.Historical
open MixedBlockValidation (PreparedSource HeaderChecked HeaderSource Accepted SourceWith SproutReady)

/-- Independent facts not replaced by the verdict adapter. These describe
original state equations, commitments and authorization, never the success
of the staged finisher. The complete header, ordered receipt fold and
Script replay are supplied separately by the selected producers. -/
structure WovenRules (p : Interpreters) (plan : Plan) (rows : List Receipt) (header : HeaderChecked)
    (sprout : Option (SproutReady plan.scope)) (fold completion : Completion) (after : State) : Prop where
  preparedFold : SourcePreparedFold plan.scope.prepared.before plan.scope.prepared.block plan.scope.prepared
  rules : SourceCompletionRules plan.scope.prepared completion after
  ironwoodRecovery : ∃ prim, Ironwood.Source prim plan.scope rows completion.ironwoodRecovered
  saplingRecovery : Sapling.Source plan.scope rows completion.recovered
  note : NoteSource p plan.scope.prepared plan.scope.commitments.projection fold
  sapling : SaplingSource p plan.scope.prepared plan.scope.commitments.projection fold
  sproutAgreement : SproutAgreement sprout fold completion
  authorization : AuthorizationSource p.blake plan.authorization plan.scope rows
  joinSplit : JoinSplitSource p plan.scope rows
  history : HistorySource p.blake plan.scope ⟨header, rows, completion, after⟩

private theorem SproutAgreement.fields {plan : Plan} {sprout : Option (SproutReady plan.scope)} {fold completion}
    (h : SproutAgreement sprout fold completion) :
    completion = { fold with sprout := completion.sprout, trace := completion.trace } := by
  cases sprout with
  | none =>
    change completion = fold at h
    subst completion
    cases fold
    rfl
  | some ready =>
    obtain ⟨_, _, same⟩ := h
    rw [same]

/-- Header/Script/commitment/local recovery coverage is realized by the
actual packet. Only the exact remaining shapes, clean residual Script
fields, and zero residual sigops are needed for its verdict composition.
Other consensus equations remain explicit and govern the proposed state. -/
theorem ofProduced {p : Interpreters} {plan : Plan} {out : Produced plan} {packet : Materialized plan}
    {before cursor time residual sprout after sigops}
    (hash : p.blake = Blake2b256.hash)
    (prepared : PreparedSource p.sha p.blake before cursor time plan.scope)
    (verdicts : plan.mode.verdicts = true)
    (produced : plan.produce = .ok out) (woven : plan.materialize out residual = .ok packet)
    (exact : ExactNativeReceiptShapes plan.scope.prepared plan.residualJobs residual)
    (originalCounts : Sigops.fromOriginal plan.scope.commitments.projection plan.scope.prepared = some sigops)
    (clean : ∀ row ∈ residual, row.scriptExecution = none) (zero : ∀ row ∈ residual, row.sigops = 0)
    (other : ∀ (header : HeaderChecked) (fold : Completion), header.scope = plan.scope → HeaderSource p.blake header →
      SourceReceiptCompletion plan.scope.prepared plan.jobs packet.receipts 0 fold →
      ∃ completion, WovenRules p plan packet.receipts header sprout fold completion after) :
    ScriptLocal.combined.check packet.receipts = true ∧
      ∃ result, Source p plan.authorization plan.scope packet.receipts sprout result ∧ result.after = after := by
  obtain ⟨aligned, shapes⟩ := plan.materialize_source_shapes prepared produced woven exact
  obtain ⟨fold, folded⟩ := plan.complete_of_shapes shapes
  have semanticFold := completeReceipts_success_source_completion _ _ _ _ _ folded
  have concrete := hash ▸ prepared
  obtain ⟨header, sameScope, sourceHeader, guard⟩ := materializedHeader verdicts concrete
    prepared.binding.2.2.2 produced aligned semanticFold
  have headerProof : HeaderSource p.blake header := hash.symm ▸ sourceHeader
  obtain ⟨completion, rules⟩ := other header fold sameScope headerProof semanticFold
  obtain ⟨scripts, profile⟩ := materializedScripts verdicts produced woven exact (Slot.Source.receipt_shape prepared) clean
  have agreement := rules.sproutAgreement.fields (plan := plan)
  have exactHeader : header.combined.all (fun value => completion.blockCommitment == some value) = true := by
    rw [agreement]
    exact guard
  have counted := plan.materialize_sigops prepared verdicts originalCounts produced aligned shapes zero
  let result : Accepted := ⟨header, packet.receipts, completion, after⟩
  refine ⟨profile, result, ?_, rfl⟩
  refine ⟨sameScope, rfl, ⟨before, cursor, time, ?_, headerProof, ?_, exactHeader, ?_⟩,
    rules.preparedFold, .owned originalCounts counted, rules.ironwoodRecovery, rules.saplingRecovery,
    ?_, rules.authorization, .produced (hash.symm ▸ scripts), rules.joinSplit, rules.history⟩
  · exact sameScope.symm ▸ prepared
  · exact ⟨fold, by simpa only [Accepted.prepared, result, sameScope, Plan.jobs] using semanticFold, agreement⟩
  · simpa only [Accepted.prepared, result, sameScope] using rules.rules
  · intro native nativeFold
    have same := Except.ok.inj (nativeFold.finishFacts.1.symm.trans folded)
    subst native
    exact ⟨rules.note, rules.sapling, rules.sproutAgreement⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion
