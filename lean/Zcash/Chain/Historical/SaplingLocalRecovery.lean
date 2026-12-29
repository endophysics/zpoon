module

public import Zcash.Chain.Historical.RecoveryKeys
public import Zcash.Chain.Historical.SaplingLocalRetained

@[expose] public section

namespace Zcash.Validation.Historical.RecoveryKeys

open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Chain.Historical.SaplingHistory
open Zcash.Pools.Sapling
open SaplingGroth16 (LocalAccepted LocalCompletion LocalSource LocalStep)
open SaplingAuthorization (componentOf)
open MixedBlockValidation (Accepted PreparedSource)

/-- The selected job's context uses the actual input, parent, era, and parsed block.
    `SourceNativeJobBinding` is an association, not a provider truth premise. -/
def LocalRecoveryContext (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (before : State) (raw : ByteArray) (time : Nat) (result : Accepted) (r : Receipt) : Prop :=
  PreparedSource sha hash before ⟨raw, 0, raw.size⟩ time result.checked.scope ∧
  SourceNativeJobBinding (nextNativeContext raw before result.commitments.projection.block result.prepared.era) r.job ∧
  r.job.kind = .coinbaseRecovery ∧ r.job.txIndex = 0 ∧
  SourceCompletionRules result.prepared result.completion result.after

private theorem sourceContext {sha hash before raw time keys} {accepted : LocalAccepted keys} {r : Receipt}
    (source : LocalSource sha hash before ⟨raw, 0, raw.size⟩ time accepted)
    (bound : r.job = SaplingRecovery.expected accepted.result.prepared) :
    LocalRecoveryContext sha hash before raw time accepted.result r := by
  have binding := source.preparation.binding
  refine ⟨source.preparation, ?_, ?_, ?_, source.transition⟩
  · have sameBlock : accepted.result.prepared.block = accepted.result.commitments.projection.block := binding.2.1
    rw [bound, ← binding.1, ← sameBlock]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [bound]; rfl
  · rw [bound]; rfl

private theorem exactShapes {prepared : Prepared} {jobs receipts sigops completion}
    (fold : SourceReceiptCompletion prepared jobs receipts sigops completion) :
    ExactNativeReceiptShapes prepared jobs receipts := by
  induction jobs generalizing receipts sigops completion with
  | nil => cases receipts with | nil => trivial | cons => exact fold.elim
  | cons _ jobs ih =>
    cases receipts with
    | nil => exact fold.elim
    | cons _ receipts =>
      obtain ⟨shape, _, recursive, _⟩ := fold
      exact ⟨shape, ih recursive⟩

private theorem residualShapes {hash result} (source : LocalCompletion hash result) :
    ExactNativeReceiptShapes result.prepared
      ((.localOnly : MixedBlockValidation.ReceiptMode).jobs result.checked.scope) result.receipts := by
  obtain ⟨_, folded, _⟩ := source.residual
  exact exactShapes folded

private theorem zero_eq_head (xs : List α) : xs[0]? = xs.head? := by cases xs <;> rfl

/-- Recover the modern head on the locally installed edge. Key/Pedersen and
    hash operations are checked concretely; `Covers` is confined to the two
    decryption sites on each actual recovery transcript. -/
theorem saplingSelectedLocal {sha hash before raw time keys} {accepted : LocalAccepted keys} {v r profile}
    {p : SaplingPrimitives}
    (source : LocalSource sha hash before ⟨raw, 0, raw.size⟩ time accepted) (parent : StateInvariant before)
    (checked : check accepted.result.checked.scope accepted.result.receipts profile .localOnly = .ok ())
    (selected : SaplingRecovery.selected accepted.result.commitments.projection = some v)
    (nonempty : (componentOf v).outputs ≠ []) (response : SaplingRecovery.responses accepted.result.receipts = [r])
    (covered : ∀ t ∈ r.saplingRecovery, Recovery.Covers profile.sapling p t.calls) :
    SaplingRecovery.AcceptedBundle (Recovery.keyPrimitives p) raw accepted.result v r .localOnly ∧
    SaplingEntries p v accepted.result.prepared.block.rawSha256 0 (componentOf v).outputs
      r.saplingRecovery accepted.result.completion.recovered profile.sapling ∧
    LocalRecoveryContext sha hash before raw time accepted.result r := by
  let result := accepted.result
  have shapes := residualShapes source.toLocalCompletion
  obtain ⟨enabled, version, branch, scheduled, boundJob, success, summary, inventory, replay, entries⟩ :=
    saplingSelectedRows (checkedPools shapes checked).1 source.saplingRecovery selected nonempty response covered
  have head := SaplingRecovery.selected_iff.mp selected
  have prep := source.preparation
  obtain ⟨tx, ordinary, txs, shape, _⟩ := prep.admission.coinbase
  have indexed : result.commitments.projection.view.transactions[0]? = some v.supported := (zero_eq_head _).trans head
  have txs' : result.commitments.projection.block.transactions = tx :: ordinary := txs
  have atTx : result.commitments.projection.block.transactions[0]? = some tx := by rw [txs']; rfl
  have readback := (transactionReadback prep.commitments.projection atTx indexed).2
  have actual : tx.saplingCommitments = (componentOf v).outputs.map (·.cmu) := by
    cases v <;> simpa [sourceCommitments, SaplingTreeOccurrences.outputs, componentOf,
      ActionAuthorization.TxView.supported, List.map_map, Function.comp_def] using readback
  have hasBundle : semanticHasSaplingBundle tx = true := by simp [semanticHasSaplingBundle, actual, nonempty]
  have sameBlock : result.prepared.block = result.commitments.projection.block := prep.binding.2.1
  have preparedAt : result.prepared.block.transactions[0]? = some tx := by rw [sameBlock]; exact atTx
  obtain ⟨_, _, txBranch, _⟩ := prepareBlock_success_transactions _ _ _ _ source.prepareBlock tx (List.mem_of_getElem? preparedAt)
  have fold := (prepareBlock_success_foldInvariant _ _ _ _ parent source.prepareBlock).1
  obtain ⟨owner, original, same, index, _, within, _⟩ := SaplingAuthorization.original_of_prepared
    prep.commitments.projection prep.binding fold atTx indexed txBranch hasBundle
  obtain ⟨_, _, _, _, _, _, money, ⟨cb, cbHead, funding⟩, _⟩ := source.transition
  have preparedHead : result.prepared.block.transactions.head? = some tx := (zero_eq_head _).symm.trans preparedAt
  have sameTx : cb = tx := Option.some.inj (cbHead.symm.trans preparedHead)
  subst cb
  exact ⟨⟨head, same ▸ original.bytes, ⟨owner, original, same, index, within⟩, enabled, version, branch,
    scheduled, response, SaplingRecovery.position shapes scheduled response, boundJob, success, summary,
    inventory, replay, money, tx, preparedHead, shape, funding⟩, entries, sourceContext source boundJob⟩

set_option maxHeartbeats 600000 in
/-- Installed local Sapling recovery in the keys profile. No local or native
    Sapling authorization meaning is assumed beyond the checked local edge. -/
theorem saplingInstalledLocal {sha hash pedersen before raw time keys} {accepted : LocalAccepted keys} {v r}
    {p : SaplingPrimitives}
    (step : LocalStep sha hash pedersen before raw time accepted) (parent : StateInvariant before)
    (checked : check accepted.result.checked.scope accepted.result.receipts {} .localOnly = .ok ())
    (selected : SaplingRecovery.selected accepted.result.commitments.projection = some v)
    (nonempty : (componentOf v).outputs ≠ []) (response : SaplingRecovery.responses accepted.result.receipts = [r])
    (residual : ∀ t ∈ r.saplingRecovery, Recovery.KeyResidual p.aead t.calls) :
    SaplingRecovery.AcceptedBundle (Recovery.keyPrimitives p) raw accepted.result v r .localOnly ∧
    SaplingEntries p v accepted.result.prepared.block.rawSha256 0 (componentOf v).outputs
      r.saplingRecovery accepted.result.completion.recovered ∧
    LocalRecoveryContext sha hash before raw time accepted.result r := by
  exact saplingSelectedLocal (p := p) (profile := {}) step.source parent checked selected nonempty response fun t h =>
    Recovery.KeyResidual.covers (p := p) (residual t h)

private theorem recoveredFrom {prepared : Prepared} {jobs receipts sigops completion}
    (fold : SourceReceiptCompletion prepared jobs receipts sigops completion) :
    completion.recovered = ((SaplingRecovery.responses receipts).head?.map (·.recoveredOutputs)).getD [] := by
  induction jobs generalizing receipts sigops completion with
  | nil => cases receipts with | nil => cases fold; rfl | cons => exact fold.elim
  | cons job jobs ih =>
    cases receipts with
    | nil => exact fold.elim
    | cons r rs =>
      obtain ⟨shape, tail, recursive, changed⟩ := fold
      have head := shape.1.1
      have rest := ih recursive
      simp only [SaplingRecovery.responses, List.filter_cons, head]
      cases kind : job.kind <;> rw [kind] at changed <;> first
        | exact congrArg Completion.recovered changed
        | exact (congrArg Completion.recovered changed).trans rest
        | obtain ⟨_, _, _, _, value⟩ := changed
          exact (congrArg Completion.recovered value).trans rest
        | obtain ⟨_, _, value⟩ := changed
          exact (congrArg Completion.recovered value).trans rest

/-- The V4 replay interface has no concrete transcript. Adopt just its one
    native recovery result at transaction zero, never native authorization.
    The schedule premise selects the supported recovery-bearing case. -/
theorem saplingV4InstalledLocal {sha hash before raw time keys} {accepted : LocalAccepted keys} {view r}
    (source : LocalSource sha hash before ⟨raw, 0, raw.size⟩ time accepted)
    (head : accepted.result.commitments.projection.view.transactions.head? = some (.v4 view))
    (scheduled : SaplingRecovery.jobs accepted.result.prepared = [SaplingRecovery.expected accepted.result.prepared])
    (responses : SaplingRecovery.responses accepted.result.receipts = [r])
    (native : NativeBlockContext → Nat → Option (List RecoveredOutput))
    (answer : native (nextNativeContext raw before accepted.result.commitments.projection.block
      accepted.result.prepared.era) 0 = some r.recoveredOutputs) :
    (∃ i j, SaplingRecovery.ReceiptPosition .localOnly accepted.result r i j) ∧
    LocalRecoveryContext sha hash before raw time accepted.result r ∧
    Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next ∧ view.bytes = raw ∧
    (∀ t ∈ accepted.result.receipts, t.saplingRecovery = []) ∧
    accepted.result.completion.recovered.length = view.saplingOutputs.length ∧
    SourceRecoveredIndices 0 accepted.result.completion.recovered ∧
    native (nextNativeContext raw before accepted.result.commitments.projection.block accepted.result.prepared.era) 0 =
      some accepted.result.completion.recovered := by
  let result := accepted.result
  have mem : r ∈ SaplingRecovery.responses result.receipts := by rw [responses]; simp
  obtain ⟨inReceipts, recovery⟩ := List.mem_filter.mp mem
  have residual : r.job ∈ MixedBlockValidation.residualJobs result.checked.scope :=
    source.toLocalCompletion.receiptJobs ▸ List.mem_map_of_mem inReceipts
  have plan : r.job ∈ SaplingRecovery.jobs result.prepared :=
    List.mem_filter.mpr ⟨(Prepared.mem_residualSaplingJobs.mp residual).1, recovery⟩
  rw [scheduled] at plan
  have bound : r.job = SaplingRecovery.expected result.prepared := by simpa using plan
  have chosen : SaplingRecovery.selected accepted.result.commitments.projection = none := by
    simp [SaplingRecovery.selected, head]
  have framed : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ result.commitments.projection.view
      ⟨raw, raw.size, raw.size⟩ := by
    obtain ⟨_, _, wire, _, _, assembled⟩ := source.preparation.commitments.projection
    exact congrArg MixedBlockProjection.Projection.view assembled ▸ wire
  have indexed : result.commitments.projection.view.transactions[0]? = some (.v4 view) := (zero_eq_head _).trans head
  obtain ⟨wire, bytes, _⟩ := framed.transaction_at indexed
  obtain ⟨_, folded, installed⟩ := source.residual
  have recovered : result.completion.recovered = r.recoveredOutputs := by
    have eq := installed.recovered_eq.trans (recoveredFrom folded)
    rw [responses] at eq
    exact eq
  have actualSchedule : SaplingRecovery.jobs result.prepared = [r.job] :=
    scheduled.trans (congrArg (fun j => [j]) bound.symm)
  obtain ⟨i, j, position⟩ := SaplingRecovery.position (mode := .localOnly) (exactShapes folded) actualSchedule responses
  have context := sourceContext source bound
  have contract := position.2.2.2.1.2.2
  rw [context.2.2.1] at contract
  obtain ⟨_, _, _, _, _, _, _, _, _, tx, atTx, count, indices, _⟩ := contract
  have sameBlock : result.prepared.block = result.commitments.projection.block := source.preparation.binding.2.1
  rw [context.2.2.2.1, sameBlock] at atTx
  have commitments := (transactionReadback source.preparation.commitments.projection atTx indexed).2
  have extent : tx.saplingCommitments.length = view.saplingOutputs.length := by
    rw [commitments]
    simp [sourceCommitments, SaplingTreeOccurrences.outputs]
  exact ⟨⟨i, j, position⟩, context, wire, bytes, (SaplingRecovery.legacy chosen).mp source.saplingRecovery,
    (congrArg List.length recovered).trans (count.trans extent), recovered.symm ▸ indices,
    answer.trans (congrArg some recovered.symm)⟩

end Zcash.Validation.Historical.RecoveryKeys

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Validation.Historical.RecoveryKeys
open Zcash.Primitives.Historical Zcash.Pools.Sapling

/-- A retained local edge is read at its branch ordinal, never at the current
    tip or against a different accepted completion. The postflight check is
    explicitly the check for this edge's selected receipt inventory. -/
theorem RetainedLocal.saplingRecoveryAt {p keys path} {n : Nat} {edge : Edge} {v r} {recovery : SaplingPrimitives}
    (history : RetainedLocal p keys path) (atEdge : path.records.reverse[n]? = some edge)
    (checked : RecoveryKeys.check edge.result.checked.scope edge.result.receipts {} .localOnly = .ok ())
    (selected : SaplingRecovery.selected edge.result.commitments.projection = some v)
    (nonempty : (SaplingAuthorization.componentOf v).outputs ≠ [])
    (response : SaplingRecovery.responses edge.result.receipts = [r])
    (residual : ∀ t ∈ r.saplingRecovery, Recovery.KeyResidual recovery.aead t.calls) :
    (∃ common, Certified p common ∧ common.records.reverse[n]? = some edge) ∨
    (SaplingRecovery.AcceptedBundle (Recovery.keyPrimitives recovery) edge.source.raw edge.result v r .localOnly ∧
      LocalRecoveryContext p.sha p.blake edge.before edge.source.raw edge.source.receivedAt edge.result r) := by
  rcases history.atEdge atEdge with common | ⟨prior, observed⟩
  · exact .inl common
  · obtain ⟨accepted, same, step⟩ := observed.localStep
    rw [← same] at checked selected response ⊢
    obtain ⟨bundle, _, context⟩ := saplingInstalledLocal step prior.invariant checked selected nonempty response residual
    exact .inr ⟨bundle, context⟩

end Zcash.Chain.Historical.Branch
