module

public import Zcash.Chain.Historical.Ironwood.LocalRetained
public import Zcash.Runtime.Historical.BranchStagedIO
public import Zcash.Runtime.Historical.BranchSelectionIO

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood Zcash.Primitives Zcash.Primitives.Historical
open BranchStagedIO

/-- Laws of the two per-call exchange bundles actually obtained by the
configured branch worker. `realize` is the same backend extension supplied
by the actor (for example local Pedersen or Equihash); it is not a checker
or a source of successful steps. Providers may refuse a request. -/
structure LocalIOExchanges (p : Interpreters) (providers : Providers)
    (realize : Backend Transport → Backend Transport) (mode : ProofMode := .localOnly) : Prop where
  checksAction : mode ≠ .native
  resources : ∀ (input : Input) plan,
    MixedBlockCommitments.Staged.preflight ⟨input.raw, 0, input.raw.size⟩ = .ok plan →
      MixedBlockCommitments.Staged.ResourceBound plan
  preparation : ∀ b, Returned (backend providers mode) b →
    ShaReplies p.sha (realize b).sha ∧ BlakeReplies p.blake (realize b).blake
  completion : ∀ b, Returned (backend providers mode) b → ∀ scope receipts e,
    Returns ((realize b).authorize scope receipts) e →
      BlakeReplies p.blake e.blake ∧ HistoryReplies p.blake e.history ∧
      NoteReplies p.sinsemilla e.note ∧ SaplingReplies p.pedersen e.sapling

/-- Issuance evidence supplied by the caller's provider boundary. An accepted
receipt schedule binds positions and shapes, but does not authenticate origin.
Use the actual recorded edge (including its parent and issuance), not a receipt
label or an earlier contender's edge. -/
abbrev ReplyAuthentication := Edge → Nat → Job → Receipt → Prop

/-- Only associated rows of the successful shape are eligible for the native
meaning contract. The two lookups have the same ordinal. -/
def LocalIORow (mode : ProofMode) (keys : Option SaplingGroth16.Keys) (edge : Edge)
    (i : Nat) (job : Job) (receipt : Receipt) : Prop :=
  ((mode.receiptMode keys.isSome).jobs edge.result.checked.scope)[i]? = some job ∧
    edge.result.receipts[i]? = some receipt ∧
    SourceReceiptShape edge.result.prepared job receipt

def AuthenticatedLocalReplies (authenticate : ReplyAuthentication) (mode : ProofMode)
    (keys : Option SaplingGroth16.Keys) (edge : Edge) : Prop :=
  ∀ i job receipt, LocalIORow mode keys edge i job receipt → authenticate edge i job receipt

/-- Native meaning of authenticated, successfully shaped rows of this exact
completion or replayed edge. Proof-only mode retains native signatures;
full-local mode omits both native authorization roles at covered sites. -/
def LocalIOResidual (primitives : HistoricalPrimitives) (authenticate : ReplyAuthentication) (mode : ProofMode)
    (keys : Option SaplingGroth16.Keys) (edge : Edge) : Prop :=
  ∀ i job receipt, LocalIORow mode keys edge i job receipt → authenticate edge i job receipt →
    SourceNativeJob primitives
      (nextNativeContext edge.source.raw edge.before edge.result.commitments.projection.block edge.result.prepared.era)
      job receipt

def LocalIONativeMeanings (primitives : HistoricalPrimitives) (mode : ProofMode)
    (keys : Option SaplingGroth16.Keys) (edge : Edge) : Prop :=
  ExactNativeMeanings primitives
    (nextNativeContext edge.source.raw edge.before edge.result.commitments.projection.block edge.result.prepared.era)
    edge.result.prepared ((mode.receiptMode keys.isSome).jobs edge.result.checked.scope) edge.result.receipts

theorem preparation_resources {sha blake j before cursor time scope}
    (bound : ∀ plan, MixedBlockCommitments.Staged.preflight cursor = .ok plan →
      MixedBlockCommitments.Staged.ResourceBound plan)
    (ready : MixedBlockValidation.prepareExactM (m := Id) sha blake j before cursor time = .ok scope) :
    ∃ plan, MixedBlockProjection.planExact cursor = .ok plan ∧
      MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () ∧
      MixedBlockCommitments.Staged.ResourceBound plan := by
  open MixedBlockCommitments.Staged in
  cases checked : preflight cursor with
  | error e =>
    unfold MixedBlockValidation.prepareExactM at ready
    split at ready
    · cases ready
    · simp [decodeExactM, checked] at ready
  | ok plan =>
    have within := bound plan checked
    unfold preflight at checked
    cases planned : MixedBlockProjection.planExact cursor with
    | error => simp [planned, Except.mapError, bind, Except.bind] at checked
    | ok plan' =>
      cases count : MixedBlockCommitments.checkCount plan'.view.transactions.length with
      | error => simp [planned, count, Except.mapError, bind, Except.bind] at checked
      | ok u =>
        cases u
        cases bounded : checkResources plan' with
        | error => simp [planned, count, bounded, Except.mapError, bind, Except.bind] at checked
        | ok u =>
          cases u
          have eq : plan' = plan := by
            simpa [planned, count, bounded, Except.mapError, bind, Except.bind, pure, Except.pure] using checked
          subst plan
          exact ⟨plan', rfl, count, within⟩

theorem noteIdealTruth (tree) : NoteTreeStaged.Truthful tree (NoteTreeStaged.idealExchange tree) := by
  intro q replies ran r mem _
  cases Except.ok.inj ran
  have same := List.mem_singleton.mp mem
  cases same
  rfl

theorem saplingIdealTruth (tree) : SaplingTreeStaged.Truthful tree (SaplingTreeStaged.idealExchange tree) := by
  intro q replies ran r mem _
  cases Except.ok.inj ran
  have same := List.mem_singleton.mp mem
  cases same
  rfl

private theorem exactMeanings {primitives context prepared jobs receipts}
    (shapes : ExactNativeReceiptShapes prepared jobs receipts)
    (provider : ∀ (i : Nat) job receipt, jobs[i]? = some job → receipts[i]? = some receipt →
      SourceReceiptShape prepared job receipt → SourceNativeJob primitives context job receipt) :
    ExactNativeMeanings primitives context prepared jobs receipts := by
  induction jobs generalizing receipts with
  | nil => cases receipts <;> simp_all [ExactNativeReceiptShapes, ExactNativeMeanings]
  | cons j js ih =>
    cases receipts with
    | nil => cases shapes
    | cons r rs =>
      exact ⟨shapes.1, provider 0 j r rfl rfl shapes.1,
        ih shapes.2 fun i j r jm rm good => provider (i+1) j r jm rm good⟩

/-- Read the actual worker return, both inventories and the installed state in
the selected Action-checking mode. Native meanings are optional and require issuance
evidence for the successfully shaped rows of this exact return. -/
theorem attemptWithLocalAction_completed {p providers realize sprout mode check limit c x} {ok : Checked c x}
    (laws : LocalIOExchanges p providers realize mode)
    (ran : Returned (attemptWith providers limit realize sprout (some ⟨mode, check⟩) c x) (.ok ok)) :
    ∃ (out : Finished check) (same : out.result = ok.result),
      ok.localAuthorization = same ▸ out.sapling ∧
      ok.localAction = same ▸ out.action.map (⟨check, ·⟩) ∧
      out.Completed mode providers.localSapling p.sha p.blake p.sinsemilla p.pedersen
        c.active.state ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt ∧
      ∀ primitives authenticate,
        AuthenticatedLocalReplies authenticate mode providers.localSapling (recorded ok) →
        LocalIOResidual primitives authenticate mode providers.localSapling (recorded ok) →
        LocalIONativeMeanings primitives mode providers.localSapling (recorded ok) := by
  obtain ⟨b,issued,checked⟩ := attemptWith_local_returned ran
  obtain ⟨scope,e,sprout,_,out,ready,_,_,authorized,_,finished,_,same,sapling,action⟩ :=
    validateLocalProofsM_returned checked
  obtain ⟨sha,blake⟩ := laws.preparation b issued
  obtain ⟨hash,history,note,tree⟩ := laws.completion b issued scope x.receipts e authorized
  have prepared := BranchStagedIO.prepare blake sha (realize b).job c.active.state
    ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt scope ready
  obtain ⟨_,planned,count,bound⟩ := preparation_resources (laws.resources x.source) prepared
  have staged := finishLocalProofs hash history note tree check mode providers.localSapling
    (realize b).job e.noteJob scope e.receipts sprout out finished
  have historyTruth : ∀ call q r, historyExchange p.blake call q = .ok r → Blake2b256.Batch.Truthful p.blake [q] r := by
    intro call q r eq
    cases Except.ok.inj eq
    exact Blake2b256.Batch.ideal_truthful _ _
  have pureDone := finishLocalProofsM_success_truthful (Blake2b256.Batch.ideal p.blake)
    (Blake2b256.Batch.ideal_truthful _) (historyExchange p.blake) historyTruth _ (noteIdealTruth p.sinsemilla)
    _ (saplingIdealTruth p.pedersen) staged
  have completed := finishLocalProofs_completed
    (MixedBlockValidation.prepareExactM_success_source p.sha p.blake _ _ (Sha256.Batch.ideal_truthful _)
      (Blake2b256.Batch.ideal_truthful _) (realize b).job c.active.state planned count bound x.source.receivedAt scope prepared)
    (MixedBlockValidation.prepareExactM_success_preparation prepared) pureDone
  refine ⟨out,same,sapling,action,completed,?_⟩
  intro primitives authenticate issuedRows residual
  have shapes : ExactNativeReceiptShapes ok.result.prepared
      ((mode.receiptMode providers.localSapling.isSome).jobs ok.result.checked.scope) ok.result.receipts := by
    simpa only [same] using completed.source.residual
  exact exactMeanings shapes fun i job receipt j r shape =>
    let row : LocalIORow mode providers.localSapling (recorded ok) i job receipt := ⟨j,r,shape⟩
    residual i job receipt row (issuedRows i job receipt row)

theorem attemptWithLocalAction_observed {p providers realize sprout mode check limit c x} {ok : Checked c x}
    (laws : LocalIOExchanges p providers realize mode)
    (ran : Returned (attemptWith providers limit realize sprout (some ⟨mode, check⟩) c x) (.ok ok)) :
    LocalProofObserved p check mode providers.localSapling (recorded ok) := by
  obtain ⟨out,same,_,_,completed,_⟩ := attemptWithLocalAction_completed laws ran
  exact ⟨out,same,completed⟩

end Zcash.Runtime.Historical.BranchProbe
