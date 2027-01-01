module

public import Zcash.Validation.Historical.LocalStateCompletion
public import Zcash.Chain.Historical.SproutLocalJoinSplit
public import Zcash.Runtime.Historical.JoinSplitSignatures
import all Zcash.Runtime.Historical.JoinSplitSignatures
import all Zcash.Validation.Historical.LocalTrees
import all Zcash.Validation.Historical.LocalStateExec

@[expose] public section

namespace Zcash.Validation.Historical.LocalState

open Zcash.Primitives.Historical Zcash.Pools.Sprout.Statement
open Zcash.Runtime.Historical
open JoinSplitPlan (BoundReceipt AuthorizationCall Ed25519Adapter Ed25519Deployment LocalSignatureMode)

/-- The state-stage schedule still has the row synthesized by standalone
signature normalization. Only this further, ordered subsequence is external. -/
def Plan.wireJobs (p : Plan) (signatureMode : Option LocalSignatureMode) : List Job :=
  JoinSplitSignatures.wireJobs signatureMode p.residualJobs

theorem Plan.wire_sublist (p : Plan) (signatureMode : Option LocalSignatureMode) :
    (p.wireJobs signatureMode).Sublist p.residualJobs := by
  cases signatureMode with
  | none => exact List.Sublist.refl _
  | some mode =>
    cases mode with
    | standalone => exact List.filter_sublist
    | compare => exact List.Sublist.refl _

/-- Standalone signature selection only removes more residual work; it never
reintroduces a state-owned verdict at the actual external boundary. -/
theorem Plan.wire_no_verdicts {p : Plan} {signatureMode : Option LocalSignatureMode}
    (selected : p.mode.verdicts = true) {job : Job} (listed : job ∈ p.wireJobs signatureMode) :
    job.kind ≠ .header ∧ job.kind ≠ .scripts ∧ job.kind ≠ .historyAuthCommitment :=
  Plan.residual_no_verdicts selected ((p.wire_sublist signatureMode).subset listed)

theorem Plan.wire_no_orchardRecovery {p : Plan} {signatureMode : Option LocalSignatureMode}
    (selected : p.mode.orchardRecovery = true) {job : Job} (listed : job ∈ p.wireJobs signatureMode) :
    job.kind ≠ .orchardCoinbaseRecovery :=
  Plan.residual_no_orchardRecovery selected ((p.wire_sublist signatureMode).subset listed)

def Plan.WireMeanings (p : Plan) (signatureMode : Option LocalSignatureMode)
    (primitives : HistoricalPrimitives) (raw : ByteArray) (wire : List Receipt) : Prop :=
  ExactNativeMeanings primitives
    (nextNativeContext raw p.scope.prepared.before p.scope.prepared.block p.scope.prepared.era)
    p.scope.prepared (p.wireJobs signatureMode) wire

private abbrev external (job : Job) : Bool := job.kind != .joinSplitSignature

private theorem external_iff {job : Job} : external job = true ↔ job.kind ≠ .joinSplitSignature := by
  change (job.kind != .joinSplitSignature) = true ↔ job.kind ≠ .joinSplitSignature
  cases job.kind <;> decide

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError

private theorem bound_standalone_wire {prepared : Prepared} {deployment jobs calls supplied bound}
    (boundOK : JoinSplitPlan.bindReceipts prepared (.standalone deployment) jobs calls supplied = .ok bound) :
    (bound.map BoundReceipt.receipt).filter (external ∘ Receipt.job) = supplied := by
  induction jobs generalizing calls supplied bound with
  | nil =>
    cases calls <;> cases supplied <;> simp [JoinSplitPlan.bindReceipts] at boundOK
    cases boundOK
    rfl
  | cons job jobs ih =>
    by_cases signed : job.kind = .joinSplitSignature
    · cases calls with
      | nil => simp [JoinSplitPlan.bindReceipts, signed, throwThe, throw] at boundOK
      | cons call calls =>
        by_cases jobEq : call.job = job
        · by_cases revision : call.input.revision = JoinSplitPlan.signatureRevision prepared.era
          · cases tail : JoinSplitPlan.bindReceipts prepared (.standalone deployment) jobs calls supplied with
            | error err => simp [JoinSplitPlan.bindReceipts, signed, jobEq, revision, tail] at boundOK
            | ok boundTail =>
              simp [JoinSplitPlan.bindReceipts, signed, jobEq, revision, tail] at boundOK
              subst bound
              have dropped : external call.job = false :=
                Bool.eq_false_of_not_eq_true fun kept => (external_iff.mp kept) (jobEq ▸ signed)
              simpa only [List.map_cons, List.filter_cons, Function.comp_apply, BoundReceipt.receipt,
                AuthorizationCall.receipt, dropped, Bool.false_eq_true, ↓reduceIte] using ih tail
          · simp [JoinSplitPlan.bindReceipts, signed, jobEq, revision, throwThe, throw] at boundOK
        · simp [JoinSplitPlan.bindReceipts, signed, jobEq, throwThe, throw] at boundOK
    · cases supplied with
      | nil => simp [JoinSplitPlan.bindReceipts, signed, throwThe, throw] at boundOK
      | cons row rest =>
        by_cases attached : row.sproutSignature = none
        · cases success : successfulReceiptFor prepared job row with
          | true =>
            have sameJob : row.job = job := (successful_receipt_shape _ _ _ success).1.1
            have kept : external row.job = true := external_iff.mpr (by simpa only [sameJob] using signed)
            cases tail : JoinSplitPlan.bindReceipts prepared (.standalone deployment) jobs calls rest with
            | error err => simp [JoinSplitPlan.bindReceipts, signed, attached, success, tail] at boundOK
            | ok boundTail =>
              simp [JoinSplitPlan.bindReceipts, signed, attached, success, tail] at boundOK
              subst bound
              simp only [List.map_cons, List.filter_cons, BoundReceipt.receipt, Function.comp_apply,
                kept, ↓reduceIte, ih tail]
          | false =>
            by_cases stopped : (rest.isEmpty && failedReceiptFor job row) = true
            · have reached := stopped
              simp only [Bool.and_eq_true] at reached
              have failed := reached.2
              unfold failedReceiptFor at failed
              simp only [Bool.and_eq_true, decide_eq_true_eq] at failed
              have sameJob : row.job = job := failed.1.1
              have kept : external row.job = true := external_iff.mpr (by simpa only [sameJob] using signed)
              simp [JoinSplitPlan.bindReceipts, signed, attached, success, stopped] at boundOK
              subst bound
              have empty : rest = [] := List.isEmpty_iff.mp reached.1
              subst rest
              simp only [List.map_cons, List.map_nil, List.filter_cons, BoundReceipt.receipt, Function.comp_apply,
                kept, ↓reduceIte, List.filter_nil]
            · simp [JoinSplitPlan.bindReceipts, signed, attached, success, stopped, throwThe, throw] at boundOK
        · simp [JoinSplitPlan.bindReceipts, signed, attached, throwThe, throw] at boundOK

private theorem normalization_steps {p : Plan} {mode supplied normalized}
    (ran : MixedBlockValidation.localSignatureReceipts mode p.scope supplied p.residualJobs = .ok normalized) :
    ∃ calls bound, JoinSplitPlan.authorizations p.scope.prepared p.scope.commitments.projection = .ok calls ∧
      JoinSplitPlan.bindReceipts p.scope.prepared mode p.residualJobs calls supplied = .ok bound ∧
      bound.findSome? (BoundReceipt.signatureError Ed25519Adapter.verify mode.deployment p.scope.prepared.era) = none ∧
      normalized = bound.map BoundReceipt.receipt := by
  unfold MixedBlockValidation.localSignatureReceipts JoinSplitPlan.normalizeSignatures at ran
  cases calls : JoinSplitPlan.authorizations p.scope.prepared p.scope.commitments.projection with
  | error err => simp [calls] at ran
  | ok calls' =>
    cases bound : JoinSplitPlan.bindReceipts p.scope.prepared mode p.residualJobs calls' supplied with
    | error err => simp [calls, bound] at ran
    | ok slots =>
      cases checked : slots.findSome? (BoundReceipt.signatureError Ed25519Adapter.verify mode.deployment
          p.scope.prepared.era) with
      | some err => simp [calls, bound, checked, throwThe, throw] at ran
      | none =>
        simp [calls, bound, checked] at ran
        exact ⟨calls', slots, rfl, bound, checked, ran.symm⟩

/-- Standalone signature normalization retains exactly the supplied wire
rows in order when its synthesized signature rows are omitted. This also
holds when the original input stops at a terminal native refusal. -/
theorem Plan.standaloneWireRows {p : Plan} {deployment supplied normalized}
    (ran : MixedBlockValidation.localSignatureReceipts (.standalone deployment) p.scope supplied p.residualJobs =
      .ok normalized) : JoinSplitSignatures.replayReceipts (.standalone deployment) normalized = supplied := by
  obtain ⟨_, _, _, bound, _, rfl⟩ := normalization_steps ran
  exact bound_standalone_wire bound

private theorem normalized_signature {p : Plan} {mode supplied normalized}
    (ran : MixedBlockValidation.localSignatureReceipts mode p.scope supplied p.residualJobs = .ok normalized)
    {row : Receipt} (member : row ∈ normalized) {observation} (atRow : row.sproutSignature = some observation) :
    mode.deployment.supports p.scope.prepared.era = true ∧
      (mode.deployment.adapter p.scope.prepared.era).Valid Ed25519.concreteSha512
        ⟨JoinSplitPlan.signatureRevision p.scope.prepared.era, observation.publicKey, observation.signature,
          observation.sighash⟩ := by
  obtain ⟨_, bound, _, _, checked, rfl⟩ := normalization_steps ran
  obtain ⟨slot, inside, rfl⟩ := List.mem_map.mp member
  have gate := List.findSome?_eq_none_iff.mp checked slot inside
  cases slot with
  | other r unsigned => simp [BoundReceipt.receipt, unsigned] at atRow
  | signature call native revision =>
    have obs : call.observation = observation := Option.some.inj atRow
    subst observation
    have support : mode.deployment.supports p.scope.prepared.era = true := by
      cases h : mode.deployment.supports p.scope.prepared.era <;> simp_all [BoundReceipt.signatureError]
    have verified : Ed25519Adapter.verify (mode.deployment.adapter p.scope.prepared.era) call.input = true := by
      cases h : Ed25519Adapter.verify (mode.deployment.adapter p.scope.prepared.era) call.input with
      | false => simp [BoundReceipt.signatureError, support, h] at gate; split at gate <;> cases gate
      | true => rfl
    refine ⟨support, ?_⟩
    simpa only [JoinSplitPlan.AuthorizationCall.observation, ← revision] using
      (Ed25519Adapter.verify_eq_true_iff _ _).mp verified

private theorem unsigned_slot {p trees job slot}
    (source : Slot.Source p trees job slot) {value} (owned : slot.localResult = some value) :
    value.receipt.sproutSignature = none := by
  rcases source with ⟨_, source⟩
  cases selected : p.mode.owner job.kind <;> simp only [selected] at source
  · cases source.symm.trans owned
  · obtain ⟨tree, row, _, found, made⟩ := source
    cases Option.some.inj (made.symm.trans owned)
    change row.sproutSignature = none
    cases kind : job.kind <;> simp [LocalTrees.Result.receipt, kind] at found <;>
      try (subst row; rfl)
    cases history : tree.history <;> simp [history] at found
    subst row
    rfl
  all_goals
    obtain ⟨w, _, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    rfl

private theorem signature_residual {p trees jobs slots rows residual}
    (source : Slots p trees jobs slots) (aligned : Aligned slots residual rows)
    {row sid} (member : row ∈ rows) (signed : row.sproutSignature = some sid) : row ∈ residual := by
  induction aligned generalizing jobs with
  | nil => cases member
  | owned owned next ih =>
    cases source with
    | cons source tail =>
      rcases List.mem_cons.mp member with rfl | later
      · rw [unsigned_slot source owned] at signed
        cases signed
      · exact ih tail later
  | native external next ih =>
    cases source with
    | cons source tail =>
      rcases List.mem_cons.mp member with rfl | later
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih tail later)

private theorem weave_signature {p trees jobs slots rows residual}
    (source : Slots p trees jobs slots) (woven : weave slots residual = .ok rows)
    {row sid} (member : row ∈ rows) (signed : row.sproutSignature = some sid) : row ∈ residual := by
  induction source generalizing residual rows with
  | nil =>
    cases residual with
    | nil =>
      cases Except.ok.inj woven
      cases member
    | cons => cases woven
  | @cons job slot jobs slots head _ ih =>
    cases selected : slot.localResult with
    | some owned =>
      cases tail : weave slots residual with
      | error err => simp [weave, selected, tail] at woven
      | ok rest =>
        have same : owned.receipt :: rest = rows := by simpa [weave, selected, tail] using woven
        rcases List.mem_cons.mp (same ▸ member) with here | later
        · rw [here, unsigned_slot head selected] at signed
          cases signed
        · exact ih tail later
    | none =>
      cases residual with
      | nil => simp [weave, selected] at woven
      | cons first tail =>
        by_cases same : first.job = slot.job
        · cases accepted : first.ok with
          | false =>
            cases tail with
            | nil =>
              have sameRows : [first] = rows := by simpa [weave, selected, same, accepted] using woven
              exact sameRows ▸ member
            | cons => simp [weave, selected, same, accepted] at woven
          | true =>
            cases next : weave slots tail with
            | error err => simp [weave, selected, same, accepted, next] at woven
            | ok rest =>
              have sameRows : first :: rest = rows := by simpa [weave, selected, same, accepted, next] using woven
              rcases List.mem_cons.mp (sameRows ▸ member) with eq | later
              · exact List.mem_cons.mpr (.inl eq)
              · exact List.mem_cons_of_mem _ (ih next later)
        · simp [weave, selected, same] at woven

/-- State operations never create a signature-bearing receipt, even when
materialization preserves an exact terminal refusal for the finisher. -/
theorem Plan.materialize_signature_origin {p : Plan} {out residual packet}
    (produced : p.produce = .ok out) (woven : p.materialize out residual = .ok packet)
    {row : Receipt} {sid} (member : row ∈ packet.receipts)
    (signed : row.sproutSignature = some sid) : row ∈ residual := by
  have sources := (Plan.produce_source produced).slots
  unfold Plan.materialize at woven
  cases run : weave out.slots residual with
  | error err => simp [run] at woven
  | ok rows =>
    have same : rows = packet.receipts := by
      simpa [run] using congrArg (Except.map Materialized.receipts) woven
    exact weave_signature sources run (same ▸ member) signed

private theorem wire_meanings {prepared context jobs normalized}
    (primitives : HistoricalPrimitives) (shapes : ExactNativeReceiptShapes prepared jobs normalized)
    (provider : ∀ job row,
      (job, row) ∈ (jobs.filter external).zip (normalized.filter (external ∘ Receipt.job)) →
        SourceNativeJob primitives context job row) :
    ExactNativeMeanings primitives context prepared
      (jobs.filter external) (normalized.filter (external ∘ Receipt.job)) := by
  induction jobs generalizing normalized with
  | nil =>
    cases normalized with
    | nil => exact True.intro
    | cons => cases shapes
  | cons job jobs ih =>
    cases normalized with
    | nil => cases shapes
    | cons row rows =>
      obtain ⟨head, tail⟩ := shapes
      have same : row.job = job := head.1.1
      cases selected : external job with
      | false =>
        simp only [List.filter_cons, Function.comp_apply, same, selected, Bool.false_eq_true, ↓reduceIte] at provider ⊢
        exact ih tail provider
      | true =>
        simp only [List.filter_cons, Function.comp_apply, same, selected, ↓reduceIte] at provider ⊢
        exact ⟨head, provider job row (List.mem_cons_self ..), ih tail
          (fun j r listed => provider j r (List.mem_cons_of_mem _ listed))⟩

/-- Script enrichment can attach only a Script transcript at a Script job.
It leaves the sequence of normalized signatures intact. -/
inductive ScriptEnrichment : List Receipt → List Receipt → Prop where
  | nil : ScriptEnrichment [] []
  | keep : ScriptEnrichment rows enriched → ScriptEnrichment (row :: rows) (row :: enriched)
  | attach : row.job.kind = .scripts → ScriptEnrichment rows enriched →
      ScriptEnrichment (row :: rows) ({ row with scriptExecution := transcript } :: enriched)

theorem ScriptEnrichment.refl (rows : List Receipt) : ScriptEnrichment rows rows := by
  induction rows with
  | nil => exact .nil
  | cons _ _ ih => exact .keep ih

theorem ScriptEnrichment.signature {rows enriched row observation}
    (relation : ScriptEnrichment rows enriched) (member : row ∈ enriched)
    (observed : row.sproutSignature = some observation) :
    ∃ original ∈ rows, original.sproutSignature = some observation := by
  induction relation with
  | nil => cases member
  | keep hs ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨row, List.mem_cons_self .., observed⟩
    · obtain ⟨original, listed, same⟩ := ih later
      exact ⟨original, List.mem_cons_of_mem _ listed, same⟩
  | attach kind hs ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, List.mem_cons_self .., observed⟩
    · obtain ⟨original, listed, same⟩ := ih later
      exact ⟨original, List.mem_cons_of_mem _ listed, same⟩

theorem ScriptEnrichment.inputShapes {prepared jobs normal enriched}
    (relation : ScriptEnrichment normal enriched)
    (shapes : ExactNativeReceiptShapes prepared jobs enriched) :
    ExactNativeReceiptShapes prepared jobs normal := by
  induction relation generalizing jobs with
  | nil => exact shapes
  | keep relation ih =>
    cases jobs with
    | nil => cases shapes
    | cons job jobs => exact ⟨shapes.1, ih shapes.2⟩
  | attach kind relation ih =>
    cases jobs with
    | nil => cases shapes
    | cons job jobs =>
      have sameKind : job.kind = .scripts := (congrArg Job.kind shapes.1.1.1).symm.trans kind
      refine ⟨?_, ih shapes.2⟩
      simpa only [SourceReceiptShape, SuccessfulNativeReceipt, sameKind, SourceEmptyReceiptData,
        SourceNoTreeResult, SourceNoModernResult, SourceZeroCryptoCounts] using shapes.1

/-- The selected signature check is independent of every other receipt
meaning, including any locally produced proof in the normalized input. -/
theorem Installed.localAuthorization_enriched {p packet result mode supplied normalized blake}
    (done : Installed p packet result)
    (ran : MixedBlockValidation.localSignatureReceipts mode p.scope supplied p.residualJobs = .ok normalized)
    (enrichment : ScriptEnrichment normalized packet.residual) :
    MixedBlockValidation.LocalJoinSplitAuthorization mode.deployment blake result := by
  intro row member observation witnessed
  have residual := signature_residual done.produced.slots done.aligned member witnessed
  obtain ⟨original, listed, signed⟩ := enrichment.signature residual witnessed
  have checked := normalized_signature ran listed signed
  simpa only [MixedBlockValidation.Accepted.prepared, done.scope_eq] using checked

/-- At the installed edge the provider only interprets wire rows. The local
signature statement comes instead from the selected normalization, even in a
completion that also installs locally derived trees and coinbase recovery. -/
theorem Installed.standaloneWire_enriched {p packet result deployment supplied normalized blake}
    (done : Installed p packet result)
    (ran : MixedBlockValidation.localSignatureReceipts (.standalone deployment) p.scope supplied p.residualJobs =
      .ok normalized)
    (enrichment : ScriptEnrichment normalized packet.residual)
    (primitives : HistoricalPrimitives) (raw : ByteArray)
    (provider : ∀ job row, (job, row) ∈ (p.wireJobs (some (.standalone deployment))).zip supplied →
      SourceNativeJob primitives
        (nextNativeContext raw p.scope.prepared.before p.scope.prepared.block p.scope.prepared.era) job row) :
    p.WireMeanings (some (.standalone deployment)) primitives raw supplied ∧
      MixedBlockValidation.LocalJoinSplitAuthorization deployment blake result := by
  have suppliedRows := Plan.standaloneWireRows ran
  refine ⟨?_, ?_⟩
  · unfold Plan.WireMeanings
    rw [← suppliedRows]
    exact wire_meanings primitives (enrichment.inputShapes done.residual)
      (fun j r found => provider j r (suppliedRows ▸ found))
  · exact done.localAuthorization_enriched ran enrichment

theorem Installed.standaloneWire {p packet result deployment supplied blake}
    (done : Installed p packet result)
    (ran : MixedBlockValidation.localSignatureReceipts (.standalone deployment) p.scope supplied p.residualJobs =
      .ok packet.residual)
    (primitives : HistoricalPrimitives) (raw : ByteArray)
    (provider : ∀ job row, (job, row) ∈ (p.wireJobs (some (.standalone deployment))).zip supplied →
      SourceNativeJob primitives
        (nextNativeContext raw p.scope.prepared.before p.scope.prepared.block p.scope.prepared.era) job row) :
    p.WireMeanings (some (.standalone deployment)) primitives raw supplied ∧
      MixedBlockValidation.LocalJoinSplitAuthorization deployment blake result :=
  done.standaloneWire_enriched ran (ScriptEnrichment.refl _) primitives raw provider

end Zcash.Validation.Historical.LocalState
