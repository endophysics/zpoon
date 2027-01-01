module

public import Zcash.Runtime.Historical.WorkerCompletion
public import Zcash.Runtime.Historical.RedJubjub.CoveredExecution
public import Zcash.Runtime.Historical.WorkerAuthorization
import Zcash.Validation.Historical.JoinSplitPlan.ReceiptProofs
import all Zcash.Runtime.Historical.WorkerCompletionSource
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Runtime.Historical.JoinSplitSignatures
import all Zcash.Runtime.Historical.MixedBlockProbe
import all Zcash.Runtime.Historical.RedJubjub.StagedPublication
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import Std.Data.DTreeMap.Internal.WF.Lemmas

public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

open Zcash.Validation.Historical Zcash.Validation.Historical.MixedBlockValidation
open Zcash.Primitives Zcash.Primitives.Historical

set_option maxHeartbeats 1500000 in
private theorem Source.directBound {p mode scope rows sprout result}
    (h : Source p mode scope rows sprout result) :
    finishBound mode p.blake p.sinsemilla p.pedersen scope rows sprout = .ok ⟨result, h.scope_eq⟩ := by
  obtain ⟨_, _, _, preparation, headerSource, _, _⟩ := h.accepted
  rw [h.scope_eq] at preparation
  have blockSize := preparation.admission.shape.1
  obtain ⟨actionBytes, outputBytes⟩ :=
    treeExtents preparation.commitments.projection preparation.binding.2.1 h.preparedFold
  obtain ⟨native, fold, completionEq⟩ := h.fold
  obtain ⟨noteSource, saplingSource, sproutSource⟩ := h.trees native fold
  obtain ⟨windows, parent, next, windowsEq, historyPlan, parentEval, nextEval, _, _⟩ := h.history.plans
  obtain ⟨noteInputs, notePreflight, noteEval⟩ := noteSource.complete blockSize actionBytes
  obtain ⟨_, _, saplingEval⟩ := saplingSource.complete blockSize outputBytes
  obtain ⟨_, joinSplit⟩ := h.joinSplit.checked
  obtain ⟨foldEq, notFailed⟩ := fold.finishFacts
  let notes : NoteFinalization := ⟨windows, noteInputs, native⟩
  obtain ⟨_, recoverIronwood⟩ := h.ironwoodRecovery
  have recovered : result.completion.recovered = native.recovered := by
    have same := congrArg Completion.recovered completionEq
    exact same
  have recoveredIronwood : result.completion.ironwoodRecovered = native.ironwoodRecovered := by
    have same := congrArg Completion.ironwoodRecovered completionEq
    exact same
  have notesEq : planNotesFor mode scope rows = .ok notes := by
    cases last : rows.getLast? <;>
      simp [planNotesFor, windowsEq, notePreflight, NoteTreeValidation.failedAppendFor, notFailed,
        saplingRefusedFor, last, CheckedHistory.readCompletionFor, foldEq, h.sigops.checked,
        ← recoveredIronwood, ← recovered, recoverIronwood.checked, h.saplingRecovery.checked, notes,
        bind, Except.bind, pure, Except.pure, Except.mapError]
  have header : checkHeader p.blake scope = .ok result.checked :=
    h.scope_eq ▸ HeaderSource.checked headerSource
  have planned : planHistory result.checked notes result.completion = .ok parent := by
    simp [planHistory, h.scope_eq, notes, historyPlan, Except.mapError]
  have compare : compareSapling native native.sapling = .ok native := by
    cases native; simp [compareSapling]
  have accepted : (⟨⟨scope, result.checked.combined⟩, rows, result.completion, result.after⟩ : Accepted) = result := by
    obtain ⟨⟨resultScope, combined⟩, resultReceipts, completion, after⟩ := result
    cases h.scope_eq
    cases h.receipts_eq
    rfl
  simp [finishBound, bind, Except.bind, pure, Except.pure, header, saplingEval, notesEq,
    h.authorization.modern, h.script.checked, h.authorization.legacy, joinSplit, notes, noteEval, compare,
    sproutSource.checked, planned, parentEval, nextEval, Except.mapError, accepted]

/-- Checked local authorization is shared by the independent direct replay
and the bounded staged interpretation of the same original packet. -/
theorem Source.directLocal_eq_model {p providers scope rows sprout result job noteJob}
    (source : Source p providers.receiptMode scope rows sprout result)
    (jobABI : job < HistoryStaged.jobBound)
    (noteABI : noteJob < 2 ^ 64) :
    Ironwood.finishLocalProofs providers.checkAction providers.actionMode providers.localSapling
      p.blake p.sinsemilla p.pedersen scope rows sprout =
      localModel p providers job noteJob scope rows sprout := by
  have staged := source.bound (noteJob := noteJob) jobABI noteABI
  unfold boundModel Providers.receiptMode at staged
  have direct := source.directBound
  unfold Providers.receiptMode at direct
  unfold Ironwood.finishLocalProofs localModel Ironwood.finishLocalProofsM Ironwood.finishWithActionM
  cases Ironwood.checkSapling providers.localSapling scope <;>
    cases Ironwood.checkAction providers.checkAction providers.actionMode scope <;>
    simp only [Except.bind, bind, pure]
  cases Ironwood.sproutGuard (providers.actionMode.receiptMode providers.localSapling.isSome)
      scope rows sprout with
  | error e => rfl
  | ok done =>
    cases done
    rw [direct]
    change _ = Ironwood.complete _ _ _ (MixedBlockValidation.finishBoundM (m := Id) _ _ _ _ _ _ _ _ _ _)
    exact congrArg (Ironwood.complete _ _ _) staged.symm

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

namespace Zcash.Runtime.Historical.RedJubjub.LocalCompleteness

open Zcash.Types Zcash.Validation.Historical Zcash.Primitives.Historical MixedBlockProbe

open LocalState in
private theorem noOwnedSignature {p : Plan} {trees job slot value}
    (source : Slot.Source p trees job slot) (owned : slot.localResult = some value)
    (bound : value.receipt.job = job) : (value.receipt.job.kind == .joinSplitSignature) = false := by
  rw [bound]
  cases kind : job.kind <;> try rfl
  have native := source.native
  simp [Slot.native, owned, kind, Mode.external, Mode.owner] at native

open LocalState in
private theorem preserveSignatures {p : Plan} {trees jobs slots residual rows}
    (slotsSource : Slots p trees jobs slots)
    (aligned : Aligned slots residual rows)
    (shapes : ExactNativeReceiptShapes p.scope.prepared jobs rows) :
    rows.filter (fun row => row.job.kind == .joinSplitSignature) =
      residual.filter (fun row => row.job.kind == .joinSplitSignature) := by
  induction aligned generalizing jobs with
  | nil => rfl
  | owned selected tail ih =>
    cases slotsSource with
    | cons head more =>
      simp only [List.filter_cons, noOwnedSignature head selected shapes.1.1.1, Bool.false_eq_true, ↓reduceIte]
      exact ih more shapes.2
  | native _ tail ih =>
    cases slotsSource with
    | cons _ more =>
      simp only [List.filter_cons, ih more shapes.2]

open LocalState JoinSplitPlan BranchProbe.WorkerAuthorization BranchProbe.WorkerCompletion in
private theorem matchUnsigned {calls rows}
    (exact : Matches calls rows)
    (signatures : ∀ a, Call.signature a ∈ calls → a.job.kind = .joinSplitSignature) :
    ∀ row ∈ rows, row.job.kind ≠ .joinSplitSignature → row.sproutSignature = none := by
  induction exact with
  | nil => simp
  | @cons call first rest later matchFirst _ ih =>
    intro row member off
    rcases List.mem_cons.mp member with rfl | more
    · cases call with
      | proof _ => exact matchFirst.2.2.2.2
      | signature a =>
        exact (off ((congrArg Job.kind matchFirst.2.2.1).trans
          (signatures a (List.mem_cons_self ..)))).elim
    · exact ih (fun a mem => signatures a (List.mem_cons_of_mem _ mem)) row more off

open LocalState JoinSplitPlan BranchProbe.WorkerAuthorization BranchProbe.WorkerCompletion in
/-- Local state-owned rows do not alter any JoinSplit signature slot in the
normalized vector. The sequential pure replay rechecks the signatures on
the full packet and reproduces exactly that packet. -/
theorem signatureReplay {p : Zcash.Chain.Historical.Branch.Interpreters}
    {providers : BranchProbe.Providers} {scope proof residual}
    {packet : Materialized ⟨providers.state, providers.receiptMode, scope⟩}
    {produced : Produced ⟨providers.state, providers.receiptMode, scope⟩}
    {sprout result deployment}
    (signature : SignatureSource providers scope proof residual)
    (selected : providers.joinSplitSignatures = some (.standalone deployment))
    (blake : p.blake = Zcash.Primitives.Blake2b256.hash)
    (made : (⟨providers.state, providers.receiptMode, scope⟩ : Plan).produce = .ok produced)
    (woven : (⟨providers.state, providers.receiptMode, scope⟩ : Plan).materialize produced residual = .ok packet)
    (completion : Source p providers.receiptMode scope packet.receipts sprout result) :
    MixedBlockValidation.localSignatureReceipts (.standalone deployment) scope
      (JoinSplitSignatures.replayReceipts (.standalone deployment) packet.receipts)
      (providers.receiptMode.jobs scope) = .ok packet.receipts := by
  cases signature with
  | native off _ => simp [off] at selected
  | @selectedLocal mode inventory rows on planned signature =>
    cases Option.some.inj (on.symm.trans selected)
    obtain ⟨_, folded, _⟩ := completion.fold
    have shapes := folded.exactShapes
    have made' := Plan.produce_source made
    obtain ⟨producedEq, _, read⟩ := Plan.materialize_source woven
    have read' : packet.enrichedResidual packet.receipts = some residual := read
    have aligned := (Materialized.aligned (producedEq.symm ▸ made') read' shapes).1
    have slots := (preserveSignatures (producedEq.symm ▸ made'.slots) aligned shapes).trans signature.slots
    have sigKind (a : AuthorizationCall) (mem : Call.signature a ∈ inventory.calls) :
        a.job.kind = .joinSplitSignature := by
      obtain ⟨tx, present, picked⟩ := List.mem_flatMap.mp mem
      have same : tx.authorization = a := by
        rcases List.mem_cons.mp picked with eq | later
        · exact Call.signature.inj eq.symm
        · obtain ⟨_, _, eq⟩ := List.mem_map.mp later
          cases eq
      subst a
      have inRows := List.mem_map_of_mem (f := fun tx => tx.authorization.receipt true) present
      rw [← signature.slots] at inRows
      have on := (List.mem_filter.mp inRows).2
      change (tx.authorization.job.kind == .joinSplitSignature) = true at on
      have beq (kind : JobKind) : (kind == .joinSplitSignature) = decide (kind = .joinSplitSignature) := by
        cases kind <;> rfl
      exact of_decide_eq_true ((beq _).symm.trans on)
    have matched := completion.joinSplit.replies inventory (blake.symm ▸ planned)
    have unsigned : ∀ row ∈ packet.receipts, row.job.kind ≠ .joinSplitSignature →
        row.sproutSignature = none := by
      intro row mem off
      by_cases existsSig : row.sproutSignature.isSome
      · have member : row ∈ packet.receipts.filter receiptSelected := by
          refine List.mem_filter.mpr ⟨mem, ?_⟩
          cases h : row.job.kind <;> simp [receiptSelected, h, existsSig]
        exact matchUnsigned matched sigKind row member off
      · cases h : row.sproutSignature <;> simp_all
    have replay := (MixedBlockValidation.LocalSignatureSource.mk shapes slots unsigned signature.valid).complete planned
    simpa only [JoinSplitSignatures.replayReceipts, LocalSignatureMode.wireReceipts] using replay

private theorem indexPresent (m : Std.TreeMap Hash32 TreeState compare) {i : Nat} (h : i < m.size) :
    ∃ value, m.entryAtIdx? i = some value := by
  change i < m.inner.inner.size at h
  let balanced := m.inner.wf.balanced
  have fits := Std.DTreeMap.Internal.Impl.size_eq_length m.inner.inner balanced ▸ h
  unfold Std.TreeMap.entryAtIdx? Std.DTreeMap.Const.entryAtIdx?
  rw [Std.DTreeMap.Internal.Impl.Const.entryAtIdx?_eq_getElem? balanced, List.getElem?_eq_getElem fits]
  exact ⟨_, rfl⟩

private theorem sameTree (value : TreeState) : sameTreeState value value = true := by
  simp [sameTreeState]

private theorem sameAnchorsGo (m : Std.TreeMap Hash32 TreeState compare) (n i : Nat)
    (fits : i + n ≤ m.size) : sameTreeStateMapGo m m i n = true := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_, present⟩ := indexPresent m (i := i) (by omega)
    rw [sameTreeStateMapGo, present]
    simp [sameTree, ih (i + 1) (by omega)]

open Zcash.Network.Historical Zcash.Commitments.Historical

local instance : ReflBEq Output where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq OutPoint where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq Utxo where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq HeaderRecord where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq PrefixEntry where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq HistoryPeak where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq History where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq AnchorTrace where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq RecoveredOutput where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq Genesis where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq Activations where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq Pow where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq Founder where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq RecipientKind where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq FundingAddress where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq FundingRecipient where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq FundingStream where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq LockboxDisbursement where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq Subsidy where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq SproutBalanceCheckpoint where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq Exceptions where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq Nu7Parameters where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq Consensus where rfl := by deriving_ReflEq_tactic
local instance : ReflBEq Profile where rfl := by deriving_ReflEq_tactic

private theorem sameState_refl (value : State) : sameStateFields value value = true := by
  have anchors := sameAnchorsGo value.sprout.anchors value.sprout.anchors.size 0 (by omega)
  simp [sameStateFields, sameSproutState, sameNotePoolState, sameTree, sameTreeStateMap, anchors]

/-- The production comparison accepts identical results, including every
entry in a supplied parent's Sprout cache. -/
theorem replayAgrees_refl (value : MixedBlockValidation.Accepted) : HistoricalReplayAgrees value value := by
  change sameCompletion value.completion value.completion = true ∧
    sameStateFields value.after value.after = true ∧ (value.checked.combined == value.checked.combined) = true
  exact ⟨by simp [sameCompletion, sameTree], sameState_refl _, by simp⟩

end Zcash.Runtime.Historical.RedJubjub.LocalCompleteness
