module

public import Zcash.Validation.Historical.MixedBlockValidationProofs
public import Zcash.Validation.Historical.NoteTreeNativeSpec
import all Zcash.Validation.Historical.HistoryProofs
import all Zcash.Validation.Historical.MixedBlockValidationExec

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Primitives.Historical
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Pools.Sapling.NoteTree (Pedersen)
open Zcash.Commitments.History (HashCall Plan)
open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful)

/-- The native global and trace writer forms need not share the exact retained
cache bytes. Both comparisons are required before installing the local result. -/
theorem compareSprout_success {native completed : Completion} {computed : SproutConstruction.Result}
    (ok : compareSprout native computed = .ok completed) :
    sproutNativeCurrent computed = some native.sprout ∧ native.trace = computed.nativeTrace ∧
      completed = { native with sprout := computed.current, trace := computed.trace } := by
  by_cases tree : sproutNativeCurrent computed = some native.sprout <;>
    by_cases trace : native.trace = computed.nativeTrace <;>
    simp [compareSprout, tree, trace] at ok ⊢
  exact ok.symm

private theorem selectedHistory_install {blake : Zcash.Primitives.Blake2b256.Interpretation}
    {prepared : Zcash.Validation.Historical.Prepared} {selection : CheckedHistory.Selection}
    {required : Option Zcash.Types.Hash32} {completed : Completion}
    {parent : Plan (Plan (Except CheckedHistory.Error State))} {next : Plan (Except CheckedHistory.Error State)}
    {after : State}
    (planned : CheckedHistory.planCompleted prepared selection completed required = .ok parent)
    (first : Plan.eval blake parent = .ok next) (last : Plan.eval blake next = .ok (.ok after)) :
    ∃ candidate built,
      CheckedHistory.candidateLeaf prepared completed selection.next = .ok candidate ∧
      CheckedHistory.install prepared completed built = .ok after := by
  simp only [CheckedHistory.planCompleted, CheckedHistory.bind_ok, CheckedHistory.require_ok,
    CheckedHistory.mapError_ok, CheckedHistory.exists_unit, pure, Except.pure, Except.ok.injEq] at planned
  obtain ⟨_, _, _, _, _, _, candidate, candidateOk, parentEq⟩ := planned
  subst parent
  simp only [Plan.eval_bind, Plan.eval, CheckedHistory.bind_ok, Except.ok.injEq] at first
  obtain ⟨retained, _, rfl⟩ := first
  simp only [Plan.eval_bind, Plan.eval, CheckedHistory.bind_ok, Except.ok.injEq] at last
  obtain ⟨built, _, installed⟩ := last
  exact ⟨candidate, built, candidateOk, installed⟩

private theorem foldShapes {prepared : Zcash.Validation.Historical.Prepared} {jobs receipts sigops completed}
    (fold : SourceReceiptCompletion prepared jobs receipts sigops completed) :
    ExactNativeReceiptShapes prepared jobs receipts := by
  induction jobs generalizing receipts sigops completed with
  | nil =>
    cases receipts with
    | nil => exact True.intro
    | cons => exact fold
  | cons job jobs ih =>
    cases receipts with
    | nil => exact fold
    | cons receipt receipts => exact ⟨fold.1, ih fold.2.choose_spec.1⟩

/-- The successful selected finisher uses the actual native job vector for
association, the bound local Sprout plan for data, and the same mixed header,
Script, Sapling and history checks for acceptance. No native interpretation
of either replaced Sprout operation is a premise. -/
structure SproutInstalled (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (scope : Prepared) (receipts : List Receipt) (computed : SproutConstruction.Result)
    (accepted : Accepted) : Prop where
  scopeEq : accepted.checked.scope = scope
  receiptsEq : accepted.receipts = receipts
  header : HeaderSource blake accepted.checked
  compared : ∃ native, SourceReceiptCompletion scope.prepared scope.prepared.jobs receipts 0 native ∧
    sproutNativeCurrent computed = some native.sprout ∧ native.trace = computed.nativeTrace ∧
    accepted.completion = { native with sprout := computed.current, trace := computed.trace }
  script : ScriptExecution.check blake scope.commitments.projection scope.prepared receipts = .ok ()
  saplingAuthorization : SaplingAuthorization.check blake scope.commitments.projection receipts = .ok ()
  saplingV4Inputs : SaplingV4.check blake scope.prepared scope.commitments.projection receipts = .ok ()
  joinSplitInputs : ∃ inventory, JoinSplitPlan.check Zcash.Primitives.Sha256.hash blake scope.prepared
    scope.commitments.projection receipts = .ok inventory
  rules : SourceCompletionRules scope.prepared accepted.completion accepted.after
  history : ∃ selection parent next,
    CheckedHistory.selectWindows scope.prepared = .ok selection ∧
    CheckedHistory.planCompleted scope.prepared selection accepted.completion accepted.checked.combined = .ok parent ∧
    Plan.eval blake parent = .ok next ∧ Plan.eval blake next = .ok (.ok accepted.after)

theorem finishSprout_installed {blake sinsemilla pedersen scope ready receipts accepted}
    (done : finishSprout blake sinsemilla pedersen scope ready receipts = .ok accepted) :
    SproutInstalled blake scope receipts ready.result accepted := by
  unfold finishSprout at done
  cases refusal : checkSproutRefusal scope receipts with
  | error e => simp [bind, Except.bind, refusal] at done
  | ok checked =>
    cases checked
    simp only [refusal, bind, Except.bind] at done
    obtain ⟨notes, parent, next, native, header, bound, returned, planned, built, selected, history,
      parentEval, nextEval, _, saplingAuth, script⟩ := finish_success_selection blake scope receipts accepted done
    have read := (planNotes_success planned).2.2.1
    have window := (planNotes_success planned).1
    have realNative : notes.native = native := (NoteTreeValidation.plan_success built).1.symm
    have comparison := compareSprout_success selected
    have stages : CheckedHistory.planCompleted scope.prepared notes.selected
        accepted.completion accepted.checked.combined = .ok parent := by
      simpa only [planHistory, bound, CheckedHistory.mapError_ok] using history
    have v4 := finish_saplingV4Inputs done
    have joinsplit := finish_joinSplitInputs done
    simp only [Accepted.prepared, Accepted.commitments, bound, returned] at v4 joinsplit
    refine ⟨bound, returned, checkHeader_success_source blake scope accepted.checked header,
      ⟨native, ?_, comparison⟩, script, saplingAuth, v4, joinsplit, ?_,
      ⟨notes.selected, parent, next, window, stages, parentEval, nextEval⟩⟩
    · exact completeReceipts_success_source_completion _ _ _ _ _
        ((CheckedHistory.readCompletion_ok read).2.trans (congrArg Except.ok realNative))
    · obtain ⟨_, _, _, installed⟩ := selectedHistory_install stages parentEval nextEval
      exact acceptPrepared_success_completion_rules _ _ _ (CheckedHistory.install_sound installed).2

/-- The selected history phase consumes the actual candidate leaf; its active
pool roots are those in the state installed by the same finisher. -/
theorem SproutInstalled.historyLeaf {blake scope receipts computed accepted}
    (used : SproutInstalled blake scope receipts computed accepted) :
    ∃ selection candidate,
      CheckedHistory.selectWindows scope.prepared = .ok selection ∧
      CheckedHistory.candidateLeaf scope.prepared accepted.completion selection.next = .ok candidate ∧
      ∀ window leaf, selection.next = some window → candidate = some (window, leaf) →
        (window.epoch.format ≠ .v1 → scope.prepared.era.hasOrchard = true) →
        (window.epoch.format = .v3 → scope.prepared.era.hasIronwood = true) →
        Zcash.Commitments.History.SourceLeaf window.epoch.format
          (CheckedHistory.sourceLeafFields window.epoch.format (scope.prepared.before.height + 1)
            scope.prepared.block (CheckedHistory.PoolRoots.ofState accepted.after)) leaf := by
  obtain ⟨selection, _, _, windows, plan, first, last⟩ := used.history
  obtain ⟨candidate, _, formed, installed⟩ := selectedHistory_install plan first last
  refine ⟨selection, candidate, windows, formed, ?_⟩
  intro window leaf chosen found orchard ironwood
  rw [← CheckedHistory.accepted_leaf_roots (CheckedHistory.install_sound installed).2 orchard ironwood]
  exact CheckedHistory.candidateLeaf_sound (by simpa only [chosen, found] using formed)

theorem finishSproutM_success_truthful (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (exchange : List Request → List Reply) (truth : ∀ req, Truthful blake req (exchange req))
    (history : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call req replies, history call req = .ok replies → Truthful blake [req] replies)
    {sinsemilla : Sinsemilla} {pedersen : Pedersen}
    (note : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla note)
    (sapling : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen sapling)
    {job noteJob scope ready receipts accepted}
    (done : finishSproutM (m := Id) exchange history note sapling job noteJob scope ready receipts = .ok accepted) :
    finishSprout blake sinsemilla pedersen scope ready receipts = .ok accepted := by
  cases guard : checkSproutRefusal scope receipts with
  | error e => simp [finishSproutM, guard, pure] at done
  | ok pass =>
    cases pass
    simp only [finishSproutM, guard] at done
    simpa [finishSprout, guard, Except.bind, bind] using
      finishM_success_selection_truthful blake exchange truth history historyTruth note noteTruth sapling saplingTruth
        job noteJob scope receipts accepted done

/-- Explicit residual scope. Append and anchor trace are *both* comparison
jobs, alongside the already checked other-pool append and history jobs. -/
def LocallyComparedTreeJob (kind : JobKind) : Prop :=
  kind = .sproutAppend ∨ kind = .sproutAnchorTrace ∨ kind = .saplingAppend ∨
    kind = .orchardAppend ∨ kind = .ironwoodAppend ∨ kind = .historyAppend

def ResidualSproutNativeMeanings (primitives : HistoricalPrimitives) (context : NativeBlockContext)
    (scope : Prepared) (receipts : List Receipt) : Prop :=
  ExactNativeReceiptShapes scope.prepared scope.prepared.jobs receipts ∧
    ∀ job receipt, (job, receipt) ∈ scope.prepared.jobs.zip receipts →
      ¬ LocallyComparedTreeJob job.kind → SourceNativeJob primitives context job receipt

theorem SproutInstalled.residual {blake scope receipts computed accepted}
    (installed : SproutInstalled blake scope receipts computed accepted)
    (primitives : HistoricalPrimitives) (raw : ByteArray)
    (native : ∀ job receipt, (job, receipt) ∈ scope.prepared.jobs.zip receipts →
      ¬ LocallyComparedTreeJob job.kind → SourceNativeJob primitives
        (nextNativeContext raw scope.prepared.before scope.prepared.block scope.prepared.era) job receipt) :
    ResidualSproutNativeMeanings primitives
      (nextNativeContext raw scope.prepared.before scope.prepared.block scope.prepared.era) scope receipts := by
  obtain ⟨_, fold, _, _, _⟩ := installed.compared
  exact ⟨foldShapes fold, native⟩

/-- Neither opaque operation can be recovered as a premise, even indirectly
through the residual predicate. -/
theorem residualSproutNativeMeanings_replace (primitives : HistoricalPrimitives) (context : NativeBlockContext)
    (scope : Prepared) (receipts : List Receipt)
    (append : NativeBlockContext → ByteArray → Option (Zcash.Types.Hash32 × ByteArray))
    (trace : NativeBlockContext → ByteArray → List SproutAnchorTree → Option (List AnchorTrace)) :
    ResidualSproutNativeMeanings { primitives with sproutAppend := append, sproutAnchorTrace := trace }
        context scope receipts ↔ ResidualSproutNativeMeanings primitives context scope receipts := by
  constructor <;> intro ⟨shape, meaning⟩ <;> refine ⟨shape, ?_⟩ <;>
    intro job receipt aligned other <;> have prior := meaning job receipt aligned other <;>
    cases kind : job.kind <;> first
    | simpa only [SourceNativeJob, kind, SourceHeaderPrimitive, SourceOrchardVerification,
        SourceIronwoodVerification] using prior
    | exact (other (by simp [LocallyComparedTreeJob, kind])).elim

end Zcash.Validation.Historical.MixedBlockValidation
