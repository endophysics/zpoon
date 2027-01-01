module
import all Zcash.Validation.Historical.MixedBlockValidationExec

public import Zcash.Validation.Historical.AdmissionProofs
public import Zcash.Validation.Historical.CompletionProofs
public import Zcash.Validation.Historical.HistoryChainProofs
public import Zcash.Validation.Historical.MixedBlockCommitmentsProofs
public import Zcash.Validation.Historical.MixedBlockCommitmentsStagedProofs
public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Validation.Historical.NoteTreeValidationProofs
public import Zcash.Validation.Historical.SaplingCheckProofs
public import Zcash.Validation.Historical.SaplingV4CheckProofs
public import Zcash.Validation.Historical.JoinSplitPlan.StagedProofs
public import Zcash.Primitives.Sha256.Batch.Proofs
public import Zcash.Validation.Historical.ScriptStagedProofs
public import Zcash.Commitments.HistoryAuthorization.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Commitments.Historical
open Zcash.Commitments.History (HashCall Plan)
open Zcash.Primitives.Historical
open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla combine)

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError

/-- A successful pure component check relates the selected header rule to the
retained parent and the exact computed authorization root. -/
theorem checkHeader_success_source (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (scope : Prepared) (checked : HeaderChecked)
    (accepted : checkHeader blake scope = .ok checked) : HeaderSource blake checked := by
  cases selected : scope.selected.headerRoot with
  | historyAndAuthorization =>
      cases parent : scope.prepared.before.history with
      | none => simp [checkHeader, selected, parent] at accepted
      | some history =>
          let combined := Zcash.Commitments.HistoryAuthorization.combine blake history.root
            scope.commitments.authorizationRoot
          by_cases agrees : scope.prepared.block.commitment = combined
          · have same : ⟨scope, some combined⟩ = checked := by
              simpa [checkHeader, selected, parent, combined, agrees] using accepted
            subst checked
            simp only [HeaderSource, selected]
            exact ⟨history, combined, parent, rfl, rfl, agrees⟩
          · simp [checkHeader, selected, parent, combined, agrees] at accepted
  | unchecked =>
      have same : ⟨scope, none⟩ = checked := by
        simpa [checkHeader, selected] using accepted
      subst checked
      simp [HeaderSource, selected]
  | sapling =>
      have same : ⟨scope, none⟩ = checked := by
        simpa [checkHeader, selected] using accepted
      subst checked
      simp [HeaderSource, selected]
  | activationZero =>
      have same : ⟨scope, none⟩ = checked := by
        simpa [checkHeader, selected] using accepted
      subst checked
      simp [HeaderSource, selected]
  | parentHistory =>
      have same : ⟨scope, none⟩ = checked := by
        simpa [checkHeader, selected] using accepted
      subst checked
      simp [HeaderSource, selected]
private theorem checkHeader_success_scope (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (scope : Prepared) (checked : HeaderChecked)
    (accepted : checkHeader blake scope = .ok checked) : checked.scope = scope := by
  cases selected : scope.selected.headerRoot with
  | historyAndAuthorization =>
      cases parent : scope.prepared.before.history with
      | none => simp [checkHeader, selected, parent] at accepted
      | some history =>
          let combined := Zcash.Commitments.HistoryAuthorization.combine blake history.root
            scope.commitments.authorizationRoot
          by_cases agrees : scope.prepared.block.commitment = combined
          · have same : ⟨scope, some combined⟩ = checked := by
              simpa [checkHeader, selected, parent, combined, agrees] using accepted
            exact (congrArg HeaderChecked.scope same).symm
          · simp [checkHeader, selected, parent, combined, agrees] at accepted
  | unchecked =>
      have same : ⟨scope, none⟩ = checked := by
        simpa [checkHeader, selected] using accepted
      exact (congrArg HeaderChecked.scope same).symm
  | sapling =>
      have same : ⟨scope, none⟩ = checked := by
        simpa [checkHeader, selected] using accepted
      exact (congrArg HeaderChecked.scope same).symm
  | activationZero =>
      have same : ⟨scope, none⟩ = checked := by
        simpa [checkHeader, selected] using accepted
      exact (congrArg HeaderChecked.scope same).symm
  | parentHistory =>
      have same : ⟨scope, none⟩ = checked := by
        simpa [checkHeader, selected] using accepted
      exact (congrArg HeaderChecked.scope same).symm

private theorem planNotesFor_success {mode : ReceiptMode} {scope : Prepared} {receipts : List Receipt}
    {notes : NoteFinalization} (ok : planNotesFor mode scope receipts = .ok notes) :
    CheckedHistory.selectWindows scope.prepared = .ok notes.selected ∧
      NoteTreeValidation.prepare scope.prepared scope.commitments.projection = .ok notes.inputs ∧
      CheckedHistory.readCompletionFor scope.prepared (mode.jobs scope) receipts = .ok notes.native ∧
      Sigops.agrees scope.commitments.projection scope.prepared receipts = true ∧
      IronwoodRecovery.check scope.commitments.projection scope.prepared receipts
        notes.native.ironwoodRecovered = .ok () ∧
      SaplingRecovery.check scope.commitments.projection scope.prepared receipts
        notes.native.recovered = .ok () := by
  cases policy : CheckedHistory.selectWindows scope.prepared <;>
    cases trees : NoteTreeValidation.prepare scope.prepared scope.commitments.projection <;>
    cases refusal : NoteTreeValidation.failedAppendFor scope.prepared (mode.jobs scope) receipts <;>
    cases declined : saplingRefusedFor scope.prepared (mode.jobs scope) receipts <;>
    cases folded : CheckedHistory.readCompletionFor scope.prepared (mode.jobs scope) receipts <;>
    simp [planNotesFor, policy, trees, refusal, declined, folded] at ok
  cases counts : Sigops.agrees scope.commitments.projection scope.prepared receipts <;>
    simp [counts] at ok
  rename_i native
  cases recovery : IronwoodRecovery.check scope.commitments.projection scope.prepared receipts
      native.ironwoodRecovered with
  | error e => simp [recovery] at ok
  | ok u =>
    cases u
    cases sapling : SaplingRecovery.check scope.commitments.projection scope.prepared receipts
        native.recovered with
    | error e => simp [recovery, sapling] at ok
    | ok passed =>
      cases passed
      simp [recovery, sapling] at ok
      cases ok
      exact ⟨rfl, rfl, rfl, rfl, recovery, sapling⟩

theorem planNotes_success {scope : Prepared} {receipts : List Receipt} {notes : NoteFinalization}
    (ok : planNotes scope receipts = .ok notes) :
    CheckedHistory.selectWindows scope.prepared = .ok notes.selected ∧
      NoteTreeValidation.prepare scope.prepared scope.commitments.projection = .ok notes.inputs ∧
      CheckedHistory.readCompletion scope.prepared receipts = .ok notes.native ∧
      Sigops.agrees scope.commitments.projection scope.prepared receipts = true ∧
      IronwoodRecovery.check scope.commitments.projection scope.prepared receipts
        notes.native.ironwoodRecovered = .ok () ∧
      SaplingRecovery.check scope.commitments.projection scope.prepared receipts
        notes.native.recovered = .ok () :=
  planNotesFor_success (mode := .native) ok

theorem compareSapling_success {modern completed : Completion} {tree : TreeState}
    (ok : compareSapling modern tree = .ok completed) :
    completed = modern ∧ completed.sapling = tree := by
  unfold compareSapling at ok
  split at ok
  · rename_i same
    subst tree
    cases Except.ok.inj ok
    exact ⟨rfl, rfl⟩
  · cases ok

/-- Trace the shared pure finisher from its exact receipt fold through the
selected tree comparison to the two MMR phases. -/
private theorem finishFor_success_checks (mode : ReceiptMode) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (scope : Prepared) (receipts : List Receipt) (result : Accepted) {sprout : Option (SproutReady scope)}
    (accepted : finishFor mode blake sinsemilla pedersen scope receipts sprout = .ok result) :
    ∃ notes parent next native,
      checkHeader blake scope = .ok result.checked ∧ result.checked.scope = scope ∧
      result.receipts = receipts ∧ planNotesFor mode scope receipts = .ok notes ∧
      Zcash.Pools.Orchard.NoteTree.Plan.eval (combine sinsemilla)
        (NoteTreeValidation.plan notes.inputs notes.native) = .ok native ∧
      selectSprout sprout native = .ok result.completion ∧
      planHistory result.checked notes result.completion = .ok parent ∧ Plan.eval blake parent = .ok next ∧
      Plan.eval blake next = .ok (.ok result.after) ∧
      Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen)
        (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) = .ok native.sapling ∧
      checkModernFor mode blake scope receipts = .ok () ∧
      ScriptExecution.check blake scope.commitments.projection scope.prepared receipts = .ok () ∧
      checkV4For mode blake scope receipts = .ok () ∧
      ∃ inventory, JoinSplitPlan.check Zcash.Primitives.Sha256.hash blake scope.prepared
        scope.commitments.projection receipts = .ok inventory := by
  cases header : checkHeader blake scope with
  | error error => simp [finishFor, finishBound, header] at accepted
  | ok checked =>
    obtain ⟨computed, tree⟩ : ∃ t, Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen)
        (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) = .ok t := by
      cases built : Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen)
        (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) with
      | error e => simp [finishFor, finishBound, header, built] at accepted
      | ok value => exact ⟨value, rfl⟩
    cases notePlan : planNotesFor mode scope receipts with
    | error error => simp [finishFor, finishBound, header, tree, notePlan] at accepted
    | ok notes =>
      have sapling : checkModernFor mode blake scope receipts = .ok () := by
        cases gate : checkModernFor mode blake scope receipts with
        | error e => simp [finishFor, finishBound, header, tree, notePlan, gate] at accepted
        | ok u => cases u; rfl
      have script : ScriptExecution.check blake scope.commitments.projection scope.prepared receipts = .ok () := by
        cases gate : ScriptExecution.check blake scope.commitments.projection scope.prepared receipts with
        | error e => simp [finishFor, finishBound, header, tree, notePlan, sapling, gate] at accepted
        | ok u => cases u; rfl
      have v4 : checkV4For mode blake scope receipts = .ok () := by
        cases gate : checkV4For mode blake scope receipts with
        | error e => simp [finishFor, finishBound, header, tree, notePlan, sapling, script, gate] at accepted
        | ok u => cases u; rfl
      obtain ⟨inventory, joinsplit⟩ : ∃ inventory, JoinSplitPlan.check Zcash.Primitives.Sha256.hash
          blake scope.prepared scope.commitments.projection receipts = .ok inventory := by
        cases gate : JoinSplitPlan.check Zcash.Primitives.Sha256.hash blake scope.prepared
            scope.commitments.projection receipts with
        | error e => simp [finishFor, finishBound, header, tree, notePlan, sapling, script, v4, gate] at accepted
        | ok inventory => exact ⟨inventory, rfl⟩
      simp only [finishFor, finishBound, sapling, script, v4, joinsplit, Except.mapError, Except.bind, bind] at accepted
      cases built : Zcash.Pools.Orchard.NoteTree.Plan.eval (combine sinsemilla)
          (NoteTreeValidation.plan notes.inputs notes.native) with
      | error error => simp [header, tree, notePlan, built] at accepted
      | ok completion =>
        obtain ⟨completed, compared⟩ : ∃ c, compareSapling completion computed = .ok c := by
          cases comp : compareSapling completion computed with
          | error e => simp [header, tree, notePlan, built, comp] at accepted
          | ok value => exact ⟨value, rfl⟩
        obtain ⟨same, installedTree⟩ := compareSapling_success compared
        subst completed
        simp only [header, tree, notePlan, built, compared] at accepted
        cases choice : selectSprout sprout completion with
        | error e => simp [choice] at accepted
        | ok selected =>
          cases history : planHistory checked notes selected with
          | error e => simp [choice, history] at accepted
          | ok parent =>
            cases parentEval : Plan.eval blake parent with
            | error e => simp [choice, history, parentEval] at accepted
            | ok next =>
              cases nextEval : Plan.eval blake next with
              | error e => simp [choice, history, parentEval, nextEval] at accepted
              | ok installed =>
                cases installed with
                | error e => simp [choice, history, parentEval, nextEval] at accepted
                | ok after =>
                  have same : (⟨⟨scope, checked.combined⟩, receipts, selected, after⟩ : Accepted) = result := by
                    simpa [choice, history, parentEval, nextEval] using accepted
                  have canonical : (⟨scope, checked.combined⟩ : HeaderChecked) = checked := by
                    have bound := checkHeader_success_scope blake scope checked header
                    cases checked
                    cases bound
                    rfl
                  cases same
                  exact ⟨notes, parent, next, completion, congrArg Except.ok canonical.symm, rfl,
                    rfl, rfl, built, choice, by simpa only [canonical] using history,
                    parentEval, nextEval, installedTree.symm ▸ tree,
                    sapling, script, v4, ⟨inventory, joinsplit⟩⟩

private theorem finish_success_checks (blake : Zcash.Primitives.Blake2b256.Interpretation)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (scope : Prepared) (receipts : List Receipt) (result : Accepted) {sprout : Option (SproutReady scope)}
    (accepted : finish blake sinsemilla pedersen scope receipts sprout = .ok result) :
    ∃ notes parent next native,
      checkHeader blake scope = .ok result.checked ∧ result.checked.scope = scope ∧
      result.receipts = receipts ∧ planNotes scope receipts = .ok notes ∧
      Zcash.Pools.Orchard.NoteTree.Plan.eval (combine sinsemilla)
        (NoteTreeValidation.plan notes.inputs notes.native) = .ok native ∧
      selectSprout sprout native = .ok result.completion ∧
      planHistory result.checked notes result.completion = .ok parent ∧ Plan.eval blake parent = .ok next ∧
      Plan.eval blake next = .ok (.ok result.after) ∧
      Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen)
        (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) = .ok native.sapling ∧
      SaplingAuthorization.check blake scope.commitments.projection receipts = .ok () ∧
      ScriptExecution.check blake scope.commitments.projection scope.prepared receipts = .ok () ∧
      SaplingV4.check blake scope.prepared scope.commitments.projection receipts = .ok () ∧
      ∃ inventory, JoinSplitPlan.check Zcash.Primitives.Sha256.hash blake scope.prepared
        scope.commitments.projection receipts = .ok inventory :=
  finishFor_success_checks .native blake scope receipts result accepted

theorem finish_success_selection (blake : Zcash.Primitives.Blake2b256.Interpretation)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (scope : Prepared) (receipts : List Receipt) (result : Accepted) {sprout : Option (SproutReady scope)}
    (accepted : finish blake sinsemilla pedersen scope receipts sprout = .ok result) :
    ∃ notes parent next native,
      checkHeader blake scope = .ok result.checked ∧ result.checked.scope = scope ∧
      result.receipts = receipts ∧ planNotes scope receipts = .ok notes ∧
      Zcash.Pools.Orchard.NoteTree.Plan.eval (combine sinsemilla)
        (NoteTreeValidation.plan notes.inputs notes.native) = .ok native ∧
      selectSprout sprout native = .ok result.completion ∧
      planHistory result.checked notes result.completion = .ok parent ∧ Plan.eval blake parent = .ok next ∧
      Plan.eval blake next = .ok (.ok result.after) ∧
      Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen)
        (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) = .ok native.sapling ∧
      SaplingAuthorization.check blake scope.commitments.projection receipts = .ok () ∧
      ScriptExecution.check blake scope.commitments.projection scope.prepared receipts = .ok () := by
  obtain ⟨notes, parent, next, native, head, scopeEq, receiptEq, planned, built, selected, history,
    first, last, tree, sapling, script, _, _⟩ := finish_success_checks blake scope receipts result accepted
  exact ⟨notes, parent, next, native, head, scopeEq, receiptEq, planned, built, selected, history,
    first, last, tree, sapling, script⟩

/-- The selected V4 batch check used the original prepared source and the
same exact receipt vector returned by the finisher. -/
theorem finish_saplingV4Inputs {blake sinsemilla pedersen scope receipts result}
    {sprout : Option (SproutReady scope)}
    (accepted : finish blake sinsemilla pedersen scope receipts sprout = .ok result) :
    SaplingV4.check blake result.prepared result.commitments.projection result.receipts = .ok () := by
  obtain ⟨_, _, _, _, _, scopeEq, receiptEq, _, _, _, _, _, _, _, _, _, v4, _⟩ :=
    finish_success_checks blake scope receipts result accepted
  simpa only [Accepted.prepared, Accepted.commitments, scopeEq, receiptEq] using v4

/-- The successful JoinSplit comparisons bind both the proof rows and the
transaction authorization to the exact result source, independent of any
meaning assigned to the native cryptographic verdicts. -/
theorem finish_joinSplitInputs {blake sinsemilla pedersen scope receipts result}
    {sprout : Option (SproutReady scope)}
    (accepted : finish blake sinsemilla pedersen scope receipts sprout = .ok result) :
    ∃ inventory, JoinSplitPlan.check Zcash.Primitives.Sha256.hash blake result.prepared
      result.commitments.projection result.receipts = .ok inventory := by
  obtain ⟨_, _, _, _, _, scopeEq, receiptEq, _, _, _, _, _, _, _, _, _, _, joinsplit⟩ :=
    finish_success_checks blake scope receipts result accepted
  simpa only [Accepted.prepared, Accepted.commitments, scopeEq, receiptEq] using joinsplit

/-- Compatibility selection leaves the exact receipt completion unchanged. -/
theorem finish_success_plans (blake : Zcash.Primitives.Blake2b256.Interpretation)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen} (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    (accepted : finish blake sinsemilla pedersen scope receipts = .ok result) :
    ∃ notes parent next,
      checkHeader blake scope = .ok result.checked ∧ result.checked.scope = scope ∧
      result.receipts = receipts ∧ planNotes scope receipts = .ok notes ∧
      Zcash.Pools.Orchard.NoteTree.Plan.eval (combine sinsemilla)
        (NoteTreeValidation.plan notes.inputs notes.native) = .ok result.completion ∧
      planHistory result.checked notes result.completion = .ok parent ∧ Plan.eval blake parent = .ok next ∧
      Plan.eval blake next = .ok (.ok result.after) ∧
      Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen)
        (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) = .ok result.completion.sapling := by
  obtain ⟨notes, parent, next, native, header, bound, returned, planned, built, selected, history,
    parentEval, nextEval, tree, _, _⟩ := finish_success_selection blake scope receipts result accepted
  have same : native = result.completion := Except.ok.inj (by simpa only [selectSprout_none] using selected)
  subst native
  exact ⟨notes, parent, next, header, bound, returned, planned, built, history, parentEval, nextEval, tree⟩

/-- The gate ran on the receipt vector and the completion actually returned,
not a new provider snapshot or a separately constructed list. -/
theorem finish_recovery {blake sinsemilla pedersen scope receipts result}
    (accepted : finish blake sinsemilla pedersen scope receipts = .ok result) :
    IronwoodRecovery.check result.commitments.projection result.prepared result.receipts
      result.completion.ironwoodRecovered = .ok () := by
  obtain ⟨_, _, _, _, same, returned, planned, built, _⟩ :=
    finish_success_plans blake scope receipts result accepted
  simpa only [Accepted.commitments, Accepted.prepared, same, returned, (NoteTreeValidation.plan_success built).1]
    using (planNotes_success planned).2.2.2.2.1

theorem finish_sapling_recovery {blake sinsemilla pedersen scope receipts result}
    (accepted : finish blake sinsemilla pedersen scope receipts = .ok result) :
    SaplingRecovery.check result.commitments.projection result.prepared result.receipts
      result.completion.recovered = .ok () := by
  obtain ⟨_, _, _, _, same, returned, planned, built, _⟩ :=
    finish_success_plans blake scope receipts result accepted
  simpa only [Accepted.commitments, Accepted.prepared, same, returned, (NoteTreeValidation.plan_success built).1]
    using (planNotes_success planned).2.2.2.2.2

theorem finish_sapling {blake sinsemilla pedersen scope receipts result}
    (accepted : finish blake sinsemilla pedersen scope receipts = .ok result) :
    SaplingAuthorization.check blake result.commitments.projection result.receipts = .ok () := by
  obtain ⟨_, _, _, _, _, scopeEq, receiptEq, _, _, _, _, _, _, _, sapling, _, _, _⟩ :=
    finish_success_checks blake scope receipts result accepted
  simpa only [Accepted.commitments, scopeEq, receiptEq] using sapling

theorem finish_scripts {blake sinsemilla pedersen scope receipts result}
    (accepted : finish blake sinsemilla pedersen scope receipts = .ok result) :
    ScriptExecution.check blake result.commitments.projection result.prepared result.receipts = .ok () := by
  obtain ⟨_, _, _, _, _, scopeEq, receiptEq, _, _, _, _, _, _, _, _, script, _, _⟩ :=
    finish_success_checks blake scope receipts result accepted
  simpa only [Accepted.commitments, Accepted.prepared, scopeEq, receiptEq] using script

theorem finish_success_steps (blake : Zcash.Primitives.Blake2b256.Interpretation) (scope : Prepared)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen} (receipts : List Receipt) (result : Accepted)
    (accepted : finish blake sinsemilla pedersen scope receipts = .ok result) :
    checkHeader blake scope = .ok result.checked ∧ result.checked.scope = scope ∧
      result.receipts = receipts ∧
      completeReceipts scope.prepared scope.prepared.jobs receipts 0 = .ok result.completion ∧
      result.checked.combined.all (fun value => result.completion.blockCommitment == some value) = true ∧
      CheckedHistory.finalize blake scope.prepared receipts = .ok result.after := by
  obtain ⟨notes, parent, next, header, binding, sameReceipts, planned, built, history, first, last, _⟩ :=
    finish_success_plans blake scope receipts result accepted
  obtain ⟨chosen, _, folded, _⟩ := planNotes_success planned
  have native := (NoteTreeValidation.plan_success built).1
  have stages : CheckedHistory.planCompleted scope.prepared notes.selected result.completion
      result.checked.combined = .ok parent := by
    simp only [planHistory, binding] at history
    cases phase : CheckedHistory.planCompleted scope.prepared notes.selected result.completion result.checked.combined with
    | error error => simp [phase] at history
    | ok plan => simpa [phase] using history
  have comparison : CheckedHistory.planFinalization scope.prepared receipts result.checked.combined =
      .ok (result.completion, parent) := by
    simp [CheckedHistory.planFinalization, chosen, folded, ← native, stages]
  obtain ⟨read, combined, ordinary⟩ := CheckedHistory.planFinalization_success comparison
  exact ⟨header, binding, sameReceipts, read, combined, by
    simp [CheckedHistory.finalize, ordinary, first, last]⟩

/-- Local Sapling completion rejects native authorization payloads even on
otherwise unrelated receipts. -/
theorem finishFor_noSaplingAttachments {mode blake sinsemilla pedersen scope receipts result}
    {sprout : Option (SproutReady scope)} (isLocal : mode.localSapling = true)
    (accepted : finishFor mode blake sinsemilla pedersen scope receipts sprout = .ok result) :
    ∀ receipt ∈ result.receipts, receipt.saplingAuthorization = none ∧ receipt.saplingV4Authorization = none := by
  obtain ⟨_, _, _, _, _, _, returned, _, _, _, _, _, _, _, modern, _, v4, _⟩ :=
    finishFor_success_checks mode blake scope receipts result accepted
  intro receipt member
  rw [returned] at member
  have absent {α : Type} {attachment : Receipt → Option α}
      (checked : checkNoAttachment attachment receipts = .ok ()) : attachment receipt = none := by
    unfold checkNoAttachment at checked
    split at checked
    next all => exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp all receipt member)
    next => contradiction
  exact ⟨absent (by simpa [checkModernFor, isLocal] using modern),
    absent (by simpa [checkV4For, isLocal] using v4)⟩

private theorem finishFor_success_phases (mode : ReceiptMode)
    (blake : Zcash.Primitives.Blake2b256.Interpretation)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    {sprout : Option (SproutReady scope)}
    (accepted : finishFor mode blake sinsemilla pedersen scope receipts sprout = .ok result) :
    ∃ folded selection parent next,
      checkHeader blake scope = .ok result.checked ∧ result.checked.scope = scope ∧
      result.receipts = receipts ∧
      completeReceipts scope.prepared (mode.jobs scope) receipts 0 = .ok folded ∧
      selectSprout sprout folded = .ok result.completion ∧
      CheckedHistory.selectWindows scope.prepared = .ok selection ∧
      CheckedHistory.planCompleted scope.prepared selection result.completion result.checked.combined = .ok parent ∧
      Plan.eval blake parent = .ok next ∧ Plan.eval blake next = .ok (.ok result.after) := by
  obtain ⟨notes, parent, next, native, header, binding, returned, planned, built, selected,
    history, first, last, _⟩ := finishFor_success_checks mode blake scope receipts result accepted
  obtain ⟨chosen, _, folded, _⟩ := planNotesFor_success planned
  have nativeEq := (NoteTreeValidation.plan_success built).1
  have phases : CheckedHistory.planCompleted scope.prepared notes.selected result.completion
      result.checked.combined = .ok parent := by
    simp only [planHistory, binding] at history
    cases checked : CheckedHistory.planCompleted scope.prepared notes.selected
        result.completion result.checked.combined with
    | error error => simp [checked] at history
    | ok plan => simpa [checked] using history
  exact ⟨notes.native, notes.selected, parent, next, header, binding, returned,
    (CheckedHistory.readCompletionFor_ok folded).2, nativeEq ▸ selected, chosen, phases, first, last⟩

/-- Completion checks every receipt of the selected schedule, and the two
history phases install only the completion it actually returns. -/
theorem finishFor_success_steps (mode : ReceiptMode)
    (blake : Zcash.Primitives.Blake2b256.Interpretation)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    {sprout : Option (SproutReady scope)}
    (accepted : finishFor mode blake sinsemilla pedersen scope receipts sprout = .ok result) :
    ∃ folded, checkHeader blake scope = .ok result.checked ∧ result.checked.scope = scope ∧
      result.receipts = receipts ∧
      completeReceipts scope.prepared (mode.jobs scope) receipts 0 = .ok folded ∧
      selectSprout sprout folded = .ok result.completion ∧
      result.checked.combined.all (fun value => result.completion.blockCommitment == some value) = true ∧
      acceptPrepared scope.prepared result.completion = .ok result.after := by
  obtain ⟨folded, _, _, _, header, binding, returned, exactFold, selected, _, planned, first, last⟩ :=
    finishFor_success_phases mode blake scope receipts result accepted
  obtain ⟨_, _, _, _, combined, _, _, _, _, _, installed⟩ :=
    CheckedHistory.planCompleted_success_stages planned first last
  exact ⟨folded, header, binding, returned, exactFold, selected, combined,
    (CheckedHistory.install_sound installed).2⟩

theorem finishFor_success_exact_shapes {mode blake sinsemilla pedersen scope receipts result}
    {sprout : Option (SproutReady scope)}
    (accepted : finishFor mode blake sinsemilla pedersen scope receipts sprout = .ok result) :
    ExactNativeReceiptShapes result.prepared (mode.jobs result.checked.scope) result.receipts := by
  obtain ⟨folded, _, bound, returned, complete, _, _, _⟩ :=
    finishFor_success_steps mode blake scope receipts result accepted
  simpa only [Accepted.prepared, bound, returned] using
    (completeReceipts_success_source_completion _ _ _ _ folded complete).exactShapes

private theorem selectSprout_preserves_receipt_data {scope : Prepared}
    {sprout : Option (SproutReady scope)} {folded completion : Completion}
    (selected : selectSprout sprout folded = .ok completion) :
    completion = { folded with sprout := completion.sprout, trace := completion.trace } := by
  cases sprout with
  | none =>
      cases Except.ok.inj (by simpa only [selectSprout_none] using selected)
      cases folded
      rfl
  | some ready =>
      simp only [selectSprout, compareSprout] at selected
      split at selected
      · contradiction
      · split at selected
        · contradiction
        · cases Except.ok.inj selected
          rfl

/-- The selected receipt schedule and exact installation refine their source
rules. Local proof and signature authorization remain separate obligations. -/
theorem finishFor_success_source (mode : ReceiptMode)
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) (scope : Prepared)
    (receipts : List Receipt) (result : Accepted)
    (prepared : PreparedSource sha blake state cursor receivedAt scope)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    {sprout : Option (SproutReady scope)}
    (accepted : finishFor mode blake sinsemilla pedersen scope receipts sprout = .ok result) :
    SourceWith mode sha blake state cursor receivedAt result := by
  obtain ⟨folded, header, binding, returned, complete, selected, combined, installed⟩ :=
    finishFor_success_steps mode blake scope receipts result accepted
  refine ⟨by simpa only [binding] using prepared, checkHeader_success_source blake scope result.checked header,
    ⟨folded, ?_, selectSprout_preserves_receipt_data selected⟩, combined, ?_⟩
  · simpa only [Accepted.prepared, binding, returned] using
      completeReceipts_success_source_completion _ _ _ _ folded complete
  · simpa only [Accepted.prepared, binding] using acceptPrepared_success_completion_rules _ _ _ installed

/-- Every selected schedule extends exactly the supplied parent's interpreted
history and appends the original bytes with the actually installed roots. -/
theorem finishFor_success_history (mode : ReceiptMode)
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) (scope : Prepared)
    (receipts : List Receipt) (result : Accepted) (blocks : List CheckedHistory.AcceptedOccurrence)
    (prepared : PreparedSource sha blake state cursor receivedAt scope)
    (ancestry : CheckedHistory.HistoryOf blake blocks state)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    {sprout : Option (SproutReady scope)}
    (accepted : finishFor mode blake sinsemilla pedersen scope receipts sprout = .ok result) :
    CheckedHistory.HistoryOf blake (blocks ++ [
      ⟨cursor.bytes.extract cursor.position cursor.limit, result.commitments.projection.block,
        state.height + 1, CheckedHistory.PoolRoots.ofState result.after⟩]) result.after := by
  obtain ⟨_, _, _, _, _, binding, _, _, _, choice, planned, first, last⟩ :=
    finishFor_success_phases mode blake scope receipts result accepted
  have prior : CheckedHistory.HistoryOf blake blocks scope.prepared.before :=
    prepared.binding.1.symm ▸ ancestry
  have extended := CheckedHistory.planCompleted_epoch_step
    (cursor.bytes.extract cursor.position cursor.limit) prior choice planned first last
  simpa only [Accepted.commitments, binding, prepared.binding.1, prepared.binding.2.1] using extended

/-- Pure completion composes the checked original header with receipt
association and the existing accepted-state rules. -/
theorem finish_success_source
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) (scope : Prepared)
    (receipts : List Receipt) (result : Accepted)
    (preparedSource : PreparedSource sha blake state cursor receivedAt scope)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen} (accepted : finish blake sinsemilla pedersen scope receipts = .ok result) :
    Source sha blake state cursor receivedAt result := by
  obtain ⟨header, sameScope, sameReceipts, completed, combined, finalized⟩ :=
    finish_success_steps blake scope receipts result accepted
  obtain ⟨completion, sameFold, installed⟩ := CheckedHistory.finalize_success_completion finalized
  have sameCompletion : completion = result.completion := Except.ok.inj (sameFold.symm.trans completed)
  subst completion
  refine ⟨?_, checkHeader_success_source blake scope result.checked header, ?_, combined, ?_⟩
  · simpa only [sameScope] using preparedSource
  · simpa only [sameScope, sameReceipts] using completeReceipts_success_source_completion _ _ _ _ _ completed
  · simpa only [sameScope] using acceptPrepared_success_completion_rules _ _ _ installed

/-- The state installed by exact mixed completion extends the interpreted
history over this same block and its installed pool roots. It needs the
parent's ancestry; no native history-append interpretation is required. -/
theorem finish_success_history
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) (scope : Prepared)
    (receipts : List Receipt) (result : Accepted) (blocks : List CheckedHistory.AcceptedOccurrence)
    (prepared : PreparedSource sha blake state cursor receivedAt scope)
    (ancestry : CheckedHistory.HistoryOf blake blocks state)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen} (accepted : finish blake sinsemilla pedersen scope receipts = .ok result) :
    CheckedHistory.HistoryOf blake (blocks ++ [
      ⟨cursor.bytes.extract cursor.position cursor.limit, result.commitments.projection.block,
        state.height + 1, CheckedHistory.PoolRoots.ofState result.after⟩]) result.after := by
  obtain ⟨_, sameScope, _, _, _, finalized⟩ := finish_success_steps blake scope receipts result accepted
  have binding := prepared.binding
  have prior : CheckedHistory.HistoryOf blake blocks scope.prepared.before := binding.1.symm ▸ ancestry
  have interpreted := CheckedHistory.finalize_epoch_step
    (cursor.bytes.extract cursor.position cursor.limit) prior finalized
  simpa only [Accepted.commitments, sameScope, binding.1, binding.2.1] using interpreted

/-- The shared execution decomposition used by both source construction and
the public operational bridge. -/
private theorem prepareFromResult_success_steps (state : State)
    (commitments : MixedBlockCommitments.Result) (receivedAt : Nat) (scope : Prepared)
    (accepted : prepareFromResult state commitments receivedAt = .ok scope) :
    scope.commitments = commitments ∧
      commitments.transactionTree.root = commitments.projection.block.merkleRoot ∧
        selectPolicy state.profile (candidate state) = .selected scope.selected ∧
          PreparationBinding state commitments.projection.block scope.prepared ∧
            scope.prepared.effective = scope.selected ∧
              prepareBlock state commitments.projection.block receivedAt = .ok scope.prepared := by
  have boundary : nu8Preflight state = false := by
    cases h : nu8Preflight state <;> simp [prepareFromResult, h] at accepted ⊢
  simp only [prepareFromResult, boundary, Bool.false_eq_true, ↓reduceIte,
    bind, pure, Except.bind, Except.pure] at accepted
  by_cases roots : commitments.transactionTree.root = commitments.projection.block.merkleRoot
  · cases selection : selectPolicy state.profile (candidate state) with
    | selected selected =>
        cases preflight : NoteTreeValidation.preflight state selected.orchard selected.ironwood with
        | error error =>
            simp [selectNextPolicy, roots, selection, preflight] at accepted
        | ok passed =>
          cases passed
          cases preparation : prepareBlock state commitments.projection.block receivedAt with
          | ok prepared =>
              by_cases era : prepared.era = selected.era
              · by_cases policy : prepared.effective = selected
                · have same : ⟨commitments, selected, prepared⟩ = scope := by
                    simpa [prepareFromResult, selectNextPolicy, roots, selection, preflight, preparation, era, policy]
                      using accepted
                  cases same
                  refine ⟨rfl, roots, ?_, ?_, policy, rfl⟩
                  · simp
                  · exact prepareBlock_success_binding state commitments.projection.block receivedAt prepared preparation
                · simp [selectNextPolicy, roots, selection, preflight, preparation, era, policy] at accepted
              · simp [selectNextPolicy, roots, selection, preflight, preparation, era] at accepted
          | error error => simp [selectNextPolicy, roots, selection, preflight, preparation] at accepted
    | invalidDeployment => simp [selectNextPolicy, roots, selection] at accepted
    | unresolvedCandidate => simp [selectNextPolicy, roots, selection] at accepted
    | unsupportedNu7 => simp [selectNextPolicy, roots, selection] at accepted
    | unsupportedNu8 => simp [selectNextPolicy, roots, selection] at accepted
  · simp [roots] at accepted
/-- The maintained preparation cannot accept without the policy-selected
hash-free parent checks, independently of later receipt and root checks. -/
theorem prepareFromResult_preflight (state : State) (commitments : MixedBlockCommitments.Result)
    (receivedAt : Nat) (scope : Prepared)
    (accepted : prepareFromResult state commitments receivedAt = .ok scope) :
    NoteTreeValidation.preflight state scope.selected.orchard scope.selected.ironwood = .ok () := by
  have boundary : nu8Preflight state = false := by
    cases h : nu8Preflight state <;> simp [prepareFromResult, h] at accepted ⊢
  simp only [prepareFromResult, boundary, Bool.false_eq_true, ↓reduceIte,
    bind, pure, Except.bind, Except.pure] at accepted
  by_cases roots : commitments.transactionTree.root = commitments.projection.block.merkleRoot
  · cases selection : selectPolicy state.profile (candidate state) with
    | selected selected =>
      cases preflight : NoteTreeValidation.preflight state selected.orchard selected.ironwood with
      | error error =>
        simp [selectNextPolicy, roots, selection, preflight] at accepted
      | ok passed =>
        cases passed
        cases preparation : prepareBlock state commitments.projection.block receivedAt with
        | error error =>
          simp [selectNextPolicy, roots, selection, preflight, preparation] at accepted
        | ok prepared =>
          by_cases era : prepared.era = selected.era
          · by_cases policy : prepared.effective = selected
            · have same : (⟨commitments, selected, prepared⟩ : Prepared) = scope := by
                simpa [prepareFromResult, selectNextPolicy, roots, selection, preflight, preparation, era, policy]
                  using accepted
              cases same
              exact preflight
            · simp [selectNextPolicy, roots, selection, preflight, preparation, era, policy] at accepted
          · simp [selectNextPolicy, roots, selection, preflight, preparation, era] at accepted
    | invalidDeployment => simp [selectNextPolicy, roots, selection] at accepted
    | unresolvedCandidate => simp [selectNextPolicy, roots, selection] at accepted
    | unsupportedNu7 => simp [selectNextPolicy, roots, selection] at accepted
    | unsupportedNu8 => simp [selectNextPolicy, roots, selection] at accepted
  · simp [roots] at accepted
/-- Successful maintained preparation establishes local canonical geometry
and derived count for each pool selected by the actual next policy. -/
theorem prepareFromResult_checkedGeometry (state : State) (commitments : MixedBlockCommitments.Result)
    (receivedAt : Nat) (scope : Prepared)
    (accepted : prepareFromResult state commitments receivedAt = .ok scope) :
    (scope.selected.orchard = true →
      ∃ frontier : Zcash.Pools.Orchard.NoteTree.Frontier Zcash.Pools.Orchard.NoteTree.Node
          Zcash.Pools.Orchard.NoteTree.depth,
        Zcash.Pools.Orchard.NoteTree.Codec.Format state.orchard.current.frontier frontier ∧
          frontier.count = state.orchard.current.leafCount) ∧
    (scope.selected.ironwood = true →
      ∃ frontier : Zcash.Pools.Orchard.NoteTree.Frontier Zcash.Pools.Orchard.NoteTree.Node
          Zcash.Pools.Orchard.NoteTree.depth,
        Zcash.Pools.Orchard.NoteTree.Codec.Format state.ironwood.current.frontier frontier ∧
          frontier.count = state.ironwood.current.leafCount) := by
  have checks := NoteTreeValidation.preflight_sound
    (prepareFromResult_preflight state commitments receivedAt scope accepted)
  constructor
  · intro active
    obtain ⟨frontier, checked⟩ := checks.1 active
    exact ⟨frontier, (NoteTreeValidation.checkParent_sound checked).2⟩
  · intro active
    obtain ⟨frontier, checked⟩ := checks.2 active
    exact ⟨frontier, (NoteTreeValidation.checkParent_sound checked).2⟩


/-- Local preflight errors are returned before historical admission. -/
theorem prepareFromResult_preflight_error (state : State) (commitments : MixedBlockCommitments.Result)
    (receivedAt : Nat) (selected : Policy) (error : NoteTreeValidation.Error)
    (roots : commitments.transactionTree.root = commitments.projection.block.merkleRoot)
    (selection : selectPolicy state.profile (candidate state) = .selected selected)
    (failed : NoteTreeValidation.preflight state selected.orchard selected.ironwood = .error error) :
    prepareFromResult state commitments receivedAt = .error (.noteTree error) := by
  have selectedAt : selectAt state.profile.consensus ⟨⟨state.height⟩, state.height + 1⟩ =
      .selected selected := by
    by_cases valid : validDeployment state.profile = true
    · simpa [selectPolicy, checkDeployment, valid, candidate] using selection
    · simp [selectPolicy, checkDeployment, valid] at selection
  have boundary : nu8Preflight state = false := by
    cases h : nu8Preflight state with
    | false => rfl
    | true =>
      rw [nu8Preflight_selectAt state h] at selectedAt
      cases selectedAt
  simp [prepareFromResult, boundary, selectNextPolicy, roots, selection, failed]


/-- Successful component preparation establishes all executable guards, but
requires a separate exact-source premise before it can be treated as an
original-byte construction. -/
theorem prepareFromResult_success (state : State) (commitments : MixedBlockCommitments.Result)
    (receivedAt : Nat) (scope : Prepared)
    (accepted : prepareFromResult state commitments receivedAt = .ok scope) :
    scope.commitments = commitments ∧
      commitments.transactionTree.root = commitments.projection.block.merkleRoot ∧
        selectPolicy state.profile (candidate state) = .selected scope.selected ∧
          PreparationBinding state commitments.projection.block scope.prepared ∧
            scope.prepared.effective = scope.selected := by
  obtain ⟨sameCommitments, roots, selection, binding, policy, _⟩ :=
    prepareFromResult_success_steps state commitments receivedAt scope accepted
  exact ⟨sameCommitments, roots, selection, binding, policy⟩

/-- Mixed preparation success retains the exact ordinary preparation call on
the same source-derived candidate and the actual receipt time. -/
theorem prepareFromResult_success_preparation (state : State)
    (commitments : MixedBlockCommitments.Result) (receivedAt : Nat) (scope : Prepared)
    (accepted : prepareFromResult state commitments receivedAt = .ok scope) :
    prepareBlock state scope.commitments.projection.block receivedAt = .ok scope.prepared := by
  obtain ⟨sameCommitments, _, _, _, _, preparation⟩ :=
    prepareFromResult_success_steps state commitments receivedAt scope accepted
  simpa [sameCommitments] using preparation

/-- Pairing the component result with the central exact-source relation is the
point at which the contextual preparation becomes source-bound. -/
theorem prepareFromResult_success_source
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (commitments : MixedBlockCommitments.Result) (scope : Prepared)
    (source : MixedBlockCommitments.Source sha blake cursor commitments)
    (accepted : prepareFromResult state commitments receivedAt = .ok scope) :
    PreparedSource sha blake state cursor receivedAt scope := by
  obtain ⟨sameCommitments, roots, selection, binding, policy⟩ :=
    prepareFromResult_success state commitments receivedAt scope accepted
  have preparation := prepareFromResult_success_preparation state commitments receivedAt scope accepted
  refine {
    commitments := by simpa [sameCommitments] using source
    transactionRoot := by simpa [sameCommitments] using roots
    selectedPolicy := selection
    binding := by simpa [sameCommitments] using binding
    effectivePolicy := policy
    admission := ?_
  }
  exact prepareBlock_success_admission state scope.commitments.projection.block
    receivedAt scope.prepared preparation

/-- Exact construction followed by preparation is source-bound; this is the
only preparation theorem that turns a mixed commitment result into an
original-byte claim. -/
theorem prepare_success_source
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) (scope : Prepared)
    (accepted : prepare sha blake state cursor receivedAt = .ok scope) :
    PreparedSource sha blake state cursor receivedAt scope := by
  have boundary : nu8Preflight state = false := by
    cases h : nu8Preflight state <;> simp [prepare, h] at accepted ⊢
  simp only [prepare, boundary, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind] at accepted
  cases decoded : MixedBlockCommitments.decodeExact sha blake cursor with
  | error error => simp [decoded] at accepted
  | ok commitments =>
      have prepared : prepareFromResult state commitments receivedAt = .ok scope := by
        simpa [prepare, decoded] using accepted
      exact prepareFromResult_success_source sha blake state cursor receivedAt commitments scope
        (MixedBlockCommitments.decodeExact_sound sha blake decoded) prepared

/-- Pure raw preparation retains the exact ordinary preparation equation for
the source-derived block and received time. -/
theorem prepare_success_preparation
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) (scope : Prepared)
    (accepted : prepare sha blake state cursor receivedAt = .ok scope) :
    prepareBlock state scope.commitments.projection.block receivedAt = .ok scope.prepared := by
  have boundary : nu8Preflight state = false := by
    cases h : nu8Preflight state <;> simp [prepare, h] at accepted ⊢
  simp only [prepare, boundary, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind] at accepted
  cases decoded : MixedBlockCommitments.decodeExact sha blake cursor with
  | error error => simp [decoded] at accepted
  | ok commitments =>
      have scopedPreparation : prepareFromResult state commitments receivedAt = .ok scope := by
        simpa [prepare, decoded] using accepted
      exact prepareFromResult_success_preparation state commitments receivedAt scope scopedPreparation

/-- Pure raw preparation carries independent ordinary admission for the same
source-derived candidate and prepared aggregates. -/
theorem prepare_success_admission
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) (scope : Prepared)
    (accepted : prepare sha blake state cursor receivedAt = .ok scope) :
    SourceBlockAdmission state scope.commitments.projection.block receivedAt scope.prepared.era
      scope.prepared.feeTotal scope.prepared.deferredNetChange scope.prepared.totalSubsidy
      scope.prepared.nextNsmValueBalance :=
  prepareBlock_success_admission state scope.commitments.projection.block receivedAt scope.prepared
    (prepare_success_preparation sha blake state cursor receivedAt scope accepted)

/-- Success of the public raw endpoint derives the exact block construction,
transaction-root/header equality, next-height policy, parent authorization
component, receipt association, and accepted completion rules for one result. -/
theorem validateExact_success_source
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) (result : Accepted)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen} (accepted : validateExact sha blake sinsemilla pedersen state cursor receivedAt receipts = .ok result) :
    Source sha blake state cursor receivedAt result := by
  cases prepared : prepare sha blake state cursor receivedAt with
  | error error => simp [validateExact, prepared] at accepted
  | ok scope =>
      have finished : finish blake sinsemilla pedersen scope (receipts scope.prepared) = .ok result := by
        simpa [validateExact, prepared] using accepted
      exact finish_success_source sha blake state cursor receivedAt scope (receipts scope.prepared) result
        (prepare_success_source sha blake state cursor receivedAt scope prepared) finished

/-- Full raw validation preserves the ordinary preparation equation for the
scope actually installed by the accepted result. -/
theorem validateExact_success_preparation
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) (result : Accepted)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen} (accepted : validateExact sha blake sinsemilla pedersen state cursor receivedAt receipts = .ok result) :
    prepareBlock state result.commitments.projection.block receivedAt = .ok result.prepared := by
  cases prepared : prepare sha blake state cursor receivedAt with
  | error error => simp [validateExact, prepared] at accepted
  | ok scope =>
      have finished : finish blake sinsemilla pedersen scope (receipts scope.prepared) = .ok result := by
        simpa [validateExact, prepared] using accepted
      obtain ⟨_, sameScope, _, _, _, _⟩ := finish_success_steps blake scope
        (receipts scope.prepared) result finished
      have ordinary := prepare_success_preparation sha blake state cursor receivedAt scope prepared
      simpa only [Accepted.commitments, Accepted.prepared, sameScope] using ordinary

/-- Full raw validation exposes independent admission for the actual
source-derived candidate and its installed preparation aggregates. -/
theorem validateExact_success_admission
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) (result : Accepted)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen} (accepted : validateExact sha blake sinsemilla pedersen state cursor receivedAt receipts = .ok result) :
    SourceBlockAdmission state result.commitments.projection.block receivedAt result.prepared.era
      result.prepared.feeTotal result.prepared.deferredNetChange result.prepared.totalSubsidy
      result.prepared.nextNsmValueBalance :=
  prepareBlock_success_admission state result.commitments.projection.block receivedAt result.prepared
    (validateExact_success_preparation sha blake state cursor receivedAt receipts result accepted)

/-- With a truthful associated BLAKE2b reply, staged header checking is exactly
the pure header check; the result still carries no externally supplied combined
value. -/
theorem checkHeaderM_truthful (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      List Zcash.Primitives.Blake2b256.Batch.Reply)
    (truth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful blake requests (exchange requests))
    (job : Nat) (scope : Prepared) :
    checkHeaderM (m := Id) exchange job scope = checkHeader blake scope := by
  cases selected : scope.selected.headerRoot with
  | historyAndAuthorization =>
      cases parent : scope.prepared.before.history with
      | none => simp [checkHeaderM, checkHeader, selected, parent]
      | some history =>
          have combined := Zcash.Commitments.HistoryAuthorization.combineM_truthful blake exchange truth
            job history.root scope.commitments.authorizationRoot
          simp [checkHeaderM, checkHeader, selected, parent, combined]
  | unchecked => simp [checkHeaderM, checkHeader, selected]
  | sapling => simp [checkHeaderM, checkHeader, selected]
  | activationZero => simp [checkHeaderM, checkHeader, selected]
  | parentHistory => simp [checkHeaderM, checkHeader, selected]

private theorem finishForM_proofInputs (mode : ReceiptMode)
    (exchange : List Request → List Reply)
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (job noteJob : Nat) (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    {sprout : Option (SproutReady scope)}
    (accepted : finishForM (m := Id) mode exchange historyExchange noteExchange saplingExchange job noteJob
        scope receipts sprout = .ok result) :
    result.checked.scope = scope ∧ result.receipts = receipts ∧
      checkModernForM (m := Id) mode exchange job scope receipts = .ok () ∧
      checkV4ForM (m := Id) mode exchange job scope receipts = .ok () ∧
      ∃ inventory, JoinSplitPlan.checkM (m := Id) joinSplitSha exchange job scope.prepared
        scope.commitments.projection receipts = .ok inventory := by
  have mapId {α β : Type} (f : α → β) (value : Id α) : f <$> value = f value := rfl
  obtain ⟨bound, finished, rfl⟩ :
      ∃ bound, finishBoundM (m := Id) mode exchange historyExchange noteExchange saplingExchange job noteJob
        scope receipts sprout = .ok bound ∧ bound.val = result := by
    cases staged : finishBoundM (m := Id) mode exchange historyExchange noteExchange saplingExchange job noteJob
        scope receipts sprout with
    | error e => simp [finishForM, staged, Except.map] at accepted
    | ok bound =>
      exact ⟨bound, rfl, Except.ok.inj (by simpa only [finishForM, mapId, staged, Except.map] using accepted)⟩
  simp only [finishBoundM, withHistoryPlanM, bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont,
    ExceptT.pure, pure, mapId, Except.mapError] at finished
  cases header : checkHeaderM (m := Id) exchange job scope with
  | error e => simp [header] at finished
  | ok checked =>
    cases trees : SaplingTreeStaged.run (m := Id) saplingExchange (saplingContext noteJob scope)
        (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) with
    | error e => simp [header, trees] at finished
    | ok tree =>
      cases tree with
      | error e => simp [header, trees] at finished
      | ok computed =>
        cases notes : planNotesFor mode scope receipts with
        | error e => simp [header, trees, notes] at finished
        | ok notes =>
          cases modern : checkModernForM (m := Id) mode exchange job scope receipts with
          | error e => simp [header, trees, notes, modern] at finished
          | ok u =>
            cases u
            cases scripts : ScriptExecution.checkM (m := Id) exchange job scope.commitments.projection
                scope.prepared receipts with
            | error e => simp [header, trees, notes, modern, scripts] at finished
            | ok u =>
              cases v4 : checkV4ForM (m := Id) mode exchange job scope receipts with
              | error e => simp [header, trees, notes, modern, scripts, v4] at finished
              | ok passed =>
                cases passed
                cases sproutGate : JoinSplitPlan.checkM (m := Id) joinSplitSha exchange job scope.prepared
                    scope.commitments.projection receipts with
                | error e => simp [header, trees, notes, modern, scripts, v4, sproutGate] at finished
                | ok inventory =>
                  simp only [header, trees, notes, modern, scripts, v4, sproutGate] at finished
                  repeat' first | contradiction | split at finished
                  cases finished
                  exact ⟨rfl, rfl, rfl, rfl, ⟨inventory, rfl⟩⟩

/-- The actual staged exchanges passed both new comparisons on the same
prepared source and receipts. This inversion requires no exchange truth. -/
theorem finishM_proofInputs
    (exchange : List Request → List Reply)
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (job noteJob : Nat) (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    {sprout : Option (SproutReady scope)}
    (accepted : finishM (m := Id) exchange historyExchange noteExchange saplingExchange job noteJob
        scope receipts sprout = .ok result) :
    result.checked.scope = scope ∧ result.receipts = receipts ∧
      SaplingV4.checkM (m := Id) exchange job scope.prepared scope.commitments.projection receipts = .ok () ∧
      ∃ inventory, JoinSplitPlan.checkM (m := Id) joinSplitSha exchange job scope.prepared
        scope.commitments.projection receipts = .ok inventory :=
  let ⟨bound, returned, _, v4, joinsplit⟩ := finishForM_proofInputs .native exchange historyExchange
    noteExchange saplingExchange job noteJob scope receipts result accepted
  ⟨bound, returned, v4, joinsplit⟩

private theorem checkModernForM_sound (mode : ReceiptMode) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (exchange : List Request → List Reply) (truth : ∀ reqs, Truthful blake reqs (exchange reqs))
    (job : Nat) (scope : Prepared) (receipts : List Receipt)
    (done : checkModernForM (m := Id) mode exchange job scope receipts = .ok ()) :
    checkModernFor mode blake scope receipts = .ok () := by
  cases isLocal : mode.localSapling with
  | true =>
      simpa [checkModernFor, isLocal] using
        (show checkNoAttachment Receipt.saplingAuthorization receipts = .ok () from by
          simpa [checkModernForM, isLocal] using done)
  | false =>
      simp [checkModernForM, isLocal] at done
      simpa [checkModernFor, isLocal] using
        SaplingAuthorization.checkM_sound blake exchange truth job _ receipts done

private theorem checkV4ForM_sound (mode : ReceiptMode) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (exchange : List Request → List Reply) (truth : ∀ reqs, Truthful blake reqs (exchange reqs))
    (job : Nat) (scope : Prepared) (receipts : List Receipt)
    (done : checkV4ForM (m := Id) mode exchange job scope receipts = .ok ()) :
    checkV4For mode blake scope receipts = .ok () := by
  cases isLocal : mode.localSapling with
  | true =>
      simpa [checkV4For, isLocal] using
        (show checkNoAttachment Receipt.saplingV4Authorization receipts = .ok () from by
          simpa [checkV4ForM, isLocal] using done)
  | false =>
      simp [checkV4ForM, isLocal] at done
      simpa [checkV4For, isLocal] using
        SaplingV4.checkM_sound blake exchange truth job _ _ _ done

private theorem proofInputs_sound (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (exchange : List Request → List Reply) (truth : ∀ reqs, Truthful blake reqs (exchange reqs))
    (job : Nat) (scope : Prepared) (receipts : List Receipt) (inventory : JoinSplitPlan.Inventory)
    (v4 : SaplingV4.checkM (m := Id) exchange job scope.prepared scope.commitments.projection receipts = .ok ())
    (joinsplit : JoinSplitPlan.checkM (m := Id) joinSplitSha exchange job scope.prepared
      scope.commitments.projection receipts = .ok inventory) :
    SaplingV4.check blake scope.prepared scope.commitments.projection receipts = .ok () ∧
      JoinSplitPlan.check Zcash.Primitives.Sha256.hash blake scope.prepared
        scope.commitments.projection receipts = .ok inventory :=
  ⟨SaplingV4.checkM_sound blake exchange truth job _ _ _ v4,
    JoinSplitPlan.checkM_sound Zcash.Primitives.Sha256.hash blake joinSplitSha exchange
      (Zcash.Primitives.Sha256.Batch.ideal_truthful _) truth job _ _ _ inventory joinsplit⟩

/-- Only the authorization BLAKE exchange needs a truth premise to read back
the exact successful checks on the returned source; the SHA exchange is local. -/
theorem finishM_sourceProofInputs
    (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (exchange : List Request → List Reply) (truth : ∀ reqs, Truthful blake reqs (exchange reqs))
    {historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply)}
    {noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)}
    {saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)}
    {job noteJob scope receipts result} {sprout : Option (SproutReady scope)}
    (accepted : finishM (m := Id) exchange historyExchange noteExchange saplingExchange job noteJob
        scope receipts sprout = .ok result) :
    SaplingV4.check blake result.prepared result.commitments.projection result.receipts = .ok () ∧
      ∃ inventory, JoinSplitPlan.check Zcash.Primitives.Sha256.hash blake result.prepared
        result.commitments.projection result.receipts = .ok inventory := by
  obtain ⟨scopeEq, receiptEq, stagedV4, inventory, stagedJoinSplit⟩ :=
    finishM_proofInputs exchange historyExchange noteExchange saplingExchange job noteJob scope receipts result accepted
  obtain ⟨v4, joinsplit⟩ := proofInputs_sound blake exchange truth job scope receipts inventory stagedV4 stagedJoinSplit
  simpa only [Accepted.prepared, Accepted.commitments, scopeEq, receiptEq] using
    And.intro v4 (Exists.intro inventory joinsplit)

/-- Truthful, associated staging exchanges refine pure completion in the
same receipt mode, preserving the returned occurrence and installed state. -/
theorem finishForM_success_truthful (mode : ReceiptMode) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (exchange : List Request → List Reply) (truth : ∀ requests, Truthful blake requests (exchange requests))
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, historyExchange call request = .ok replies →
      Truthful blake [request] replies)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla noteExchange)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    (job noteJob : Nat) (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    {sprout : Option (SproutReady scope)}
    (accepted : finishForM (m := Id) mode exchange historyExchange noteExchange saplingExchange job noteJob scope receipts sprout = .ok result) :
    finishFor mode blake sinsemilla pedersen scope receipts sprout = .ok result := by
  obtain ⟨_, _, modernPass, v4Pass, inventory, jsPass⟩ :=
    finishForM_proofInputs mode exchange historyExchange noteExchange saplingExchange job noteJob scope receipts result accepted
  have sapling := checkModernForM_sound mode blake exchange truth job scope receipts modernPass
  have v4 := checkV4ForM_sound mode blake exchange truth job scope receipts v4Pass
  have js := JoinSplitPlan.checkM_sound Zcash.Primitives.Sha256.hash blake joinSplitSha exchange
    (Zcash.Primitives.Sha256.Batch.ideal_truthful _) truth job _ _ _ inventory jsPass
  have truthfulHeader := checkHeaderM_truthful blake exchange truth job scope
  have mapId {α β : Type} (f : α → β) (value : Id α) : f <$> value = f value := rfl
  simp only [finishForM, finishBoundM, withHistoryPlanM, bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont,
    ExceptT.pure, pure, mapId, truthfulHeader, modernPass, v4Pass, jsPass] at accepted
  cases header : checkHeader blake scope with
  | error error => simp [header] at accepted
  | ok checked =>
    obtain ⟨computed, treeRun⟩ : ∃ t, SaplingTreeStaged.run (m := Id) saplingExchange
        (saplingContext noteJob scope) (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) =
          .ok (.ok t) := by
      cases sent : SaplingTreeStaged.run (m := Id) saplingExchange (saplingContext noteJob scope)
          (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) with
      | error e => simp [header, sent] at accepted
      | ok tree =>
        cases tree with
        | error e => simp [header, sent] at accepted
        | ok value => exact ⟨value, rfl⟩
    have treeEval := SaplingTreeStaged.run_sound saplingTruth (saplingContext noteJob scope) treeRun
    rw [treeRun] at accepted
    cases notesEq : planNotesFor mode scope receipts with
    | error error => simp [header, notesEq] at accepted
    | ok notes =>
      have executed : ScriptExecution.checkM (m := Id) exchange job scope.commitments.projection
          scope.prepared receipts = .ok () := by
        cases gate : ScriptExecution.checkM (m := Id) exchange job scope.commitments.projection
            scope.prepared receipts with
        | error e => simp [header, notesEq, gate] at accepted
        | ok u => cases u; rfl
      have script := ScriptExecution.checkM_sound blake exchange truth job _ _ _ executed
      rw [executed] at accepted
      cases noteRun : NoteTreeStaged.run (m := Id) noteExchange (noteContext noteJob scope)
          (NoteTreeValidation.plan notes.inputs notes.native) with
      | error error => simp [header, notesEq, noteRun] at accepted
      | ok built =>
        have noteEval := NoteTreeStaged.run_sound noteTruth (noteContext noteJob scope) noteRun
        cases built with
        | error error => simp [header, notesEq, noteRun] at accepted
        | ok completion =>
          obtain ⟨completed, compared⟩ : ∃ c, compareSapling completion computed = .ok c := by
            cases comp : compareSapling completion computed with
            | error e => simp [header, notesEq, noteRun, comp] at accepted
            | ok value => exact ⟨value, rfl⟩
          have same := (compareSapling_success compared).1
          subst completed
          simp only [header, notesEq, noteRun, Except.mapError, compared] at accepted
          cases choice : selectSprout sprout completion with
          | error e => simp [choice] at accepted
          | ok selected =>
            cases historyEq : planHistory checked notes selected with
            | error error => simp [choice, historyEq] at accepted
            | ok parent =>
              cases parentRun : HistoryStaged.run (m := Id) historyExchange job .parent parent with
              | error error => simp [choice, historyEq, parentRun] at accepted
              | ok next =>
                cases nextRun : HistoryStaged.run (m := Id) historyExchange job .next next with
                | error error => simp [choice, historyEq, parentRun, nextRun] at accepted
                | ok installed =>
                  have parentEval := HistoryStaged.run_success_eval historyExchange historyTruth job .parent parentRun
                  have nextEval := HistoryStaged.run_success_eval historyExchange historyTruth job .next nextRun
                  cases installed with
                  | error error => simp [choice, historyEq, parentRun, nextRun] at accepted
                  | ok after =>
                    have staged : (Except.ok ⟨⟨scope, checked.combined⟩, receipts, selected, after⟩ : Except Error Accepted) =
                        .ok result := by
                      simp [choice, historyEq, parentRun, nextRun] at accepted
                      first | exact accepted | exact congrArg Except.ok accepted
                    simpa [finishFor, finishBound, header, treeEval, notesEq, sapling, script, v4, js, noteEval, compared, choice, historyEq,
                      parentEval, nextEval] using staged

/-- Association checks do not imply primitive truth. In addition to both
BLAKE2b channels, use truthful Sinsemilla and Pedersen replies at the exact note stages. -/
theorem finishM_success_selection_truthful (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (exchange : List Request → List Reply) (truth : ∀ requests, Truthful blake requests (exchange requests))
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, historyExchange call request = .ok replies →
      Truthful blake [request] replies)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla noteExchange)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    (job noteJob : Nat) (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    {sprout : Option (SproutReady scope)}
    (accepted : finishM (m := Id) exchange historyExchange noteExchange saplingExchange job noteJob scope receipts sprout = .ok result) :
    finish blake sinsemilla pedersen scope receipts sprout = .ok result :=
  finishForM_success_truthful .native blake exchange truth historyExchange historyTruth
    noteExchange noteTruth saplingExchange saplingTruth job noteJob scope receipts result accepted

theorem finishM_success_truthful (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (exchange : List Request → List Reply) (truth : ∀ requests, Truthful blake requests (exchange requests))
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, historyExchange call request = .ok replies →
      Truthful blake [request] replies)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla noteExchange)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    (job noteJob : Nat) (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    (accepted : finishM (m := Id) exchange historyExchange noteExchange saplingExchange job noteJob scope receipts = .ok result) :
    finish blake sinsemilla pedersen scope receipts = .ok result :=
  finishM_success_selection_truthful blake exchange truth historyExchange historyTruth noteExchange noteTruth
    saplingExchange saplingTruth job noteJob scope receipts result accepted

private theorem prepareExactM_success_fromResult
    {shaExchange blakeExchange job state cursor receivedAt scope}
    (prepared : prepareExactM (m := Id) shaExchange blakeExchange job state cursor receivedAt = .ok scope) :
    ∃ commitments,
      MixedBlockCommitments.Staged.decodeExactM (m := Id) shaExchange blakeExchange job cursor =
        .ok commitments ∧
      prepareFromResult state commitments receivedAt = .ok scope := by
  have boundary : nu8Preflight state = false := by
    cases h : nu8Preflight state <;> simp [prepareExactM, h] at prepared ⊢
  cases decoded : MixedBlockCommitments.Staged.decodeExactM (m := Id) shaExchange blakeExchange job cursor with
  | error error => simp [prepareExactM, boundary, decoded, bind, pure] at prepared
  | ok commitments =>
    exact ⟨commitments, rfl, by simpa [prepareExactM, boundary, decoded, bind, pure] using prepared⟩

/-- Staged preparation uses the ordinary ordered preparation on exactly the
block in the returned scope. Original-byte binding uses the separate exchange
truth and resource premises of `prepareExactM_success_source`. -/
theorem prepareExactM_success_preparation
    {shaExchange blakeExchange job state cursor receivedAt scope}
    (prepared : prepareExactM (m := Id) shaExchange blakeExchange job state cursor receivedAt = .ok scope) :
    prepareBlock state scope.commitments.projection.block receivedAt = .ok scope.prepared := by
  obtain ⟨commitments, _, ready⟩ := prepareExactM_success_fromResult prepared
  exact prepareFromResult_success_preparation state commitments receivedAt scope ready

theorem prepareExactM_success_source
    (sha : Zcash.Primitives.Sha256.Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request → List Zcash.Primitives.Sha256.Batch.Reply)
    (blakeExchange : List Request → List Reply)
    (shaTruth : ∀ requests, Zcash.Primitives.Sha256.Batch.Truthful sha requests (shaExchange requests))
    (blakeTruth : ∀ requests, Truthful blake requests (blakeExchange requests))
    (job : Nat) (state : State) {cursor : Zcash.Encoding.Fields.Cursor} {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact cursor = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan) (receivedAt : Nat)
    (scope : Prepared)
    (prepared : prepareExactM (m := Id) shaExchange blakeExchange job state cursor receivedAt = .ok scope) :
    PreparedSource sha blake state cursor receivedAt scope := by
  obtain ⟨commitments, decoded, ready⟩ := prepareExactM_success_fromResult prepared
  have raw := MixedBlockCommitments.Staged.decodeExactM_source
    sha blake shaExchange blakeExchange job planned count bound shaTruth blakeTruth decoded
  exact prepareFromResult_success_source sha blake state cursor receivedAt commitments scope raw ready

/-- The two checked stages used by the compiled probe establish the
whole-source and actual-parent validation relation, with the same residual
native receipt premises as the pure adapter. -/
theorem staged_success_source
    (sha : Zcash.Primitives.Sha256.Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request → List Zcash.Primitives.Sha256.Batch.Reply)
    (blakeExchange : List Zcash.Primitives.Blake2b256.Batch.Request → List Zcash.Primitives.Blake2b256.Batch.Reply)
    (shaTruth : ∀ requests, Zcash.Primitives.Sha256.Batch.Truthful sha requests (shaExchange requests))
    (blakeTruth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful blake requests (blakeExchange requests))
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, historyExchange call request = .ok replies →
      Truthful blake [request] replies)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla noteExchange)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    (job noteJob : Nat) (state : State) {cursor : Zcash.Encoding.Fields.Cursor} {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact cursor = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan) (receivedAt : Nat)
    (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    (prepared : prepareExactM (m := Id) shaExchange blakeExchange job state cursor receivedAt = .ok scope)
    (accepted : finishM (m := Id) blakeExchange historyExchange noteExchange saplingExchange job noteJob scope receipts = .ok result) :
    Source sha blake state cursor receivedAt result := by
  exact finish_success_source sha blake state cursor receivedAt scope receipts result
    (prepareExactM_success_source sha blake shaExchange blakeExchange shaTruth blakeTruth job state
      planned count bound receivedAt scope prepared)
    (finishM_success_truthful blake blakeExchange blakeTruth historyExchange historyTruth
      noteExchange noteTruth saplingExchange saplingTruth job noteJob scope receipts result accepted)

/-- Truthful staged construction and completion retain the ordinary
preparation equation for the scope actually installed by the result. -/
theorem staged_success_preparation
    (sha : Zcash.Primitives.Sha256.Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request → List Zcash.Primitives.Sha256.Batch.Reply)
    (blakeExchange : List Zcash.Primitives.Blake2b256.Batch.Request → List Zcash.Primitives.Blake2b256.Batch.Reply)
    (shaTruth : ∀ requests, Zcash.Primitives.Sha256.Batch.Truthful sha requests (shaExchange requests))
    (blakeTruth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful blake requests (blakeExchange requests))
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, historyExchange call request = .ok replies →
      Truthful blake [request] replies)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla noteExchange)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    (job noteJob : Nat) (state : State) {cursor : Zcash.Encoding.Fields.Cursor} {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact cursor = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan) (receivedAt : Nat)
    (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    (prepared : prepareExactM (m := Id) shaExchange blakeExchange job state cursor receivedAt = .ok scope)
    (accepted : finishM (m := Id) blakeExchange historyExchange noteExchange saplingExchange job noteJob scope receipts = .ok result) :
    prepareBlock state result.commitments.projection.block receivedAt = .ok result.prepared := by
  have boundary : nu8Preflight state = false := by
    cases h : nu8Preflight state <;> simp [prepareExactM, h] at prepared ⊢
  simp only [prepareExactM, boundary, Bool.false_eq_true, ↓reduceIte, bind, pure] at prepared
  cases decoded : MixedBlockCommitments.Staged.decodeExactM (m := Id)
      shaExchange blakeExchange job cursor with
  | error error => simp [decoded] at prepared
  | ok commitments =>
      have raw := (MixedBlockCommitments.Staged.decodeExactM_truthful sha blake shaExchange
        blakeExchange job planned count bound shaTruth blakeTruth commitments).mp decoded
      have purePreparation : prepare sha blake state cursor receivedAt = .ok scope := by
        simpa [prepare, boundary, raw, decoded] using prepared
      have finished := finishM_success_truthful blake blakeExchange blakeTruth historyExchange historyTruth
        noteExchange noteTruth saplingExchange saplingTruth job noteJob scope receipts result accepted
      obtain ⟨_, sameScope, _, _, _, _⟩ := finish_success_steps blake scope receipts result finished
      have ordinary := prepare_success_preparation sha blake state cursor receivedAt scope purePreparation
      simpa only [Accepted.commitments, Accepted.prepared, sameScope] using ordinary

/-- Truthful staged construction and completion expose independent admission
for the exact source-derived candidate and the aggregates actually installed. -/
theorem staged_success_admission
    (sha : Zcash.Primitives.Sha256.Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request → List Zcash.Primitives.Sha256.Batch.Reply)
    (blakeExchange : List Zcash.Primitives.Blake2b256.Batch.Request → List Zcash.Primitives.Blake2b256.Batch.Reply)
    (shaTruth : ∀ requests, Zcash.Primitives.Sha256.Batch.Truthful sha requests (shaExchange requests))
    (blakeTruth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful blake requests (blakeExchange requests))
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, historyExchange call request = .ok replies →
      Truthful blake [request] replies)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla noteExchange)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    (job noteJob : Nat) (state : State) {cursor : Zcash.Encoding.Fields.Cursor} {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact cursor = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan) (receivedAt : Nat)
    (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    (prepared : prepareExactM (m := Id) shaExchange blakeExchange job state cursor receivedAt = .ok scope)
    (accepted : finishM (m := Id) blakeExchange historyExchange noteExchange saplingExchange job noteJob scope receipts = .ok result) :
    SourceBlockAdmission state result.commitments.projection.block receivedAt result.prepared.era
      result.prepared.feeTotal result.prepared.deferredNetChange result.prepared.totalSubsidy
      result.prepared.nextNsmValueBalance :=
  prepareBlock_success_admission state result.commitments.projection.block receivedAt result.prepared
    (staged_success_preparation sha blake shaExchange blakeExchange shaTruth blakeTruth historyExchange
      historyTruth noteExchange noteTruth saplingExchange saplingTruth job noteJob state planned count bound receivedAt scope receipts result prepared accepted)

end Zcash.Validation.Historical.MixedBlockValidation
