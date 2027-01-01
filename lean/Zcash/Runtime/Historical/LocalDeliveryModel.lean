module

public import Zcash.Runtime.Historical.LocalDelivery
import all Zcash.Runtime.Historical.WorkerCompletion
import all Zcash.Runtime.Historical.WorkerCompletionSource
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.Ironwood.LocalFinish

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerAttempt.LocalDelivery

open WorkerCompletion Zcash.Validation.Historical
open Zcash.Primitives

private theorem idealNoteTruth (tree) : NoteTreeStaged.Truthful tree (NoteTreeStaged.idealExchange tree) := by
  intro req replies returned reply listed _
  unfold NoteTreeStaged.idealExchange at returned
  cases Except.ok.inj returned
  rcases List.mem_singleton.mp listed with rfl
  rfl

private theorem idealSaplingTruth (tree) : SaplingTreeStaged.Truthful tree (SaplingTreeStaged.idealExchange tree) := by
  intro req replies returned reply listed _
  unfold SaplingTreeStaged.idealExchange at returned
  cases Except.ok.inj returned
  rcases List.mem_singleton.mp listed with rfl
  rfl

/-- The selected independent source fixes the staged result, including both
local authorization inventories, to the existing coordinate-free finisher.
Consequently a report may be measured before either actual counter is read. -/
theorem localModel_unindexed {p providers equihash replay parent x after job noteJob}
    (plan : LocalPlan p providers equihash replay parent x after)
    (jobABI : job < HistoryStaged.jobBound) (noteABI : noteJob < NoteTree.Wire.jobBound) :
    localModel p providers job noteJob plan.scope plan.finishedRows plan.sprout =
      Ironwood.finishLocalProofs providers.checkAction providers.actionMode providers.localSapling
        p.blake p.sinsemilla p.pedersen plan.scope plan.finishedRows plan.sprout := by
  have staged := plan.completion.bound (job := job) (noteJob := noteJob) jobABI noteABI
  have history : HistoryStaged.idealExchange p.blake = BranchStagedIO.historyExchange p.blake := rfl
  simp only [boundModel, history] at staged
  have accepted : MixedBlockValidation.finishForM (m := Id) providers.receiptMode
      (Blake2b256.Batch.ideal p.blake) (BranchStagedIO.historyExchange p.blake)
      (NoteTreeStaged.idealExchange p.sinsemilla) (SaplingTreeStaged.idealExchange p.pedersen)
      job noteJob plan.scope plan.finishedRows plan.sprout = .ok plan.result := by
    simp only [MixedBlockValidation.finishForM, WorkerCompletion.id_map, staged, Except.map]
  have historyTruth : ∀ call q reply, BranchStagedIO.historyExchange p.blake call q = .ok reply →
      Blake2b256.Batch.Truthful p.blake [q] reply := by
    intro call q reply returned
    cases Except.ok.inj returned
    exact Blake2b256.Batch.ideal_truthful p.blake [q]
  have unindexed := MixedBlockValidation.finishForM_success_truthful providers.receiptMode p.blake _
    (Blake2b256.Batch.ideal_truthful p.blake) _ historyTruth _ (idealNoteTruth p.sinsemilla)
    _ (idealSaplingTruth p.pedersen) job noteJob plan.scope plan.finishedRows plan.result accepted
  have pureBound : MixedBlockValidation.finishBound providers.receiptMode p.blake p.sinsemilla p.pedersen
      plan.scope plan.finishedRows plan.sprout = .ok ⟨plan.result, plan.completion.scope_eq⟩ := by
    cases ran : MixedBlockValidation.finishBound providers.receiptMode p.blake p.sinsemilla p.pedersen
      plan.scope plan.finishedRows plan.sprout with
    | error e =>
      simp only [MixedBlockValidation.finishFor, ran, Except.map] at unindexed
      cases unindexed
    | ok result =>
      simp only [MixedBlockValidation.finishFor, ran, Except.map] at unindexed
      exact congrArg Except.ok (Subtype.ext (Except.ok.inj unindexed))
  have same := staged.trans pureBound.symm
  simp only [Providers.receiptMode] at same
  unfold localModel Ironwood.finishLocalProofsM Ironwood.finishWithActionM Ironwood.finishLocalProofs
  cases sapling : Ironwood.checkSapling providers.localSapling plan.scope with
  | error e => rfl
  | ok s =>
    cases action : Ironwood.checkAction providers.checkAction providers.actionMode plan.scope with
    | error e => rfl
    | ok a =>
      simp only [bind, Except.bind]
      have receiptMode : providers.receiptMode = providers.actionMode.receiptMode providers.localSapling.isSome := rfl
      cases guard : Ironwood.sproutGuard providers.receiptMode plan.scope plan.finishedRows plan.sprout with
      | error e => simp only [receiptMode] at guard; simp only [guard]; rfl
      | ok u => simp only [receiptMode] at guard; simp only [guard, WorkerCompletion.id_map, same]

/-- Pure report sizing can select the exact authorization record with no
runtime counter or world. Actual attempts return this same record. -/
theorem finish_unindexed {p providers equihash replay parent x after}
    (plan : LocalPlan p providers equihash replay parent x after) :
    ∃ out, Ironwood.finishLocalProofs providers.checkAction providers.actionMode providers.localSapling
        p.blake p.sinsemilla p.pedersen plan.scope plan.finishedRows plan.sprout = .ok out ∧
      out.result = plan.result := by
  have room : 0 < HistoryStaged.jobBound := by decide
  have noteRoom : 0 < NoteTree.Wire.jobBound := by decide
  obtain ⟨out, ran, same⟩ := plan.completion.localModel_success plan.localAuthorization room noteRoom
  exact ⟨out, (localModel_unindexed plan room noteRoom).symm.trans ran, same⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerAttempt.LocalDelivery
