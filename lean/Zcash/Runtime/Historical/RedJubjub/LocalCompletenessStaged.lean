module

public import Zcash.Validation.Historical.Ironwood.LocalFinish
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import all Zcash.Validation.Historical.HistoryStaged
import all Zcash.Validation.Historical.NoteTreeStaged
import all Zcash.Validation.Historical.SaplingTreeStaged
import all Zcash.Validation.Historical.JoinSplitPlan.Exec
import all Zcash.Validation.Historical.JoinSplitPlan.Staged
import all Zcash.Validation.Historical.ScriptDigestExec
import all Zcash.Validation.Historical.ScriptExecutionExec
import all Zcash.Transaction.Digest.V5.Staged
import all Zcash.Transaction.SignatureDigest.Staged
import all Zcash.Transaction.SignatureDigest.ScriptZipExec
import all Zcash.Primitives.Sha256.Batch.Exec
import all Zcash.Commitments.HistoryAuthorization.Exec

public section

namespace Zcash.Runtime.Historical.RedJubjub.LocalCompleteness

open Zcash.Validation.Historical Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Transaction.SignatureDigest
open Blake2b256.Batch (Reply Request)

section Pure
variable {m : Type → Type} [Monad m] [LawfulMonad m]
variable (send : List Request → List Reply)

private theorem idBind (x : Id α) (f : α → Id β) : x >>= f = f x := rfl
private theorem idPure (x : α) : (pure x : Id α) = x := rfl
private theorem idMap (f : α → β) (x : Id α) : f <$> x = f x := rfl

private theorem stagedPlan (job tx ctx plan) :
    Staged.runPlanM (m := m) (contextError := Unit) (pure ∘ send) job tx ctx plan =
      pure (Staged.runPlanM (m := Id) (contextError := Unit) send job tx ctx plan) := by
  unfold Staged.runPlanM Staged.exchangeNonemptyM
  simp only [idBind, idPure] at *
  repeat' first | rfl | simp only [Function.comp_apply, pure_bind] | split

private theorem zipDigest (job tx role view ctx) :
    ScriptZip.digestM (m := m) (pure ∘ send) job tx role view ctx =
      pure (ScriptZip.digestM (m := Id) send job tx role view ctx) := by
  unfold ScriptZip.digestM ScriptZip.runPlanM Staged.exchangeNonemptyM
  simp only [idBind, idPure] at *
  repeat' first | rfl | simp only [Function.comp_apply, pure_bind] | split

open Zcash.Transaction.Digest.V5.Staged in
private theorem digestWork (scope limit fuel work) :
    runWorkM (m := m) (pure ∘ send) scope limit fuel work =
      pure (runWorkM (m := Id) send scope limit fuel work) := by
  induction fuel generalizing work with
  | zero => cases work <;> rfl
  | succ fuel ih =>
    cases work with
    | done => rfl
    | hash =>
      simp only [runWorkM]
      simp only [idBind, idPure] at *
      repeat' first | rfl | simp only [Function.comp_apply, pure_bind, ih] | split

private theorem scriptMessage (job tx view coins input index trial) :
    ScriptDigest.messageM (m := m) (pure ∘ send) job tx view coins input index trial =
      pure (ScriptDigest.messageM (m := Id) send job tx view coins input index trial) := by
  unfold ScriptDigest.messageM
  cases h : ScriptDigest.plan view coins input trial with
  | error => rfl
  | ok result =>
    cases result <;> simp only [h, zipDigest, Zcash.Transaction.Digest.V5.Staged.runSelectedM_eq,
      Zcash.Transaction.Digest.V5.Staged.runM, digestWork, pure_bind, idBind, idPure]

private theorem scriptFrom (job tx view coins input index events signing) :
    ScriptDigest.checkFromM (m := m) (pure ∘ send) job tx view coins input index events signing =
      pure (ScriptDigest.checkFromM (m := Id) send job tx view coins input index events signing) := by
  induction events generalizing index signing with
  | nil => cases signing <;> rfl
  | cons event events ih =>
    cases event <;> simp only [ScriptDigest.checkFromM, scriptMessage, pure_bind, ih]
    simp only [idBind, idPure] at *
    split
    · rfl
    · split <;> first | rfl | exact ih _ _

private theorem scriptMessages (job work) :
    ScriptExecution.messagesM (m := m) (pure ∘ send) job work =
      pure (ScriptExecution.messagesM (m := Id) send job work) := by
  induction work with
  | nil => rfl
  | cons w rest ih =>
    simp only [ScriptExecution.messagesM, ScriptDigest.checkM, scriptFrom, pure_bind, ih]
    simp only [idBind, idPure] at *
    split <;> first | exact ih | rfl

private theorem scriptCheck (job projection prepared rows) :
    ScriptExecution.checkM (m := m) (pure ∘ send) job projection prepared rows =
      pure (ScriptExecution.checkM (m := Id) send job projection prepared rows) := by
  unfold ScriptExecution.checkM
  cases ScriptExecution.collect projection prepared rows with
  | ok work => exact scriptMessages send job work
  | error err =>
    cases err <;> first | rfl | simp only [scriptMessages, pure_bind, idBind, idPure] <;> split <;> rfl

open JoinSplitPlan in
private theorem joinSigning (job era target) :
    signingMessageM (m := m) (pure ∘ MixedBlockValidation.joinSplitSha) (pure ∘ send) job era target =
      pure (signingMessageM (m := Id) MixedBlockValidation.joinSplitSha send job era target) := by
  unfold signingMessageM
  rcases h : signingSchedule era target with _ | (_ | _)
  · rfl
  · simp only [h, signingShaM, Zcash.Primitives.Sha256.Batch.runSingleDigestM, idBind, idPure]
    repeat' first | rfl | simp only [Function.comp_apply, pure_bind, idBind, idPure] |
      (split <;> try simp_all only [idBind, idPure])
  · simp only [h, stagedPlan, pure_bind, idBind, idPure]
    split <;> rfl

open JoinSplitPlan in
private theorem joinSig (job tx ordinal input) :
    hSigM (m := m) (pure ∘ send) job tx ordinal input = pure (hSigM (m := Id) send job tx ordinal input) := by
  unfold hSigM
  cases h : Blake2b256.Batch.planWithin [hSigRequest job tx ordinal input] with
  | error => simp only [h, idPure]
  | ok requests =>
    simp only [h, Function.comp_apply, pure_bind, idBind, idPure]
    split <;> rfl

open JoinSplitPlan in
private theorem collectPure (f : α → Except JoinSplitPlan.Error β) (rows : List α) :
    collectM (m := m) (pure ∘ f) rows = pure (collectM (m := Id) f rows) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [collectM, Function.comp_apply, pure_bind, ih]
    simp only [idBind, idPure] at *
    split <;> simp only [ih, pure_bind]
    all_goals rfl

open JoinSplitPlan in
private theorem joinTx (job prep target) :
    buildTransactionM (m := m) prep
      (signingMessageM (pure ∘ MixedBlockValidation.joinSplitSha) (pure ∘ send) job prep.era)
      (hSigM (pure ∘ send) job) target =
    pure (buildTransactionM (m := Id) prep
      (signingMessageM MixedBlockValidation.joinSplitSha send job prep.era) (hSigM send job) target) := by
  have item (row : SproutSource.Description × Nat) :
      (do let d ← hSigM (m := m) (pure ∘ send) job target.txIndex row.2
                (messageFor (target.authorization.materialize target.view.bytes).publicKey row.1)
          pure (d.map (makeProof prep target row.2 row.1
            (messageFor (target.authorization.materialize target.view.bytes).publicKey row.1)))) =
        pure ((hSigM (m := Id) send job target.txIndex row.2
          (messageFor (target.authorization.materialize target.view.bytes).publicKey row.1)).map
            (makeProof prep target row.2 row.1
              (messageFor (target.authorization.materialize target.view.bytes).publicKey row.1))) := by
    rw [joinSig, pure_bind]
  unfold buildTransactionM
  rw [joinSigning, pure_bind]
  simp only [idBind, idPure]
  cases h : signingMessageM (m := Id) MixedBlockValidation.joinSplitSha send job prep.era target with
  | error => rfl
  | ok =>
    simp only [h]
    rw [show (fun (row : SproutSource.Description × Nat) => _) = (pure ∘ fun row => _) from
      funext item, collectPure, pure_bind]

open JoinSplitPlan in
private theorem joinCheck (job prepared projection rows) :
    checkM (m := m) (fun requests => pure (MixedBlockValidation.joinSplitSha requests))
      (pure ∘ send) job prepared projection rows =
      pure (checkM (m := Id) MixedBlockValidation.joinSplitSha send job prepared projection rows) := by
  unfold checkM planM buildM
  cases h : targets projection with
  | error => simp [h, idBind, idPure]
  | ok targets =>
    let finish := buildTransactionM (m := Id) prepared
      (signingMessageM MixedBlockValidation.joinSplitSha send job prepared.era) (hSigM send job)
    have each : buildTransactionM (m := m) prepared
      (signingMessageM (fun requests => pure (MixedBlockValidation.joinSplitSha requests)) (pure ∘ send) job prepared.era)
      (hSigM (pure ∘ send) job) = pure ∘ finish := funext (joinTx send job prepared)
    simp only [each, collectPure (m := m) finish targets, pure_bind, idBind, idPure]
    rfl

private theorem headerCheck (job scope) :
    MixedBlockValidation.checkHeaderM (m := m) (pure ∘ send) job scope =
      pure (MixedBlockValidation.checkHeaderM (m := Id) send job scope) := by
  unfold MixedBlockValidation.checkHeaderM Zcash.Commitments.HistoryAuthorization.combineM
  simp only [idBind, idPure] at *
  repeat' first | rfl | simp only [Function.comp_apply, pure_bind] | split

open Zcash.Pools.Orchard.NoteTree (Plan Call)
private theorem treeRun (f : Nat → Call α ρ d → Except ε α) (limit : ε) (fuel round : Nat)
    (program : Plan α ρ d β) :
    TreeRounds.run (m := m) limit (fun r c => pure (f r c)) fuel round program =
      pure (TreeRounds.run (m := Id) limit f fuel round program) := by
  induction fuel generalizing round program with
  | zero => cases program <;> rfl
  | succ fuel ih =>
    cases program with
    | done => rfl
    | call call resume =>
      simp only [TreeRounds.run, pure_bind]
      simp only [idBind, idPure] at *
      split <;> first | rfl | exact ih _ _

private theorem noteRun (send : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (ctx) (program : NoteTreeStaged.Program α) :
    NoteTreeStaged.run (m := m) (pure ∘ send) ctx program =
      pure (NoteTreeStaged.run (m := Id) send ctx program) := by
  unfold NoteTreeStaged.run
  rw [show NoteTreeStaged.resolve (m := m) (pure ∘ send) ctx =
      fun r c => pure (NoteTreeStaged.resolve (m := Id) send ctx r c) from by
    funext r c; unfold NoteTreeStaged.resolve; split <;> simp_all only [Function.comp_apply, pure_bind, idBind, idPure]]
  exact treeRun ..

private theorem saplingRun
    (send : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (ctx) (program : SaplingTreeStaged.Program α) :
    SaplingTreeStaged.run (m := m) (pure ∘ send) ctx program =
      pure (SaplingTreeStaged.run (m := Id) send ctx program) := by
  unfold SaplingTreeStaged.run
  rw [show SaplingTreeStaged.resolve (m := m) (pure ∘ send) ctx =
      fun r c => pure (SaplingTreeStaged.resolve (m := Id) send ctx r c) from by
    funext r c; unfold SaplingTreeStaged.resolve; split <;> simp_all only [Function.comp_apply, pure_bind, idBind, idPure]]
  exact treeRun ..

private theorem historyLoop (send : Zcash.Commitments.History.HashCall → Request →
    Except HistoryStaged.Error (List Reply)) (job phase fuel) (plan : Zcash.Commitments.History.Plan α) :
    HistoryStaged.runLoop (m := m) (fun call req => pure (send call req)) job phase fuel plan =
      pure (HistoryStaged.runLoop (m := Id) send job phase fuel plan) := by
  induction fuel generalizing plan with
  | zero => cases plan <;> rfl
  | succ fuel ih =>
    cases plan with
    | done | fail => rfl
    | hash call resume =>
      simp only [HistoryStaged.runLoop]
      simp only [idBind, idPure] at *
      split
      · rfl
      · simp only [pure_bind]
        split <;> first | rfl | exact ih _

private theorem exceptPure (value : α) :
    (pure value : ExceptT ε m α) = ExceptT.mk (pure (.ok value)) := rfl

private theorem exceptBind (first : Except ε α) (next : α → Except ε β) :
    (ExceptT.mk (pure first) >>= fun a => ExceptT.mk (pure (next a)) : ExceptT ε m β) =
      ExceptT.mk (pure (first.bind next)) := by
  cases first <;> simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, pure_bind] <;> rfl

private theorem idExceptBind (first : Except ε α) (next : α → Except ε β) :
    (ExceptT.mk (m := Id) first >>= fun a => ExceptT.mk (next a) : ExceptT ε Id β) =
      (ExceptT.mk (m := Id) (first.bind next) : ExceptT ε Id β) := by cases first <;> rfl

open MixedBlockValidation in
private theorem finishBoundPure (mode : ReceiptMode) (localSapling : mode.localSapling = true)
    (history : Zcash.Commitments.History.HashCall → Request → Except HistoryStaged.Error (List Reply))
    (note : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (sapling : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (job noteJob scope rows sprout) :
    finishBoundM (m := m) mode (pure ∘ send) (fun c q => pure (history c q))
      (pure ∘ note) (pure ∘ sapling) job noteJob scope rows sprout =
      pure (finishBoundM (m := Id) mode send history note sapling job noteJob scope rows sprout) := by
  unfold finishBoundM withHistoryPlanM
  simp only [headerCheck, saplingRun, scriptCheck, joinCheck, noteRun, HistoryStaged.run, historyLoop,
    checkModernForM, checkV4ForM, localSapling, ↓reduceIte, map_pure, exceptPure, exceptBind,
    idMap, idPure, idExceptBind]
  first | rfl | rw [exceptBind] <;> rfl

/-- The selected covered completion has no IO turns before authorization
readback. Its staged result is the same when interpreted in a lawful monad
with the four indivisible, in-process exchanges as in `Id`. -/
theorem stagedLocalPure (check keys history note sapling job noteJob scope rows sprout) :
    Ironwood.finishLocalProofsM (m := m) check .fullLocal (some keys) (pure ∘ send)
      (fun c q => pure (history c q)) (pure ∘ note) (pure ∘ sapling) job noteJob scope rows sprout =
      pure (Ironwood.finishLocalProofsM (m := Id) check .fullLocal (some keys) send history note sapling
        job noteJob scope rows sprout) := by
  unfold Ironwood.finishLocalProofsM Ironwood.finishWithActionM
  cases Ironwood.checkSapling (some keys) scope <;>
    cases Ironwood.checkAction check .fullLocal scope <;> try rfl
  have mode : Ironwood.ProofMode.receiptMode .fullLocal (some keys).isSome = .actionFull true := rfl
  simp only [mode]
  cases g : Ironwood.sproutGuard (.actionFull true) scope rows sprout with
  | error => simp only [g, idPure]
  | ok done =>
    cases done
    simp only [g, finishBoundPure send (.actionFull true) rfl, map_pure, idMap]

end Pure

end Zcash.Runtime.Historical.RedJubjub.LocalCompleteness
