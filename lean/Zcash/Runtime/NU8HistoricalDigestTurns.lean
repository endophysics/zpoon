module

public import Zcash.Runtime.NU8HistoricalPrepare
public import Zcash.Validation.Historical.ConcreteBlakeProofs
import all Zcash.Validation.Historical.MixedBlockValidationExec

@[expose] public section
namespace Zcash.Runtime.NU8Capacity.HistoricalDigest
open HistoricalPrepare Zcash.Runtime.Historical Zcash.Validation.Historical
open Zcash.Transaction.SignatureDigest Zcash.Primitives.Blake2b256
open Batch (Request Reply)

variable (send : List Request → BranchProbe.Transport (List Reply))

/-- The selected exchange may read an already retained Script batch. Its
position, echo and reply must belong to this exact request frontier. -/
def request (r : List Request) := turn (send r) (ConcreteBlake.exchange r)

private theorem batch (r) : Tracks (send r) (request send r) (ConcreteBlake.exchange r) := Tracks.turn _ _

private theorem components (r) :
    Tracks (Staged.exchangeNonemptyM send r) (Staged.exchangeNonemptyM (request send) r)
      (Staged.exchangeNonemptyM (m := Id) ConcreteBlake.exchange r) := by
  unfold Staged.exchangeNonemptyM
  split
  · exact Tracks.pure _
  · exact batch _ _

private theorem zip (job tx index view ctx) :
    Tracks (ScriptZip.digestM send job tx index view ctx) (ScriptZip.digestM (request send) job tx index view ctx)
      (ScriptZip.digestM (m := Id) ConcreteBlake.exchange job tx index view ctx) := by
  unfold ScriptZip.digestM ScriptZip.runPlanM
  repeat' first | exact Tracks.pure _ | exact components send _ | exact batch send _ | apply Tracks.bind | (intro x) | split | dsimp only

private theorem modern (scope node limit) :
    Tracks (Zcash.Transaction.Digest.V5.Staged.runM send scope node limit)
      (Zcash.Transaction.Digest.V5.Staged.runM (request send) scope node limit)
      (Zcash.Transaction.Digest.V5.Staged.runM (m := Id) ConcreteBlake.exchange scope node limit) :=
  frontier send ConcreteBlake.exchange _ _ _ _

private theorem message (job i tx prev input index trial) :
    Tracks (ScriptDigest.messageM send job i tx prev input index trial)
      (ScriptDigest.messageM (request send) job i tx prev input index trial)
      (ScriptDigest.messageM (m := Id) ConcreteBlake.exchange job i tx prev input index trial) := by
  unfold ScriptDigest.messageM
  split
  · exact Tracks.pure _
  · exact Tracks.pure _
  · exact Tracks.bind (zip send _ _ _ _ _) (fun _ => Tracks.pure _)
  · simp only [Zcash.Transaction.Digest.V5.Staged.runSelectedM_eq]
    exact Tracks.bind (modern send _ _ _) (fun _ => Tracks.pure _)

private theorem events (job i tx prev input index es signing) :
    Tracks (ScriptDigest.checkFromM send job i tx prev input index es signing)
      (ScriptDigest.checkFromM (request send) job i tx prev input index es signing)
      (ScriptDigest.checkFromM (m := Id) ConcreteBlake.exchange job i tx prev input index es signing) := by
  induction es generalizing index signing with
  | nil => cases signing <;> exact Tracks.pure _
  | cons e es ih =>
    cases e with
    | attempt | hash => exact ih _ _
    | verify =>
      simp only [ScriptDigest.checkFromM]
      apply Tracks.bind (message send _ _ _ _ _ _ _)
      rintro (_|_)
      · exact Tracks.pure _
      repeat' first | exact Tracks.pure _ | exact ih _ _ | split

private theorem messages (job work) :
    Tracks (ScriptExecution.messagesM send job work) (ScriptExecution.messagesM (request send) job work)
      (ScriptExecution.messagesM (m := Id) ConcreteBlake.exchange job work) := by
  induction work with
  | nil => exact Tracks.pure _
  | cons w ws ih =>
    simp only [ScriptExecution.messagesM,ScriptDigest.checkM]
    apply Tracks.bind (events send _ _ _ _ _ _ _ _)
    rintro (_|_)
    · exact Tracks.pure _
    · exact ih

/-- Covers the successful and interrupted transcript branches, including the
reached prefix of a failing input; no successful Script reducer is a premise. -/
theorem scripts (job proj prep rows) :
    Tracks (ScriptExecution.checkM send job proj prep rows)
      (ScriptExecution.checkM (request send) job proj prep rows)
      (ScriptExecution.checkM (m := Id) ConcreteBlake.exchange job proj prep rows) := by
  unfold ScriptExecution.checkM
  split
  · apply Tracks.bind (messages send _ _)
    rintro (_|⟨⟩) <;> exact Tracks.pure _
  · exact Tracks.pure _
  · exact messages send _ _

theorem header (job scope) :
    Tracks (MixedBlockValidation.checkHeaderM send job scope)
      (MixedBlockValidation.checkHeaderM (request send) job scope)
      (MixedBlockValidation.checkHeaderM (m := Id) ConcreteBlake.exchange job scope) := by
  unfold MixedBlockValidation.checkHeaderM Zcash.Commitments.HistoryAuthorization.combineM
  repeat' first | exact Tracks.pure _ | exact batch send _ | apply Tracks.bind | (intro x) | split

private theorem saplingOne (job proj r) :
    Tracks (SaplingAuthorization.checkOneM send job proj r)
      (SaplingAuthorization.checkOneM (request send) job proj r)
      (SaplingAuthorization.checkOneM (m := Id) ConcreteBlake.exchange job proj r) := by
  unfold SaplingAuthorization.checkOneM
  repeat' first | exact Tracks.pure _ | exact modern send _ _ _ | apply Tracks.bind | (intro x) | split

theorem sapling (job proj rows) :
    Tracks (SaplingAuthorization.checkM send job proj rows)
      (SaplingAuthorization.checkM (request send) job proj rows)
      (SaplingAuthorization.checkM (m := Id) ConcreteBlake.exchange job proj rows) := by
  induction rows with
  | nil => exact Tracks.pure _
  | cons r rs ih =>
    simp only [SaplingAuthorization.checkM]
    apply Tracks.bind (saplingOne send _ _ _)
    rintro (_|_)
    · exact Tracks.pure _
    · exact ih

private theorem v4One (job prep proj r) :
    Tracks (SaplingV4.checkOneM send job prep proj r) (SaplingV4.checkOneM (request send) job prep proj r)
      (SaplingV4.checkOneM (m := Id) ConcreteBlake.exchange job prep proj r) := by
  unfold SaplingV4.checkOneM SaplingV4.buildPlanM SaplingV4.messageM
  repeat' first | exact Tracks.pure _ | exact zip send _ _ _ _ _ | apply Tracks.bind | (intro x) | split

theorem saplingV4 (job prep proj rows) :
    Tracks (SaplingV4.checkM send job prep proj rows) (SaplingV4.checkM (request send) job prep proj rows)
      (SaplingV4.checkM (m := Id) ConcreteBlake.exchange job prep proj rows) := by
  induction rows with
  | nil => exact Tracks.pure _
  | cons r rs ih =>
    simp only [SaplingV4.checkM]
    apply Tracks.bind (v4One send _ _ _ _)
    rintro (_|_)
    · exact Tracks.pure _
    · exact ih

open JoinSplitPlan
private theorem collect {f : α → BranchProbe.Transport (Except JoinSplitPlan.Error β)}
    {g : α → Schedule (Except JoinSplitPlan.Error β)} {k : α → Id (Except JoinSplitPlan.Error β)}
    (rows : List α) (each : ∀ a, Tracks (f a) (g a) (k a)) :
    Tracks (collectM f rows) (collectM g rows) (collectM (m := Id) k rows) := by
  induction rows with
  | nil => exact Tracks.pure _
  | cons r rs ih =>
    simp only [collectM]
    apply Tracks.bind (each r)
    rintro (_|_)
    · exact Tracks.pure _
    · exact Tracks.bind ih (fun _ => Tracks.pure _)

private theorem joinSig (job i j input) :
    Tracks (hSigM send job i j input) (hSigM (request send) job i j input)
      (hSigM (m := Id) ConcreteBlake.exchange job i j input) := by
  unfold hSigM
  repeat' first | exact Tracks.pure _ | exact batch send _ | apply Tracks.bind | (intro x) | split | dsimp only

private theorem joinMessage (job era target) :
    Tracks (signingMessageM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) send job era target)
      (signingMessageM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) (request send) job era target)
      (signingMessageM (m := Id) MixedBlockValidation.joinSplitSha ConcreteBlake.exchange job era target) := by
  unfold signingMessageM signingShaM Zcash.Primitives.Sha256.Batch.runSingleDigestM Staged.runPlanM
  repeat' first | exact Tracks.pure _ | exact components send _ | exact batch send _ | apply Tracks.bind | (intro x) | split | dsimp only

private theorem joinTx (job prep target) :
    Tracks (buildTransactionM prep (signingMessageM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) send job prep.era)
        (hSigM send job) target)
      (buildTransactionM prep (signingMessageM (fun rs => pure (MixedBlockValidation.joinSplitSha rs))
        (request send) job prep.era) (hSigM (request send) job) target)
      (buildTransactionM (m := Id) prep (signingMessageM MixedBlockValidation.joinSplitSha ConcreteBlake.exchange job prep.era)
        (hSigM ConcreteBlake.exchange job) target) := by
  unfold buildTransactionM
  apply Tracks.bind (joinMessage send _ _ _)
  rintro (_|_)
  · exact Tracks.pure _
  refine Tracks.bind ?_ (fun _ => Tracks.pure _)
  apply collect
  rintro ⟨d,i⟩
  exact Tracks.bind (joinSig send _ _ _ _) (fun _ => Tracks.pure _)

theorem joinSplits (job prep proj rows) :
    Tracks (JoinSplitPlan.checkM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) send job prep proj rows)
      (JoinSplitPlan.checkM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) (request send) job prep proj rows)
      (JoinSplitPlan.checkM (m := Id) MixedBlockValidation.joinSplitSha ConcreteBlake.exchange job prep proj rows) := by
  unfold JoinSplitPlan.checkM planM buildM
  refine Tracks.bind ?_ (fun _ => Tracks.pure _)
  split
  · exact Tracks.pure _
  · exact collect _ (joinTx send _ _)

end Zcash.Runtime.NU8Capacity.HistoricalDigest
