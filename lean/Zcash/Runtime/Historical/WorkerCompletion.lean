module

public import Zcash.Runtime.Historical.WorkerPreparation
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

open WorkerPreparation Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Commitments.History (HashCall Plan)
open MixedBlockValidation (ReceiptMode Error)

abbrev World := ST.Internal.Void IO.RealWorld

/-- Availability/fidelity of a reached service. This includes canonical
negative replies; it neither postulates a successful validation nor selects
an installed state. -/
def Aligned (live : World → Prop) (act : Transport α) (expected : Id α) : Prop :=
  ∀ s, live s → TransportAt act expected s live

theorem Aligned.pure {live} (x : α) : Aligned live (pure x) x := fun s h => ⟨s,rfl,h⟩

theorem Aligned.bind {live} {act : Transport α} {x : Id α} {f : α → Transport β} {g : α → Id β}
    (first : Aligned live act x) (next : ∀ a, Aligned live (f a) (g a)) :
    Aligned live (act >>= f) (x >>= g) := by
  intro s alive
  obtain ⟨t,ran,alive⟩ := first s alive
  obtain ⟨u,done,alive⟩ := next x t alive
  refine ⟨u,?_,alive⟩
  change EST.bind act.run (ExceptT.bindCont f) s = _
  simp only [EST.bind, ran, ExceptT.bindCont]
  exact done

theorem Aligned.map {live} {act : Transport α} {x : Id α} (first : Aligned live act x) (f : α → β) :
    Aligned live (f <$> act) (f x) := first.bind (fun a => .pure (f a))

private theorem id_map (f : α → β) (a : Id α) : Functor.map (f := Id) f a = f a := rfl

/-- A successful source step moves from one world invariant to another.
Refusal in the pure source does not demand arrival at a later stage. -/
def PositiveAt (before after : World → Prop) (act : Transport (Except ε α)) (expected : Except ε α) : Prop :=
  ∀ a s, expected = .ok a → before s → TransportAt act (.ok a) s after

theorem Aligned.positive {live} {act : Transport (Except ε α)} {x : Except ε α}
    (h : Aligned live act x) : PositiveAt live live act x := by
  intro a s equal alive
  exact equal ▸ h s alive

private theorem PositiveAt.refused {before after} (act : Transport (Except ε α)) (e : ε) :
    PositiveAt before after act (.error e) := fun _ _ impossible _ => nomatch impossible

private theorem PositiveAt.map {before after} {act : Transport (Except ε α)} {x : Except ε α}
    (h : PositiveAt before after act x) (f : Except ε α → Except δ β)
    (refused : ∀ e a, f (.error e) ≠ .ok a) :
    PositiveAt before after (f <$> act) (f x) := by
  intro a s success alive
  cases chosen : x with
  | error e => exact False.elim (refused e a (by simpa only [chosen] using success))
  | ok y =>
    obtain ⟨t,ran,next⟩ := h y s chosen alive
    rw [chosen] at success
    refine ⟨t,?_,next⟩
    change EST.bind act.run (ExceptT.bindCont (fun v => pure (f v))) s = _
    simp only [EST.bind, ran, ExceptT.bindCont, success]
    rfl

private theorem PositiveAt.mapError {before after} {act : Transport (Except ε α)} {x : Except ε α}
    (h : PositiveAt before after act x) (error : ε → δ) :
    PositiveAt before after ((·.mapError error) <$> act) (x.mapError error) :=
  h.map (·.mapError error) (by intro _ _ impossible; cases impossible)

private theorem positiveExcept {before mid after} {act : Transport (Except ε α)} {x : Except ε α}
    {f : α → ExceptT ε Transport β} {g : α → ExceptT ε Id β}
    (first : PositiveAt before mid act x)
    (next : ∀ a, x = .ok a → PositiveAt mid after (f a).run (g a).run) :
    PositiveAt before after ((ExceptT.mk act >>= f).run) ((ExceptT.mk x >>= g).run) := by
  intro b s success alive
  cases hx : x with
  | error e => rw [hx] at success; cases success
  | ok a =>
    rw [hx] at success
    obtain ⟨t,ran,ready⟩ := first a s hx alive
    obtain ⟨u,done,finish⟩ := next a hx b t success ready
    refine ⟨u,?_,finish⟩
    change (act >>= ExceptT.bindCont f).run s = _
    change EST.bind act.run (ExceptT.bindCont (ExceptT.bindCont f)) s = _
    simp only [EST.bind, ran, ExceptT.bindCont]
    exact done

private theorem positiveValue {before after} {x : Except ε α}
    {f : α → ExceptT ε Transport β} {g : α → ExceptT ε Id β}
    (next : ∀ a, x = .ok a → PositiveAt before after (f a).run (g a).run) :
    PositiveAt before after ((ExceptT.mk (pure x) >>= f).run) ((ExceptT.mk x >>= g).run) :=
  positiveExcept (Aligned.pure x).positive next

/-- Only associated individual history replies enter the next hash program. -/
theorem history_run {live send hash} {a : Type}
    (turns : ∀ call q, Aligned live (send call q) (BranchStagedIO.historyExchange hash call q))
    (j phase fuel) (program : Plan a) :
    Aligned live (HistoryStaged.runLoop send j phase fuel program)
      (HistoryStaged.runLoop (m := Id) (BranchStagedIO.historyExchange hash) j phase fuel program) := by
  induction fuel generalizing program with
  | zero => cases program <;> exact .pure _
  | succ fuel ih =>
    cases program with
    | done | fail => exact .pure _
    | hash call next =>
      simp only [HistoryStaged.runLoop]
      split
      · exact .pure _
      · apply Aligned.bind (turns _ _)
        intro reply
        split
        · exact .pure _
        · exact ih _

@[no_expose] def modernStage := @MixedBlockValidation.checkModernForM
@[no_expose] def legacyStage := @MixedBlockValidation.checkV4ForM
@[no_expose] def notePlan := @MixedBlockValidation.planNotesFor

/-- The caller of production `finishBoundM` supplies exactly these
independent services. Hash/Script/receipt checks use the same receipt
vector and both tree writer schedules use the same bound source scope. -/
structure Turns (before after : World → Prop) (p : Interpreters) (calls : Exchanges Transport)
    (mode : ReceiptMode) (job : Nat) (scope : MixedBlockValidation.Prepared) : Prop where
  header : Aligned before (MixedBlockValidation.checkHeaderM calls.blake job scope)
    (MixedBlockValidation.checkHeaderM (m := Id) (Blake2b256.Batch.ideal p.blake) job scope)
  sapling : Aligned before (SaplingTreeStaged.run calls.sapling (MixedBlockValidation.saplingContext calls.noteJob scope)
      (SaplingTreeValidation.plan scope.prepared scope.commitments.projection))
    (SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange p.pedersen)
      (MixedBlockValidation.saplingContext calls.noteJob scope)
      (SaplingTreeValidation.plan scope.prepared scope.commitments.projection))
  modern : Aligned before (modernStage mode calls.blake job scope calls.receipts)
    (modernStage (m := Id) mode (Blake2b256.Batch.ideal p.blake) job scope calls.receipts)
  script : PositiveAt before after (ScriptExecution.checkM calls.blake job scope.commitments.projection scope.prepared calls.receipts)
    (ScriptExecution.checkM (m := Id) (Blake2b256.Batch.ideal p.blake) job scope.commitments.projection
      scope.prepared calls.receipts)
  legacy : Aligned after (legacyStage mode calls.blake job scope calls.receipts)
    (legacyStage (m := Id) mode (Blake2b256.Batch.ideal p.blake) job scope calls.receipts)
  joinSplit : Aligned after (JoinSplitPlan.checkM (fun rs => pure (MixedBlockValidation.joinSplitSha rs))
      calls.blake job scope.prepared scope.commitments.projection calls.receipts)
    (JoinSplitPlan.checkM (m := Id) MixedBlockValidation.joinSplitSha (Blake2b256.Batch.ideal p.blake)
      job scope.prepared scope.commitments.projection calls.receipts)
  note : ∀ notes, notePlan mode scope calls.receipts = .ok notes →
    Aligned after (NoteTreeStaged.run calls.note (MixedBlockValidation.noteContext calls.noteJob scope)
      (NoteTreeValidation.plan notes.inputs notes.native))
    (NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange p.sinsemilla)
      (MixedBlockValidation.noteContext calls.noteJob scope) (NoteTreeValidation.plan notes.inputs notes.native))
  history : ∀ call q, Aligned after (calls.history call q) (BranchStagedIO.historyExchange p.blake call q)

private theorem Turns.finishBound {before after p calls mode job scope}
    (turns : Turns before after p calls mode job scope) (sprout : Option (MixedBlockValidation.SproutReady scope)) :
    PositiveAt before after (MixedBlockValidation.finishBoundM mode calls.blake calls.history calls.note calls.sapling
      job calls.noteJob scope calls.receipts sprout)
    (MixedBlockValidation.finishBoundM (m := Id) mode (Blake2b256.Batch.ideal p.blake)
      (BranchStagedIO.historyExchange p.blake) (NoteTreeStaged.idealExchange p.sinsemilla)
      (SaplingTreeStaged.idealExchange p.pedersen) job calls.noteJob scope calls.receipts sprout) := by
  unfold MixedBlockValidation.finishBoundM
  apply positiveExcept turns.header.positive
  intro checked _
  apply positiveExcept (turns.sapling.positive.mapError _)
  intro tree _
  apply positiveValue
  intro computed _
  apply positiveValue
  intro notes boundNotes
  apply positiveExcept (turns.modern.positive.mapError _)
  intro _ _
  apply positiveExcept (turns.script.mapError _)
  intro _ _
  apply positiveExcept (turns.legacy.positive.mapError _)
  intro _ _
  apply positiveExcept (turns.joinSplit.positive.mapError _)
  intro _ _
  apply positiveExcept ((turns.note notes boundNotes).positive.mapError _)
  intro built _
  apply positiveValue
  intro modern _
  apply positiveValue
  intro compared _
  apply positiveValue
  intro completed _
  apply positiveValue
  intro parent _
  apply positiveExcept ((history_run turns.history _ _ _ parent).positive.mapError _)
  intro next _
  apply positiveExcept ((history_run turns.history _ _ _ next).positive.mapError _)
  intro installed _
  apply positiveValue
  intro installedState _
  exact (Aligned.pure _).positive

def model (p : Interpreters) (mode : ReceiptMode) (job noteJob : Nat) (scope : MixedBlockValidation.Prepared)
    (rows : List Receipt) (sprout : Option (MixedBlockValidation.SproutReady scope)) : Except Error MixedBlockValidation.Accepted :=
  MixedBlockValidation.finishForM (m := Id) mode (Blake2b256.Batch.ideal p.blake)
    (BranchStagedIO.historyExchange p.blake) (NoteTreeStaged.idealExchange p.sinsemilla)
    (SaplingTreeStaged.idealExchange p.pedersen) job noteJob scope rows sprout

theorem Turns.finishFor {before after p calls mode job scope}
    (turns : Turns before after p calls mode job scope) (sprout : Option (MixedBlockValidation.SproutReady scope)) :
    PositiveAt before after (MixedBlockValidation.finishForM mode calls.blake calls.history calls.note calls.sapling
      job calls.noteJob scope calls.receipts sprout) (model p mode job calls.noteJob scope calls.receipts sprout) :=
  (turns.finishBound sprout).map (·.map Subtype.val) (by intro _ _ impossible; cases impossible)

/-- Pure feasibility is the selected job schedule, including any independently
checked local proof inventories. A comparison cannot skip its native side. -/
def localModel (p : Interpreters) (providers : Providers) (job noteJob : Nat) (scope : MixedBlockValidation.Prepared)
    (rows : List Receipt) (sprout : Option (MixedBlockValidation.SproutReady scope)) :
    Except Ironwood.FinishError (Ironwood.Finished providers.checkAction) :=
  Ironwood.finishLocalProofsM (m := Id) providers.checkAction providers.actionMode providers.localSapling
    (Blake2b256.Batch.ideal p.blake) (BranchStagedIO.historyExchange p.blake) (NoteTreeStaged.idealExchange p.sinsemilla)
    (SaplingTreeStaged.idealExchange p.pedersen) job noteJob scope rows sprout

theorem Turns.finishLocal {before after p calls job scope providers}
    (turns : Turns before after p calls providers.receiptMode job scope)
    (sprout : Option (MixedBlockValidation.SproutReady scope)) :
    PositiveAt before after (Ironwood.finishLocalProofsM providers.checkAction providers.actionMode providers.localSapling
      calls.blake calls.history calls.note calls.sapling job calls.noteJob scope calls.receipts sprout)
    (localModel p providers job calls.noteJob scope calls.receipts sprout) := by
  unfold localModel Ironwood.finishLocalProofsM Ironwood.finishWithActionM
  cases e : Ironwood.checkSapling providers.localSapling scope with
  | error => exact PositiveAt.refused _ _
  | ok sapling =>
    cases a : Ironwood.checkAction providers.checkAction providers.actionMode scope with
    | error => exact PositiveAt.refused _ _
    | ok inventory =>
      dsimp only
      cases guard : Ironwood.sproutGuard (providers.actionMode.receiptMode providers.localSapling.isSome)
          scope calls.receipts sprout with
      | error => exact PositiveAt.refused _ _
      | ok u =>
        cases u
        have finished := (turns.finishBound sprout).map (Ironwood.complete providers.actionMode sapling inventory)
          (by intro _ _ impossible; cases impossible)
        simpa only [Providers.receiptMode, id_map] using finished

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion
