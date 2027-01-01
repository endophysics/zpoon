module

public import Zcash.Runtime.Historical.WorkerPreparation
public import Zcash.Runtime.Historical.HistoryCapacity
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

private theorem Aligned.bindReached {live} {act : Transport α} {x : Id α} {f : α → Transport β} {g : α → Id β}
    (first : Aligned live act x) (next : Aligned live (f x) (g x)) :
    Aligned live (act >>= f) (x >>= g) := by
  intro s alive
  obtain ⟨t,ran,alive⟩ := first s alive
  obtain ⟨u,done,alive⟩ := next t alive
  refine ⟨u,?_,alive⟩
  change EST.bind act.run (ExceptT.bindCont f) s = _
  simp only [EST.bind, ran, ExceptT.bindCont]
  exact done

theorem Aligned.bind {live} {act : Transport α} {x : Id α} {f : α → Transport β} {g : α → Id β}
    (first : Aligned live act x) (next : ∀ a, Aligned live (f a) (g a)) :
    Aligned live (act >>= f) (x >>= g) := first.bindReached (next x)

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

abbrev HistoryRequest := HashCall × Blake2b256.Batch.Request

private def historyReply (hash : Blake2b256.Interpretation) (call : HashCall) (q : Blake2b256.Batch.Request) :=
  BranchStagedIO.historyExchange hash call q >>= HistoryStaged.checkReply q

private def historyPhase (hash : Blake2b256.Interpretation) (job : Nat) (phase : HistoryStaged.Phase) :
    Nat → Plan α → List HistoryRequest × Except HistoryStaged.Error α
  | _, .done value => ([], .ok value)
  | _, .fail error => ([], .error (.history error))
  | 0, .hash .. => ([], .error .roundLimit)
  | fuel + 1, .hash call resume =>
    match HistoryStaged.checkedRequest job phase call with
    | .error e => ([], .error e)
    | .ok q =>
      let tail : List HistoryRequest × Except HistoryStaged.Error α := match historyReply hash call q with
        | .error e => ([], .error e)
        | .ok digest => historyPhase hash job phase fuel (resume digest)
      ((call, q) :: tail.1, tail.2)

/-- Exact guarded prefix of primitive requests. A refusal in the ideal
reply check cannot create a later demand. -/
@[no_expose] def historyPhaseDemand (hash : Blake2b256.Interpretation) (job : Nat) (phase : HistoryStaged.Phase)
    (fuel : Nat) (plan : Plan α) : List HistoryRequest :=
  (historyPhase hash job phase fuel plan).1

private theorem historyPhase_result (hash) (job) (phase) (fuel) (plan : Plan α) :
    (historyPhase hash job phase fuel plan).2 =
      HistoryStaged.runLoop (m := Id) (BranchStagedIO.historyExchange hash) job phase fuel plan := by
  induction fuel generalizing plan with
  | zero => cases plan <;> rfl
  | succ fuel ih =>
    cases plan with
    | done | fail => rfl
    | hash call resume =>
      cases checked : HistoryStaged.checkedRequest job phase call with
      | error _ => simp only [historyPhase, HistoryStaged.runLoop, checked]; rfl
      | ok q =>
        simp only [historyPhase, HistoryStaged.runLoop, checked]
        change (match historyReply hash call q with
          | .error error => ([], Except.error error)
          | .ok digest => historyPhase hash job phase fuel (resume digest)).2 =
          (match historyReply hash call q with
          | .error error => .error error
          | .ok digest => HistoryStaged.runLoop (m := Id) (BranchStagedIO.historyExchange hash) job phase fuel (resume digest))
        cases historyReply hash call q with
        | error _ => rfl
        | ok digest => exact ih (resume digest)

private theorem historyPhaseDemand_capacity (hash) (job) (phase) (fuel) (plan : Plan α) :
    let requests := historyPhaseDemand hash job phase fuel plan
    requests.length ≤ fuel ∧ ∀ entry ∈ requests, History.RequestCapacity entry.2 := by
  induction fuel generalizing plan with
  | zero => cases plan <;> simp [historyPhaseDemand, historyPhase]
  | succ fuel ih =>
    cases plan with
    | done | fail => simp [historyPhaseDemand, historyPhase]
    | hash call resume =>
      cases checked : HistoryStaged.checkedRequest job phase call with
      | error _ => simp [historyPhaseDemand, historyPhase, checked]
      | ok q =>
        cases reply : historyReply hash call q with
        | error _ =>
          simp [historyPhaseDemand, historyPhase, checked, reply, History.checked_request_capacity checked]
        | ok digest =>
          obtain ⟨length, fits⟩ := ih (resume digest)
          refine ⟨?_, ?_⟩
          · simpa only [historyPhaseDemand, historyPhase, checked, reply, List.length_cons] using Nat.succ_le_succ length
          · intro entry entered
            simp only [historyPhaseDemand, historyPhase, checked, reply, List.mem_cons] at entered
            rcases entered with rfl | later
            · exact History.checked_request_capacity checked
            · exact fits _ later

/-- Only entered History requests require a provider turn. The checked
request at that turn, not the environment, supplies its ABI and wire bound. -/
theorem history_run {live send hash} {a : Type} (j phase fuel) (program : Plan a)
    (turns : ∀ call q, (call, q) ∈ historyPhaseDemand hash j phase fuel program →
      History.RequestCapacity q → Aligned live (send call q) (BranchStagedIO.historyExchange hash call q)) :
    Aligned live (HistoryStaged.runLoop send j phase fuel program)
      (HistoryStaged.runLoop (m := Id) (BranchStagedIO.historyExchange hash) j phase fuel program) := by
  induction fuel generalizing program with
  | zero => cases program <;> exact .pure _
  | succ fuel ih =>
    cases program with
    | done | fail => exact .pure _
    | hash call next =>
      cases checked : HistoryStaged.checkedRequest j phase call with
      | error _ =>
        simp only [HistoryStaged.runLoop, checked]
        exact .pure _
      | ok q =>
        simp only [HistoryStaged.runLoop, checked]
        apply Aligned.bindReached (turns call q (by simp [historyPhaseDemand, historyPhase, checked])
          (History.checked_request_capacity checked))
        change Aligned live (match historyReply hash call q with
          | .error error => pure (.error error)
          | .ok digest => HistoryStaged.runLoop send j phase fuel (next digest))
          (match historyReply hash call q with
          | .error error => .error error
          | .ok digest => HistoryStaged.runLoop (m := Id) (BranchStagedIO.historyExchange hash) j phase fuel (next digest))
        cases reply : historyReply hash call q with
        | error _ => exact .pure _
        | ok digest =>
          apply ih
          intro c req entered fits
          apply turns c req _ fits
          simp only [historyPhaseDemand, historyPhase, checked, reply]
          exact List.mem_cons_of_mem _ entered

@[no_expose] def modernStage := @MixedBlockValidation.checkModernForM
@[no_expose] def legacyStage := @MixedBlockValidation.checkV4ForM
@[no_expose] def notePlan := @MixedBlockValidation.planNotesFor

private def historyPlanFor (p : Interpreters) (mode : ReceiptMode) (job noteJob : Nat)
    (scope : MixedBlockValidation.Prepared) (rows : List Receipt)
    (sprout : Option (MixedBlockValidation.SproutReady scope)) :=
  (MixedBlockValidation.withHistoryPlanM (m := Id) mode (Blake2b256.Batch.ideal p.blake)
    (NoteTreeStaged.idealExchange p.sinsemilla) (SaplingTreeStaged.idealExchange p.pedersen)
    job noteJob scope rows sprout (fun _ _ parent => pure parent)).run

private def historyDemandFrom (hash : Blake2b256.Interpretation) (job : Nat) (parent : Plan (Plan α)) :
    List HistoryRequest :=
  let phase := historyPhase hash job .parent HistoryStaged.maxRounds parent
  match phase.2 with
  | .error _ => phase.1
  | .ok next => phase.1 ++ historyPhaseDemand hash job .next HistoryStaged.maxRounds next

/-- The actual finisher's two History phases, in order, following the ideal
checked replies. No demand exists before the production prefix supplies a
parent plan; a refused parent phase cannot enter the next phase. -/
@[no_expose] def historyDemand (p : Interpreters) (mode : ReceiptMode) (job noteJob : Nat)
    (scope : MixedBlockValidation.Prepared) (rows : List Receipt)
    (sprout : Option (MixedBlockValidation.SproutReady scope)) : List HistoryRequest :=
  match historyPlanFor p mode job noteJob scope rows sprout with
  | .error _ => []
  | .ok parent => historyDemandFrom p.blake job parent

/-- A finite demand inventory for this exact completion schedule, with a
derived wire certificate for every entered request. -/
theorem historyDemand_capacity (p mode job noteJob scope rows sprout) :
    let requests := historyDemand p mode job noteJob scope rows sprout
    requests.length ≤ 2 * HistoryStaged.maxRounds ∧
      ∀ entry ∈ requests, History.RequestCapacity entry.2 := by
  unfold historyDemand
  split
  · simp
  · rename_i parent _
    obtain ⟨length, fits⟩ := historyPhaseDemand_capacity p.blake job .parent HistoryStaged.maxRounds parent
    cases result : (historyPhase p.blake job .parent HistoryStaged.maxRounds parent).2 with
    | error _ =>
      simp only [historyDemandFrom, result]
      exact ⟨Nat.le_trans length (by omega), fits⟩
    | ok next =>
      simp only [historyDemandFrom, result]
      obtain ⟨nextLength, nextFits⟩ := historyPhaseDemand_capacity p.blake job .next HistoryStaged.maxRounds next
      refine ⟨?_, ?_⟩
      · rw [List.length_append]
        exact Nat.le_trans (Nat.add_le_add length nextLength) (by omega)
      · intro entry entered
        rcases List.mem_append.mp entered with first | second
        · exact fits _ first
        · exact nextFits _ second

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
  history : ∀ sprout call q, (call, q) ∈ historyDemand p mode job calls.noteJob scope calls.receipts sprout →
    History.RequestCapacity q → Aligned after (calls.history call q) (BranchStagedIO.historyExchange p.blake call q)

private theorem Turns.finishBound {before after p calls mode job scope}
    (turns : Turns before after p calls mode job scope) (sprout : Option (MixedBlockValidation.SproutReady scope)) :
    PositiveAt before after (MixedBlockValidation.finishBoundM mode calls.blake calls.history calls.note calls.sapling
      job calls.noteJob scope calls.receipts sprout)
    (MixedBlockValidation.finishBoundM (m := Id) mode (Blake2b256.Batch.ideal p.blake)
      (BranchStagedIO.historyExchange p.blake) (NoteTreeStaged.idealExchange p.sinsemilla)
      (SaplingTreeStaged.idealExchange p.pedersen) job calls.noteJob scope calls.receipts sprout) := by
  unfold MixedBlockValidation.finishBoundM MixedBlockValidation.withHistoryPlanM
  apply positiveExcept turns.header.positive
  intro checked hHeader
  apply positiveExcept (turns.sapling.positive.mapError _)
  intro tree hTree
  apply positiveValue
  intro computed hComputed
  apply positiveValue
  intro notes boundNotes
  apply positiveExcept (turns.modern.positive.mapError _)
  intro _ hModern
  apply positiveExcept (turns.script.mapError _)
  intro _ hScript
  apply positiveExcept (turns.legacy.positive.mapError _)
  intro _ hLegacy
  apply positiveExcept (turns.joinSplit.positive.mapError _)
  intro _ hJoinSplit
  apply positiveExcept ((turns.note notes boundNotes).positive.mapError _)
  intro built hBuilt
  apply positiveValue
  intro modern hBuiltModern
  apply positiveValue
  intro compared hCompared
  apply positiveValue
  intro completed hCompleted
  apply positiveValue
  intro parent hParent
  have started : historyPlanFor p mode job calls.noteJob scope calls.receipts sprout = .ok parent := by
    unfold modernStage at hModern
    unfold legacyStage at hLegacy
    unfold historyPlanFor MixedBlockValidation.withHistoryPlanM
    simp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, ExceptT.pure, pure,
      hHeader, id_map, hTree, hComputed, boundNotes, hModern, hScript, hLegacy, hJoinSplit, hBuilt,
      hBuiltModern, hCompared, hCompleted, hParent]
  have serve := turns.history sprout
  simp only [historyDemand, started, historyDemandFrom] at serve
  apply positiveExcept ((history_run job .parent HistoryStaged.maxRounds parent (by
    intro call q entered fits
    apply serve call q _ fits
    split
    · exact entered
    · exact List.mem_append_left _ entered)).positive.mapError _)
  intro next hNext
  have nextStarted : HistoryStaged.run (m := Id) (BranchStagedIO.historyExchange p.blake) job .parent parent = .ok next := by
    change (HistoryStaged.run (m := Id) (BranchStagedIO.historyExchange p.blake) job .parent parent).mapError
      Error.historyTransport = .ok next at hNext
    cases h : HistoryStaged.run (m := Id) (BranchStagedIO.historyExchange p.blake) job .parent parent with
    | error e =>
      rw [h] at hNext
      change (.error (Error.historyTransport e) : Except Error _) = .ok next at hNext
      cases hNext
    | ok a =>
      rw [h] at hNext
      change (.ok a : Except Error _) = .ok next at hNext
      cases hNext
      rfl
  unfold HistoryStaged.run at nextStarted
  simp only [historyPhase_result, nextStarted] at serve
  apply positiveExcept ((history_run job .next HistoryStaged.maxRounds next (by
    intro call q entered fits
    exact serve call q (List.mem_append_right _ entered) fits)).positive.mapError _)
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
