module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.NoteTreeStaged
import all Zcash.Validation.Historical.SaplingTreeStaged
public import Zcash.Runtime.NU8HistoricalDigestTurns
public import Zcash.Validation.Historical.ConcreteBlakeProofs
public import Zcash.Runtime.NU8HistoricalFinishModel
public import Zcash.Runtime.NU8HistoricalAttemptAuthorize

@[expose] public section

namespace Zcash.Runtime.NU8Capacity

open Zcash.Experimental.NU8.Acceptance (Meaning)
open Zcash.Validation.Historical Zcash.Runtime.Historical Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Commitments.History (HashCall Plan)
open Blake2b256.Batch (Request Reply)
open NU8HistoricalCapture
namespace HistoricalFinish
open MixedBlockValidation (ReceiptMode HeaderChecked NoteFinalization)

/-- Advance to the exact world of an independently delivered stage. The
continuation cannot silently switch owner or repeat that stage. -/
def Stage (live : World → Prop) (s : World) (act : BranchProbe.Transport α) (expected : α)
    (next : World → Prop) : Prop :=
  HistoricalAt live s act expected ∧ ∀ t, act.run s = .ok (.ok expected) t → live t → next t

/-- Historical history delivery is needed only for requests actually passed by
its own job, round, and message checks. -/
def HistoryTurns (live : World → Prop)
    (send : HashCall → Request → BranchProbe.Transport (Except HistoryStaged.Error (List Reply)))
    (j : Nat) (phase : HistoryStaged.Phase) : Nat → Plan α → World → Prop
  | fuel + 1, .hash call next, w =>
    match HistoryStaged.checkedRequest j phase call with
    | .error _ => True
    | .ok q =>
      let answer := ConcreteBlake.historyExchange call q
      Stage live w (send call q) answer fun t =>
        match answer >>= HistoryStaged.checkReply q with
        | .error _ => True
        | .ok d => HistoryTurns live send j phase fuel (next d) t
  | _, _, _ => True

theorem HistoryTurns.run {live send j phase fuel} {p : Plan α} {s : World}
    (turns : HistoryTurns live send j phase fuel p s) (hs : live s) :
    HistoricalAt live s (HistoryStaged.runLoop send j phase fuel p)
      (HistoryStaged.runLoop (m := Id) ConcreteBlake.historyExchange j phase fuel p) := by
  induction fuel generalizing p s with
  | zero => cases p <;> exact .pure hs _
  | succ fuel ih =>
    cases p with
    | done | fail => exact .pure hs _
    | hash call next =>
      simp only [HistoryTurns, HistoryStaged.runLoop] at turns ⊢
      cases sent : HistoryStaged.checkedRequest j phase call with
      | error e => exact HistoricalAt.pure hs (Except.error e)
      | ok q =>
        simp only [sent] at turns ⊢
        apply turns.1.bind
        intro t ran ht
        have rest := turns.2 t ran ht
        change HistoricalAt live t _ (match ConcreteBlake.historyExchange call q >>= HistoryStaged.checkReply q with
          | .error e => Except.error e
          | .ok digest => HistoryStaged.runLoop (m := Id) ConcreteBlake.historyExchange j phase fuel (next digest))
        cases reply : (ConcreteBlake.historyExchange call q >>= HistoryStaged.checkReply q) with
        | error e => exact HistoricalAt.pure ht (Except.error e)
        | ok d => exact ih (by simpa only [reply] using rest) ht

/-- The historical modern and v4 modes suppress the native digest work only
when no such attachments are admitted. -/
def ModernAuth [Monad m] (mode : ReceiptMode) (send : List Request → m (List Reply))
    (job : Nat) (scope : MixedBlockValidation.Prepared) (rows : List Receipt) :
    m (Except SaplingAuthorization.Error Unit) :=
  if mode.localSapling then pure (if rows.all (fun r => r.saplingAuthorization.isNone) then .ok () else .error .association)
  else SaplingAuthorization.checkM send job scope.commitments.projection rows

def V4Auth [Monad m] (mode : ReceiptMode) (send : List Request → m (List Reply))
    (job : Nat) (scope : MixedBlockValidation.Prepared) (rows : List Receipt) :
    m (Except SaplingAuthorization.Error Unit) :=
  if mode.localSapling then pure (if rows.all (fun r => r.saplingV4Authorization.isNone) then .ok () else .error .association)
  else SaplingV4.checkM send job scope.prepared scope.commitments.projection rows

private theorem modernTurns {send : List Request → BranchProbe.Transport (List Reply)}
    (actor : HistoricalDigest.ConcreteActor send) (mode job scope rows) (ready : live s) :
    HistoricalAt live s (ModernAuth mode send job scope rows)
      (ModernAuth (m := Id) mode ConcreteBlake.exchange job scope rows) := by
  unfold ModernAuth
  split
  · exact HistoricalAt.pure ready _
  · exact HistoricalDigest.sapling_direct send actor _ _ _ ready

private theorem v4Turns {send : List Request → BranchProbe.Transport (List Reply)}
    (actor : HistoricalDigest.ConcreteActor send) (mode job scope rows) (ready : live s) :
    HistoricalAt live s (V4Auth mode send job scope rows)
      (V4Auth (m := Id) mode ConcreteBlake.exchange job scope rows) := by
  unfold V4Auth
  split
  · exact HistoricalAt.pure ready _
  · exact HistoricalDigest.saplingV4_direct send actor _ _ _ _ ready

/-- `demand` computes only primitive delivery requirements. It carries no
success test on the interpreter, its receipts or the completed transition. -/
def Scheduled (live : World → Prop) (s : World) (demand : HistoricalPrepare.Schedule α)
    (act : BranchProbe.Transport α) (expected : α) (next : World → Prop) : Prop :=
  demand.needs s live ∧ ∀ t, act.run s = .ok (.ok expected) t → live t → next t

@[no_expose] def notePlan := @MixedBlockValidation.planNotesFor

/-- Availability at the scheduled stages of historical completion. Native
note-tree frame limits are discharged by `HistoricalActionRounds.run` and
`HistoricalSaplingRounds.run`; no external stage chooses either tree result.
The external digest turns frame the cursor and flag. The local Script
turn advances that cursor; the subsequent concrete JoinSplit checks
leave the world unchanged. -/
def Turns (cells : HistoricalCaptureCells live) (capture : ScriptTrace.Capture)
    (p : BranchProbe.Providers) (m : Meaning)
    (calls : Zcash.Chain.Historical.Branch.Exchanges BranchProbe.Transport)
    (mode : ReceiptMode) (job : Nat) (scope : MixedBlockValidation.Prepared) (s : World) : Prop :=
  let before := cells.Indexed capture 0
  let after := cells.Indexed capture capture.replies.size
  let demand := HistoricalDigest.request calls.blake
  let proj := scope.commitments.projection
  let prep := scope.prepared
  let rows := calls.receipts
  let st := MixedBlockValidation.saplingContext calls.noteJob scope
  let nt := MixedBlockValidation.noteContext calls.noteJob scope
  let tree := SaplingTreeValidation.plan prep proj
  let header := MixedBlockValidation.checkHeaderM (m := Id) ConcreteBlake.exchange job scope
  before s →
  Scheduled before s (MixedBlockValidation.checkHeaderM demand job scope)
      (MixedBlockValidation.checkHeaderM calls.blake job scope) header fun w =>
    match header with
    | .error _ => True
    | .ok checked =>
      let sapling := SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen) st tree
      HistoricalSaplingRounds before p calls m.pedersen st tree w ∧
      ∀ t, (SaplingTreeStaged.run calls.sapling st tree).run w = .ok (.ok sapling) t → before t →
        match sapling, notePlan mode scope rows with
        | .ok (.ok computed), .ok notes =>
          let auth := ModernAuth (m := Id) mode ConcreteBlake.exchange job scope rows
          ∀ u, (ModernAuth mode calls.blake job scope rows).run t = .ok (.ok auth) u → before u →
            match auth with
            | .error _ => True
            | .ok _ =>
              ∀ v, (ScriptExecution.checkM calls.blake job proj prep rows).run u = .ok (.ok (.ok ())) v →
                after v →
                  let legacy := V4Auth (m := Id) mode ConcreteBlake.exchange job scope rows
                  ∀ w, (V4Auth mode calls.blake job scope rows).run v = .ok (.ok legacy) w → after w →
                    match legacy with
                    | .error _ => True
                    | .ok _ =>
                      match JoinSplitPlan.checkM (m := Id) MixedBlockValidation.joinSplitSha
                          ConcreteBlake.exchange job prep proj rows with
                      | .error _ => True
                      | .ok _ =>
                        let program := NoteTreeValidation.plan notes.inputs notes.native
                        let action := NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange m.sinsemilla) nt program
                        HistoricalActionRounds after p calls m.sinsemilla nt program w ∧
                        ∀ u, (NoteTreeStaged.run calls.note nt program).run w = .ok (.ok action) u → after u →
                          match action with
                          | .ok (.ok modern) =>
                            match MixedBlockValidation.compareSapling modern computed with
                            | .error _ => True
                            | .ok completed =>
                              match MixedBlockValidation.planHistory checked notes completed with
                              | .error _ => True
                              | .ok parent =>
                                HistoryTurns after calls.history job .parent HistoryStaged.maxRounds parent u ∧
                                ∀ v, (HistoryStaged.run calls.history job .parent parent).run u =
                                    .ok (.ok (HistoryStaged.run (m := Id) ConcreteBlake.historyExchange job .parent parent)) v →
                                  after v → match HistoryStaged.run (m := Id) ConcreteBlake.historyExchange job .parent parent with
                                    | .error _ => True
                                    | .ok next => HistoryTurns after calls.history job .next HistoryStaged.maxRounds next v
                          | _ => True
        | _, _ => True

private theorem bindStage {x : BranchProbe.Transport (Except ε α)} {p : Except ε α}
    {f : α → ExceptT ε BranchProbe.Transport β} {g : α → ExceptT ε Id β} {out : β}
    (run : HistoricalAt frame s x p)
    (success : ((ExceptT.mk p >>= g).run) = .ok out)
    (tail : ∀ a t, p = .ok a → x.run s = .ok (.ok p) t → frame t →
      (g a).run = .ok out → HistoricalAt finish t (f a).run (.ok out)) :
    HistoricalAt finish s ((ExceptT.mk x >>= f).run) (.ok out) := by
  obtain ⟨_, t, ran, rfl, ht⟩ := run
  cases h : p with
  | error => rw [h] at success; cases success
  | ok a =>
    rw [h] at success
    obtain ⟨_, u, done, rfl, hu⟩ := tail a t h ran ht success
    refine ⟨_, u, bind_run ran ?_, rfl, hu⟩
    simp only [ExceptT.bindCont, h]
    exact done

private theorem mapStage {x : BranchProbe.Transport (Except δ α)} {p : Except δ α}
    {f : α → ExceptT ε BranchProbe.Transport β} {g : α → ExceptT ε Id β} {out : β} (error : δ → ε)
    (run : HistoricalAt frame s x p)
    (success : ((ExceptT.mk (m := Id) (p.mapError error) >>= g).run) = .ok out)
    (tail : ∀ a t, p = .ok a → x.run s = .ok (.ok p) t → frame t →
      (g a).run = .ok out → HistoricalAt finish t (f a).run (.ok out)) :
    HistoricalAt finish s ((ExceptT.mk ((·.mapError error) <$> x) >>= f).run) (.ok out) := by
  obtain ⟨observed,t,ran,same,ht⟩ := run
  subst observed
  have mapped : (((·.mapError error) <$> x : BranchProbe.Transport (Except ε α))).run s =
      .ok (.ok (p.mapError error)) t := bind_run ran rfl
  apply bindStage (show HistoricalAt frame s ((·.mapError error) <$> x) (p.mapError error) from
    ⟨_,t,mapped,rfl,ht⟩) success
  intro a u ha actual alive passed
  have world := (EST.Out.ok.inj (mapped.symm.trans actual)).2
  subst u
  cases p with
  | error => simp [Except.mapError] at ha
  | ok v =>
    have same := Except.ok.inj ha
    subst a
    exact tail v t rfl ran alive passed

private theorem pureStage {p : Except ε α} {f : α → ExceptT ε BranchProbe.Transport β}
    {g : α → ExceptT ε Id β} {out : β}
    (success : ((ExceptT.mk p >>= g).run) = .ok out)
    (tail : ∀ a, p = .ok a → (g a).run = .ok out → HistoricalAt finish s (f a).run (.ok out)) :
    HistoricalAt finish s ((ExceptT.mk (pure p : BranchProbe.Transport _) >>= f).run) (.ok out) := by
  cases h : p with
  | error => rw [h] at success; cases success
  | ok a => rw [h] at success; exact tail a h success

private theorem finishBound {live p m calls mode job scope s capture} {cells : HistoricalCaptureCells live}
    (turns : Turns cells capture p m calls mode job scope s)
    (entry : cells.Indexed capture 0 s) (replay : CapturedReplay cells capture job scope)
    {other : List Request → BranchProbe.Transport (List Reply)}
    (exchange : calls.blake = capture.exchange other) (rows : calls.receipts = capture.receipts)
    (actor : HistoricalDigest.ConcreteActor other)
    {out : MixedBlockValidation.BoundAccepted scope}
    (success : MixedBlockValidation.finishBoundM (m := Id) mode ConcreteBlake.exchange ConcreteBlake.historyExchange
        (NoteTreeStaged.idealExchange m.sinsemilla) (SaplingTreeStaged.idealExchange m.pedersen)
        job calls.noteJob scope calls.receipts none = .ok out) :
    HistoricalAt (cells.Indexed capture capture.replies.size) s
      (MixedBlockValidation.finishBoundM mode calls.blake calls.history calls.note calls.sapling
        job calls.noteJob scope calls.receipts none) (.ok out) := by
  unfold MixedBlockValidation.finishBoundM at success ⊢
  have turns := turns entry
  dsimp only [Turns] at turns
  unfold notePlan at turns
  apply bindStage ((HistoricalDigest.header calls.blake job scope).2 _ _ turns.1) success
  intro checked w hc hw alive passed
  have entered := turns.2 w hw alive
  rw [hc] at entered
  apply mapStage _ (HistoricalSaplingRounds.run entered.1 alive) passed
  intro tree t htree ht alive passed
  have entered := entered.2 t ht alive
  rw [htree] at entered
  apply pureStage (p := tree.mapError MixedBlockValidation.Error.saplingTree) passed
  intro computed hc passed
  cases tree with
  | error => cases hc
  | ok tree =>
    cases hc
    apply pureStage (p := MixedBlockValidation.planNotesFor mode scope calls.receipts) passed
    intro notes hn passed
    rw [hn] at entered
    have concreteActor : HistoricalDigest.ConcreteActor calls.blake :=
      exchange.symm ▸ HistoricalDigest.ConcreteActor.capture capture actor
    apply mapStage _ (modernTurns concreteActor mode job scope calls.receipts alive) passed
    intro token u ha hu alive passed
    cases token
    have entered := entered u hu alive
    rw [ha] at entered
    have scriptOK := rows.symm ▸ replay.1
    have scripted := replay.2 other u alive
    rw [← exchange, ← rows] at scripted
    rw [scriptOK] at passed
    apply mapStage _ scripted passed
    intro _ v _ hv alive passed
    have entered := entered v hv alive
    apply mapStage _ (v4Turns concreteActor mode job scope calls.receipts alive) passed
    intro _ w he hw alive passed
    have entered := entered w hw alive
    rw [he] at entered
    have joined := HistoricalDigest.joinSplits_direct calls.blake concreteActor job
      scope.prepared scope.commitments.projection calls.receipts
    apply mapStage _ (joined.symm ▸ HistoricalAt.pure alive _) passed
    intro inventory t he ht alive passed
    rw [joined] at ht
    cases ht
    change JoinSplitPlan.checkM (m := Id) MixedBlockValidation.joinSplitSha ConcreteBlake.exchange
      job scope.prepared scope.commitments.projection calls.receipts = .ok inventory at he
    rw [he] at entered
    apply mapStage _ (HistoricalActionRounds.run entered.1 alive) passed
    intro built u hb hu alive passed
    have entered := entered.2 u hu alive
    rw [hb] at entered
    apply pureStage (p := built.mapError MixedBlockValidation.Error.noteTree) passed
    intro modern hm passed
    cases built with
    | error => cases hm
    | ok built =>
      cases hm
      dsimp only at entered
      apply pureStage (p := MixedBlockValidation.compareSapling modern computed) passed
      intro compared hc passed
      rw [hc] at entered
      apply pureStage (p := MixedBlockValidation.selectSprout none compared) passed
      intro completed hc passed
      cases hc
      dsimp only at entered
      apply pureStage (p := MixedBlockValidation.planHistory checked notes compared) passed
      intro parent hp passed
      rw [hp] at entered
      apply mapStage _ (HistoryTurns.run entered.1 alive) passed
      intro next v hn hv alive passed
      have entered := entered.2 v hv alive
      simp only [HistoryStaged.run, hn] at entered
      apply mapStage _ (HistoryTurns.run entered alive) passed
      intro installed w _ _ alive passed
      apply pureStage (p := installed.mapError MixedBlockValidation.historyFailure) passed
      intro after _ done
      exact done ▸ HistoricalAt.pure alive _

private theorem localBind (a : α) (next : α → BranchProbe.Transport β) :
    (pure a >>= next) = next a := rfl

private theorem modelBind (a : Id α) (next : α → Id β) :
    (a >>= next) = next a := rfl

private theorem localRound {ε q r α : Type} (request : Except ε q)
    (send : q → Except ε (List r)) (check : q → List r → Except ε α) :
    checkedTreeTurn request (fun q => (pure (send q) : BranchProbe.Transport _)) check =
      pure (checkedTreeTurn (m := Id) request send check) := by
  cases request <;> rfl

private theorem localTreeRun {α ρ β ε : Type} {d : Nat} (limit : ε)
    (resolve : Nat → Zcash.Pools.Orchard.NoteTree.Call α ρ d → Except ε α)
    (fuel round : Nat) (program : Zcash.Pools.Orchard.NoteTree.Plan α ρ d β) :
    TreeRounds.run limit (fun i call => (pure (resolve i call) : BranchProbe.Transport _)) fuel round program =
      pure (TreeRounds.run (m := Id) limit resolve fuel round program) := by
  induction fuel generalizing round program with
  | zero => cases program <;> rfl
  | succ fuel ih =>
    cases program with
    | done => rfl
    | call call next =>
      simp only [TreeRounds.run, localBind, modelBind]
      split
      · rfl
      · exact ih _ _

private theorem saplingLocal {α} (m : Meaning) (ctx : SaplingTreeStaged.Context)
    (p : SaplingTreeStaged.Program α) :
    SaplingTreeStaged.run (fun q => (pure (SaplingTreeStaged.idealExchange m.pedersen q) :
      BranchProbe.Transport _)) ctx p =
      pure (SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen) ctx p) := by
  unfold SaplingTreeStaged.run
  have same {M : Type → Type} [Monad M] (send : SaplingTreeStaged.Request → M _) :
      SaplingTreeStaged.resolve send ctx = fun i c =>
        checkedTreeTurn (SaplingTreeStaged.checkRequest ctx i c) send SaplingTreeStaged.checkReply := by
    funext i c
    unfold SaplingTreeStaged.resolve checkedTreeTurn
    cases SaplingTreeStaged.checkRequest ctx i c <;> rfl
  simp only [same, localRound, localTreeRun]

private theorem noteLocal {α} (m : Meaning) (ctx : NoteTreeStaged.Context) (p : NoteTreeStaged.Program α) :
    NoteTreeStaged.run (fun q => (pure (NoteTreeStaged.idealExchange m.sinsemilla q) :
      BranchProbe.Transport _)) ctx p =
      pure (NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange m.sinsemilla) ctx p) := by
  unfold NoteTreeStaged.run
  have same {M : Type → Type} [Monad M] (send : NoteTreeStaged.Request → M _) :
      NoteTreeStaged.resolve send ctx = fun i c =>
        checkedTreeTurn (NoteTreeStaged.checkRequest ctx i c) send NoteTreeStaged.checkReply := by
    funext i c
    unfold NoteTreeStaged.resolve checkedTreeTurn
    cases NoteTreeStaged.checkRequest ctx i c <;> rfl
  simp only [same, localRound, localTreeRun]

private theorem historyLocal (job : Nat) (phase : HistoryStaged.Phase) (plan : Plan α) :
    HistoryStaged.run (fun call req => (pure (ConcreteBlake.historyExchange call req) :
      BranchProbe.Transport _)) job phase plan =
      pure (HistoryStaged.run (m := Id) ConcreteBlake.historyExchange job phase plan) := by
  unfold HistoryStaged.run
  induction HistoryStaged.maxRounds generalizing plan with
  | zero => cases plan <;> rfl
  | succ rounds ih =>
    cases plan with
    | done | fail => rfl
    | hash call next =>
      simp only [HistoryStaged.runLoop]
      split
      · rfl
      · rename_i req _
        simp only [localBind, modelBind]
        split
        · rfl
        · exact ih _

private theorem headerLocal (job : Nat) (scope : MixedBlockValidation.Prepared) :
    MixedBlockValidation.checkHeaderM (fun request => (pure (ConcreteBlake.exchange request) :
      BranchProbe.Transport _)) job scope =
      pure (MixedBlockValidation.checkHeaderM (m := Id) ConcreteBlake.exchange job scope) := by
  unfold MixedBlockValidation.checkHeaderM
  split
  · split
    · rfl
    · rename_i parent _
      have direct :
          Zcash.Commitments.HistoryAuthorization.combineM
            (fun request => (pure (ConcreteBlake.exchange request) : BranchProbe.Transport _)) job parent.root
              scope.commitments.authorizationRoot =
          pure (Zcash.Commitments.HistoryAuthorization.combineM (m := Id) ConcreteBlake.exchange job parent.root
            scope.commitments.authorizationRoot) := by
        simp only [Zcash.Commitments.HistoryAuthorization.combineM, localBind, modelBind]
        split <;> rfl
      simp only [direct, localBind, modelBind]
      split
      · rfl
      · split <;> rfl
  · rfl

/-- Each completion stage runs the selected in-process implementation.
There are no captured replies, tree turns, or residual provider worlds. -/
private theorem finishBound_local {live : World → Prop} {s : World} (hs : live s)
    (m : Meaning) (calls : Zcash.Chain.Historical.Branch.Exchanges BranchProbe.Transport)
    (blake : calls.blake = fun q => pure (ConcreteBlake.exchange q))
    (history : calls.history = fun c q => pure (ConcreteBlake.historyExchange c q))
    (note : calls.note = fun q => pure (NoteTreeStaged.idealExchange m.sinsemilla q))
    (sapling : calls.sapling = fun q => pure (SaplingTreeStaged.idealExchange m.pedersen q))
    {mode job scope sprout} {out : MixedBlockValidation.BoundAccepted scope}
    (success : MixedBlockValidation.finishBoundM (m := Id) mode ConcreteBlake.exchange ConcreteBlake.historyExchange
        (NoteTreeStaged.idealExchange m.sinsemilla) (SaplingTreeStaged.idealExchange m.pedersen)
        job calls.noteJob scope calls.receipts sprout = .ok out) :
    HistoricalAt live s
      (MixedBlockValidation.finishBoundM mode calls.blake calls.history calls.note calls.sapling
        job calls.noteJob scope calls.receipts sprout) (.ok out) := by
  let send (q : List Request) : BranchProbe.Transport (List Reply) := pure (ConcreteBlake.exchange q)
  have actor : HistoricalDigest.ConcreteActor send := fun _ _ => rfl
  unfold MixedBlockValidation.finishBoundM at success ⊢
  rw [blake, history, note, sapling]
  apply bindStage ((headerLocal job scope).symm ▸ HistoricalAt.pure hs _) success
  intro checked w _ _ hw passed
  apply mapStage _ ((saplingLocal m _ _).symm ▸ HistoricalAt.pure hw _) passed
  intro tree t _ _ ht passed
  apply pureStage (p := tree.mapError MixedBlockValidation.Error.saplingTree) passed
  intro computed _ passed
  apply pureStage (p := MixedBlockValidation.planNotesFor mode scope calls.receipts) passed
  intro notes _ passed
  apply mapStage _ (modernTurns actor mode job scope calls.receipts ht) passed
  intro _ u _ _ hu passed
  apply mapStage _ ((script_check_local job scope.commitments.projection scope.prepared calls.receipts).symm ▸
    HistoricalAt.pure hu _) passed
  intro _ v _ _ hv passed
  apply mapStage _ (v4Turns actor mode job scope calls.receipts hv) passed
  intro _ w _ _ hw passed
  have joined := HistoricalDigest.joinSplits_direct send actor job scope.prepared scope.commitments.projection calls.receipts
  apply mapStage _ (joined.symm ▸ HistoricalAt.pure hw _) passed
  intro _ t _ _ ht passed
  apply mapStage _ ((noteLocal m _ _).symm ▸ HistoricalAt.pure ht _) passed
  intro built u _ _ hu passed
  apply pureStage (p := built.mapError MixedBlockValidation.Error.noteTree) passed
  intro modern _ passed
  apply pureStage (p := MixedBlockValidation.compareSapling modern computed) passed
  intro compared _ passed
  apply pureStage (p := MixedBlockValidation.selectSprout sprout compared) passed
  intro completed _ passed
  apply pureStage (p := MixedBlockValidation.planHistory checked notes completed) passed
  intro parent _ passed
  apply mapStage _ ((historyLocal job .parent parent).symm ▸ HistoricalAt.pure hu _) passed
  intro next v _ _ hv passed
  apply mapStage _ ((historyLocal job .next next).symm ▸ HistoricalAt.pure hv _) passed
  intro installed w _ _ hw passed
  apply pureStage (p := installed.mapError MixedBlockValidation.historyFailure) passed
  intro _ _ done
  exact done ▸ HistoricalAt.pure hw _

end HistoricalFinish
end Zcash.Runtime.NU8Capacity
