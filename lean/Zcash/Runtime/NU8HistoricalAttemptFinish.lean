module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Runtime.NU8HistoricalDigestTurns
public import Zcash.Validation.Historical.ConcreteBlakeProofs
public import Zcash.Runtime.NU8HistoricalFinishModel

@[expose] public section

namespace Zcash.Runtime.NU8Capacity

open Zcash.Experimental.NU8.Acceptance (Meaning)
open Zcash.Validation.Historical Zcash.Runtime.Historical Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Commitments.History (HashCall Plan)
open Blake2b256.Batch (Request Reply)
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

private theorem modernTurns (send : List Request → BranchProbe.Transport (List Reply)) (mode job scope rows) :
    HistoricalPrepare.Tracks (ModernAuth mode send job scope rows)
      (ModernAuth mode (HistoricalDigest.request send) job scope rows)
      (ModernAuth (m := Id) mode ConcreteBlake.exchange job scope rows) := by
  unfold ModernAuth
  split
  · exact .pure _
  · exact HistoricalDigest.sapling send _ _ _

private theorem v4Turns (send : List Request → BranchProbe.Transport (List Reply)) (mode job scope rows) :
    HistoricalPrepare.Tracks (V4Auth mode send job scope rows)
      (V4Auth mode (HistoricalDigest.request send) job scope rows)
      (V4Auth (m := Id) mode ConcreteBlake.exchange job scope rows) := by
  unfold V4Auth
  split
  · exact .pure _
  · exact HistoricalDigest.saplingV4 send _ _ _ _

/-- `demand` computes only primitive delivery requirements. It carries no
success test on the interpreter, its receipts or the completed transition. -/
def Scheduled (live : World → Prop) (s : World) (demand : HistoricalPrepare.Schedule α)
    (act : BranchProbe.Transport α) (expected : α) (next : World → Prop) : Prop :=
  demand.needs s live ∧ ∀ t, act.run s = .ok (.ok expected) t → live t → next t

@[no_expose] def notePlan := @MixedBlockValidation.planNotesFor

/-- Availability at the scheduled stages of historical completion. Native
note-tree frame limits are discharged by `HistoricalActionRounds.run` and
`HistoricalSaplingRounds.run`; no external stage chooses either tree result.
All digest arms use their reached per-batch service in the original order. -/
def Turns (live : World → Prop) (p : BranchProbe.Providers) (m : Meaning)
    (calls : Zcash.Chain.Historical.Branch.Exchanges BranchProbe.Transport)
    (mode : ReceiptMode) (job : Nat) (scope : MixedBlockValidation.Prepared) (s : World) : Prop :=
  let demand := HistoricalDigest.request calls.blake
  let proj := scope.commitments.projection
  let prep := scope.prepared
  let rows := calls.receipts
  let st := MixedBlockValidation.saplingContext calls.noteJob scope
  let nt := MixedBlockValidation.noteContext calls.noteJob scope
  let tree := SaplingTreeValidation.plan prep proj
  let header := MixedBlockValidation.checkHeaderM (m := Id) ConcreteBlake.exchange job scope
  Scheduled live s (MixedBlockValidation.checkHeaderM demand job scope)
      (MixedBlockValidation.checkHeaderM calls.blake job scope) header fun w =>
    match header with
    | .error _ => True
    | .ok checked =>
      let sapling := SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen) st tree
      HistoricalSaplingRounds live p calls m.pedersen st tree w ∧
      ∀ t, (SaplingTreeStaged.run calls.sapling st tree).run w = .ok (.ok sapling) t → live t →
        match sapling, notePlan mode scope rows with
        | .ok (.ok computed), .ok notes =>
          let auth := ModernAuth (m := Id) mode ConcreteBlake.exchange job scope rows
          Scheduled live t (ModernAuth mode demand job scope rows)
              (ModernAuth mode calls.blake job scope rows) auth fun u =>
            match auth with
            | .error _ => True
            | .ok _ =>
              let script := ScriptExecution.checkM (m := Id) ConcreteBlake.exchange job proj prep rows
              Scheduled live u (ScriptExecution.checkM demand job proj prep rows)
                  (ScriptExecution.checkM calls.blake job proj prep rows) script fun v =>
                match script with
                | .error _ => True
                | .ok _ =>
                  let legacy := V4Auth (m := Id) mode ConcreteBlake.exchange job scope rows
                  Scheduled live v (V4Auth mode demand job scope rows)
                      (V4Auth mode calls.blake job scope rows) legacy fun w =>
                    match legacy with
                    | .error _ => True
                    | .ok _ =>
                      let js := JoinSplitPlan.checkM (m := Id) MixedBlockValidation.joinSplitSha ConcreteBlake.exchange
                        job prep proj rows
                      Scheduled live w (JoinSplitPlan.checkM (fun rs => pure (MixedBlockValidation.joinSplitSha rs))
                          demand job prep proj rows) (JoinSplitPlan.checkM (fun rs => pure (MixedBlockValidation.joinSplitSha rs))
                          calls.blake job prep proj rows) js fun t =>
                        match js with
                        | .error _ => True
                        | .ok _ =>
                          let program := NoteTreeValidation.plan notes.inputs notes.native
                          let action := NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange m.sinsemilla) nt program
                          HistoricalActionRounds live p calls m.sinsemilla nt program t ∧
                          ∀ u, (NoteTreeStaged.run calls.note nt program).run t = .ok (.ok action) u → live u →
                            match action with
                            | .ok (.ok modern) =>
                              match MixedBlockValidation.compareSapling modern computed with
                              | .error _ => True
                              | .ok completed =>
                                match MixedBlockValidation.planHistory checked notes completed with
                                | .error _ => True
                                | .ok parent =>
                                  HistoryTurns live calls.history job .parent HistoryStaged.maxRounds parent u ∧
                                  ∀ v, (HistoryStaged.run calls.history job .parent parent).run u =
                                      .ok (.ok (HistoryStaged.run (m := Id) ConcreteBlake.historyExchange job .parent parent)) v →
                                    live v → match HistoryStaged.run (m := Id) ConcreteBlake.historyExchange job .parent parent with
                                      | .error _ => True
                                      | .ok next => HistoryTurns live calls.history job .next HistoryStaged.maxRounds next v
                            | _ => True
        | _, _ => True

private theorem bindStage {x : BranchProbe.Transport (Except ε α)} {p : Except ε α}
    {f : α → ExceptT ε BranchProbe.Transport β} {g : α → ExceptT ε Id β}
    (run : HistoricalAt live s x p)
    (tail : ∀ a t, p = .ok a → x.run s = .ok (.ok p) t → live t →
      HistoricalAt live t (f a).run (g a).run) :
    HistoricalAt live s ((ExceptT.mk x >>= f).run) ((ExceptT.mk p >>= g).run) := by
  apply run.bind
  intro t ran ht
  cases h : p with
  | error e => exact .pure ht _
  | ok a => exact tail a t h ran ht

private theorem mapStage {x : BranchProbe.Transport (Except δ α)} {p : Except δ α}
    {f : α → ExceptT ε BranchProbe.Transport β} {g : α → ExceptT ε Id β} (error : δ → ε)
    (run : HistoricalAt live s x p)
    (tail : ∀ a t, p = .ok a → x.run s = .ok (.ok p) t → live t →
      HistoricalAt live t (f a).run (g a).run) :
    HistoricalAt live s ((ExceptT.mk ((·.mapError error) <$> x) >>= f).run)
      ((ExceptT.mk (m := Id) (p.mapError error) >>= g).run) := by
  obtain ⟨observed,t,ran,same,ht⟩ := run
  subst observed
  have mapped : (((·.mapError error) <$> x : BranchProbe.Transport (Except ε α))).run s =
      .ok (.ok (p.mapError error)) t := bind_run ran rfl
  apply bindStage (show HistoricalAt live s ((·.mapError error) <$> x) (p.mapError error) from
    ⟨_,t,mapped,rfl,ht⟩)
  intro a u ha actual alive
  have world := (EST.Out.ok.inj (mapped.symm.trans actual)).2
  subst u
  cases p with
  | error => simp [Except.mapError] at ha
  | ok v =>
    have same := Except.ok.inj ha
    subst a
    exact tail v t rfl ran alive

private theorem pureStage {p : Except ε α} {f : α → ExceptT ε BranchProbe.Transport β}
    {g : α → ExceptT ε Id β} (hs : live s)
    (tail : ∀ a, p = .ok a → HistoricalAt live s (f a).run (g a).run) :
    HistoricalAt live s ((ExceptT.mk (pure p : BranchProbe.Transport _) >>= f).run)
      ((ExceptT.mk p >>= g).run) := by
  cases h : p with
  | error e => exact .pure hs _
  | ok a => exact tail a h

private theorem finishBound {live p m calls mode job scope s}
    (turns : Turns live p m calls mode job scope s) (hs : live s) :
    HistoricalAt live s (MixedBlockValidation.finishBoundM mode calls.blake calls.history calls.note calls.sapling
      job calls.noteJob scope calls.receipts none)
      (MixedBlockValidation.finishBoundM (m := Id) mode ConcreteBlake.exchange ConcreteBlake.historyExchange
        (NoteTreeStaged.idealExchange m.sinsemilla) (SaplingTreeStaged.idealExchange m.pedersen)
        job calls.noteJob scope calls.receipts none) := by
  unfold MixedBlockValidation.finishBoundM
  unfold Turns at turns
  dsimp only at turns
  unfold notePlan at turns
  apply bindStage ((HistoricalDigest.header calls.blake job scope).2 _ _ turns.1)
  intro checked w hc hw alive
  have entered := turns.2 w hw alive
  rw [hc] at entered
  apply mapStage _ (HistoricalSaplingRounds.run entered.1 alive)
  intro tree t htree ht alive
  have entered := entered.2 t ht alive
  rw [htree] at entered
  apply pureStage alive
  intro computed hc
  cases tree with
  | error => cases hc
  | ok tree =>
    cases hc
    apply pureStage alive
    intro notes hn
    rw [hn] at entered
    apply mapStage _ ((modernTurns calls.blake mode job scope calls.receipts).2 _ _ entered.1)
    intro _ u ha hu alive
    have entered := entered.2 u hu alive
    rw [ha] at entered
    apply mapStage _ ((HistoricalDigest.scripts calls.blake job _ _ _).2 _ _ entered.1)
    intro _ v he hv alive
    have entered := entered.2 v hv alive
    rw [he] at entered
    apply mapStage _ ((v4Turns calls.blake mode job scope calls.receipts).2 _ _ entered.1)
    intro _ w he hw alive
    have entered := entered.2 w hw alive
    rw [he] at entered
    apply mapStage _ ((HistoricalDigest.joinSplits calls.blake job _ _ _).2 _ _ entered.1)
    intro _ t he ht alive
    have entered := entered.2 t ht alive
    rw [he] at entered
    apply mapStage _ (HistoricalActionRounds.run entered.1 alive)
    intro built u hb hu alive
    have entered := entered.2 u hu alive
    rw [hb] at entered
    apply pureStage alive
    intro modern hm
    cases built with
    | error => cases hm
    | ok built =>
      cases hm
      dsimp only at entered
      apply pureStage alive
      intro compared hc
      rw [hc] at entered
      apply pureStage alive
      intro completed hc
      cases hc
      dsimp only at entered
      apply pureStage alive
      intro parent hp
      rw [hp] at entered
      apply mapStage _ (HistoryTurns.run entered.1 alive)
      intro next v hn hv alive
      have entered := entered.2 v hv alive
      simp only [HistoryStaged.run, hn] at entered
      apply mapStage _ (HistoryTurns.run entered alive)
      intro installed w _ _ alive
      apply pureStage alive
      intro after _
      exact .pure alive _

theorem Turns.run {live p m calls mode job scope s}
    (turns : Turns live p m calls mode job scope s) (hs : live s) :
    HistoricalAt live s (MixedBlockValidation.finishForM mode calls.blake calls.history calls.note calls.sapling
      job calls.noteJob scope calls.receipts none) (model m mode job calls.noteJob scope calls.receipts) := by
  unfold model MixedBlockValidation.finishForM
  change HistoricalAt live s _ (Except.map Subtype.val (MixedBlockValidation.finishBoundM (m := Id)
    mode ConcreteBlake.exchange ConcreteBlake.historyExchange _ _ job calls.noteJob scope calls.receipts none))
  exact (finishBound turns hs).map (fun r => r.map Subtype.val)

end HistoricalFinish
end Zcash.Runtime.NU8Capacity
