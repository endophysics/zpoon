module

public import Zcash.Runtime.NU8AcceptanceSessionWorker
public import Zcash.Runtime.NU8FailedCharges
import all Zcash.Runtime.NU8FailedCharges
import all Zcash.Runtime.NU8BatchPublication
import all Zcash.Runtime.NU8ServeProof
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8AttemptCapacity
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession

open Lean Zcash.Experimental.NU8 Acceptance NU8Acceptance
open Zcash.Runtime.Historical
open Zcash.Runtime.NU8Capacity
open Zcash.Runtime.NU8AttemptCapacity (ObservedCells observedWorker)
open Zcash.Runtime.NU8Capacity.AcceptanceWorker (InstallCell startupReport)
open Zcash.Runtime.NU8Capacity.Selection (AttemptSpoolOpened discardSpool)
open NU8BatchOwner (Charge)
open NU8BatchPublication (Deployment PassiveAt WorkerSite workerClose CommandCharges
  recordedAttempt reachedRecordedWorkerWire ScopedFailureFrame workerExit recorded_worker_wire_timeline)

abbrev OwnerContinues (d : Deployment) (s t : World) := (d.lock.state s).Continues (d.lock.state t)

/-- Framing of the actual owner by administrative effects and scoped worker
    primitives. It assumes neither reservation history nor the result of a
    checker, rebuild, or command. -/
structure OwnerEffects (cfg : Context) (d : Deployment) : Prop where
  sameProviders : cfg.providers = d.providers
  attached : cfg.providers.batch = some d.handle
  alloc : ∀ {α : Type} (x : α) s, PassiveAt d (IO.mkRef x : IO (IO.Ref α)) s
  load : ∀ {α : Type} (ref : IO.Ref α) s, PassiveAt d (ref.get : IO α) s
  store : ∀ {α : Type} (ref : IO.Ref α) (x : α) s, PassiveAt d (ref.set x : IO Unit) s
  transport : ∀ c look s, PassiveAt d (readInput cfg.reader c look) s
  spool : ∀ (attempts : Report.Attempts) row s, PassiveAt d (attempts.record row) s
  initial : ∀ c s, PassiveAt d (startupReport cfg.providers cfg.label cfg.replay cfg.past c cfg.execution) s
  report : ∀ before input attempts result s, PassiveAt d (turnReport cfg before input attempts result) s
  cleanup : ∀ attempts s, PassiveAt d (discardSpool attempts) s
  close : ∀ s, PassiveAt d (workerClose d) s
  primitive : ∀ session q s record trace u, ObservedCells s record trace u →
    ScopedFailureFrame d (WorkerSite.mkAt (action := cfg.action) (record := some (record.set ∘ some))
      session trace q u)

private theorem at_return {d : Deployment} {α : Type} {act : IO α} {s t result}
    (frame : PassiveAt d act s) (ran : act s = .ok result t) : OwnerContinues d s t := by
  simpa only [PassiveAt,ran,workerExit] using frame

abbrev ObservedChecker (cfg : Context) (session : Nat) (attempts : Report.Attempts) :=
  observedWorker cfg.providers cfg.action session attempts cfg.execution

def VisitCharges (cfg : Context) (d : Deployment) (session : Nat) (attempts : Report.Attempts)
    (visit : Visit (ObservedChecker cfg session attempts)) (cs : List Charge) : Prop :=
  let q := scope visit.before.active.state.view visit.before.generation visit.raw
  ∃ (record : IO.Ref (Option Report.AttemptRecord)) (trace : IO.Ref (Array Json)) (u v : World)
      (inner : Except Failure (Ready q)),
    ObservedCells visit.entry record trace u ∧
    recordedAttempt d.providers session trace (record.set ∘ some) cfg.action q u = .ok inner v ∧
    ∃ frame : ScopedFailureFrame d (WorkerSite.mkAt (action := cfg.action)
        (record := some (record.set ∘ some)) session trace q u),
      CommandCharges d (reachedRecordedWorkerWire frame) cs

private theorem Visit.accounted {cfg d session attempts}
    (effects : OwnerEffects cfg d) (visit : Visit (ObservedChecker cfg session attempts)) :
    ∃ cs, VisitCharges cfg d session attempts visit cs ∧
      (d.lock.state visit.entry).Charges (d.lock.state visit.exit) cs := by
  have run := visit.ran
  unfold ObservedChecker observedWorker NU8Acceptance.observedCheck at run
  obtain ⟨record,a,allocated,tail⟩ := BranchProbe.returned_bind run
  obtain ⟨trace,u,traceAllocated,tail⟩ := BranchProbe.returned_bind tail
  obtain ⟨result,v,checked,tail⟩ := BranchProbe.returned_bind tail
  obtain ⟨seen,w,loaded,tail⟩ := BranchProbe.returned_bind tail
  obtain ⟨success,y,saved,tail⟩ := BranchProbe.returned_bind tail
  let q := scope visit.before.active.state.view visit.before.generation visit.raw
  have cells : ObservedCells visit.entry record trace u := ⟨a,allocated,traceAllocated⟩
  have frame := effects.primitive session q visit.entry record trace u cells
  have actual : recordedAttempt d.providers session trace (record.set ∘ some) cfg.action q u = .ok result v := by
    rw [← effects.sameProviders]
    exact checked
  have prior := (at_return (effects.alloc _ _) allocated).trans (at_return (effects.alloc _ _) traceAllocated)
  have later := (at_return (effects.load _ _) loaded).trans (at_return (effects.spool _ _ _) saved)
  have final : OwnerContinues d v visit.exit := by
    cases success with
    | true =>
      have same := (EST.Out.ok.inj tail).2
      exact same ▸ later
    | false =>
      obtain ⟨⟨⟩,z,stopped,finished⟩ := BranchProbe.returned_bind tail
      have same := (EST.Out.ok.inj finished).2
      have closed : workerClose d y = .ok () z := by
        unfold workerClose
        rw [← effects.sameProviders]
        exact stopped
      exact same ▸ later.trans (at_return (effects.close y) closed)
  have charged := (recorded_worker_wire_timeline frame).charges frame
  change ∃ cs, CommandCharges d (reachedRecordedWorkerWire frame) cs ∧
    (d.lock.state u).Charges (d.lock.state (workerExit (recordedAttempt d.providers session trace
      (record.set ∘ some) cfg.action q u))) cs at charged
  rw [actual,workerExit] at charged
  obtain ⟨cs,observed,debit⟩ := charged
  exact ⟨cs,⟨record,trace,u,v,result,cells,actual,frame,observed⟩,debit.frame prior final⟩

inductive AttemptCharges (cfg : Context) (d : Deployment) (session : Nat) (attempts : Report.Attempts) :
    List (Visit (ObservedChecker cfg session attempts)) → List Charge → Prop where
  | nil : AttemptCharges cfg d session attempts [] []
  | cons (checked : VisitCharges cfg d session attempts visit xs)
      (rest : AttemptCharges cfg d session attempts visits ys) :
      AttemptCharges cfg d session attempts (visit :: visits) (xs ++ ys)

private theorem SourceReplay.accounted {cfg d session attempts judge c progress raws s result t visits}
    (effects : OwnerEffects cfg d)
    (trace : SourceReplay judge (ObservedChecker cfg session attempts) c progress raws s result t visits) :
    ∃ cs, AttemptCharges cfg d session attempts visits cs ∧ (d.lock.state s).Charges (d.lock.state t) cs := by
  induction trace with
  | empty => exact ⟨[],.nil,.empty .same⟩
  | refuse =>
    obtain ⟨cs,recorded,charged⟩ : ∃ cs, VisitCharges cfg d session attempts (by assumption) cs ∧ _ :=
      Visit.accounted effects (by assumption)
    exact ⟨cs,by simpa only [List.append_nil] using AttemptCharges.cons recorded .nil,charged⟩
  | advance _ _ _ ih =>
    obtain ⟨xs,observed,debit⟩ := Visit.accounted effects (show Visit (ObservedChecker cfg session attempts) from by assumption)
    obtain ⟨ys,tail,rest⟩ := ih
    exact ⟨xs ++ ys,.cons observed tail,debit.append rest⟩

private theorem Switch.accounted {cfg d session attempts judge c keys raws s result t visits}
    (effects : OwnerEffects cfg d)
    (selected : Switch judge (ObservedChecker cfg session attempts) c keys raws s result t visits) :
    ∃ cs, AttemptCharges cfg d session attempts visits cs ∧ (d.lock.state s).Charges (d.lock.state t) cs := by
  cases selected with
  | stale => exact ⟨[],.nil,.empty .same⟩
  | rebuilt _ trace => exact trace.accounted effects

private theorem SourceTurn.accounted {cfg d session attempts judge c pending s input result t visits}
    (effects : OwnerEffects cfg d)
    (turn : SourceTurn judge (ObservedChecker cfg session attempts) cfg.providers.batch c pending s input result t visits) :
    ∃ cs, AttemptCharges cfg d session attempts visits cs ∧ (d.lock.state s).Charges (d.lock.state t) cs := by
  cases turn with
  | change _ selected | resume _ _ selected => exact selected.accounted effects
  | mode owner ran =>
    have same := Option.some.inj (effects.attached.symm.trans owner)
    exact ⟨[],.nil,.empty (d.lock.mode_history (same.symm ▸ ran))⟩
  | _ => exact ⟨[],.nil,.empty .same⟩

theorem RecordedTurn.accounted {cfg judge cell before after s t d}
    (effects : OwnerEffects cfg d) (turn : RecordedTurn cfg judge cell before after s t) :
    ∃ cs, AttemptCharges cfg d before.installed.1.session turn.attempts turn.visits cs ∧
      (d.lock.state s).Charges (d.lock.state t) cs := by
  have opened := turn.spool
  unfold AttemptSpoolOpened at opened
  obtain ⟨file,stats,a,start,allocated,_⟩ := opened
  have beforeWork := (at_return (effects.load _ _) turn.readInstalled).trans
    ((at_return (effects.transport _ _ _) turn.readInput).trans
      ((at_return (effects.alloc _ _) start).trans (at_return (effects.alloc _ _) allocated)))
  have afterWork := (at_return (effects.store _ _ _) turn.wrote).trans
    ((at_return (effects.report _ _ _ _ _) turn.replied).trans (at_return (effects.cleanup _ _) turn.disposed))
  obtain ⟨cs,observed,charged⟩ := turn.turn.accounted effects
  exact ⟨cs,observed,charged.frame beforeWork afterWork⟩

/-- Exact, ordered concatenation of the real command debits, independent of
    whether each command retained its private work. -/
inductive PrefixCharges (d : Deployment) :
    {cfg : Context} → {judge : Judgment} → {cell : InstallCell} → {first : Cursor} → {origin : World} →
      {last : Cursor} → {t : World} → RecordedPrefix cfg judge cell first origin last t → List Charge → Prop where
  | nil {cfg : Context} {judge : Judgment} {cell : InstallCell} {first : Cursor} {origin : World} :
      PrefixCharges d (RecordedPrefix.start (cfg := cfg) (judge := judge) (cell := cell)
      (first := first) (origin := origin)) []
  | snoc {cfg : Context} {judge : Judgment} {cell : InstallCell} {first before after : Cursor}
      {origin s t : World} {prior : RecordedPrefix cfg judge cell first origin before s}
      {turn : RecordedTurn cfg judge cell before after s t}
      (earlier : PrefixCharges d prior xs)
      (command : AttemptCharges cfg d before.installed.1.session turn.attempts turn.visits ys) :
      PrefixCharges d (RecordedPrefix.snoc prior turn) (xs ++ ys)

theorem RecordedPrefix.accounted {cfg judge cell first origin last t d}
    (effects : OwnerEffects cfg d) (history : RecordedPrefix cfg judge cell first origin last t) :
    ∃ cs, PrefixCharges d history cs ∧ (d.lock.state origin).Charges (d.lock.state t) cs := by
  induction history with
  | start => exact ⟨[],.nil,.empty .same⟩
  | snoc _ command ih =>
    obtain ⟨xs,previous,paid⟩ := ih
    obtain ⟨ys,current,charged⟩ := command.accounted effects
    exact ⟨xs ++ ys,.snoc previous current,paid.append charged⟩

/-- No successful publication is needed to charge the exact same EOF return;
    later use of the owner only continues this history. -/
theorem RecordedSession.accounted {cfg judge first origin returned t d}
    (effects : OwnerEffects cfg d) (record : RecordedSession cfg judge first origin returned t) :
    ∃ (cs : List Charge) (cell : InstallCell) (last : Cursor) (u v : World)
      (history : RecordedPrefix cfg judge cell first u last v), PrefixCharges d history cs ∧
      (d.lock.state origin).Charges (d.lock.state t) cs ∧ returned = last.installed.1 := by
  obtain ⟨cell,last,a,u,v,eofAt,opening,allocated,history,_,readAt,loaded,eof,final,returned⟩ := record.reached
  obtain ⟨cs,actual,charged⟩ := history.accounted effects
  have before := (at_return (effects.initial _ _) opening).trans (at_return (effects.alloc _ _) allocated)
  have after := (at_return (effects.load _ _) loaded).trans
    ((at_return (effects.transport _ _ _) eof).trans (at_return (effects.load _ _) final))
  exact ⟨cs,cell,last,u,v,history,actual,charged.frame before after,returned⟩

/-- Preserve accounting across the production worker's final close, on the
    same attached owner created for the historical/modern startup. -/
theorem WorkerSession.accounted {options startup profileBytes genesis live opening m lines paths
    headerCommand deadline limits oldLimit frames judge returned t}
    (record : WorkerSession (options := options) (startup := startup) (profileBytes := profileBytes)
      (genesis := genesis) (live := live) opening m lines paths headerCommand deadline limits oldLimit frames judge returned t)
    (owner : ∀ setup replay p reader session start, opening.Replayed m lines setup replay →
      Zcash.Runtime.NU8Capacity.AcceptanceWorker.RuntimeOpened options paths setup headerCommand deadline limits oldLimit
        p reader session start → ∃ d, OwnerEffects (runtimeContext options setup replay p reader) d) :
    ∃ (cfg : Context) (d : Deployment) (first last : Cursor) (cell : InstallCell)
      (start entered reached : World) (cs : List Charge)
      (history : RecordedPrefix cfg (judge cfg) cell first entered last reached),
        PrefixCharges d history cs ∧ (d.lock.state start).Charges (d.lock.state t) cs ∧
        returned = last.installed.1 := by
  obtain ⟨setup,replay,p,reader,session,start,eof,replayed,runtime,trace,closed⟩ := record.reached
  obtain ⟨d,effects⟩ := owner setup replay p reader session start replayed runtime
  obtain ⟨cs,cell,last,u,v,history,charges,paid,state⟩ := trace.accounted effects
  have cleaned : workerClose d eof = .ok () t := by
    unfold workerClose
    rw [← effects.sameProviders]
    exact closed
  exact ⟨_,d,_,last,cell,start,u,v,cs,history,charges,paid.frame .same (at_return (effects.close eof) cleaned),state⟩

end Zcash.Runtime.NU8AcceptanceSession
