module

public import Zcash.Runtime.NU8AcceptanceSessionSource
import all Zcash.Runtime.NU8Acceptance
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession

open Lean Zcash.Experimental.NU8 Acceptance NU8Acceptance
open Zcash.Runtime.Historical
open Zcash.Runtime.NU8Capacity

def refused (c : Retained.Controller) (pending : Option Retained.Pending) (e : Failure) : Result :=
  ⟨⟨c,some e,0⟩,pending,none,false,"ok"⟩

def unchanged (c : Retained.Controller) (pending : Option Retained.Pending) : Result :=
  {outcome := ⟨c,none,0⟩, pending}

def switched (ids : List Nat) (raws : List Retained.Input) (pending : Option Retained.Pending)
    (outcome : Retained.Outcome) : Result :=
  {outcome, pending, committed := outcome.failure.isNone && (!ids.isEmpty || !raws.isEmpty)}

def resumed (outcome : Retained.Outcome) : Result :=
  {outcome, pending := none, committed := outcome.failure.isNone}

/-- Source command semantics at the installed controller before the invocation.
    `change` validates only the fresh replacement after undoing the indicated
    retained occurrences. A failed private suffix keeps its trace and retires
    its issuance coordinates without installing any of that suffix. -/
inductive SourceTurn (judge : Judgment) (check : Retained.Checker IO)
    (batch : Option NU8BatchOwner.Handle) (c : Retained.Controller) (pending : Option Retained.Pending)
    (s : World) : Except Failure Operation → Result → World → List (Visit check) → Prop where
  | malformed : SourceTurn judge check batch c pending s (.error why) (refused c pending why) s []
  | observe : SourceTurn judge check batch c pending s (.ok .observe) (unchanged c pending) s []
  | cancelledStaged : SourceTurn judge check batch c pending s (.ok .cancelStaged)
      {unchanged c pending with status := "cancelled"} s []
  | stray : SourceTurn judge check batch c pending s (.ok (.part part))
      (refused c pending (.operational "unexpected switch part")) s []
  | cancelMissing (absent : pending = none) : SourceTurn judge check batch c pending s (.ok .cancel)
      (refused c pending (.stale "no outstanding job")) s []
  | cancelStale (existing : pending = some old) (stale : (old.generation == c.generation) = false) :
      SourceTurn judge check batch c pending s (.ok .cancel) (refused c pending (.stale "pending owner")) s []
  | cancelLive (existing : pending = some old) (current : old.generation = c.generation) :
      SourceTurn judge check batch c pending s (.ok .cancel)
        {unchanged (RetainedCore.retire c) none with status := "cancelled"} s []
  | noBatch (missing : batch = none) : SourceTurn judge check batch c pending s (.ok (.batchMode mode))
      (refused c pending (.operational "batch unavailable")) s []
  | mode (owner : batch = some h) (set : NU8BatchOwner.setMode h next s = .ok () t) :
      SourceTurn judge check batch c pending s (.ok (.batchMode next))
        (unchanged (RetainedCore.retire c) none) t []
  | handles (failed : Retained.selectHandles c ids = .error why) :
      SourceTurn judge check batch c pending s (.ok (.change ids raws)) (refused c pending why) s []
  | change (handles : Retained.selectHandles c ids = .ok keys)
      (checked : Switch judge check c keys raws s outcome t visits) :
      SourceTurn judge check batch c pending s (.ok (.change ids raws)) (switched ids raws pending outcome) t visits
  | pending (existing : pending = some old) (current : old.generation = c.generation) :
      SourceTurn judge check batch c pending s (.ok (.prepare raw))
        (refused c pending (.stale "already issued")) s []
  | prepareRefused (available : ∀ old, pending = some old → old.generation ≠ c.generation)
      (computed : prepareNotice c raw = .error why) :
      SourceTurn judge check batch c pending s (.ok (.prepare raw)) (refused c pending why) s []
  | prepare (available : ∀ old, pending = some old → old.generation ≠ c.generation)
      (computed : prepareNotice c raw = .ok job) :
      SourceTurn judge check batch c pending s (.ok (.prepare raw))
        {unchanged c (some (Retained.pending c raw)) with announced := some job} s []
  | resumeMissing (absent : pending = none) : SourceTurn judge check batch c pending s (.ok (.resume raw))
      (refused c none (.stale "no outstanding job")) s []
  | resumeStale (existing : pending = some old)
      (stale : Retained.current c old c.session c.generation raw = false) :
      SourceTurn judge check batch c pending s (.ok (.resume raw))
        (resumed ⟨RetainedCore.retire c,some (.stale "pending owner"),0⟩) s []
  | resume (existing : pending = some old) (live : Retained.current c old c.session c.generation raw = true)
      (checked : Switch judge check c [] [raw] s outcome t visits) :
      SourceTurn judge check batch c pending s (.ok (.resume raw)) (resumed outcome) t visits

private theorem pure_bind_io (a : α) (f : α → IO β) : (pure a >>= f : IO β) = f a := rfl

private theorem prepare_run {check c pending batch raw s}
    (available : ∀ old, pending = some old → old.generation ≠ c.generation) :
    operate check c pending batch (.ok (.prepare raw)) s =
      .ok (match prepareNotice c raw with
        | .error why => refused c pending why
        | .ok job => {unchanged c (some (Retained.pending c raw)) with announced := some job}) s := by
  cases h : pending with
  | none =>
    simp only [operate, pure_bind_io, refused, unchanged]
    cases prepareNotice c raw <;> rfl
  | some old =>
    have stale : (old.generation == c.generation) = false := by simpa using available old h
    simp only [operate, pure_bind_io, stale, Bool.false_eq_true, ↓reduceIte, refused, unchanged]
    cases prepareNotice c raw <;> rfl

theorem SourceTurn.run {judge check batch c pending s command result t visits}
    (turn : SourceTurn judge check batch c pending s command result t visits) :
    operate check c pending batch command s = .ok result t := by
  cases turn with
  | malformed | observe | cancelledStaged | stray => rfl
  | cancelMissing absent => subst pending; rfl
  | cancelStale existing stale => subst pending; simp only [operate, stale]; rfl
  | cancelLive existing current => subst pending; simp only [operate, current, beq_self_eq_true]; rfl
  | noBatch missing => subst batch; rfl
  | mode owner set => subst batch; exact bind_run rfl (bind_run set rfl)
  | handles failed => simp only [operate,pure_bind_io]; rw [failed]; rfl
  | change handles chosen =>
    simp only [operate,pure_bind_io]; rw [handles]; exact bind_run chosen.run rfl
  | pending existing current => subst pending; simp only [operate, current, beq_self_eq_true]; rfl
  | prepareRefused available computed | prepare available computed =>
    rw [prepare_run available, computed]
  | resumeMissing absent => subst pending; rfl
  | resumeStale existing stale =>
    subst pending
    change RetainedCore.current c _ c.session c.generation _ = false at stale
    simp only [operate, pure_bind_io, Retained.resumeM, RetainedCore.resumeM, stale]; rfl
  | resume existing current chosen =>
    subst pending
    change RetainedCore.current c _ c.session c.generation _ = true at current
    simp only [operate, pure_bind_io, Retained.resumeM, RetainedCore.resumeM, current]
    exact bind_run chosen.run rfl

theorem SourceTurn.ancestry {judge root check batch c pending s command result t visits}
    (turn : SourceTurn judge check batch c pending s command result t visits)
    (prior : Ancestry judge root c.active) : Ancestry judge root result.outcome.published.active := by
  cases turn with
  | change _ chosen | resume _ _ chosen => exact chosen.ancestry prior
  | _ => exact prior

theorem SourceTurn.refusal {judge check batch c pending s command result t visits}
    (turn : SourceTurn judge check batch c pending s command result t visits)
    (failure : result.outcome.failure.isSome = true) : result.outcome.published.active = c.active := by
  cases turn with
  | change _ chosen | resume _ _ chosen => exact chosen.refusal failure
  | _ => rfl

/-- A source demand can be made only after the actual retained handles or
    pending token resolve. Later demands are indexed by the same private
    controller and actual world returned by the previously checked occurrence. -/
inductive Demand (judge : Judgment) (check : Retained.Checker IO) (c : Retained.Controller)
    (pending : Option Retained.Pending) (entry : World) :
    Except Failure Operation → Retained.Controller → Retained.Input → World → Prop where
  | change (handles : Retained.selectHandles c ids = .ok keys) (cut : Retained.rewind c keys = .ok base)
      (reached : VisitPrefix judge check ⟨base,c.generation,c.session⟩ entry raws work (raw :: rest) s) :
      Demand judge check c pending entry (.ok (.change ids raws)) work raw s
  | resume (existing : pending = some old) (current : Retained.current c old c.session c.generation source = true)
      (cut : Retained.rewind c [] = .ok base)
      (reached : VisitPrefix judge check ⟨base,c.generation,c.session⟩ entry [source] work (raw :: rest) s) :
      Demand judge check c pending entry (.ok (.resume source)) work raw s

private theorem VisitPrefix.remaining_le {judge check base start original c rest s}
    (prior : VisitPrefix judge check base start original c rest s) :
    rest.length ≤ original.length := by
  induction prior with
  | start => exact Nat.le_refl _
  | advance _ _ _ ih => exact (Nat.le_succ _).trans ih

private theorem select_empty (c : Retained.Controller) : Retained.selectHandles c [] = .ok [] := by
  cases h : c.active.records <;> simp [Retained.selectHandles,Retained.selectHandles.go,h]

/-- A direct single-candidate extension makes exactly one demand, at the
    installed controller and the actual spool entry. -/
theorem Demand.appendOne {judge check c pending entry work source raw s}
    (demand : Demand judge check c pending entry (.ok (.change [] [source])) work raw s) :
    work = c ∧ raw = source ∧ s = entry := by
  cases demand with
  | change handles cut prior =>
    have keys := select_empty c
    rw [keys] at handles
    cases handles
    have rewound : Retained.rewind c [] = .ok c.active := rfl
    rw [rewound] at cut
    cases cut
    cases prior with
    | start => exact ⟨by cases c; rfl,rfl,rfl⟩
    | advance prev _ _ =>
      have room := prev.remaining_le
      simp only [List.length_cons,List.length_nil] at room
      omega

private theorem SourceReplay.emptyResult {judge check c progress s result t visits}
    (trace : SourceReplay judge check c progress [] s result t visits) :
    result = .ok c ∧ visits = [] := by
  cases trace
  exact ⟨rfl,rfl⟩

private theorem SourceReplay.appendOne {judge check c progress raw s result t visits}
    (trace : SourceReplay judge check c progress [raw] s result t visits)
    (valid : ∀ outcome, judge c.active.state.view c.generation raw outcome → outcome.isOk = true) :
    ∃ checked : Ready (scope c.active.state.view c.generation raw),
      result = .ok (RetainedCore.install checked) ∧ Verdict judge c raw (.ok checked) ∧ visits.length = 1 := by
  cases trace with
  | refuse failed verdict =>
    have impossible := valid _ verdict
    rw [failed] at impossible
    cases impossible
  | advance checked verdict tail =>
    obtain ⟨success,rfl⟩ := tail.emptyResult
    exact ⟨_,success,checked ▸ verdict,rfl⟩

/-- A decoded single-candidate extension described by a success-only
    source judgment really installs that candidate, with one visit. -/
theorem SourceTurn.appendOne {judge check batch c pending s raw result t visits}
    (turn : SourceTurn judge check batch c pending s (.ok (.change [] [raw])) result t visits)
    (valid : ∀ outcome, judge c.active.state.view c.generation raw outcome → outcome.isOk = true) :
    ∃ checked : Ready (scope c.active.state.view c.generation raw),
      result = switched [] [raw] pending ⟨RetainedCore.install checked,none,1⟩ ∧
      Verdict judge c raw (.ok checked) ∧ visits.length = 1 := by
  have handles := select_empty c
  have cut : Retained.rewind c [] = .ok c.active := rfl
  cases turn with
  | handles failed => rw [handles] at failed; cases failed
  | change chosen selected =>
    rw [handles] at chosen
    cases chosen
    cases selected with
    | stale failed => rw [cut] at failed; cases failed
    | rebuilt rewound trace =>
      rw [cut] at rewound
      cases rewound
      obtain ⟨checked,same,source,one⟩ := trace.appendOne valid
      rw [same]
      exact ⟨checked,rfl,source,one⟩

/-- Derive the command step by opening only its reached source occurrences and
    the one actual owner-mode transition. In particular staleness has no delivery
    obligation and a refused private suffix cannot inspect its remaining input. -/
theorem SourceTurn.complete {judge : Judgment} {check : Retained.Checker IO} {batch c pending s command}
    {live : World → Prop}
    (deliver : ∀ work raw t, Demand judge check c pending s command work raw t → live t →
      At (check (scope work.active.state.view work.generation raw)) t
      (fun r u => live u ∧ Verdict judge work raw r))
    (modes : ∀ h next, batch = some h → live s → At (NU8BatchOwner.setMode h next) s (fun _ t => live t))
    (initial : live s) :
    ∃ result t visits, SourceTurn judge check batch c pending s command result t visits ∧ live t := by
  cases command with
  | error why => exact ⟨_,_,[],.malformed,initial⟩
  | ok op =>
    cases op with
    | observe => exact ⟨_,_,[],.observe,initial⟩
    | cancelStaged => exact ⟨_,_,[],.cancelledStaged,initial⟩
    | part part => exact ⟨_,_,[],.stray,initial⟩
    | cancel =>
      cases h : pending with
      | none => exact ⟨_,_,[],.cancelMissing rfl,initial⟩
      | some old =>
        by_cases current : old.generation = c.generation
        · exact ⟨_,_,[],.cancelLive rfl current,initial⟩
        · exact ⟨_,_,[],.cancelStale rfl (by simpa using current),initial⟩
    | batchMode next =>
      cases h : batch with
      | none => exact ⟨_,_,[],.noBatch rfl,initial⟩
      | some owner =>
        obtain ⟨⟨⟩,_,changed,alive⟩ := modes owner next h initial
        exact ⟨_,_,[],.mode rfl changed,alive⟩
    | change ids raws =>
      cases h : Retained.selectHandles c ids with
      | error why => exact ⟨_,_,[],.handles h,initial⟩
      | ok keys =>
        obtain ⟨_,_,_,selected,alive⟩ := Switch.complete (c := c) (keys := keys) (raws := raws)
          (fun _ cut work raw _ t reached => deliver work raw t (.change h cut reached)) initial
        exact ⟨_,_,_,.change h selected,alive⟩
    | prepare raw =>
      by_cases existsLive : ∃ old, pending = some old ∧ old.generation = c.generation
      · obtain ⟨old,existing,current⟩ := existsLive
        exact ⟨_,_,[],.pending existing current,initial⟩
      · have available : ∀ old, pending = some old → old.generation ≠ c.generation :=
          fun old h eq => existsLive ⟨old,h,eq⟩
        cases computed : prepareNotice c raw with
        | ok job => exact ⟨_,_,[],.prepare available computed,initial⟩
        | error why => exact ⟨_,_,[],.prepareRefused available computed,initial⟩
    | resume raw =>
      cases h : pending with
      | none => exact ⟨_,_,[],.resumeMissing rfl,initial⟩
      | some old =>
        cases current : Retained.current c old c.session c.generation raw with
        | false => exact ⟨_,_,[],.resumeStale rfl current,initial⟩
        | true =>
          obtain ⟨_,_,_,selected,alive⟩ := Switch.complete (c := c) (keys := []) (raws := [raw])
            (fun _ cut work original _ t reached => deliver work original t (.resume h current cut reached)) initial
          exact ⟨_,_,_,.resume rfl current selected,alive⟩

end Zcash.Runtime.NU8AcceptanceSession
