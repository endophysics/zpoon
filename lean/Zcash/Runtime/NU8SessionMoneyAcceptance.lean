module

public import Zcash.Runtime.NU8AcceptanceSession
public import Zcash.Runtime.NU8MonetaryPublication
public import Zcash.Runtime.NU8SessionCharges
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8BatchPublication
import all Zcash.Runtime.NU8LocalActionPublication
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession

open Zcash.Experimental.NU8 Acceptance Monetary NU8Acceptance
open Zcash.Chain.Historical.Monetary (OpeningLookup Inventory InitialWitness)
open Zcash.Validation.Historical
open Zcash.Runtime.NU8AttemptCapacity (observedWorker)
open Parallel.SpendBatch (Observation OwnedSession TranscriptBad)
open NU8BatchPublication

/-- The selected reader interprets only the worker's actual returned output.
Opening-family laws are independent of whether the operation succeeds. -/
abbrev AcceptanceReader (m : Meaning) (check : Retained.Checker IO) :=
  ∀ {q} {out : Ready q}, Returned (check q) (.ok out) → Fidelity m q.before →
    (¬ TranscriptBad out.batch) → ReachedSource m out

/-- Duties for the fixed source reader at only the installed fresh sites.
The worker equation is obtained from the turn, and the preceding monetary
image determines the creator lookup. -/
def AcceptanceOpenings {m p} {past : Zcash.Chain.Historical.Branch.Path} {initial : Inventory}
    {authority : Zcash.Chain.Historical.Monetary.Occurrence → InitialWitness} {choice : OpeningChoices p}
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash}
    {check : Retained.Checker IO} (site : LivePath.CheckReturn check → Retained.Path → Prop)
    (read : AcceptanceReader m check) : Prop :=
  OpeningAt (choice := choice) (historic := historic) (authority := authority)
    (past := past) (initial := initial) site
    (fun parent ok returned => AcceptedOpeningLaws parent.selected ok (read returned))

/-- All opening obligations refer to visits selected by the real switch's
retained command; a refused private suffix has no opening obligation. -/
theorem Switch.money {judge check c keys raws s outcome t visits m p past initial authority historic recent live}
    {choice : OpeningChoices p}
    (switch : Switch judge check c keys raws s outcome t visits)
    (before : RetainedOpenings m p past initial choice authority (historic := historic) c.active recent live)
    (read : AcceptanceReader m check)
    (laws : AcceptanceOpenings (choice := choice) (historic := historic) (authority := authority)
      (past := past) (initial := initial) (CommandSite c keys (LivePath.switch_trace switch.run).choose) read)
    (authorization : OpeningAt (m := m) (choice := choice) (historic := historic) (authority := authority)
      (past := past) (initial := initial) (CommandSite c keys (LivePath.switch_trace switch.run).choose)
      (fun _ ok _ => ¬ TranscriptBad ok.batch)) :
    ∃ opened inventory, Nonempty (RetainedOpenings m p past initial choice authority
      (historic := historic) outcome.published.active opened inventory) :=
  (NU8MonetaryPublication.switched switch.run before (fun parent ok u v ran site =>
    OpenedReturn.ofReached parent.selected (read ⟨u,v,ran⟩)
      (authorization parent ok u v ran site) (laws parent ok u v ran site))).1

/-- A deterministic retained replay needs no exclusion on a sampler. The
site condition records the deterministic route actually delivered by the
source worker (strict or ordinary), not a fresh check of the signature. -/
theorem Switch.deterministicMoney {judge check c keys raws s outcome t visits m p past initial authority historic recent live}
    {choice : OpeningChoices p}
    (switch : Switch judge check c keys raws s outcome t visits)
    (before : RetainedOpenings m p past initial choice authority (historic := historic) c.active recent live)
    (read : AcceptanceReader m check)
    (laws : AcceptanceOpenings (choice := choice) (historic := historic) (authority := authority)
      (past := past) (initial := initial) (CommandSite c keys (LivePath.switch_trace switch.run).choose) read)
    (individual : OpeningAt (m := m) (choice := choice) (historic := historic) (authority := authority)
      (past := past) (initial := initial) (CommandSite c keys (LivePath.switch_trace switch.run).choose)
      (fun _ ok _ => ok.assurance.entries = [])) :
    ∃ opened inventory, Nonempty (RetainedOpenings m p past initial choice authority
      (historic := historic) outcome.published.active opened inventory) :=
  switch.money before read laws (fun parent ok u v ran site => by
    simp [Ready.batch,Assurance.batch,individual parent ok u v ran site,TranscriptBad])

/-- Changes of authorization policy choose evidence, not a different
consensus successor of the same original accepted occurrence. -/
theorem prescribed_mode_agreement {m q x y plan plan' build build' a b}
    (individual : Admitted m q x plan build a) (audit : Admitted m q y plan' build' b)
    (parent : Fidelity m q.before)
    (sapling : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (actions : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (time : Header.Eligible q x.block) :
    x.after q.before = y.after q.before := individual.prescription_unique audit parent sapling actions time

/-- The selected wire may add diagnostic fields, but a successful spool
response still carries the very same entered checker and ready value. -/
theorem observed_entered {providers action session attempts execution q out}
    (seen : Returned (observedWorker providers action session attempts execution q) (.ok out)) :
    ∃ (cell : IO.Ref (Option Report.AttemptRecord)) (traces : IO.Ref (Array Lean.Json)),
      Returned (recordedAttempt providers session traces (cell.set ∘ some) action q) (.ok out) := by
  obtain ⟨s,t,ran⟩ := seen
  unfold observedWorker NU8Acceptance.observedCheck at ran
  obtain ⟨cell,_,_,ran⟩ := returned_bind ran
  obtain ⟨traces,u,_,ran⟩ := returned_bind ran
  obtain ⟨_,v,entered,ran⟩ := returned_bind ran
  obtain ⟨_,_,_,ran⟩ := returned_bind ran
  obtain ⟨spooled,_,_,ran⟩ := returned_bind ran
  cases spooled
  · obtain ⟨_,_,_,ran⟩ := returned_bind ran
    cases ran
  · cases ran
    exact ⟨cell,traces,u,v,entered⟩

noncomputable def observedActionReader {providers check m session attempts execution}
    (laws : NU8LocalAction.Exchanges providers check m) :
    AcceptanceReader (NU8LocalAction.selectedMeaning providers check m)
      (observedWorker providers (some check) session attempts execution) :=
  fun seen =>
    let observed := observed_entered seen
    NU8MonetaryPublication.recordedActionWorkerSource observed.choose_spec.choose_spec laws

/-- The ordinary and strict lanes use the same source reader as the actual
selected check. With no batch owner, only the ordinary case is reachable. -/
theorem observed_individual {providers check session attempts execution q out}
    (unowned : providers.batch = none)
    (seen : Returned (observedWorker providers (some check) session attempts execution q) (.ok out)) :
    out.assurance.entries = [] := by
  obtain ⟨_,_,entered⟩ := observed_entered seen
  cases NU8LocalAction.selected_record_readback (p := providers) (check := check) (session := session) entered with
  | individual receipt => rw [receipt.run.deterministic]; rfl
  | opted _ _ active _ _ => simp [unowned] at active

/-- The selected readback determines the one entered record and its live
owner. This host duty supplies retirement framing, not a paid row. -/
def ObservedActionFrames {d : Deployment} {check session attempts execution q out}
    (seen : Returned (observedWorker d.providers (some check) session attempts execution q) (.ok out)) : Prop :=
  let worker := observed_entered seen
  ∀ s t, recordedAttempt d.providers session worker.choose_spec.choose (worker.choose.set ∘ some) (some check) q s =
    .ok (.ok out) t →
    ∀ entered : ActionEntered d check session worker.choose_spec.choose q out s t (some (worker.choose.set ∘ some)),
      entered.Frame

/-- Use the actual owner's retired readback for this acceptance output. A
later strict check of another input says nothing about these observations. -/
theorem observed_paid_safe {d : Deployment} {check session attempts execution q out}
    {owner : OwnedSession cap} {path : owner.Coordinates} {lifetime : List Observation}
    (seen : Returned (observedWorker d.providers (some check) session attempts execution q) (.ok out))
    (frames : ObservedActionFrames seen) (closed : Closed d path)
    (included : path.observations ⊆ lifetime) (safe : ¬ TranscriptBad lifetime) :
    ¬ TranscriptBad out.batch := by
  let worker := observed_entered seen
  obtain ⟨s,t,ran⟩ := worker.choose_spec.choose_spec
  obtain ⟨entered⟩ := action_record_entered_exists (d := d) ran
  exact Zcash.Runtime.NU8Capacity.Selection.paid_excludes closed included (entered.paid (frames s t ran entered)) safe

/-- Exact source commands that enter a switch. Management, stale pending,
shape rejection and observation do not create an opening duty. -/
inductive OpensSwitch (c : Retained.Controller) (pending : Option Retained.Pending) :
    Except Failure Operation → List Retained.Handle → List Retained.Input → Prop where
  | change {ids raws keys} (handles : Retained.selectHandles c ids = .ok keys) :
    OpensSwitch c pending (.ok (.change ids raws)) keys raws
  | resume {raw token} (existing : pending = some token)
      (current : Retained.current c token c.session c.generation raw = true) :
    OpensSwitch c pending (.ok (.resume raw)) [] [raw]

abbrev SwitchSites {judge check c keys raws s outcome t visits}
    (switch : Switch judge check c keys raws s outcome t visits) :=
  CommandSite c keys (LivePath.switch_trace switch.run).choose

/-- Application of the opening-family laws at one actual acceptance turn.
Its safety proof can use empty fresh rows or qualification on paid rows. -/
structure AcceptanceTurnMoneyLaws {m p past initial authority} (choice : OpeningChoices p)
    (historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash)
    {judge check batch c pending s command result t visits}
    (_turn : SourceTurn judge check batch c pending s command result t visits)
    (read : AcceptanceReader m check) : Prop where
  openings : ∀ keys raws (switch : Switch judge check c keys raws s result.outcome t visits),
    OpensSwitch c pending command keys raws →
    AcceptanceOpenings (choice := choice) (historic := historic) (authority := authority)
      (past := past) (initial := initial) (SwitchSites switch) read
  authorization : ∀ keys raws (switch : Switch judge check c keys raws s result.outcome t visits),
    OpensSwitch c pending command keys raws →
    OpeningAt (m := m) (choice := choice) (historic := historic) (authority := authority)
      (past := past) (initial := initial) (SwitchSites switch)
      (fun _ ok _ => ¬ TranscriptBad ok.batch)

/-- Ordinary or strict checks discharge the fresh qualification with their
actual returned evidence; the incumbent still needs its certified spine. -/
theorem AcceptanceTurnMoneyLaws.deterministic {m p past initial authority} {choice : OpeningChoices p}
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash}
    {judge check batch c pending s command result t visits}
    {turn : SourceTurn judge check batch c pending s command result t visits}
    {read : AcceptanceReader m check}
    (openings : ∀ keys raws (switch : Switch judge check c keys raws s result.outcome t visits),
      OpensSwitch c pending command keys raws →
      AcceptanceOpenings (choice := choice) (historic := historic) (authority := authority)
        (past := past) (initial := initial) (SwitchSites switch) read)
    (fresh : ∀ {q} {out : Ready q}, Returned (check q) (.ok out) → out.assurance.entries = []) :
    AcceptanceTurnMoneyLaws (past := past) (initial := initial) (authority := authority) choice historic turn read :=
  ⟨openings,by
    intro _ _ _ _ path recent inventory issued source prior ok u v ran site
    simp [Ready.batch,Assurance.batch,fresh ⟨u,v,ran⟩,TranscriptBad]⟩

theorem SourceTurn.money {judge check batch c pending s command result t visits}
    {m p past initial authority historic recent live} {choice : OpeningChoices p}
    (turn : SourceTurn judge check batch c pending s command result t visits)
    (prior : RetainedOpenings m p past initial choice authority (historic := historic) c.active recent live)
    (read : AcceptanceReader m check)
    (laws : AcceptanceTurnMoneyLaws (past := past) (initial := initial) (authority := authority) choice historic turn read) :
    ∃ opened inventory, Nonempty (RetainedOpenings m p past initial choice authority
      (historic := historic) result.outcome.published.active opened inventory) := by
  cases turn with
  | change handles chosen =>
    exact chosen.money prior read (laws.openings _ _ chosen (.change handles))
      (laws.authorization _ _ chosen (.change handles))
  | resume pending current chosen =>
    exact chosen.money prior read (laws.openings _ _ chosen (.resume pending current))
      (laws.authorization _ _ chosen (.resume pending current))
  | _ => exact ⟨_,_,⟨prior⟩⟩

/-- The same returned acceptance controller retains its original monetary
spine across an arbitrary finite prefix. In particular only the fresh
installed portion after a rewind is opened; refusing keeps the prior spine. -/
theorem RecordedPrefix.money {cfg judge cell first origin final exit m p past initial authority historic recent live}
    {choice : OpeningChoices p} (recorded : RecordedPrefix cfg judge cell first origin final exit)
    (start : RetainedOpenings m p past initial choice authority
      (historic := historic) first.installed.1.active recent live)
    (reader : ∀ {before after s t} (frame : RecordedTurn cfg judge cell before after s t),
      AcceptanceReader m (observedWorker cfg.providers cfg.action before.installed.1.session frame.attempts cfg.execution))
    (law : ∀ {before after s t} (frame : RecordedTurn cfg judge cell before after s t),
      AcceptanceTurnMoneyLaws (past := past) (initial := initial) (authority := authority)
        choice historic frame.turn (reader frame)) :
    ∃ opened inventory, Nonempty (RetainedOpenings m p past initial choice authority
      (historic := historic) final.installed.1.active opened inventory) := by
  induction recorded with
  | start => exact ⟨_,_,⟨start⟩⟩
  | snoc _ command ih =>
    obtain ⟨_,_,⟨prior⟩⟩ := ih
    rw [command.advanced]
    exact command.turn.money prior (reader command) (law command)

/-- EOF does not replay or select a new monetary opening family. Apply
`RetainedOpenings.accounting` to this returned spine and its historical cut. -/
theorem RecordedSession.money {cfg judge first origin returned exit m p past initial authority historic recent live}
    {choice : OpeningChoices p} (session : RecordedSession cfg judge first origin returned exit)
    (start : RetainedOpenings m p past initial choice authority
      (historic := historic) first.installed.1.active recent live)
    (reader : ∀ {cell before after s t} (frame : RecordedTurn cfg judge cell before after s t),
      AcceptanceReader m (observedWorker cfg.providers cfg.action before.installed.1.session frame.attempts cfg.execution))
    (law : ∀ {cell before after s t} (frame : RecordedTurn cfg judge cell before after s t),
      AcceptanceTurnMoneyLaws (past := past) (initial := initial) (authority := authority)
        choice historic frame.turn (reader frame)) :
    ∃ opened inventory, Nonempty (RetainedOpenings m p past initial choice authority
      (historic := historic) returned.active opened inventory) := by
  obtain ⟨_,_,_,_,_,_,_,_,recorded,_,_,_,_,_,same⟩ := session.reached
  rw [same]
  exact recorded.money start reader law

end Zcash.Runtime.NU8AcceptanceSession
