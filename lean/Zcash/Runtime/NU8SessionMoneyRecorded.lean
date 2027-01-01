import Zcash.Runtime.NU8SessionCharges
import Zcash.Runtime.NU8SessionMoney

namespace Zcash.Runtime.NU8Capacity.Selection

open Zcash.Experimental.NU8 Acceptance Monetary
open Zcash.Experimental.NU8.Selection
open Parallel.SpendBatch (OwnedSession OwnedEntry TranscriptBad Observation)
open NU8BatchPublication NU8BatchOwner NU8MonetaryPublication

/-- The selected opening-family laws are scoped to the original offers of
each command. In particular no law asks the worker to accept that offer. -/
def RecordedOpeningLaws {meaning p} (boundary : Boundary meaning p) (d : Deployment)
    (action : Option NU8Acceptance.ActionCheck) : RecordedCommand → Prop
  | .complete invocation attempts book _ request _ =>
    SelectionLaws boundary (recordedSelector d invocation action attempts book) [request]
  | .publish invocation attempts book _ _ =>
    SelectionLaws boundary (recordedSelector d invocation action attempts book) (publicationInputs book)

/-- The opened publication is identified by its original command, concrete
validator invocation, precise private exit world, and returned book. -/
def RecordedPublicationMoney {meaning p} (boundary : Boundary meaning p) (d : Deployment)
    (action : Option NU8Acceptance.ActionCheck) (trace : List RecordedCommand) : Publication → Prop
  | .acceptance _ => False
  | .selection before key result => ∃ invocation attempts entry exit,
    RecordedCommand.publish invocation attempts before key entry ∈ trace ∧
    publishM (recordedSelector d invocation action attempts before) before key entry = .ok result exit ∧
    SessionPublicationMoney boundary (recordedSelector d invocation action attempts before) before key result

private theorem RecordedPublicationMoney.extend {meaning p} {boundary : Boundary meaning p} {d action trace x}
    {trace' : List RecordedCommand} (money : RecordedPublicationMoney boundary d action trace x)
    (kept : trace ⊆ trace') : RecordedPublicationMoney boundary d action trace' x := by
  cases x with
  | acceptance => exact False.elim money
  | selection before key result =>
    obtain ⟨i,a,s,t,seen,ran,inventory⟩ := money
    exact ⟨i,a,s,t,kept seen,ran,inventory⟩

private theorem paid_image {d : Deployment} {path : Path} (paid : RewindPaid d path) :
    ∀ e ∈ path.image.batchEntries, d.Paid e := by
  cases paid with
  | origin rows | next _ _ rows => exact rows

private theorem paid_image_excludes {d : Deployment} {owner : OwnedSession cap} {path : owner.Coordinates}
    {image : Image} {lifetime : List Observation} (closed : Closed d path) (earlier : path.observations ⊆ lifetime)
    (safe : ¬ TranscriptBad lifetime) (rows : ∀ e ∈ image.batchEntries, d.Paid e) :
    ¬ TranscriptBad image.batch := by
  rw [← image.batchEntries_exact]
  exact paid_excludes closed earlier rows safe

/-- Induction over the recorded prefix produced by the session execution.
Successful checks add only the opened candidate, while a publication starts
from the exact rewound certificate. Neither a refused suffix nor a stale
submission creates openings; both remain in `trace` for charge readback.
The exclusion can be over a larger lifetime than this one retired owner. -/
theorem RecordedPrefix.conditionalMoney {d m root check old memo book xs origin exit trace}
    {meaning p} {boundary : Boundary meaning p} {owner : OwnedSession cap} {path : owner.Coordinates}
    {lifetime : List Observation}
    (history : RecordedPrefix d m root (some check) old memo book xs origin exit trace)
    (base : boundary.base = root)
    (rules : ∀ command ∈ trace, RecordedOpeningLaws boundary d (some check) command)
    (closed : Closed d path) (earlier : path.observations ⊆ lifetime) (safe : ¬ TranscriptBad lifetime) :
    SessionMoney boundary book ∧
      ∀ published ∈ xs, RecordedPublicationMoney boundary d (some check) trace published := by
  induction history with
  | start limits same _ => exact ⟨SessionMoney.start (base.trans same.symm),by simp⟩
  | interleave _ _ _ ih => exact ih rules
  | receive _ ran ih =>
    obtain ⟨prior,published⟩ := ih rules
    exact ⟨prior.receive ran,published⟩
  | detach _ ran ih =>
    obtain ⟨prior,published⟩ := ih rules
    exact ⟨prior.detach ran,published⟩
  | configure _ _ ih | mode _ _ ih =>
    obtain ⟨prior,published⟩ := ih rules
    exact ⟨prior.reframe rfl rfl rfl,published⟩
  | cancel _ ih =>
    obtain ⟨prior,published⟩ := ih rules
    exact ⟨prior.reframe rfl rfl rfl,published⟩
  | @complete book xs origin s t trace key request result history log budget attempts frame ran evidence ih =>
    obtain ⟨prior,published⟩ := ih (fun command mem => rules command (List.mem_append_left _ mem))
    have retained := action_recorded_completion (history.sound log budget).1 ran evidence
    exact ⟨prior.complete (rules _ (List.mem_append_right _ List.mem_cons_self)) ran
      (fun tip mem => paid_image_excludes closed earlier safe (paid_image (retained.paidTips tip mem))),
      fun out mem => (published out mem).extend (fun _ inTrace => List.mem_append_left _ inTrace)⟩
  | @publish book xs origin s t trace key result history log budget attempts frame ran laws evidence ih =>
    obtain ⟨prior,publishedEarlier⟩ := ih (fun command mem => rules command (List.mem_append_left _ mem))
    have publishRules : SelectionLaws boundary (recordedSelector d ⟨old,log,memo,budget⟩ (some check) attempts book)
        (publicationInputs book) := rules _ (List.mem_append_right _ List.mem_cons_self)
    by_cases success : result.status = .published
    · have retained := (history.sound log budget).1
      obtain ⟨_,paid⟩ := action_recorded_paid retained.paidCurrent
        (fun tip mem => retained.paidTips tip (Registry.eligible_iff.mp mem).1) ran (evidence success) success
      obtain ⟨money,publishedHere⟩ := prior.publish publishRules ran success (paid_excludes closed earlier paid safe)
      refine ⟨money,?_⟩
      intro out mem
      rw [published, ite_eq_left success] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_,_,_,_,List.mem_append_right _ List.mem_cons_self,ran,publishedHere⟩
      · exact (publishedEarlier out mem).extend (fun _ inTrace => List.mem_append_left _ inTrace)
    · refine ⟨prior.refuse ran success,?_⟩
      intro out mem
      rw [published, ite_eq_right success] at mem
      exact (publishedEarlier out mem).extend (fun _ inTrace => List.mem_append_left _ inTrace)

/-- The same original paid rows also discharge the execution's conditional
authorization conclusion. This is separate from the opening laws used for
the inventory, and does not rely on the current mode of the owner. -/
theorem RecordedPublicationMoney.authorization {d m root check old memo book xs origin exit trace publication}
    {meaning p} {boundary : Boundary meaning p} {owner : OwnedSession cap} {path : owner.Coordinates}
    {lifetime : List Observation}
    (money : RecordedPublicationMoney boundary d (some check) trace publication)
    (history : RecordedPrefix d m root (some check) old memo book xs origin exit trace)
    (retained : publication ∈ xs) (closed : Closed d path)
    (included : path.observations ⊆ lifetime) (safe : ¬ TranscriptBad lifetime) :
    NU8LocalAction.LocalValid d check m root publication := by
  cases publication with
  | acceptance => exact money.elim
  | selection before key result =>
    obtain ⟨i,_,_,_,_,_,_⟩ := money
    have supported := (history.sound i.log i.budget).2 _ retained
    exact supported.2 (paid_excludes closed included supported.1 safe)

/-- The final monetary indices and the entire chronological charge
projection are consequences of the same installed session prefix. Ledger
closing is only the real owner cut, not permission to restart the session. -/
theorem RecordedPrefix.conditionalSettlement {d m root check old memo book xs origin exit trace}
    {meaning p} {boundary : Boundary meaning p} {owner : OwnedSession cap} {path : owner.Coordinates}
    {lifetime : List Observation}
    (history : RecordedPrefix d m root (some check) old memo book xs origin exit trace)
    (base : boundary.base = root) (rules : ∀ command ∈ trace, RecordedOpeningLaws boundary d (some check) command)
    (closed : Closed d path) (later : OwnerContinues d exit d.last)
    (earlier : path.observations ⊆ lifetime) (safe : ¬ TranscriptBad lifetime) :
    SessionMoney boundary book ∧
    (∀ published ∈ xs, RecordedPublicationMoney boundary d (some check) trace published) ∧
    ∃ cs, RecordedPrefixCharges d (some check) trace cs ∧ SessionDebits d origin exit cs path := by
  obtain ⟨money,published⟩ := history.conditionalMoney base rules closed earlier safe
  exact ⟨money,published,history.sessionDebits closed later⟩

/-- Audit policy at the actual mode-read positions of one selected
validator, including entered visits which fail. It promises no result of
any validator, and does not constrain future mode changes. -/
def DeterministicModes (d : Deployment) (i : Invocation) (check : NU8Acceptance.ActionCheck)
    (attempts : Report.Attempts) (book : Book) : Prop :=
  ∀ {session q s t result} (within : q.input.job < book.current.generation + i.budget)
    (ran : (recordedSelector d i (some check) attempts book).modern session q s = .ok result t),
    ∀ w, NU8BatchOwner.mode d.handle (recordedVisit (d := d) (i := i) (book := book) within ran).start ≠
      .ok (some .conditional) w

theorem DeterministicModes.checks {d i check attempts book}
    (policy : DeterministicModes d i check attempts book) :
    DeterministicChecks (recordedSelector d i (some check) attempts book) := by
  intro session q out seen
  obtain ⟨s,t,ran⟩ := seen
  by_cases within : q.input.job < book.current.generation + i.budget
  · let visited := recordedVisit (d := d) (i := i) (book := book) within ran
    have result : (.ok out : Except Failure (Ready q)) = visited.result := by
      rcases (recordedSelectorVisit within ran).choose_spec with same | impossible
      · exact same
      · cases impossible
    obtain ⟨entered⟩ := action_record_entered_exists (d := d) (result.symm ▸ visited.returned)
    cases entered with
    | ordinary _ _ receipt =>
      simp [Ready.batch,Assurance.batch,receipt.deterministic,Assurance.individual]
    | @opted mode read selected _ _ _ reached _ =>
      cases mode with
      | strict => exact reached.audit_empty
      | conditional => exact (policy within ran read.workerAt selected).elim
  · unfold recordedSelector recordedSelectionChecks NU8Selection.observedValidators at ran
    dsimp only at ran
    simp only [Nat.le_of_not_gt within,↓reduceIte] at ran
    cases ran

/-- A non-owning deployed worker has only its individual lane. This result
still follows from the actual local Action/Sapling reader. -/
theorem individual_recorded_checks {old providers check memo attempts limit}
    (unowned : providers.batch = none) :
    DeterministicChecks (NU8LocalAction.recordedValidators old providers check memo attempts limit) := by
  intro session q out seen
  cases NU8LocalAction.recorded_modern_readback seen with
  | individual receipt =>
    simp [Ready.batch,Assurance.batch,receipt.run.deterministic,Assurance.individual]
  | opted _ _ active _ _ => simp [unowned] at active

/-- For an owner-backed run, require audit/individual mode per entered
attempt, not merely on the last returned book. -/
def RecordedDeterminism (d : Deployment) (check : NU8Acceptance.ActionCheck) : RecordedCommand → Prop
  | .complete invocation attempts book _ _ _ | .publish invocation attempts book _ _ =>
    DeterministicModes d invocation check attempts book

theorem RecordedPrefix.deterministicSettlement {d m root check old memo book xs origin exit trace}
    {meaning p} {boundary : Boundary meaning p} {owner : OwnedSession cap} {path : owner.Coordinates}
    (history : RecordedPrefix d m root (some check) old memo book xs origin exit trace)
    (base : boundary.base = root) (rules : ∀ command ∈ trace, RecordedOpeningLaws boundary d (some check) command)
    (modes : ∀ command ∈ trace, RecordedDeterminism d check command)
    (closed : Closed d path) (later : OwnerContinues d exit d.last) :
    SessionMoney boundary book ∧ DeterministicBook book ∧
    ∃ cs, RecordedPrefixCharges d (some check) trace cs ∧ SessionDebits d origin exit cs path := by
  have opened : SessionMoney boundary book ∧ DeterministicBook book := by
    clear closed later
    induction history with
    | start _ same _ => exact ⟨.start (base.trans same.symm),.start⟩
    | interleave _ _ _ ih => exact ih rules modes
    | receive _ ran ih =>
      let ⟨prior,clean⟩ := ih rules modes
      exact ⟨prior.receive ran,clean.receive ran⟩
    | detach _ ran ih =>
      let ⟨prior,clean⟩ := ih rules modes
      exact ⟨prior.detach ran,clean.detach ran⟩
    | configure _ _ ih | mode _ _ ih | cancel _ ih =>
      let ⟨prior,clean⟩ := ih rules modes
      exact ⟨prior.reframe rfl rfl rfl,clean.reframe rfl rfl⟩
    | @complete book _ _ _ _ _ _ _ _ _ log budget attempts _ ran _ ih =>
      obtain ⟨prior,clean⟩ := ih (fun command mem => rules command (List.mem_append_left _ mem))
        (fun command mem => modes command (List.mem_append_left _ mem))
      have modeAt : DeterministicModes d ⟨old,log,memo,budget⟩ check attempts book :=
        modes _ (List.mem_append_right _ List.mem_cons_self)
      exact prior.completeChecked clean (rules _ (List.mem_append_right _ List.mem_cons_self)) modeAt.checks ran
    | @publish book _ _ _ _ _ _ _ _ log budget attempts _ ran _ _ ih =>
      obtain ⟨prior,clean⟩ := ih (fun command mem => rules command (List.mem_append_left _ mem))
        (fun command mem => modes command (List.mem_append_left _ mem))
      have modeAt : DeterministicModes d ⟨old,log,memo,budget⟩ check attempts book :=
        modes _ (List.mem_append_right _ List.mem_cons_self)
      obtain ⟨money,kept,_⟩ := prior.publishChecked clean (rules _ (List.mem_append_right _ List.mem_cons_self))
        modeAt.checks ran
      exact ⟨money,kept⟩
  exact ⟨opened.1,opened.2,history.sessionDebits closed later⟩

end Zcash.Runtime.NU8Capacity.Selection
