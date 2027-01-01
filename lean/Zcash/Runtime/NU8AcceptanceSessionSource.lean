module

public import Zcash.Runtime.NU8AcceptanceReturn
public import Zcash.Runtime.NU8LateSource
import all Zcash.Runtime.NU8Acceptance
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession

open Lean Zcash.Experimental.NU8 Acceptance
open Zcash.Runtime.Historical
open Zcash.Runtime.NU8Capacity

/-- The semantics of an attempted original occurrence, independent of IO, reports,
    ready tickets and the command loop. Operational withholding is separate from
    source validity; it does not assert a consensus failure. -/
inductive Candidate (m : Meaning) (build : Authorization.PQ.Build) (authority : Option LateAuthority) (parent : State)
    (generation : Nat) (raw : Retained.Input) : Except Failure State → Prop where
  | valid {i trees mmr}
      (domain : SupportedSource m parent generation raw i)
      (validity : SourceAllowed m parent generation raw i build)
      (canonical : SourceHistory.Canonical m parent generation raw i trees mmr) :
      Candidate m build authority parent generation raw (.ok ((i.fill trees mmr).after parent))
  | outside (unsupported : ¬ Supported (scope parent generation raw)) :
      Candidate m build authority parent generation raw (.error (domainFailure (scope parent generation raw)))
  | economics {reason}
      (refused : Economics.staged (Digest.send Digest.sha) (scope parent generation raw) = .error reason) :
      Candidate m build authority parent generation raw (.error reason)
  | header {prepared reason}
      (staged : Economics.staged (Digest.send Digest.sha) (scope parent generation raw) = .ok prepared)
      (refused : Header.prepare (scope parent generation raw) prepared.prepared.block = .error reason) :
      Candidate m build authority parent generation raw (.error reason)
  | late {selected reason} (chosen : authority = some selected) (identity : selected.build = build)
      (meaning : selected.Interprets m) (refused : LateRefusal selected (scope parent generation raw) reason) :
      Candidate m build authority parent generation raw (.error reason)
  | spool {child} (validity : Candidate m build authority parent generation raw (.ok child)) :
      Candidate m build authority parent generation raw (.error (.operation .spool "attempt spool"))

abbrev Judgment := State → Nat → Retained.Input → Except Failure State → Prop

/-- Which source candidate the session intends to submit at this occurrence.
    A success cannot be discharged by proving a different valid source recipe;
    refusal of a spool append does not relabel the valid source as invalid. -/
inductive Intent where
  | accept (source : SourceHistory.Input)
  | reject (reason : Failure)
  | spoolRefusal (source : SourceHistory.Input)

abbrev Script := State → Nat → Retained.Input → Intent

def expected (m : Meaning) (build : Authorization.PQ.Build) (authority : Option LateAuthority) (script : Script) : Judgment :=
  fun parent generation raw result =>
    Candidate m build authority parent generation raw result ∧
      match script parent generation raw with
      | .accept i => ∃ trees mmr, SourceHistory.Canonical m parent generation raw i trees mmr ∧
          result = .ok ((i.fill trees mmr).after parent)
      | .reject why => result = .error why
      | .spoolRefusal _ => result = .error (.operation .spool "attempt spool")

theorem expected_success {m build authority script parent generation raw result i}
    (judged : expected m build authority script parent generation raw result)
    (planned : script parent generation raw = .accept i) :
    ∃ trees mmr, SourceHistory.Canonical m parent generation raw i trees mmr ∧
      result = .ok ((i.fill trees mmr).after parent) := by
  have actual := judged.2
  rwa [planned] at actual

/-- `Ready` is only used to read the actual issued representation, never in the
    source judgment. -/
def Verdict (judge : Judgment) (c : Retained.Controller) (raw : Retained.Input)
    (r : Except Failure (Ready (scope c.active.state.view c.generation raw))) : Prop :=
  judge c.active.state.view c.generation raw (r.map (·.after))

/-- The ancestry of the installed path, with original occurrence, actual issuance
    generation and source successor on each retained edge. A rewind never upgrades
    the assurance of an ancestor. -/
inductive Ancestry (judge : Judgment) (root : Retained.Phase) : Retained.Path → Prop where
  | root : Ancestry judge root ⟨root, []⟩
  | edge {e : Retained.Edge} {earlier : List Retained.Edge}
      (prior : Ancestry judge root ⟨e.before, earlier⟩)
      (source : judge e.before.view e.issued e.source (.ok e.checked.after)) :
      Ancestry judge root ⟨e.after, e :: earlier⟩

@[simp] theorem Ancestry.install {judge root c raw} {ok : Ready (scope c.active.state.view c.generation raw)}
    (prior : Ancestry judge root c.active) (valid : Verdict judge c raw (.ok ok)) :
    Ancestry judge root (RetainedCore.install ok).active :=
  Ancestry.edge prior valid

private theorem Ancestry.undo {judge root session generation path key next}
    (prior : Ancestry judge root path)
    (ran : RetainedCore.undo session generation path key = .ok next) : Ancestry judge root next := by
  cases prior with
  | root => cases ran
  | @edge edge earlier prior source =>
    cases guard : RetainedCore.applicable ⟨⟨edge.after,edge :: earlier⟩,generation,session⟩ edge key with
    | false => simp [RetainedCore.undo,guard] at ran
    | true =>
      simp [RetainedCore.undo,guard] at ran
      subst next
      exact prior

theorem Ancestry.rewind {judge root c keys base} (prior : Ancestry judge root c.active)
    (cut : Retained.rewind c keys = .ok base) : Ancestry judge root base := by
  change Zcash.Chain.Retained.rewind (RetainedCore.undo c.session c.generation) c.active keys = .ok base at cut
  generalize he : c.active = path at prior cut
  clear he
  induction keys generalizing path with
  | nil => cases cut; exact prior
  | cons key keys ih =>
    simp only [Zcash.Chain.Retained.rewind] at cut
    split at cut
    · contradiction
    · rename_i next ran
      exact ih next (prior.undo ran) cut

/-- A trace of exactly those occurrences entered by a retained rebuild. It
    includes the first refusal, but no unchecked tail. Worlds are the actual
    endpoints of the observed checker, before administrative reporting. -/
structure Visit (check : Retained.Checker IO) where
  before : Retained.Controller
  raw : Retained.Input
  entry : World
  exit : World
  result : Except Failure (Ready (scope before.active.state.view before.generation raw))
  ran : check (scope before.active.state.view before.generation raw) entry = .ok result exit

inductive SourceReplay (judge : Judgment) (check : Retained.Checker IO) :
    Retained.Controller → Nat → List Retained.Input → World → Except RetainedCore.Stop Retained.Controller →
    World → List (Visit check) → Prop where
  | empty : SourceReplay judge check c progress [] s (.ok c) s []
  | refuse {visit : Visit check} {why : Failure} (failed : visit.result = .error why)
      (valid : Verdict judge visit.before visit.raw visit.result) :
      SourceReplay judge check visit.before progress (visit.raw :: remaining) visit.entry
        (.error ⟨why, progress, visit.before.generation⟩) visit.exit [visit]
  | advance {visit : Visit check} {ok : Ready (scope visit.before.active.state.view visit.before.generation visit.raw)}
      (checked : visit.result = .ok ok) (valid : Verdict judge visit.before visit.raw visit.result)
      (following : SourceReplay judge check (RetainedCore.install ok) (progress + 1) remaining visit.exit result t visits) :
      SourceReplay judge check visit.before progress (visit.raw :: remaining) visit.entry result t (visit :: visits)

theorem SourceReplay.run {judge check c progress raws s result t visits}
    (trace : SourceReplay judge check c progress raws s result t visits) :
    RetainedCore.rebuildM check c progress raws s = .ok result t := by
  induction trace with
  | empty => rfl
  | refuse failed _ =>
    have ran := (show Visit check from by assumption).ran
    rw [failed] at ran
    exact bind_run ran rfl
  | advance checked _ _ ih =>
    have ran := (show Visit check from by assumption).ran
    rw [checked] at ran
    exact bind_run ran ih

theorem SourceReplay.ancestry {judge root check c progress raws s result t visits}
    (trace : SourceReplay judge check c progress raws s result t visits)
    (prior : Ancestry judge root c.active) :
    ∀ after, result = .ok after → Ancestry judge root after.active := by
  induction trace with
  | empty => intro _ eq; cases eq; exact prior
  | refuse => intro _ eq; cases eq
  | advance checked valid _ ih => exact ih (prior.install (checked ▸ valid))

/-- Semantic progress describes both success and a terminal failed private check.
    Returning to the original path does not roll back an issuance coordinate. -/
theorem SourceReplay.coordinates {judge check c progress raws s result t visits}
    (trace : SourceReplay judge check c progress raws s result t visits) :
    match result with
    | .ok after => visits.length = raws.length ∧ after.generation = c.generation + raws.length ∧
        after.session = c.session
    | .error stop => stop.progress = progress + visits.length - 1 ∧
        stop.issued = c.generation + visits.length - 1 ∧ visits.length ≤ raws.length := by
  induction trace with
  | empty => simp
  | refuse => simp
  | advance _ _ _ ih =>
    split <;> simp only [List.length_cons, RetainedCore.install] at ih ⊢
    · exact ⟨by omega,by omega,ih.2.2⟩
    · omega

theorem SourceReplay.refusal_nonempty {judge check c progress raws s stop t visits}
    (trace : SourceReplay judge check c progress raws s (.error stop) t visits) :
    0 < visits.length := by
  cases trace <;> simp

/-- The private controller and world at a source suffix are justified by the
    checked prefix of this very rebuild, and cannot be supplied independently. -/
inductive VisitPrefix (judge : Judgment) (check : Retained.Checker IO) (base : Retained.Controller)
    (start : World) (original : List Retained.Input) : Retained.Controller → List Retained.Input → World → Prop where
  | start : VisitPrefix judge check base start original base original start
  | advance {visit : Visit check} {accepted : Ready (scope visit.before.active.state.view visit.before.generation visit.raw)}
      (prior : VisitPrefix judge check base start original visit.before (visit.raw :: remaining) visit.entry)
      (returned : visit.result = .ok accepted) (source : Verdict judge visit.before visit.raw visit.result) :
      VisitPrefix judge check base start original (RetainedCore.install accepted) remaining visit.exit

theorem SourceReplay.complete {judge : Judgment} {check : Retained.Checker IO} {live : World → Prop}
    {base start original}
    (deliver : ∀ c raw rest s, VisitPrefix judge check base start original c (raw :: rest) s →
      live s → At (check (scope c.active.state.view c.generation raw)) s (fun r t => live t ∧ Verdict judge c raw r))
    {c progress raws s} (reached : VisitPrefix judge check base start original c raws s) (initial : live s) :
    ∃ result t visits, SourceReplay judge check c progress raws s result t visits ∧ live t := by
  induction raws generalizing c progress s with
  | nil => exact ⟨_,_,[],.empty,initial⟩
  | cons raw raws ih =>
    obtain ⟨r,t,ran,alive,valid⟩ := deliver c raw raws s reached initial
    let visit : Visit check := ⟨c,raw,s,t,r,ran⟩
    cases h : visit.result with
    | error why => exact ⟨_,_,_,.refuse (visit := visit) h valid,alive⟩
    | ok accepted =>
      obtain ⟨_,_,_,rest,done⟩ := ih (c := RetainedCore.install accepted) (progress := progress + 1)
        (.advance (visit := visit) reached h valid) alive
      exact ⟨_,_,_,.advance (visit := visit) h valid rest,done⟩

/-- A command's observed checker visits, including the private prefix of an
    atomic operation that did not install. -/
inductive Switch (judge : Judgment) (check : Retained.Checker IO) (c : Retained.Controller)
    (keys : List Retained.Handle) (raws : List Retained.Input) (s : World) :
    Retained.Outcome → World → List (Visit check) → Prop where
  | stale (cut : Retained.rewind c keys = .error why) :
      Switch judge check c keys raws s ⟨RetainedCore.retire c, some why, 0⟩ s []
  | rebuilt {base result t visits} (cut : Retained.rewind c keys = .ok base)
      (replay : SourceReplay judge check ⟨base,c.generation,c.session⟩ 0 raws s result t visits) :
      Switch judge check c keys raws s (RetainedCore.settle c raws.length result) t visits

theorem Switch.run {judge check c keys raws s outcome t visits}
    (selected : Switch judge check c keys raws s outcome t visits) :
    Retained.switchM check c keys raws s = .ok outcome t := by
  cases selected with
  | stale cut =>
    unfold Retained.switchM RetainedCore.switchM Zcash.Chain.Retained.switchM
    change RetainedCore.rewind c.session c.generation c.active keys = .error _ at cut
    rw [cut]; rfl
  | rebuilt cut trace =>
    unfold Retained.switchM RetainedCore.switchM Zcash.Chain.Retained.switchM
    change RetainedCore.rewind c.session c.generation c.active keys = .ok _ at cut
    rw [cut]
    exact bind_run trace.run rfl

theorem Switch.complete {judge : Judgment} {check : Retained.Checker IO} {live : World → Prop}
    {c keys raws s}
    (deliver : ∀ base, Retained.rewind c keys = .ok base →
      ∀ work raw rest t, VisitPrefix judge check ⟨base,c.generation,c.session⟩ s raws work (raw :: rest) t →
      live t → At (check (scope work.active.state.view work.generation raw)) t (fun r u => live u ∧ Verdict judge work raw r))
    (initial : live s) :
    ∃ outcome t visits, Switch judge check c keys raws s outcome t visits ∧ live t := by
  cases cut : Retained.rewind c keys with
  | error why => exact ⟨_,_,[],.stale cut,initial⟩
  | ok base =>
    obtain ⟨_,_,_,trace,alive⟩ := SourceReplay.complete (deliver base cut) (c := ⟨base,c.generation,c.session⟩)
      (progress := 0) (raws := raws) .start initial
    exact ⟨_,_,_,.rebuilt cut trace,alive⟩

theorem Switch.ancestry {judge root check c keys raws s outcome t visits}
    (selected : Switch judge check c keys raws s outcome t visits)
    (prior : Ancestry judge root c.active) : Ancestry judge root outcome.published.active := by
  cases selected with
  | stale => exact prior
  | @rebuilt base result _ _ cut replay =>
    cases h : result with
    | error stop => exact prior
    | ok after =>
      have child := replay.ancestry (prior.rewind cut) after h
      change Ancestry judge root (if raws.length = 0 then RetainedCore.retire after else after).active
      split <;> exact child

theorem Switch.refusal {judge check c keys raws s outcome t visits}
    (selected : Switch judge check c keys raws s outcome t visits) (failed : outcome.failure.isSome = true) :
    outcome.published.active = c.active := by
  cases selected with
  | stale => rfl
  | @rebuilt base result _ _ _ _ =>
    cases result with
    | error => rfl
    | ok => cases failed

/-- Successful speculative checks and the failed check all consume their
    issuance coordinates even though the same installed path is restored. -/
theorem Switch.refusal_generation {judge check c keys raws s outcome t visits}
    (selected : Switch judge check c keys raws s outcome t visits) (failed : outcome.failure.isSome = true) :
    outcome.published.generation = c.generation + max 1 visits.length := by
  cases selected with
  | stale => rfl
  | @rebuilt base result _ _ _ trace =>
    cases result with
    | ok => cases failed
    | error stop =>
      have nonempty := trace.refusal_nonempty
      have coords := trace.coordinates
      change stop.progress = 0 + visits.length - 1 ∧ stop.issued = c.generation + visits.length - 1 ∧
        visits.length ≤ raws.length at coords
      change stop.issued + 1 = c.generation + max 1 visits.length
      rw [Nat.max_eq_right nonempty]
      omega

end Zcash.Runtime.NU8AcceptanceSession
