module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Runtime.Historical.BranchIO
public import Zcash.Chain.Historical.SelectionProofs
import all Zcash.Chain.Historical.SelectionProofs

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Runtime.Historical.BranchProbe (Returned returned_bind)

/-- Read the actual ordered suffix. The next IO invocation uses the exact
installed parent from the preceding successful invocation. -/
private theorem rebuildM_returned {check : Checker IO} {observed : Edge → Prop}
    (sound : ∀ c x (ok : Checked c x), Returned (check c x) (.ok ok) → observed (recorded ok))
    {base earlier progress blocks result} {work : Controller} (path : Suffix base earlier work.active)
    {s t} (ran : rebuildM check work progress blocks s = .ok (.ok result) t) :
    ∃ later, Suffix base (earlier ++ later) result.active ∧
      later.map Edge.source = blocks.map Candidate.source ∧ ∀ edge ∈ later, observed edge := by
  induction blocks generalizing earlier work progress s t with
  | nil =>
    simp only [rebuildM] at ran
    cases ran
    exact ⟨[], by simpa using path, rfl, by simp⟩
  | cons x rest ih =>
    rw [rebuildM] at ran
    obtain ⟨step,u,checked,tail⟩ := returned_bind ran
    cases step with
    | error => cases tail
    | ok accepted =>
      have next : Suffix base (earlier ++ [recorded accepted]) (install accepted).active := .next path
      obtain ⟨later,built,sources,seen⟩ := ih next tail
      refine ⟨recorded accepted :: later, by simpa using built, by simp [sources, recorded], ?_⟩
      intro edge member
      rcases List.mem_cons.mp member with rfl | inTail
      · exact sound work x accepted ⟨s,u,checked⟩
      · exact seen edge inTail

/-- On success, the actual switch installs the exact newly checked suffix
from the rewound parent, not the previously stored contender. -/
theorem switchM_returned {check : Checker IO} {observed : Edge → Prop}
    (sound : ∀ c x (ok : Checked c x), Returned (check c x) (.ok ok) → observed (recorded ok))
    {c keys blocks out} (ran : Returned (switchM check c keys blocks) out) (success : out.failure = none) :
    ∃ base fresh, rewind c.generation c.active keys = .ok base ∧
      Suffix base fresh out.published.active ∧ fresh.map Edge.source = blocks.map Candidate.source ∧
      (∀ edge ∈ fresh, observed edge) ∧ out.progress = blocks.length := by
  obtain ⟨s,t,ran⟩ := ran
  unfold switchM at ran
  cases cut : rewind c.generation c.active keys with
  | error e => simp only [cut] at ran; cases ran; cases success
  | ok base =>
    simp only [cut] at ran
    obtain ⟨result,u,rebuilt,settled⟩ := returned_bind ran
    cases result with
    | error => cases settled; cases success
    | ok next =>
      have start : Suffix base [] (⟨base,c.generation⟩ : Controller).active := .here
      obtain ⟨fresh,built,sources,seen⟩ := rebuildM_returned sound start rebuilt
      cases settled
      refine ⟨base,fresh,rfl,?_,sources,seen,rfl⟩
      simp only [List.nil_append] at built
      change Suffix base fresh (if blocks.length = 0 then retire next else next).active
      split <;> exact built

/-- A stopped switch never installs even a prefix of its private replay. -/
theorem switchM_refused {check : Checker IO} {c keys blocks out}
    (ran : Returned (switchM check c keys blocks) out) (failed : out.failure ≠ none) :
    out.published.active = c.active := by
  obtain ⟨s,t,ran⟩ := ran
  unfold switchM at ran
  cases cut : rewind c.generation c.active keys with
  | error => simp only [cut] at ran; cases ran; rfl
  | ok base =>
    simp only [cut] at ran
    obtain ⟨result,_,_,settled⟩ := returned_bind ran
    cases result with
    | error => cases settled; rfl
    | ok next => cases settled; exact (failed rfl).elim

end Zcash.Chain.Historical.Branch

namespace Zcash.Chain.Historical.Selection

open Branch
open Zcash.Runtime.Historical.BranchProbe (Returned returned_bind)

/-- Actual `workCheck` success extends the exact checked contender, with
no supplied certificate on the new child. -/
theorem completeM_returned {check : Checker IO} {s rank x result}
    (ran : Returned (completeM check s rank x) result) (status : result.2 = .checked) :
    ∃ (parent : Controller) (candidate : Candidate) (ok : Checked parent candidate),
      checkedAt s rank x = .ok (parent,candidate) ∧
      Returned (check parent candidate) (.ok ok) ∧ result.1.tips = ⟨rank,(install ok).active⟩ :: s.tips := by
  obtain ⟨s₀,t₀,ran⟩ := ran
  unfold completeM at ran
  cases checked : checkedAt s rank x with
  | error reason =>
    simp only [checked] at ran
    cases ran
    change reason = .checked at status
    subst reason
    by_cases duplicate : (findTip s rank).isSome = true
    · simp [checkedAt, duplicate, throwThe, throw, bind, Except.bind] at checked
      cases checked
    · cases notice : s.notices.lookup rank with
      | none =>
        simp [checkedAt, duplicate, notice, throwThe, throw] at checked
        cases checked
      | some n =>
        by_cases bound : AttemptFor n x.source
        · cases parent : findTip s n.parent <;>
            simp [checkedAt, duplicate, notice, bound, parent, throwThe, throw, pure, Except.pure] at checked <;>
            cases checked
        · simp [checkedAt, duplicate, notice, bound, throwThe, throw, bind, Except.bind] at checked
          cases checked
  | ok pair =>
    obtain ⟨parent,candidate⟩ := pair
    simp only [checked] at ran
    obtain ⟨step,u,returned,done⟩ := returned_bind ran
    have observed : Returned (check parent candidate) step := ⟨s₀,u,returned⟩
    cases step with
    | error e =>
      cases done
      have refused : classify e ≠ .checked := by
        unfold classify
        split <;> first | decide | split <;> decide
      exact (refused status).elim
    | ok ok => cases done; exact ⟨parent,candidate,ok,rfl,observed,rfl⟩

/-- The selected ticket determines the actual `publishM` replay. A published
result identifies its selected contender, retained cut, fresh chronological
suffix, matched consensus state and exact progress. -/
theorem publishM_returned {check : Checker IO} {observed : Edge → Prop}
    (sound : ∀ c x (ok : Checked c x), Returned (check c x) (.ok ok) → observed (recorded ok))
    {s key result} (ran : Returned (publishM check s key) result) (success : result.status = .published) :
    ∃ tip base fresh, nominate s = .ok tip ∧ key = ticket s tip ∧ Matches result.book.current.active tip.path ∧
      rewind s.current.generation s.current.active (handles s tip) = .ok base ∧
      Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement s tip).map Candidate.source ∧
      (∀ edge ∈ fresh, observed edge) ∧ result.progress = (replacement s tip).length := by
  obtain ⟨s₀,t₀,ran⟩ := ran
  unfold publishM at ran
  cases picked : nominate s with
  | error e => simp only [picked] at ran; cases ran; cases success
  | ok tip =>
    by_cases own : key = ticket s tip
    · simp only [picked, own, ↓reduceIte] at ran
      obtain ⟨out,u,switched,after⟩ := returned_bind ran
      have returnSwitch := show Returned (switchM check s.current (handles s tip) (replacement s tip)) out from
        ⟨s₀,u,switched⟩
      cases after
      obtain ⟨failure,matched,bookEq⟩ := finish_success success
      obtain ⟨base,fresh,cut,suffix,sources,seen,progress⟩ := switchM_returned sound returnSwitch failure
      have current := congrArg Book.current bookEq
      refine ⟨tip,base,fresh,rfl,own,?_,cut,?_,sources,seen,?_⟩
      · rwa [current]
      · rwa [current]
      · simp [finish, failure, matched, progress]
    · simp only [picked, own, ↓reduceIte] at ran; cases ran; cases success

/-- A published replay replaces only the incumbent controller. It cannot
carry a refusal or change the retained registration and comparison set. -/
theorem publishM_published_fields {check : Checker IO} {s key result}
    (ran : Returned (publishM check s key) result) (success : result.status = .published) :
    result.failure = none ∧ result.book = { s with current := result.book.current } := by
  obtain ⟨entry,exit,ran⟩ := ran
  unfold publishM at ran
  cases picked : nominate s with
  | error e => simp only [picked] at ran; cases ran; cases success
  | ok tip =>
    by_cases own : key = ticket s tip
    · simp only [picked, own, ↓reduceIte] at ran
      obtain ⟨out,_,_,after⟩ := returned_bind ran
      cases after
      obtain ⟨failure,_,book⟩ := finish_success success
      simp [failure, book]
    · simp only [picked, own, ↓reduceIte] at ran; cases ran; cases success

/-- Stale tickets, failed checks and mismatching replays do not publish;
the incumbent and comparison set remain available to a later command. -/
theorem publishM_refused {check : Checker IO} {s key result}
    (ran : Returned (publishM check s key) result) (failed : result.status ≠ .published) :
    result.book.current.active = s.current.active ∧ result.book.tips = s.tips := by
  obtain ⟨s₀,t₀,ran⟩ := ran
  unfold publishM at ran
  cases picked : nominate s with
  | error e => simp only [picked] at ran; cases ran; exact ⟨rfl,rfl⟩
  | ok tip =>
    by_cases own : key = ticket s tip
    · simp only [picked, own, ↓reduceIte] at ran
      obtain ⟨out,_,_,after⟩ := returned_bind ran
      cases after
      cases failure : out.failure with
      | some e => exact ⟨by simp [finish, failure], by simp [finish, failure]⟩
      | none =>
        by_cases same : Matches out.published.active tip.path
        · exact (failed (by simp [finish, failure, same])).elim
        · simp [finish, failure, same]
    · simp only [picked, own, ↓reduceIte] at ran; cases ran; exact ⟨rfl,rfl⟩

end Zcash.Chain.Historical.Selection
