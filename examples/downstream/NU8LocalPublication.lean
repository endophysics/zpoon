module

import Zcash.Runtime.NU8LocalSaplingSelected
import Zcash.Runtime.NU8LocalActionSelected

open Zcash.Experimental.NU8 Acceptance SaplingLifecycle Parallel.SpendBatch
open Zcash.Runtime.NU8LocalSapling Zcash.Runtime.NU8BatchPublication
open Zcash.Validation.Historical

/-- Use one real publication, not a separately certified image. With strict
calls the exclusion is vacuous. Conditional mode ranges over the actual
published and eligible observations, including losing contenders. -/
example {m old p memo keys root traces budget key result} {book : Selection.Book}
    (laws : PublicationLaws m old p memo keys)
    (initial : HistoricalRoot m keys root)
    (current : IssuedLocally old p memo root book.current.session book.current.active)
    (candidates : ∀ t ∈ Selection.eligible book, IssuedLocally old p memo root book.current.session t.path)
    (ran : Returned (Selection.publishM (selectedValidators old p traces memo book budget) book key) result)
    (success : result.status = .published)
    (safe : ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation))
    (trees : SaplingTreeValidation.InitialRootAgreement Zcash.Primitives.Pedersen.Protocol.tree
      result.book.current.active.image.past.state.profile)
    {n : Nat} {edge} (hit : result.book.current.active.image.recent[n]? = some edge) :
    (∃ tip, Selection.Greatest (Selection.roster book) tip ∧ Selection.Matches result.book.current.active tip.path) ∧
      SaplingLocal.Installed keys (ProtocolPedersen.meaning m) (issuedScope edge) edge.checked ∧
      ∀ ev ∈ edge.checked.localSapling, ev.owner.session = book.current.session := by
  obtain ⟨tip,best,_,_,matchesTip,_,inventory,_⟩ :=
    selected_publication laws initial current candidates ran success safe
  exact ⟨⟨tip,best,matchesTip⟩,(inventory.edge trees hit).2⟩

/-- The certified strict records are historical facts, not a prohibition on
later conditional successes through the same provider and owner handle. -/
example {p book result h q} {later : Ready q}
    (issued : StrictPublication p book result) (owner : p.batch = some h)
    (next : BatchReadback p book.current.session h q later) (positive : later.batch ≠ []) :
    ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation) ∧
    ¬ StrictReturn p book.current.session later ∧ p.batch = some h ∧
    Returned (batchAttemptWithRecord p book.current.session next.traceLog h next.record q) (.ok later) := by
  exact ⟨issued.safe,fun strict => positive strict.empty,owner,⟨_,_,next.attempt_returned⟩⟩

/-- All public rows are unchanged. Replacing only the proposal inside the
plan cannot give another transcript for the installed candidate. -/
example {m q child build c work replies auth trees mmr}
    (step : Transition m q child build c work replies auth trees mmr)
    (proposal) (other : proposal ≠ c.prepared.proposal) :
    let changed := {work.plan with prepared := {work.plan.prepared with proposal := proposal}}
    changed.rows = work.plan.rows ∧ work.plan.prepared = c.prepared ∧
      ¬ Coverage m c.prepared changed replies.shielded := by
  refine ⟨rfl,step.shielded.prepared,fun bad => other ?_⟩
  exact congrArg Policy.Prepared.proposal bad.prepared

/-- A prior creator's derived key and compatibility receipts can be copied
verbatim. Even at an arbitrary earlier index that native constructor cannot
be the answer used by the selected history. -/
example {session records xs} {i j : Nat} {x : SuffixOccurrence} {job : MixedShielded.Job}
    (prior : RetainedAnswers session records xs)
    (atBlock : xs[i]? = some x) (atJob : (MixedShielded.jobs x.plan)[j]? = some job)
    (sapling : job.pool = .sapling) :
    ∃ (edge : RetainedCore.Edge) (a : LocalSaplingCheck.Evidence),
      records[i]? = some edge ∧ a ∈ edge.checked.localSapling ∧
      a.owner.session = session ∧ x.shielded[j]? = some (.localSapling a) ∧
      let original := MixedShielded.Evidence.localSapling a
      let copy := MixedShielded.Evidence.mk original.derived original.receipts
      copy.derived = original.derived ∧ copy.receipts = original.receipts ∧
        x.shielded[j]? ≠ some copy := by
  obtain ⟨edge,found,inventory,owners⟩ := prior.indexed _ _ atBlock
  obtain ⟨a,atReply,kept,_,_⟩ := inventory.at atJob sapling
  exact ⟨edge,a,found,kept,owners _ kept,atReply,rfl,rfl,by rw [atReply]; nofun⟩

section ActionPublication
open Zcash.Runtime.NU8LocalAction

/-- Read both inventories on one edge published by the live record-spooling
selector. The excluded events include losing eligible paths. Both owner
sessions come from the selector, and the Sapling lookup cannot return a
native verdict. -/
example {old p check m memo root attempts limit book key result keys}
    (laws : Zcash.Runtime.NU8LocalAction.PublicationLaws old p check m memo)
    (initial : HistoryRoot p check m root)
    (current : Issued old p check memo root book.current.session book.current.active)
    (candidates : ∀ t ∈ Selection.eligible book, Issued old p check memo root book.current.session t.path)
    (ran : Returned (Selection.publishM (recordedValidators old p check memo attempts limit) book key) result)
    (success : result.status = .published)
    (safe : ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation))
    (localKeys : p.localSapling = some keys)
    {n : Nat} {edge : RetainedCore.Edge} (hit : result.book.current.active.image.recent[n]? = some edge) :
    (∃ tip, Selection.Greatest (Selection.roster book) tip ∧ Selection.Matches result.book.current.active tip.path) ∧
    ∃ build c work replies authorized trees mmr,
      Transition (selectedMeaning p check m) (issuedScope edge) edge.checked.after
        build c work replies authorized trees mmr ∧
      (∀ a ∈ edge.checked.localActions, a.residual.owner.session = book.current.session) ∧
      ∀ (i : Nat) (j : MixedShielded.Job), (MixedShielded.jobs work.plan)[i]? = some j → j.pool = .sapling →
        ∃ a : LocalSaplingCheck.Evidence, replies.shielded[i]? = some (.localSapling a) ∧
          a ∈ edge.checked.localSapling ∧ a.owner.session = book.current.session := by
  obtain ⟨tip,best,_,matchesTip,image,_⟩ :=
    Zcash.Runtime.NU8LocalAction.recorded_publication laws initial current candidates ran success safe
  obtain ⟨_,_,_,actual⟩ := image.edge hit
  obtain ⟨_,_,_,_,_,_,_,step,actions,_,sapling,_⟩ := actual
  obtain ⟨usedSapling,sessions⟩ := sapling keys localKeys
  refine ⟨⟨tip,best,matchesTip⟩,_,_,_,_,_,_,_,step,?_,?_⟩
  · intro a mem
    obtain ⟨_,_,_,_,_,_,owner,_⟩ := actions.owner mem
    exact congrArg (·.session) owner
  · intro i j jobAt pool
    obtain ⟨a,atReply,kept,_,_⟩ := usedSapling.at jobAt pool
    exact ⟨a,atReply,kept,sessions a kept⟩

/-- A charged audit has a reached owner readback but does not publish any
conditional observations. It needs no bad-event exclusion. -/
example {p check m session handle q out}
    (owner : p.batch = some handle) {a : BatchReadback p session handle q out (some (check,.strict))}
    (reached : Reached a) (laws : Zcash.Runtime.NU8LocalAction.Exchanges p check m)
    (prior : Fidelity (selectedMeaning p check m) q.before) :
    Installed p check m session out ∧ out.batch = [] :=
  audit_installed owner reached laws prior

end ActionPublication
