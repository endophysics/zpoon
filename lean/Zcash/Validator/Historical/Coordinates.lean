import Zcash.Validator.Historical.Lifecycle
import Zcash.Validator.Historical.SelectionSteps

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe.WorkerReplay

/-- The incumbent has a represented rank, and every retained original
prefix has a rank of its own. Replayed issuance journals need not be equal. -/
structure RankCoordinates (i : Index) : Prop where
  active : ActiveRank i
  prefixes : PrefixRanks i

theorem RankCoordinates.genesis {memory sdk root h i s} (live : LiveAt memory sdk root h i s)
    (rank : i.rank = 0) (state : i.state = root)
    (singleton : i.book.tips = [⟨0,⟨root,[]⟩⟩]) : RankCoordinates i := by
  have hit : Selection.findTip i.book 0 = some ⟨0,⟨root,[]⟩⟩ := by
    simp [Selection.findTip,singleton]
  exact ⟨live.genesisActiveRank rank state hit,PrefixRanks.genesis singleton⟩

/-- In research mode the represented incumbent is an eligible contender
when its tip is within the retention floor: it removes no edges. -/
theorem ActiveRank.researchReady {i} (active : ActiveRank i)
    (anchor : i.book.limits.anchor = .research)
    (floor : i.book.limits.retainedFrom ≤ i.book.current.active.records.length) :
    SelectionReady i := by
  let path := i.book.current.active
  have length : path.records.length ≤ Selection.cut path path :=
    Selection.cut_greatest path path _ (Nat.le_refl _) (Nat.le_refl _) rfl
  apply active.ready
  refine ⟨?_, floor.trans length, fun n _ => ?_⟩
  · rw [anchor]; trivial
  · rw [Nat.sub_eq_zero_of_le length]; exact Nat.zero_le n

/-- A missing required anchor excludes every tip, including the incumbent;
the public nomination has no winner rather than a consensus rejection. -/
theorem nominationPlan_missing {i : Index} (anchor : i.book.limits.anchor = .missing) :
    Selection.plan i.book = .error .empty := by
  have empty : Selection.winner i.book = none := Selection.empty_iff.mpr (by
    intro tip _ permitted
    have := permitted.1
    rwa [anchor] at this)
  simp [Selection.plan, Selection.nominate, empty, Except.map]

theorem RankCoordinates.of_same {i j} (before : RankCoordinates i) (tips : j.book.tips = i.book.tips)
    (rank : j.rank = i.rank) (active : j.book.current.active = i.book.current.active) : RankCoordinates j :=
  ⟨before.active.of_same tips rank active,before.prefixes.of_same tips⟩

theorem RankCoordinates.ofBook {i j} (before : RankCoordinates i) (book : j.book = i.book)
    (rank : j.rank = i.rank) : RankCoordinates j :=
  before.of_same (congrArg Selection.Book.tips book) rank (congrArg (·.current.active) book)

theorem RankCoordinates.ofRetains {i j} (before : RankCoordinates i) (kept : Retains i j) : RankCoordinates j :=
  before.of_same kept.tips kept.rank kept.active

theorem RankCoordinates.ofValidated {memory sdk root h i j x path child kept t}
    (before : RankCoordinates i) (received : ReceivedAt h i x path)
    (validated : ValidatedAt memory sdk root h i j x path child kept t) (rank : j.rank = i.rank) :
    RankCoordinates j :=
  ⟨before.active.ofValidated rank validated,before.prefixes.ofValidated received validated⟩

theorem RankCoordinates.ofInstalled {sdk root i j winner result} (before : RankCoordinates i)
    (installed : InstalledAt i j winner result) (registry : Registry sdk root i)
    (tips : j.book.tips = i.book.tips) : RankCoordinates j :=
  ⟨installed.activeRank registry tips,before.prefixes.of_same tips⟩

theorem RankCoordinates.ofRewound {sdk root i j target path result h} (before : RankCoordinates i)
    (rewound : RewoundAt sdk root i j target path result) (targetAt : RetainedAt h i target path)
    (registry : Registry sdk root i) : RankCoordinates j :=
  ⟨rewound.activeRank targetAt registry before.active,rewound.prefixRanks before.prefixes⟩

theorem RankCoordinates.ofConfigured {i j limits} (before : RankCoordinates i)
    (configured : ConfiguredAt i j limits) : RankCoordinates j :=
  ⟨configured.activeRank before.active,configured.prefixRanks before.prefixes⟩

/-- `current` can be used as the next parent without a second rank lookup.
The active replay and the registry path agree on original sources; checked
source determinism supplies their state equality, not journal equality. -/
theorem CurrentAt.atActiveRank {memory sdk root h i s value} (here : CurrentAt h i value)
    (live : LiveAt memory sdk root h i s) (active : ActiveRank i) :
    ∃ path, RetainedAt h i value path ∧ Selection.Matches i.book.current.active path := by
  obtain ⟨path,hit,matched⟩ := active
  obtain ⟨selected⟩ := live.selection
  have state := live.registry.active.state_eq selected (live.registry.tips _ (findTip_member hit)) matched.1
  exact ⟨path,here.retained hit matched.1 state,matched⟩

theorem current_retained_complete {memory sdk root h i s} (live : LiveAt memory sdk root h i s)
    (active : ActiveRank i) :
    At (current h) s (fun out t => ∃ value path,
      out = .ok value ∧ CurrentAt h i value ∧ RetainedAt h i value path ∧
      Selection.Matches i.book.current.active path ∧ LiveAt memory sdk root h i t) := by
  refine (current_complete live).weaken ?_
  rintro _ _ ⟨value,rfl,here,after⟩
  obtain ⟨path,known,matched⟩ := here.atActiveRank after active
  exact ⟨value,path,rfl,here,known,matched,after⟩

/-- Read the active rank's retained capability. Unlike `current`, this
returns the retained journal when replay changed the active journal. -/
theorem retained_active_complete {memory sdk root h i s} (live : LiveAt memory sdk root h i s)
    (active : ActiveRank i) :
    At (retained h i.rank) s (fun out t => ∃ parent path,
      out = .ok parent ∧ parent.rank = i.rank ∧ RetainedAt h i parent path ∧
      Selection.Matches i.book.current.active path ∧ LiveAt memory sdk root h i t) := by
  obtain ⟨path,hit,matched⟩ := active
  refine (retained_complete live hit).weaken ?_
  rintro _ _ ⟨parent,returned,rank,capability,ready⟩
  exact ⟨parent,path,returned,rank,capability,matched,ready⟩

/-- Reacquire an active original prefix by its represented rank, without
requiring the original submission or a caller-provided journal. -/
theorem RankCoordinates.activePrefix {i} (coordinates : RankCoordinates i) {n : Nat}
    (length : n ≤ i.book.current.active.records.length) :
    ∃ rank path, Selection.findTip i.book rank = some ⟨rank,path⟩ ∧
      Selection.originals path = (Selection.originals i.book.current.active).take n := by
  obtain ⟨path,hit,matched⟩ := coordinates.active
  have sameLength : i.book.current.active.records.length = path.records.length := by
    simpa [Selection.originals] using congrArg List.length matched.1
  rw [matched.1]
  exact coordinates.prefixes _ (findTip_member hit) n (sameLength ▸ length)

/-- The rank in the actual publication can be looked up for the next
`receive`; the returned parent represents precisely the nominated path. -/
theorem InstalledAt.reacquire {memory sdk root h i j s winner result}
    (installed : InstalledAt i j winner result) (registry : Registry sdk root i)
    (live : LiveAt memory sdk root h j s) (tips : j.book.tips = i.book.tips) :
    At (retained h result.installed.rank) s (fun out t => ∃ parent,
      out = .ok parent ∧ parent.rank = result.installed.rank ∧ RetainedAt h j parent winner.path ∧
      Selection.Matches j.book.current.active winner.path ∧ LiveAt memory sdk root h j t) := by
  have shape : (⟨winner.rank,winner.path⟩ : Selection.Tip) = winner := by cases winner; rfl
  have hit : Selection.findTip j.book result.installed.rank =
      some ⟨result.installed.rank,winner.path⟩ := by
    rw [installed.installedRank,shape]
    simpa only [Selection.findTip,tips] using registry.tipByRank installed.greatest.1
  refine (retained_complete live hit).weaken ?_
  rintro _ _ ⟨parent,returned,rank,capability,ready⟩
  exact ⟨parent,returned,rank,capability,installed.matched,ready⟩

/-- Public composition example: only a committed publication is followed
by a parent lookup, using that very result's installed rank. -/
def installAndReacquire (h : Handle) (ticket : Ticket) : IO (Except Error (Publication × Option Retained)) := do
  match ← install h ticket with
  | .error e => return .error e
  | .ok result =>
    if result.committed then
      return (← retained h result.installed.rank).map (fun parent => (result,some parent))
    else
      return .ok (result,none)

theorem installAndReacquire_complete {memory sdk root h i s ticket winner}
    (live : LiveAt memory sdk root h i s) (coordinates : RankCoordinates i)
    (nomination : NominatedAt h i ticket winner)
    (host : PublishHost memory s sdk root h i winner live.registry nomination.chosen)
    (finalize : Finalize memory s h i (publicationCommand i winner)) :
    At (installAndReacquire h ticket) s (fun out t => ∃ result parent j,
      out = .ok (result,some parent) ∧ InstalledAt i j winner result ∧
      RetainedAt h j parent winner.path ∧ parent.rank = result.installed.rank ∧
      RankCoordinates j ∧ LiveAt memory sdk root h j t) := by
  unfold installAndReacquire
  apply (install_complete live nomination host finalize).bind
  rintro _ u ⟨result,j,rfl,ready,installed,tips,_⟩
  simp only [installed.committed,↓reduceIte]
  apply (installed.reacquire live.registry ready tips).bind
  rintro _ _ ⟨parent,rfl,rank,capability,_,after⟩
  exact At.pure ⟨result,parent,j,rfl,installed,capability,rank,coordinates.ofInstalled installed live.registry tips,after⟩

/-- Re-elect on the same book, then try the first returned ticket, not the
replacement. The inner `Except` records the actual install result. -/
def renominateThenInstallOld (h : Handle) : IO (Except Error (Ticket × Ticket × Except Error Publication)) := do
  match ← nominate h with
  | .error e => return .error e
  | .ok old =>
    match ← nominate h with
    | .error e => return .error e
    | .ok fresh =>
      let result ← install h old
      return .ok (old,fresh,result)

/-- Both successful nominations choose the same rank, but the second
consumes a later invocation. The old ticket returns `stale` before replay. -/
theorem renominateThenInstallOld_complete {memory sdk root h i s}
    (live : LiveAt memory sdk root h i s) (coordinates : RankCoordinates i)
    (permitted : Selection.Permitted i.book.limits i.book.current.active i.book.current.active)
    (storage : DecisionStorage memory s h i .plan (nominationDecision i))
    (finalize : Finalize memory s h i .plan)
    (again : ∀ j t, LiveAt memory sdk root h j t →
      DecisionStorage memory t h j .plan (nominationDecision j) ∧ Finalize memory t h j .plan) :
    At (renominateThenInstallOld h) s (fun out t => ∃ old fresh j winner,
      out = .ok (old,fresh,.error .stale) ∧ old.rank = fresh.rank ∧
      j.book = i.book ∧ j.invocation = i.invocation + 2 ∧
      NominatedAt h j fresh winner ∧ RankCoordinates j ∧ LiveAt memory sdk root h j t) := by
  have policy := coordinates.active.ready permitted
  unfold renominateThenInstallOld
  apply (nominate_complete_coordinates live policy storage finalize).bind
  rintro _ u ⟨old,j,winner,rfl,book,ready,first,_,firstRank,firstIssued,_,firstReport⟩
  have nextPolicy : SelectionReady j :=
    ⟨by simpa only [book] using policy.incumbent,by simpa only [book] using policy.contender⟩
  obtain ⟨storage',finalize'⟩ := again j u ready
  apply (nominate_complete_coordinates ready nextPolicy storage' finalize').bind
  rintro _ v ⟨fresh,k,winner',rfl,book',ready',second,_,secondRank,secondIssued,_,secondReport⟩
  have chosenAgain : Selection.nominate j.book = .ok winner' := by simpa only [book'] using second.chosen
  have sameWinner := Except.ok.inj (first.chosen.symm.trans chosenAgain)
  have sameRank := first.rank.trans ((congrArg Selection.Tip.rank sameWinner).trans second.rank.symm)
  have later : j.nomination < k.nomination := by
    rw [firstIssued,secondIssued,firstReport.invocation]
    exact Nat.lt_succ_self _
  apply (install_stale_after_nominate ready' first (Nat.ne_of_lt later)).bind
  rintro _ _ ⟨rfl,after⟩
  have finalBook := book'.trans book
  exact At.pure ⟨old,fresh,k,winner',rfl,sameRank,finalBook,
    secondReport.invocation.trans (congrArg (· + 1) firstReport.invocation),second,
    coordinates.ofBook finalBook (secondRank.trans firstRank),after⟩

end Zcash.Validator.Historical.Proofs
