module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Experimental.NU8.Monetary.Publication
public import Zcash.Experimental.NU8.Selection.ReplayIO
public import Zcash.Experimental.NU8.Selection.LiveBook

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Chain Zcash.Chain.Historical
open Zcash.Chain.Historical.Monetary (Inventory Occurrence InitialWitness)
open Zcash.Pools.Orchard.Statement (Primitives)
open Zcash.Primitives.Pedersen.Protocol (tree)
open Acceptance.SaplingLifecycle (SuffixOccurrence)
open Selection (Image Path Controller Request Validators ObservedEdge)
open Parallel.SpendBatch (TranscriptBad OwnedEntry)

/-- A single secure cut and fixed opening selection for an entire retained
book. A sibling has its own creator lookup backed by its original prefix. -/
structure Boundary (m : Acceptance.Meaning) (p : Primitives) where
  base : Branch.Path
  choice : OpeningChoices p
  historicalChoice : (edge : Branch.Edge) →
    Option (Historical.Monetary.SelectedFamily (Selection.primitives m) p edge)
  witnesses : Occurrence → InitialWitness
  subsequent : Occurrence → InitialWitness
  cut : Historical.Monetary.CertifiedCut (Selection.primitives m) p base choice.boundary witnesses

def Boundary.authority {m p} (b : Boundary m p) :=
  Historical.Monetary.cutAuthority b.choice.boundary b.witnesses b.subsequent

abbrev Boundary.Prefix {m p} (b : Boundary m p) (past : Branch.Path) (edges : List Branch.Edge) (live : Inventory) :=
  Zcash.Experimental.NU8.Monetary.Prefix m p b.base b.choice.boundary b.witnesses b.subsequent past edges live

/-- Historical retainers stay historical; a crossed branch has a single
certified prefix and the exact installed modern `Ready` stack. -/
inductive ImageOpenings {m p} (b : Boundary m p) : Image → Inventory → Type where
  | historical {past edges live} (history : b.Prefix past edges live) : ImageOpenings b ⟨past,[]⟩ live
  | crossed {image edges historicalLive recent live} (historical : b.Prefix image.past edges historicalLive)
      (activation : AtActivation image.past) (nonempty : image.recent ≠ [])
      (opened : RetainedOpenings m p image.past historicalLive b.choice b.authority image.suffix recent live) :
      ImageOpenings b image live

/-- The arithmetic is indexed by the exact installed view and actual
retained readback; skipped mass from siblings is not accumulated here. -/
structure ImageAccounting {m p} (b : Boundary m p) (image : Image) (live : Inventory) : Prop where
  totals : ∃ edges, Branch.Suffix b.base edges image.past ∧
    AccountingResult (Acceptance.embed b.base.state) (Inventory.initial b.choice.boundary) image.phase.view live
      (Historical.Monetary.skippedValue edges + retainedSkipped image.recent)
      (Historical.Monetary.permittedLoss edges)
      (storedNsmSeedCredit b.base.state.profile.consensus image.height -
        storedNsmSeedCredit b.base.state.profile.consensus b.base.state.height)

theorem ImageOpenings.accounting {m p b image live} (h : @ImageOpenings m p b image live) :
    ImageAccounting b image live := by
  cases h with
  | historical historical =>
    refine ⟨⟨_,historical.history.suffix,?_⟩⟩
    simpa only [Image.phase,Image.height,Acceptance.RetainedCore.Phase.view,retainedSkipped,
      List.map_nil,List.sum_nil,Int.add_zero,Historical.Monetary.seedCredit] using historical.accounting b.cut
  | crossed historical activation _ opened =>
    refine ⟨⟨_,historical.history.suffix,?_⟩⟩
    rw [Selection.height_view]
    exact opened.accounting b.cut historical activation

/-- Opening one reached historical edge uses its actual source interpretation,
the secure era rule, and the per-site extraction/link law. The scheduled
arithmetic is derived by the existing historical consumer. -/
structure HistoricalOpenRule {m p} (b : Boundary m p) {past edges live}
    (prior : b.Prefix past edges live) (edge : Branch.Edge) : Prop where
  observed : Historical.Monetary.CutObservation (Selection.primitives m) edge
  domain : Historical.Monetary.ReplayDomain edge
  chosen : ∃ family : Historical.Monetary.SelectedFamily (Selection.primitives m) p edge,
    b.historicalChoice edge = some family ∧
    Historical.Monetary.OpeningSecurity (Selection.primitives m) p b.base b.choice.boundary b.witnesses b.authority
      past live (prior.creators b.cut) family.authorized.openings

theorem Boundary.historicalNext {m p} (b : Boundary m p) {past edges live issued source result}
    (prior : b.Prefix past edges live) (pedersen : m.pedersen = tree)
    (rules : HistoricalOpenRule b prior ⟨issued,source,past.state,result⟩) :
    ∃ opened, ∃ next : b.Prefix ⟨result.after,⟨issued,source,past.state,result⟩ :: past.records⟩
      (edges ++ [⟨issued,source,past.state,result⟩]) opened,
      next.trace.take edges.length = prior.trace := by
  let e : Branch.Edge := ⟨issued,source,past.state,result⟩
  have ancestry := prior.ancestry b.cut.accepted
  have installed := rules.observed.installation ancestry.stateInvariant
  have history := prior.history
  have initial := b.cut.openings
  have profile := history.profile
  have root := profile.symm ▸ b.cut.saplingRoot
  obtain ⟨trees,counts⟩ := ancestry.registeredTrees pedersen root b.cut.modernRoot
  obtain ⟨selected,_,security⟩ := rules.chosen
  let family := selected.authorized.openings
  obtain ⟨origins,opened⟩ := family.openedObligation (parent_eq := rfl)
    (prior.creators b.cut) trees installed rules.domain.era rules.observed.projection security
  rw [prior.creators_openingAt b.cut] at opened
  have earlier := prior.openedSpends (by simp [Historical.Monetary.OpenedSpends,Inventory.initial])
  have interpreted : ∀ s ∈ live.spends ++ (Historical.Monetary.openedBatch e family.rows origins).spends,
      0 < s.value → ∃ n ∈ live.creations,
        Historical.Monetary.OpenedConsumption (fun id => (b.authority id).key p) s n := by
    intro s mem positive
    rcases List.mem_append.mp mem with old | new
    · exact earlier s old positive
    · obtain ⟨note,member,linked⟩ := opened s new positive
      exact ⟨note,member,linked.opened⟩
  have rows := family.readback installed.transactions
  have tracked := history.tracked initial.tracked
  have keys := history.parentNullifiers initial.parentNullifiers
  obtain ⟨checked,deltas⟩ := Historical.Monetary.acceptedBatch rules.domain.era installed.binding installed.admission
    installed.fold installed.completed rows (history.valid initial.valid) tracked keys interpreted
  obtain ⟨t,k⟩ := tracked.advance keys (Historical.Monetary.installedFreshEntries rules.domain.era
    installed.binding installed.admission installed.fold installed.completed)
    rows (installed.leafCounts rules.domain.era rules.observed.saplingAppended)
  have frozen : Historical.Monetary.SproutFrozen e.result.commitments.projection.block := by
    rcases rules.domain.era with era | era
    · exact rules.domain.sprout era
    · exact Historical.Monetary.SproutFrozen.ofNu7 (era ▸ installed.admission)
  have step : Historical.Monetary.Step e live (Historical.Monetary.openedBatch e family.rows origins) :=
    ⟨installed,rules.domain.era,frozen,deltas.saplingDelta,deltas.orchardDelta,deltas.ironwoodDelta,checked,t,k⟩
  let next := Historical.Monetary.ExtractedSuffix.next prior selected origins rules.observed.projection counts
    (.step ancestry rules.observed) step opened
  have length := congrArg List.length prior.trace_edges
  simp only [List.length_map] at length
  refine ⟨_,next,?_⟩
  let opened : Historical.Monetary.OpenedBlock (Selection.primitives m) p := ⟨e,selected,origins⟩
  change (prior.trace ++ [opened]).take edges.length = prior.trace
  simp [← length]

/-- Each interpretive premise refers to an actual call of this validator.
The selection replay itself determines which premises are used. -/
structure SelectionLaws {m p} (b : Boundary m p) (v : Validators IO) : Prop where
  pedersen : m.pedersen = tree
  historical : ∀ {c : Controller} {x : Request} {edges live} (prior : b.Prefix c.active.image.past edges live)
      (ok : Branch.Checked (Selection.historicalParent c) x.block),
      Acceptance.Returned (v.historical c.session (Selection.historicalParent c) x.block) (.ok ok) →
      HistoricalOpenRule b prior (Branch.recorded ok)
  fixed : ∀ {past edges live} (historical : b.Prefix past edges live), AtActivation past →
      historical.openingAt = b.choice.historical past
  modern : ∀ {c : Controller} {x : Request} {edges initial} (_prior : b.Prefix c.active.image.past edges initial)
      (ok : Acceptance.Ready (Selection.modernScope c x)),
      Acceptance.Returned (v.modern c.session (Selection.modernScope c x)) (.ok ok) →
      ¬ TranscriptBad ok.batch →
      ModernOpenRule m p c.active.image.past initial b.choice b.authority ok

private theorem ImageOpenings.onHistorical {m p b image live} (before : @ImageOpenings m p b image live)
    (empty : image.recent = []) : ∃ edges, Nonempty (b.Prefix image.past edges live) := by
  cases before with
  | historical historical => exact ⟨_,⟨historical⟩⟩
  | crossed _ _ nonempty _ => exact (nonempty empty).elim

private theorem ImageOpenings.onModern {m p b image live} (before : @ImageOpenings m p b image live)
    (nonempty : image.recent ≠ []) : ∃ edges initial recent,
    Nonempty (b.Prefix image.past edges initial) ∧ AtActivation image.past ∧
    Nonempty (RetainedOpenings m p image.past initial b.choice b.authority image.suffix recent live) := by
  cases before with
  | historical _ => exact (nonempty rfl).elim
  | crossed historical activation _ opened => exact ⟨_,_,_,⟨historical⟩,activation,⟨opened⟩⟩

/-- Only the historical or modern validator selected for this original
occurrence can extend its corresponding prefix. -/
theorem ImageOpenings.advance {m p b v c x after live} (before : @ImageOpenings m p b c.active.image live)
    (edge : ObservedEdge v c x after) (rules : SelectionLaws b v)
    (safe : ¬ TranscriptBad after.batch) :
    ∃ opened, Nonempty (ImageOpenings b after opened) := by
  cases edge with
  | historical out lane returned =>
    obtain ⟨_,⟨prior⟩⟩ := before.onHistorical (Selection.route_old lane).1
    obtain ⟨_,next,_⟩ := b.historicalNext prior rules.pedersen (rules.historical prior out returned)
    exact ⟨_,⟨.historical next⟩⟩
  | modern out lane _ returned =>
    have outside : ¬ TranscriptBad out.batch := fun ⟨e,mem,bad⟩ => safe ⟨e,List.mem_append_left _ mem,bad⟩
    obtain ⟨a,domain,within,first | later⟩ := Selection.route_new lane
    · obtain ⟨empty,atHeight,_⟩ := first
      have atActivation : AtActivation c.active.image.past := by
        have height : c.active.image.past.state.height + 1 = a := by
          simpa only [Selection.Image.height,Selection.Image.phase,empty] using atHeight
        have profile : c.active.image.profile = c.active.image.past.state.profile := by
          simp only [Selection.Image.profile,Selection.Image.phase,empty]
        apply (Acceptance.Deployment.select_iff ..).mpr
        exact ⟨by simpa only [profile,height] using domain,by simpa only [profile,Selection.Image.height,
          Selection.Image.phase,empty] using within,Nat.le_refl _⟩
      obtain ⟨_,⟨prior⟩⟩ := before.onHistorical empty
      have start : HistoricalOpenings m c.active.image.past live b.choice b.authority :=
        HistoricalOpenings.ofExtractedSuffix b.choice b.cut prior (rules.fixed prior atActivation)
      have initial : RetainedOpenings m p c.active.image.past live b.choice b.authority c.active.image.suffix [] live := by
        simpa only [Selection.Image.suffix,Selection.Image.phase,empty] using
          RetainedOpenings.origin start (prior.fidelity b.cut atActivation)
      obtain ⟨_,_,⟨opened⟩⟩ := initial.openReadyOf out (rules.modern prior out returned outside)
      exact ⟨_,⟨.crossed prior atActivation (by simp [Selection.extend]) opened⟩⟩
    · obtain ⟨_,_,_,⟨prior⟩,activation,⟨current⟩⟩ := before.onModern later.1
      obtain ⟨_,_,⟨opened⟩⟩ := current.openReadyOf out (rules.modern prior out returned outside)
      exact ⟨_,⟨.crossed prior activation (by simp [Selection.extend]) opened⟩⟩

/-- Archive of exact selected before-images. Popping an edge returns the
stored monetary prefix, including its openings. No re-extraction is done. -/
inductive SelectedSpine {m p} (b : Boundary m p) (session : Nat) : Path → Type where
  | start {root live} (initial : ImageOpenings b ⟨root,[]⟩ live) : SelectedSpine b session ⟨⟨root,[]⟩,[]⟩
  | next {path generation x live} (prior : SelectedSpine b session path)
      (ok : Selection.Checked ⟨path,generation,session⟩ x)
      (opened : ImageOpenings b ok.image live) : SelectedSpine b session (Selection.install ok).active

def SelectedSpine.tip {m p b session path} (h : @SelectedSpine m p b session path) :
    (live : Inventory) × ImageOpenings b path.image live :=
  match h with
  | .start initial => ⟨_,initial⟩
  | .next _ _ opened => ⟨_,opened⟩

theorem SelectedSpine.rewind {m p b session path generation handles base}
    (h : @SelectedSpine m p b session path)
    (cut : Selection.rewind session generation path handles = .ok base) :
    Nonempty (SelectedSpine b session base) := by
  induction handles generalizing path with
  | nil =>
    simp only [Selection.rewind,Zcash.Chain.Retained.rewind,Except.ok.injEq] at cut
    exact ⟨cut ▸ h⟩
  | cons key more ih =>
    cases h with
    | start => simp [Selection.rewind,Zcash.Chain.Retained.rewind,Selection.pop] at cut
    | @next path g x live prior ok opened =>
      by_cases good : g < generation ∧ x.rank = key
      · exact ih prior (by simpa [Selection.rewind,Zcash.Chain.Retained.rewind,Selection.pop,
          Selection.install,Selection.before,good] using cut)
      · simp [Selection.rewind,Zcash.Chain.Retained.rewind,Selection.pop,
          Selection.install,Selection.before,good] at cut

private theorem batchesMonotone {v : Validators IO} {c xs final}
    (h : Selection.Replayed (@Selection.install) (fun c x out => ObservedEdge v c x out.image) c xs final) :
    c.active.image.batch ⊆ final.active.image.batch := by
  induction h with
  | nil => exact fun _ h => h
  | cons ok edge _ ih =>
    intro e mem
    apply ih
    change e ∈ ok.image.batch
    generalize ok.image = after at edge ⊢
    cases edge with
    | historical out lane returned =>
      simp [Selection.Image.batch,(Selection.route_old lane).1] at mem
    | modern out lane empty returned => exact List.mem_append_right _ mem

theorem SelectedSpine.replayed {m p b v c xs next}
    (rules : @SelectionLaws m p b v)
    (replay : Selection.Replayed (@Selection.install) (fun c x out => ObservedEdge v c x out.image) c xs next)
    (before : SelectedSpine b c.session c.active) (safe : ¬ TranscriptBad next.active.image.batch) :
    Nonempty (SelectedSpine b c.session next.active) := by
  induction replay with
  | nil => exact ⟨before⟩
  | cons ok edge rest ih =>
    obtain ⟨live,opened⟩ := before.tip
    have outside : ¬ TranscriptBad ok.image.batch := fun ⟨e,mem,bad⟩ =>
      safe ⟨e,batchesMonotone rest mem,bad⟩
    obtain ⟨_,⟨fresh⟩⟩ := opened.advance edge rules outside
    exact ih (.next before ok fresh) safe

/-- Advance the retained candidate roster using the actual `completeM`
return. Invalid or operationally blocked candidates add neither an image
nor an opening, and no completion call changes the installed spine. -/
theorem checkedCandidate {m p b v book key request s t result}
    (rules : @SelectionLaws m p b v)
    (prior : ∀ tip ∈ book.tips, Nonempty (SelectedSpine b book.current.session tip.path))
    (ran : Selection.completeM v book key request s = .ok result t)
    (safe : ∀ tip ∈ result.1.tips, ¬ TranscriptBad tip.path.image.batch) :
    result.1.current.active = book.current.active ∧
      ∀ tip ∈ result.1.tips, Nonempty (SelectedSpine b book.current.session tip.path) := by
  unfold Selection.completeM at ran
  cases selected : Selection.checkedAt book key request with
  | error e => simp only [selected] at ran; cases ran; exact ⟨rfl,prior⟩
  | ok parent =>
    simp only [selected] at ran
    obtain ⟨out,u,checked,last⟩ := Acceptance.returned_bind ran
    cases out with
    | error e => cases last; exact ⟨rfl,prior⟩
    | ok ready =>
      cases last
      obtain ⟨_,_,_,member,_,_⟩ := Selection.Registry.checkedAt_info selected
      obtain ⟨spine⟩ := prior parent member
      refine ⟨rfl,?_⟩
      intro candidate mem
      rcases List.mem_cons.mp mem with rfl | earlier
      · have reached := Selection.observed_edge ⟨_,_,checked⟩
        obtain ⟨_,⟨opened⟩⟩ := spine.tip.2.advance reached rules (safe _ List.mem_cons_self)
        exact ⟨.next spine ready opened⟩
      · exact prior candidate earlier

/-- Certified state of the returned winner and of each contender, indexed
by its own checked path. `Matches` compares the actual published replay to
the selected checked candidate; no sibling's inventory enters its sum. -/
theorem selectedPublication {m p b v book key result s t}
    (rules : @SelectionLaws m p b v)
    (current : SelectedSpine b book.current.session book.current.active)
    (contenders : ∀ tip ∈ Selection.eligible book, Nonempty (SelectedSpine b book.current.session tip.path))
    (run : Selection.publishM v book key s = .ok result t)
    (success : result.status = .published)
    (safe : ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation)) :
    (∃ tip, Selection.nominate book = .ok tip ∧ key = Selection.ticket book tip ∧
      Selection.Matches result.book.current.active tip.path) ∧
    (∃ live, ImageAccounting b result.book.current.active.image live) ∧
    ∀ tip ∈ Selection.eligible book, ∃ live, ImageAccounting b tip.path.image live := by
  obtain ⟨tip,base,next,selected,keyEq,cut,replayed,installed,agrees,_⟩ := Selection.publishIO run success
  obtain ⟨common⟩ := current.rewind cut
  have finalSafe : ¬ TranscriptBad result.book.current.active.image.batch := by
    rw [← Selection.Image.batchEntries_exact]
    intro rejected
    obtain ⟨e,mem,bad⟩ := rejected
    obtain ⟨entry,found,rfl⟩ := List.mem_map.mp mem
    exact safe ⟨_,List.mem_map_of_mem (List.mem_append_left _ found),bad⟩
  have replaySafe : ¬ TranscriptBad next.active.image.batch := by
    rw [installed] at finalSafe
    split at finalSafe <;> exact finalSafe
  obtain ⟨fresh⟩ := SelectedSpine.replayed rules replayed common replaySafe
  have final : SelectedSpine b book.current.session result.book.current.active := by
    rw [installed]
    split <;> exact fresh
  refine ⟨⟨tip,selected,keyEq,agrees⟩,⟨_,final.tip.2.accounting⟩,?_⟩
  intro candidate member
  obtain ⟨spine⟩ := contenders candidate member
  exact ⟨_,spine.tip.2.accounting⟩

/-- Rejected, blocked, stale and unsuccessful comparisons cannot install
any alternative monetary state; the same spine is transported unchanged. -/
theorem selectedRefusal {v : Validators IO} {book key result s t}
    (run : Selection.publishM v book key s = .ok result t)
    (refused : result.status ≠ .published) : result.book.current.active = book.current.active := by
  unfold Selection.publishM at run
  cases picked : Selection.nominate book with
  | error e => simp only [picked] at run; cases run; rfl
  | ok tip =>
    by_cases own : key = Selection.ticket book tip
    · simp only [picked,own,↓reduceIte] at run
      obtain ⟨out,_,_,last⟩ := Acceptance.returned_bind run
      cases last
      cases fail : out.failure with
      | some _ => simp [Selection.finish,fail]
      | none =>
        by_cases same : Selection.Matches out.published.active tip.path
        · exact (refused (by simp [Selection.finish,fail,same])).elim
        · simp [Selection.finish,fail,same]
    · simp only [picked,own,↓reduceIte] at run; cases run; rfl

end Zcash.Experimental.NU8.Monetary
