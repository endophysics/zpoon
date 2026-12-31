module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Experimental.NU8.Monetary.Publication
public import Zcash.Experimental.NU8.Selection.ReplayIO
public import Zcash.Experimental.NU8.Selection.LiveBook

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Chain Zcash.Chain.Historical
open Zcash.Chain.Historical.Monetary (Inventory Batch Occurrence InitialWitness OpenedBlock OpeningLookup)
open Zcash.Pools.Orchard.Statement (Primitives AuxiliaryInputs)
open Zcash.Types (Hash32)
open Zcash.Validation.Historical.SaplingAuthorization (Witnesses)
open Zcash.Primitives.Pedersen.Protocol (tree)
open Acceptance.SaplingLifecycle (SuffixOccurrence)
open Selection (Image Path Controller Request Validators ObservedEdge)
open Parallel.SpendBatch (TranscriptBad OwnedEntry)

/-- Byte identity and the consensus parent survive a new worker generation.
Neither the check clock nor any original-site proof object is a choice key. -/
structure HistoricalOriginal where
  profile : Zcash.Network.Historical.Profile
  parent : Hash32
  parentHeight : Nat
  bytes : ByteArray

def historicalOriginal (edge : Branch.Edge) : HistoricalOriginal :=
  ⟨edge.before.profile, edge.before.tip, edge.before.height, edge.source.raw⟩

/-- Only the extracted witnesses are shared across replays. The authorization
source and the circuit plan are certified separately at each actual return. -/
structure HistoricalRowChoices where
  sapling : Option Witnesses
  orchard : Option (List AuxiliaryInputs)
  ironwood : Option (List AuxiliaryInputs)

def historicalRowChoices {p prim e} (family : Historical.Monetary.SelectedFamily p prim e)
    (i : Nat) : HistoricalRowChoices :=
  let opens := family.authorized.openings
  ⟨opens.sapling.selected i, (opens.actions.selected .orchard i).map (·.2.2),
    (opens.actions.selected .ironwood i).map (·.2.2)⟩

/-- A single secure cut and fixed opening selection for an entire retained
book. A sibling has its own creator lookup backed by its original prefix. -/
structure Boundary (m : Acceptance.Meaning) (p : Primitives) where
  base : Branch.Path
  choice : OpeningChoices p
  historicalChoice : HistoricalOriginal → Nat → HistoricalRowChoices
  witnesses : Occurrence → InitialWitness
  subsequent : Occurrence → InitialWitness
  cut : Historical.Monetary.CertifiedCut (Selection.primitives m) p base choice.boundary witnesses

def Boundary.authority {m p} (b : Boundary m p) :=
  Historical.Monetary.cutAuthority b.choice.boundary b.witnesses b.subsequent

/-- Only physical transactions in the original accepted edge constrain the
choice. Filling an impossible ordinal can never constrain publication. -/
def Boundary.Chosen {m p} (b : Boundary m p) {edge : Branch.Edge}
    (family : Historical.Monetary.SelectedFamily (Selection.primitives m) p edge) : Prop :=
  ∀ i tx, edge.result.commitments.projection.block.transactions[i]? = some tx →
    historicalRowChoices family i = b.historicalChoice (historicalOriginal edge) i

theorem Boundary.chosen_congr {m p} (b : Boundary m p) {edge : Branch.Edge}
    {a c : Historical.Monetary.SelectedFamily (Selection.primitives m) p edge}
    (sites : ∀ i tx, edge.result.commitments.projection.block.transactions[i]? = some tx →
      historicalRowChoices a i = historicalRowChoices c i) :
    b.Chosen a ↔ b.Chosen c :=
  ⟨fun h i tx hit => (sites i tx hit).symm.trans (h i tx hit),
    fun h i tx hit => (sites i tx hit).trans (h i tx hit)⟩

theorem Boundary.Chosen.sameWitnesses {m p} {b : Boundary m p} {old fresh : Branch.Edge}
    {a : Historical.Monetary.SelectedFamily (Selection.primitives m) p old}
    {c : Historical.Monetary.SelectedFamily (Selection.primitives m) p fresh}
    (prior : b.Chosen a) (replay : b.Chosen c)
    (same : historicalOriginal old = historicalOriginal fresh) {i tx tx'}
    (oldSite : old.result.commitments.projection.block.transactions[i]? = some tx)
    (freshSite : fresh.result.commitments.projection.block.transactions[i]? = some tx') :
    historicalRowChoices a i = historicalRowChoices c i := by
  rw [prior i tx oldSite, replay i tx' freshSite, same]

/-- The selected historical spine is backed by exactly the reached prefixes.
Its creator lookup is derived from these families, not stipulated by a law
about arbitrary certified prefixes ending at the same path. -/
structure Boundary.Prefix {m p} (b : Boundary m p) (past : Branch.Path)
    (edges : List Branch.Edge) (live : Inventory) where
  extracted : Zcash.Experimental.NU8.Monetary.Prefix m p b.base b.choice.boundary b.witnesses b.subsequent past edges live
  chosen : ∀ block ∈ extracted.trace, b.Chosen block.selected

def Boundary.Prefix.here {m p} (b : Boundary m p) : b.Prefix b.base [] (Inventory.initial b.choice.boundary) :=
  ⟨⟨Historical.Monetary.ExtractedSuffix.here, by simp⟩, by
    simp [Historical.Monetary.ExtractedSuffix.trace, Historical.Monetary.ExtractedPrefix.trace,
      Historical.Monetary.ExtractedSuffix.here]⟩

/-- An unrelated value at any physically absent ordinal does not affect a
certificate, including in a nonempty selected historical prefix. -/
def Boundary.Prefix.rechooseUnused {m p} {b : Boundary m p} {past edges live}
    (h : b.Prefix past edges live) (choice : HistoricalOriginal → Nat → HistoricalRowChoices)
    (atSite : ∀ edge ∈ edges, ∀ i tx, edge.result.commitments.projection.block.transactions[i]? = some tx →
      choice (historicalOriginal edge) i = b.historicalChoice (historicalOriginal edge) i) :
    ({b with historicalChoice := choice}).Prefix past edges live where
  extracted := h.extracted
  chosen := by
    intro block member i tx hit
    have inEdges : block.edge ∈ edges := by
      rw [← h.extracted.trace_edges]
      exact List.mem_map_of_mem member
    exact (h.chosen block member i tx hit).trans (atSite block.edge inEdges i tx hit).symm

/-- Historical retainers stay historical; a crossed branch has a single
certified prefix and the exact installed modern `Ready` stack. -/
inductive ImageOpenings {m p} (b : Boundary m p) : Image → Inventory → Type where
  | historical {past edges live} (history : b.Prefix past edges live) : ImageOpenings b ⟨past,[]⟩ live
  | crossed {image edges historicalLive recent live} (historical : b.Prefix image.past edges historicalLive)
      (activation : AtActivation image.past) (nonempty : image.recent ≠ [])
      (opened : RetainedOpenings m p image.past historicalLive b.choice b.authority
        image.suffix recent live (historic := historical.extracted.openingAt)) :
      ImageOpenings b image live

/-- Exact source records retained by the opened branch. Historical and
modern proofs stay distinct even though both contribute an inventory batch. -/
inductive OpenedEdge (m : Acceptance.Meaning) (p : Primitives) where
  | historical (block : OpenedBlock (Selection.primitives m) p)
  | modern (occurrence : SuffixOccurrence)

def OpenedEdge.raw {m p} : OpenedEdge m p → ByteArray
  | .historical block => block.edge.source.raw
  | .modern occurrence => occurrence.request.input.cursor.bytes

def OpenedEdge.batch {m p} (choice : OpeningChoices p) : OpenedEdge m p → Batch
  | .historical block => block.batch
  | .modern occurrence => choice.batch occurrence

def ImageOpenings.trace {m p b image live} (h : @ImageOpenings m p b image live) : List (OpenedEdge m p) :=
  match h with
  | .historical prefixData => prefixData.extracted.trace.map .historical
  | .crossed (recent := recent) prefixData _ _ _ =>
    prefixData.extracted.trace.map .historical ++ recent.reverse.map .modern

private theorem InventoryHistory.trace_inventory {m p past initial choice authority recent s live}
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash}
    (h : InventoryHistory (p := p) m past initial choice authority recent s live (historic := historic)) :
    (recent.reverse.map choice.batch).foldl Inventory.advance initial = live := by
  induction h with
  | origin => rfl
  | next _ _ _ ih => simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

theorem ImageOpenings.trace_inventory {m p b image live} (h : @ImageOpenings m p b image live) :
    (h.trace.map (OpenedEdge.batch b.choice)).foldl Inventory.advance (Inventory.initial b.choice.boundary) = live := by
  cases h with
  | historical historical =>
    simpa only [trace,List.map_map,Function.comp_def,OpenedEdge.batch,List.foldl_map] using
      historical.extracted.trace_inventory
  | crossed historical _ _ opened =>
    simp only [trace,List.map_append,List.map_map,Function.comp_def,OpenedEdge.batch,List.foldl_append]
    have old := historical.extracted.trace_inventory
    rw [← List.foldl_map] at old
    rw [old]
    exact opened.selected.trace_inventory

/-- The arithmetic is indexed by the exact installed view and actual
retained readback; skipped mass from siblings is not accumulated here. -/
structure ImageAccounting {m p} (b : Boundary m p) (image : Image) (live : Inventory) : Prop where
  openings : Nonempty (ImageOpenings b image live)
  totals : ∃ edges, Branch.Suffix b.base edges image.past ∧
    AccountingResult (Acceptance.embed b.base.state) (Inventory.initial b.choice.boundary) image.phase.view live
      (Historical.Monetary.skippedValue edges + retainedSkipped image.recent)
      (Historical.Monetary.permittedLoss edges)
      (storedNsmSeedCredit b.base.state.profile.consensus image.height -
        storedNsmSeedCredit b.base.state.profile.consensus b.base.state.height)

theorem ImageOpenings.accounting {m p b image live} (h : @ImageOpenings m p b image live) :
    ImageAccounting b image live := by
  refine ⟨⟨h⟩, ?_⟩
  cases h with
  | historical historical =>
    refine ⟨_,historical.extracted.history.suffix,?_⟩
    simpa only [Image.phase,Image.height,Acceptance.RetainedCore.Phase.view,retainedSkipped,
      List.map_nil,List.sum_nil,Int.add_zero,Historical.Monetary.seedCredit] using historical.extracted.accounting b.cut
  | crossed historical activation _ opened =>
    refine ⟨_,historical.extracted.history.suffix,?_⟩
    rw [Selection.height_view]
    exact opened.accounting b.cut historical.extracted activation

theorem Boundary.Prefix.stateInvariant {m p} {b : Boundary m p} {past edges live}
    (prior : b.Prefix past edges live) : Zcash.Validation.Historical.StateInvariant past.state :=
  (prior.extracted.ancestry b.cut.accepted).stateInvariant

/-- Only witness agreement and creator/link security remain after reading
the historical worker's fixed authorization family. -/
def HistoricalOpeningRequirements {m p} (b : Boundary m p) {past edges live edge}
    (prior : b.Prefix past edges live)
    (family : Historical.Monetary.SelectedFamily (Selection.primitives m) p edge) : Prop :=
  b.Chosen family ∧
  Historical.Monetary.OpeningSecurity (Selection.primitives m) p b.base b.choice.boundary b.witnesses b.authority
    past live (prior.extracted.creators b.cut) family.authorized.openings

/-- NU7 admission itself implies freeze. Earlier selected historical edges
must separately be shown to have no JoinSplit descriptions. -/
structure FrozenDomain (edge : Branch.Edge) : Prop extends Historical.Monetary.ReplayDomain edge where
  sprout : edge.result.prepared.era = .nu6_3 →
    Historical.Monetary.SproutFrozen edge.result.commitments.projection.block

/-- Opening one reached historical edge uses its actual source interpretation,
the secure era rule, and the per-site extraction/link law. The scheduled
arithmetic is derived by the existing historical consumer. -/
structure HistoricalOpenRule {m p} (b : Boundary m p) {past edges live}
    (prior : b.Prefix past edges live) (edge : Branch.Edge) : Prop where
  observed : Historical.Monetary.CutObservation (Selection.primitives m) edge
  domain : FrozenDomain edge
  chosen : ∃ family : Historical.Monetary.SelectedFamily (Selection.primitives m) p edge,
    HistoricalOpeningRequirements b prior family

theorem Boundary.historicalNext {m p} (b : Boundary m p) {past edges live issued source result}
    (prior : b.Prefix past edges live) (pedersen : m.pedersen = tree)
    (rules : HistoricalOpenRule b prior ⟨issued,source,past.state,result⟩) :
    ∃ opened, ∃ next : b.Prefix ⟨result.after,⟨issued,source,past.state,result⟩ :: past.records⟩
      (edges ++ [⟨issued,source,past.state,result⟩]) opened,
      ∃ (block : Historical.Monetary.OpenedBlock (Selection.primitives m) p),
        block.edge = ⟨issued,source,past.state,result⟩ ∧
        next.extracted.trace = prior.extracted.trace ++ [block] := by
  let e : Branch.Edge := ⟨issued,source,past.state,result⟩
  have ancestry := prior.extracted.ancestry b.cut.accepted
  have installed := rules.observed.installation ancestry.stateInvariant
  have history := prior.extracted.history
  have initial := b.cut.openings
  have profile := history.profile
  have root := profile.symm ▸ b.cut.saplingRoot
  obtain ⟨trees,counts⟩ := ancestry.registeredTrees pedersen root b.cut.modernRoot
  obtain ⟨selected,fixed,security⟩ := rules.chosen
  let family := selected.authorized.openings
  obtain ⟨origins,opened⟩ := family.openedObligation (parent_eq := rfl)
    (prior.extracted.creators b.cut) trees installed rules.domain.era rules.observed.projection security
  rw [prior.extracted.creators_openingAt b.cut] at opened
  have earlier := prior.extracted.openedSpends (by simp [Historical.Monetary.OpenedSpends,Inventory.initial])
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
    ⟨installed,rules.domain.era,deltas.saplingDelta,deltas.orchardDelta,deltas.ironwoodDelta,checked,t,k⟩
  let next := Historical.Monetary.ExtractedSuffix.next prior.extracted.toExtractedSuffix selected origins
    rules.observed.projection counts
    (.step ancestry rules.observed) step opened
  let block : Historical.Monetary.OpenedBlock (Selection.primitives m) p := ⟨e,selected,origins⟩
  have chosen : ∀ item ∈ next.trace, b.Chosen item.selected := by
    intro item member
    change item ∈ prior.extracted.trace ++ [block] at member
    rcases List.mem_append.mp member with earlier | fresh
    · exact prior.chosen item earlier
    · cases List.mem_singleton.mp fresh
      exact fixed
  have stays : ∀ edge ∈ edges ++ [e], Historical.Monetary.SproutFrozen edge.result.commitments.projection.block := by
    intro edge mem
    rcases List.mem_append.mp mem with old | fresh
    · exact prior.extracted.frozen edge old
    · cases List.mem_singleton.mp fresh
      exact frozen
  exact ⟨_,⟨⟨next,stays⟩,chosen⟩,block,rfl,rfl⟩

/-- Only sources nominated by this book can need a new historical opening.
The winner's source list is fixed before replay; retained contenders do not
need to meet fresh route or extraction laws. -/
def publicationInputs (book : Selection.Book) : List Request :=
  match Selection.nominate book with
  | .ok tip => Selection.replacement book.current.active tip.path
  | .error _ => []

/-- Both routes open only nominated replay inputs. A modern return uses
the creator lookup and modern stack selected by its predecessor. -/
structure SelectionLaws {m p} (b : Boundary m p) (v : Validators IO) (sources : List Request) : Prop where
  pedersen : m.pedersen = tree
  historical : ∀ {c : Controller} {x : Request} {edges live}, x ∈ sources →
      ∀ (prior : b.Prefix c.active.image.past edges live) (ok : Branch.Checked (Selection.historicalParent c) x.block),
      Acceptance.Returned (v.historical c.session (Selection.historicalParent c) x.block) (.ok ok) →
      HistoricalOpenRule b prior (Branch.recorded ok)
  modern : ∀ {c : Controller} {x : Request} {edges initial recent live}, x ∈ sources →
      ∀ (historical : b.Prefix c.active.image.past edges initial)
        (prior : RetainedOpenings m p c.active.image.past initial b.choice b.authority
          c.active.image.suffix recent live (historic := historical.extracted.openingAt))
        (ok : Acceptance.Ready (Selection.modernScope c x)),
      Acceptance.Returned (v.modern c.session (Selection.modernScope c x)) (.ok ok) →
      ¬ TranscriptBad ok.batch →
      OpenedReturn prior.selected ok

/-- Rewinding without a replacement has no fresh authorizations or
openings to interpret, regardless of what other requests could succeed. -/
theorem SelectionLaws.empty {m p} {b : Boundary m p} {v : Validators IO}
    (pedersen : m.pedersen = tree) : SelectionLaws b v [] where
  pedersen := pedersen
  historical := fun member => (List.not_mem_nil member).elim
  modern := fun member => (List.not_mem_nil member).elim

private theorem ImageOpenings.onHistorical {m p b image live} (before : @ImageOpenings m p b image live)
    (empty : image.recent = []) : ∃ edges, ∃ h : b.Prefix image.past edges live,
      before.trace = h.extracted.trace.map .historical := by
  cases before with
  | historical historical => exact ⟨_,historical,rfl⟩
  | crossed _ _ nonempty _ => exact (nonempty empty).elim

private theorem ImageOpenings.onModern {m p b image live} (before : @ImageOpenings m p b image live)
    (nonempty : image.recent ≠ []) : ∃ edges initial recent,
    ∃ h : b.Prefix image.past edges initial, AtActivation image.past ∧
    Nonempty (RetainedOpenings m p image.past initial b.choice b.authority image.suffix recent live
      (historic := h.extracted.openingAt)) ∧
    before.trace = h.extracted.trace.map .historical ++ recent.reverse.map .modern := by
  cases before with
  | historical _ => exact (nonempty rfl).elim
  | crossed historical activation _ opened => exact ⟨_,_,_,historical,activation,⟨opened⟩,rfl⟩

private theorem freshRaw {m p past initial choice authority issued source recent fresh live}
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash}
    {prior : Acceptance.RetainedCore.Path}
    {out : Acceptance.Ready (Acceptance.scope prior.state.view issued source)}
    (opened : RetainedOpenings m p past initial choice authority
      ⟨.modern out.after, ⟨issued,source,prior.state,out⟩ :: prior.records⟩ (fresh :: recent) live
        (historic := historic)) :
    fresh.request.input.cursor.bytes = source.raw := by
  have head := (List.cons.inj opened.records).1
  exact congrArg (fun row => row.1.input.cursor.bytes) head

/-- Only the historical or modern validator selected for this original
occurrence can extend its corresponding prefix. -/
theorem ImageOpenings.advance {m p b v c x after live sources} (before : @ImageOpenings m p b c.active.image live)
    (edge : ObservedEdge v c x after) (rules : SelectionLaws b v sources) (member : x ∈ sources)
    (safe : ¬ TranscriptBad after.batch) :
    ∃ live', ∃ opened : ImageOpenings b after live',
      ∃ edge : OpenedEdge m p, edge.raw = x.block.source.raw ∧ opened.trace = before.trace ++ [edge] := by
  cases edge with
  | historical out lane returned =>
    obtain ⟨_,prior,trace⟩ := before.onHistorical (Selection.route_old lane).1
    obtain ⟨_,next,block,atEdge,extended⟩ :=
      b.historicalNext prior rules.pedersen (rules.historical member prior out returned)
    refine ⟨_,.historical next,.historical block, ?_, ?_⟩
    · exact congrArg (·.source.raw) atEdge
    · rw [trace]
      change next.extracted.trace.map OpenedEdge.historical =
        prior.extracted.trace.map OpenedEdge.historical ++ [OpenedEdge.historical block]
      rw [extended,List.map_append]
      rfl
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
      obtain ⟨_,prior,trace⟩ := before.onHistorical empty
      let start := HistoricalOpenings.ofExtractedSuffix b.choice b.cut prior.extracted.toExtractedSuffix
      have initial : RetainedOpenings m p c.active.image.past live b.choice b.authority c.active.image.suffix [] live
          (historic := prior.extracted.openingAt) := by
        have lookup : start.creators.openingAt = prior.extracted.openingAt :=
          prior.extracted.creators_openingAt b.cut
        rw [← lookup]
        simpa only [Selection.Image.suffix,Selection.Image.phase,empty,Boundary.authority] using
          RetainedOpenings.origin start (prior.extracted.fidelity b.cut atActivation)
      obtain ⟨fresh,⟨opened⟩⟩ := initial.openReady out (rules.modern member prior initial out returned outside)
      exact ⟨_,.crossed prior atActivation (by simp [Selection.extend]) opened,.modern fresh,
        freshRaw (prior := c.active.image.suffix) (out := out) opened,
        by
          rw [trace]
          simp only [ImageOpenings.trace,List.reverse_cons,List.reverse_nil,List.nil_append,
            List.map_cons,List.map_nil] <;> rfl⟩
    · obtain ⟨_,_,_,prior,activation,⟨current⟩,trace⟩ := before.onModern later.1
      obtain ⟨fresh,⟨opened⟩⟩ := current.openReady out (rules.modern member prior current out returned outside)
      exact ⟨_,.crossed prior activation (by simp [Selection.extend]) opened,.modern fresh,
        freshRaw (prior := c.active.image.suffix) (out := out) opened,
        by
          rw [trace]
          simp only [ImageOpenings.trace,List.reverse_cons,List.map_append,List.map_cons,
            List.map_nil,List.append_assoc] <;> rfl⟩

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

def SelectedSpine.trace {m p b session path} (h : @SelectedSpine m p b session path) :
    List (OpenedEdge m p) := h.tip.2.trace

/-- An ancestor is the actual stored witness, not merely a certificate of a
state at the same height on a structurally equal path. -/
inductive SelectedSpine.Ancestor {m p} {b : Boundary m p} {session path}
    (h : SelectedSpine b session path) : {tip : Path} → SelectedSpine b session tip → Prop where
  | here : Ancestor h h
  | next {prior generation x live} {prev : SelectedSpine b session prior}
      {ok : Selection.Checked ⟨prior,generation,session⟩ x} {opened : ImageOpenings b ok.image live} :
      Ancestor h prev → Ancestor h (.next prev ok opened)

theorem SelectedSpine.Ancestor.trans {m p} {b : Boundary m p} {session a c e}
    {old : SelectedSpine b session a} {middle : SelectedSpine b session c} {last : SelectedSpine b session e}
    (first : Ancestor old middle) (second : Ancestor middle last) : Ancestor old last := by
  induction second with
  | here => exact first
  | next _ ih => exact .next ih

theorem SelectedSpine.rewindTo {m p b session path generation handles base}
    (h : @SelectedSpine m p b session path)
    (cut : Selection.rewind session generation path handles = .ok base) :
    ∃ restored : SelectedSpine b session base, restored.Ancestor h := by
  induction handles generalizing path with
  | nil =>
    simp only [Selection.rewind,Zcash.Chain.Retained.rewind,Except.ok.injEq] at cut
    subst base
    exact ⟨h,.here⟩
  | cons key more ih =>
    cases h with
    | start => simp [Selection.rewind,Zcash.Chain.Retained.rewind,Selection.pop] at cut
    | @next path g x live prior ok opened =>
      by_cases good : g < generation ∧ x.rank = key
      · obtain ⟨restored,earlier⟩ := ih prior (by simpa [Selection.rewind,Zcash.Chain.Retained.rewind,
          Selection.pop,Selection.install,Selection.before,good] using cut)
        exact ⟨restored,.next earlier⟩
      · simp [Selection.rewind,Zcash.Chain.Retained.rewind,Selection.pop,
          Selection.install,Selection.before,good] at cut

theorem SelectedSpine.rewind {m p b session path generation handles base}
    (h : @SelectedSpine m p b session path)
    (cut : Selection.rewind session generation path handles = .ok base) :
    Nonempty (SelectedSpine b session base) :=
  let ⟨restored,_⟩ := h.rewindTo cut
  ⟨restored⟩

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

theorem SelectedSpine.replayedFrom {m p b v c xs next sources}
    (rules : @SelectionLaws m p b v sources)
    (replay : Selection.Replayed (@Selection.install) (fun c x out => ObservedEdge v c x out.image) c xs next)
    (included : xs ⊆ sources)
    (before : SelectedSpine b c.session c.active) (safe : ¬ TranscriptBad next.active.image.batch) :
    ∃ final : SelectedSpine b c.session next.active, before.Ancestor final ∧
      ∃ fresh : List (OpenedEdge m p), fresh.map OpenedEdge.raw = xs.map (·.block.source.raw) ∧
        final.trace = before.trace ++ fresh := by
  induction replay with
  | nil => exact ⟨before,.here,[],rfl,by simp⟩
  | cons ok edge rest ih =>
    rcases tipRead : before.tip with ⟨live,opened⟩
    have outside : ¬ TranscriptBad ok.image.batch := fun ⟨e,mem,bad⟩ =>
      safe ⟨e,batchesMonotone rest mem,bad⟩
    obtain ⟨_,current,added,raw,extension⟩ := opened.advance edge rules (included List.mem_cons_self) outside
    obtain ⟨final,ancestor,fresh,originals,extended⟩ :=
      ih (fun _ found => included (List.mem_cons_of_mem _ found)) (.next before ok current) safe
    refine ⟨final,SelectedSpine.Ancestor.trans (.next .here) ancestor,added :: fresh, ?_, ?_⟩
    · simp only [List.map_cons, raw, originals]
    · change final.trace = before.trace ++ ([added] ++ fresh)
      rw [← List.append_assoc,extended]
      have priorTrace : before.trace = opened.trace := congrArg (fun h => h.2.trace) tipRead
      rw [priorTrace]
      exact congrArg (· ++ fresh) extension

theorem SelectedSpine.replayed {m p b v c xs next}
    (rules : @SelectionLaws m p b v xs)
    (replay : Selection.Replayed (@Selection.install) (fun c x out => ObservedEdge v c x out.image) c xs next)
    (before : SelectedSpine b c.session c.active) (safe : ¬ TranscriptBad next.active.image.batch) :
    Nonempty (SelectedSpine b c.session next.active) :=
  let ⟨final,_⟩ := replayedFrom rules replay (fun _ h => h) before safe
  ⟨final⟩

/-- Advance the retained candidate roster using the actual `completeM`
return. Invalid or operationally blocked candidates add neither an image
nor an opening, and no completion call changes the installed spine. -/
theorem checkedCandidate {m p b v book key request s t result}
    (rules : @SelectionLaws m p b v [request])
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
        obtain ⟨_,opened,_⟩ := spine.tip.2.advance reached rules List.mem_cons_self (safe _ List.mem_cons_self)
        exact ⟨.next spine ready opened⟩
      · exact prior candidate earlier

/-- A published or checked readback retains the actual spine required by a
later publication. Neither the live notes nor their history is re-selected
when a consumer asks for its accounting consequence. -/
structure SelectedReadback {m p} (b : Boundary m p) (session : Nat) (path : Path) where
  spine : SelectedSpine b session path

def SelectedReadback.live {m p b session path} (out : @SelectedReadback m p b session path) : Inventory :=
  out.spine.tip.1

theorem SelectedReadback.accounting {m p b session path} (out : @SelectedReadback m p b session path) :
    ImageAccounting b path.image out.live := out.spine.tip.2.accounting

theorem SelectedReadback.activation {m p b session path} (out : @SelectedReadback m p b session path)
    (modern : path.image.recent ≠ []) : AtActivation path.image.past := by
  obtain ⟨_,_,_,_,atActivation,_,_⟩ := out.spine.tip.2.onModern modern
  exact atActivation

theorem SelectedReadback.trace_inventory {m p b session path} (out : @SelectedReadback m p b session path) :
    (out.spine.trace.map (OpenedEdge.batch b.choice)).foldl Inventory.advance
      (Inventory.initial b.choice.boundary) = out.live := out.spine.tip.2.trace_inventory

private theorem replaySession {v : Validators IO} {c xs final}
    (h : Selection.Replayed (@Selection.install) (fun c x out => ObservedEdge v c x out.image) c xs final) :
    final.session = c.session := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact ih

private theorem SelectedSpine.trace_transport {m p b session path other}
    (same : path = other) (h : @SelectedSpine m p b session path) :
    (same ▸ h : SelectedSpine b session other).trace = h.trace := by
  cases same
  rfl

private theorem SelectedSpine.live_transport {m p b session path other}
    (same : path = other) (h : @SelectedSpine m p b session path) :
    (same ▸ h : SelectedSpine b session other).tip.1 = h.tip.1 := by
  cases same
  rfl

private theorem SelectedSpine.trace_session {m p b start last path}
    (same : start = last) (h : @SelectedSpine m p b start path) :
    (same ▸ h : SelectedSpine b last path).trace = h.trace := by cases same; rfl

private theorem SelectedSpine.live_session {m p b start last path}
    (same : start = last) (h : @SelectedSpine m p b start path) :
    (same ▸ h : SelectedSpine b last path).tip.1 = h.tip.1 := by cases same; rfl

private theorem SelectedSpine.Ancestor.transportTip {m p}
    {b : Boundary m p} {session base path other} {keep : SelectedSpine b session base}
    (same : path = other) {h : SelectedSpine b session path} (earlier : keep.Ancestor h) :
    keep.Ancestor (same ▸ h : SelectedSpine b session other) := by cases same; exact earlier

private theorem SelectedSpine.session_roundTrip {m p b start last path}
    (same : start = last) (h : @SelectedSpine m p b start path) :
    (same.symm ▸ (same ▸ h : SelectedSpine b last path) : SelectedSpine b start path) = h := by
  cases same
  rfl

/-- The selected publication remembers the exact rewound certificate and
the chronological freshly checked occurrences. Its inventory folds only
those new batches from the original ancestor, never from the discarded tip. -/
structure PublicationReplay {m p} {b : Boundary m p} (v : Validators IO)
    (book : Selection.Book) (key : Selection.Ticket) (result : Selection.Result)
    (before : SelectedSpine b book.current.session book.current.active)
    (out : SelectedReadback b result.book.current.session result.book.current.active) : Prop where
  session : result.book.current.session = book.current.session
  replay : ∃ tip base next, Selection.nominate book = .ok tip ∧ key = Selection.ticket book tip ∧
    Selection.rewind book.current.session book.current.generation book.current.active
      (Selection.handles book.current.active tip.path) = .ok base ∧
    Selection.Replayed (@Selection.install) (fun c x ok => ObservedEdge v c x ok.image)
      ⟨base,book.current.generation,book.current.session⟩ (Selection.replacement book.current.active tip.path) next ∧
    result.book.current = (if (Selection.replacement book.current.active tip.path).isEmpty then
      Selection.retire next else next) ∧
    ∃ common : SelectedSpine b book.current.session base, common.Ancestor before ∧
      common.Ancestor (session ▸ out.spine) ∧
      ∃ fresh : List (OpenedEdge m p),
        fresh.map OpenedEdge.raw = (Selection.replacement book.current.active tip.path).map (·.block.source.raw) ∧
        out.spine.trace = common.trace ++ fresh ∧
        (fresh.map (OpenedEdge.batch b.choice)).foldl Inventory.advance common.tip.1 = out.live

/-- The actual published replay and its accounting stand alone: even the
retained opening certificates of unrelated contenders are not required. -/
theorem selectedWinner {m p b v book key result s t}
    (rules : @SelectionLaws m p b v (publicationInputs book))
    (current : SelectedSpine b book.current.session book.current.active)
    (run : Selection.publishM v book key s = .ok result t)
    (success : result.status = .published)
    (safe : ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation)) :
    (∃ tip, Selection.nominate book = .ok tip ∧ key = Selection.ticket book tip ∧
      Selection.Matches result.book.current.active tip.path) ∧
    (∃ out : SelectedReadback b result.book.current.session result.book.current.active,
      PublicationReplay v book key result current out) := by
  obtain ⟨tip,base,next,selected,keyEq,cut,replayed,installed,agrees,_⟩ := Selection.publishIO run success
  obtain ⟨common,kept⟩ := current.rewindTo cut
  have finalSafe : ¬ TranscriptBad result.book.current.active.image.batch := by
    rw [← Selection.Image.batchEntries_exact]
    intro rejected
    obtain ⟨e,mem,bad⟩ := rejected
    obtain ⟨entry,found,rfl⟩ := List.mem_map.mp mem
    exact safe ⟨_,List.mem_map_of_mem (List.mem_append_left _ found),bad⟩
  have replaySafe : ¬ TranscriptBad next.active.image.batch := by
    rw [installed] at finalSafe
    split at finalSafe <;> exact finalSafe
  have sources : Selection.replacement book.current.active tip.path ⊆ publicationInputs book := by
    simp [publicationInputs,selected]
  obtain ⟨final,ancestor,fresh,originals,extended⟩ :=
    SelectedSpine.replayedFrom rules replayed sources common replaySafe
  have active : next.active = result.book.current.active := by rw [installed]; split <;> rfl
  have nextSession : next.session = book.current.session :=
    replaySession (c := ⟨base,book.current.generation,book.current.session⟩) replayed
  have session : result.book.current.session = book.current.session := by
    rw [installed]
    split <;> exact nextSession
  let transported : SelectedSpine b book.current.session result.book.current.active := active ▸ final
  let out : SelectedReadback b result.book.current.session result.book.current.active := ⟨session.symm ▸ transported⟩
  refine ⟨⟨tip,selected,keyEq,agrees⟩,⟨out,⟨session,tip,base,next,selected,keyEq,cut,replayed,installed,common,
    kept,?_,fresh,originals,?_,?_⟩⟩⟩
  · have eq : (session ▸ out.spine : SelectedSpine b book.current.session result.book.current.active) =
        transported := SelectedSpine.session_roundTrip session.symm transported
    rw [eq]
    exact ancestor.transportTip active
  · change (session.symm ▸ transported : SelectedSpine b result.book.current.session result.book.current.active).trace =
      common.trace ++ fresh
    rw [SelectedSpine.trace_session,SelectedSpine.trace_transport active,extended]
  · have same : out.live = final.tip.1 := by
      unfold SelectedReadback.live
      change (session.symm ▸ transported : SelectedSpine b result.book.current.session result.book.current.active).tip.1 =
        final.tip.1
      rw [SelectedSpine.live_session,SelectedSpine.live_transport active]
    rw [same]
    have inventory := final.tip.2.trace_inventory
    change (final.trace.map (OpenedEdge.batch b.choice)).foldl Inventory.advance
      (Inventory.initial b.choice.boundary) = final.tip.1 at inventory
    rw [extended,List.map_append,List.foldl_append] at inventory
    exact common.tip.2.trace_inventory ▸ inventory

/-- Add independently certified contender readbacks when the consumer also
requests accounting for those branches. No fresh opening is needed there. -/
theorem selectedPublication {m p b v book key result s t}
    (rules : @SelectionLaws m p b v (publicationInputs book))
    (current : SelectedSpine b book.current.session book.current.active)
    (contenders : ∀ tip ∈ Selection.eligible book, Nonempty (SelectedSpine b book.current.session tip.path))
    (run : Selection.publishM v book key s = .ok result t)
    (success : result.status = .published)
    (safe : ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation)) :
    (∃ tip, Selection.nominate book = .ok tip ∧ key = Selection.ticket book tip ∧
      Selection.Matches result.book.current.active tip.path) ∧
    (∃ out : SelectedReadback b result.book.current.session result.book.current.active,
      PublicationReplay v book key result current out) ∧
    ∀ tip ∈ Selection.eligible book, Nonempty (SelectedReadback b book.current.session tip.path) := by
  obtain ⟨winner,replay⟩ := selectedWinner rules current run success safe
  refine ⟨winner,replay,?_⟩
  intro candidate member
  obtain ⟨spine⟩ := contenders candidate member
  exact ⟨⟨spine⟩⟩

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
