module

public import Zcash.Experimental.NU8.Monetary.Shielded
public import Zcash.Experimental.NU8.Monetary.Creator
public import Zcash.Experimental.NU8.Monetary.CreatorHistorical
public import Zcash.Chain.Historical.Monetary.Publication

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Types Zcash.Chain.Historical.Monetary
open Zcash.Chain.Historical
open Zcash.Pools.Orchard.Statement (Primitives)
open Acceptance (State Scope Transition Meaning Fidelity embed)
open Acceptance.SaplingLifecycle (SuffixOccurrence SuffixChain)

/-- Read the exact pre-activation inventory and creator choices. `cut` is
not a new collection of openings or an alternative seed at activation. -/
structure HistoricalOpenings {p : Primitives} (m : Meaning) (past : Branch.Path)
    (initial : Inventory) (choice : OpeningChoices p) (authority : Occurrence → InitialWitness) where
  cut : Branch.Path
  witnesses : Occurrence → InitialWitness
  creators : CreatorInventory (Selection.primitives m) p cut choice.boundary witnesses authority past initial
  valid : initial.Valid
  tracked : InventoryTracked past.state initial
  keys : ParentNullifiers past.state
  spent : ∀ x ∈ initial.spends, 0 < x.value → ∃ n ∈ initial.creations,
    OpenedConsumption (fun id => (authority id).key p) x n

/-- Use the same historical witness family already consumed by the secure
historical inventory theorem. All validity and tracking come from its proof
of that prefix, including the spends before activation. -/
def HistoricalOpenings.ofExtractedSuffix {p m base past witnesses subsequent edges initial}
    (choice : OpeningChoices p)
    (cut : CertifiedCut (Selection.primitives m) p base choice.boundary witnesses)
    (historical : ExtractedSuffix (Selection.primitives m) p (cutAuthority choice.boundary witnesses subsequent)
      base (Inventory.initial choice.boundary) past edges initial) :
    HistoricalOpenings m past initial choice (cutAuthority choice.boundary witnesses subsequent) :=
  ⟨base, witnesses, historical.creators cut,
    historical.history.valid cut.openings.valid, historical.history.tracked cut.openings.tracked,
    historical.history.parentNullifiers cut.openings.parentNullifiers,
    historical.openedSpends (by simp [OpenedSpends, Inventory.initial])⟩

structure Links {p : Primitives} (m : Meaning) (past : Branch.Path) (recent : List SuffixOccurrence)
    (choice : OpeningChoices p) (authority : Occurrence → InitialWitness)
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash} (e : SuffixOccurrence)
    (prior : Inventory) : Prop where
  readback : ∃ family, choice.Realized e family
  spends : ∀ x ∈ (choice.batch e).spends, 0 < x.value → ∃ n ∈ prior.creations,
    SpendLink m past recent choice choice.boundary historic authority e x n

/-- Only selected source statements and creator openings are supplied; prior
inventory membership and all asset equalities are derived by the spine. -/
structure SourceLinks {p : Primitives} (m : Meaning) (past : Branch.Path) (recent : List SuffixOccurrence)
    (choice : OpeningChoices p) (authority : Occurrence → InitialWitness)
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash} (e : SuffixOccurrence) : Prop where
  readback : ∃ family, choice.Realized e family
  spends : ∀ x ∈ (choice.batch e).spends, 0 < x.value → ∃ n,
    SpendLink m past recent choice choice.boundary historic authority e x n

/-- A newest-first persistent spine over the exact original checked edges.
The selections are parameters of the entire spine, including after rewind;
there is no constructor that reseeds the inventory at a modern parent. -/
inductive InventoryHistory {p : Primitives} (m : Meaning) (past : Branch.Path) (initial : Inventory)
    (choice : OpeningChoices p) (authority : Occurrence → InitialWitness) :
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash} → List SuffixOccurrence → State → Inventory → Type where
  | origin (start : HistoricalOpenings m past initial choice authority) : Fidelity m (embed past.state) →
      InventoryHistory m past initial choice authority (historic := start.creators.openingAt) [] (embed past.state) initial
  | next {historic recent q after before build c w r a trees mmr}
      (prior : InventoryHistory m past initial choice authority (historic := historic) recent q.before before)
      (step : Transition m q after build c w r a trees mmr)
      (links : Links m past recent choice authority (historic := historic) (SuffixOccurrence.ofTransition q c w r after) before) :
      InventoryHistory m past initial choice authority (historic := historic) (SuffixOccurrence.ofTransition q c w r after :: recent)
        after (before.advance (choice.batch (SuffixOccurrence.ofTransition q c w r after)))

structure InventoryFacts (p : Primitives) (m : Meaning) (state : State) (live : Inventory)
    (authority : Occurrence → InitialWitness) : Prop where
  valid : live.Valid
  tracked : Tracked state live
  fidelity : Fidelity m state
  spent : ∀ x ∈ live.spends, 0 < x.value → ∃ n ∈ live.creations,
    OpenedConsumption (fun id => (authority id).key p) x n

theorem Links.opened {p m past recent authority historic e prior} {choice : OpeningChoices p}
    (links : Links m past recent choice authority (historic := historic) e prior)
    (earlier : ∀ x ∈ prior.spends, 0 < x.value → ∃ n ∈ prior.creations,
      OpenedConsumption (fun id => (authority id).key p) x n) :
    ∀ x ∈ prior.spends ++ (choice.batch e).spends, 0 < x.value → ∃ n ∈ prior.creations,
      OpenedConsumption (fun id => (authority id).key p) x n := by
  intro x mem positive
  rcases List.mem_append.mp mem with priorUse | fresh
  · exact earlier x priorUse positive
  · obtain ⟨n, hn, link⟩ := links.spends x fresh positive
    exact ⟨n, hn, link.opened⟩

private theorem InventoryFacts.advanced {p m past recent q after before build c w r a trees mmr authority historic}
    {choice : OpeningChoices p} (prior : InventoryFacts p m q.before before authority)
    (step : Transition m q after build c w r a trees mmr)
    (links : Links m past recent choice authority (historic := historic) (SuffixOccurrence.ofTransition q c w r after) before) :
    let b := choice.batch (SuffixOccurrence.ofTransition q c w r after)
    ShieldedStep q after before b ∧ InventoryFacts p m after (before.advance b) authority := by
  intro b
  let e := SuffixOccurrence.ofTransition q c w r after
  have opened := links.opened prior.spent
  obtain ⟨family, fixed⟩ := links.readback
  have same : family.batch step (choice.originAt e) = b := by
    change Monetary.batch q.before c.prepared.block.headerId family.rows (choice.originAt e) =
      Monetary.batch q.before c.prepared.block.headerId (choice.rows e) (choice.originAt e)
    rw [OpeningChoices.realized_rows fixed]
  have exactSpends : ∀ x ∈ before.spends ++ (family.batch step (choice.originAt e)).spends,
      0 < x.value → ∃ n ∈ before.creations, OpenedConsumption (fun id => (authority id).key p) x n := by
    rw [same]
    exact opened
  have result : ShieldedStep q after before b := by
    rw [← same]
    exact OpeningFamily.installed step family prior.fidelity prior.tracked prior.valid exactSpends
  refine ⟨result, result.update.valid prior.valid, result.tracked, ?_, ?_⟩
  · obtain ⟨l, rep⟩ := prior.fidelity
    exact ⟨l.extend w.effects, step.extendsTrees l rep⟩
  · intro x member positive
    obtain ⟨n, atNote, matched⟩ := opened x member positive
    exact ⟨n, List.mem_append_left _ atNote, matched⟩

theorem InventoryHistory.facts {p m past initial authority historic recent state live} {choice : OpeningChoices p}
    (history : InventoryHistory m past initial choice authority (historic := historic) recent state live) :
    InventoryFacts p m state live authority := by
  induction history with
  | origin start fidelity => exact ⟨start.valid, Tracked.embed start.tracked start.keys, fidelity, start.spent⟩
  | next _ step links ih => exact (ih.advanced step links).2

theorem InventoryHistory.step {p m past initial authority historic recent q after before build c w r a trees mmr}
    {choice : OpeningChoices p} (prior : InventoryHistory m past initial choice authority (historic := historic) recent q.before before)
    (step : Transition m q after build c w r a trees mmr)
    (links : Links m past recent choice authority (historic := historic) (SuffixOccurrence.ofTransition q c w r after) before) :
    ShieldedStep q after before (choice.batch (SuffixOccurrence.ofTransition q c w r after)) :=
  (prior.facts.advanced step links).1

theorem InventoryHistory.chain {p m past initial authority historic recent state live} {choice : OpeningChoices p}
    (history : InventoryHistory m past initial choice authority (historic := historic) recent state live) :
    SuffixChain m (embed past.state) recent state := by
  induction history with
  | origin => exact .origin
  | next _ step _ ih => exact .next ih step

theorem InventoryHistory.agreement {p m past initial authority historic recent state live} {choice : OpeningChoices p}
    (history : InventoryHistory m past initial choice authority (historic := historic) recent state live) (pool : ShieldedPool) :
    (live.value pool : Int) - (initial.value pool : Int) =
      poolBalance pool state - poolBalance pool (embed past.state) := by
  induction history with
  | origin => simp
  | next prior accepted links ih =>
    have step := (prior.step accepted links).agreement prior.facts.valid pool
    omega

/-- Rewind peels actual paired edges and retains the very same historical
certificate, family, and authority. The installed ancestor index is the
exact parent of the oldest discarded edge. -/
def InventoryHistory.rewind {p m past initial authority historic recent state live} {choice : OpeningChoices p}
    (history : InventoryHistory m past initial choice authority (historic := historic) recent state live) (n : Nat) :
    (ancestor : State) × (inv : Inventory) × InventoryHistory m past initial choice authority (historic := historic)
      (recent.drop n) ancestor inv :=
  match n with
  | 0 => ⟨_, _, history⟩
  | n + 1 => match history with
    | .origin start fidelity => ⟨_, _, .origin start fidelity⟩
    | .next previous _ _ => previous.rewind n

theorem InventoryHistory.creation {p m past initial authority historic recent state live} {choice : OpeningChoices p}
    (history : InventoryHistory m past initial choice authority (historic := historic) recent state live) {e n}
    (belongs : e ∈ recent) (created : n ∈ (choice.batch e).creations) : n ∈ live.creations := by
  induction history with
  | origin => simp at belongs
  | next _ _ _ ih =>
    rcases List.mem_cons.mp belongs with rfl | earlier
    · exact List.mem_append_right _ created
    · exact List.mem_append_left _ (ih earlier)

theorem InventoryHistory.events {p m past initial authority historic recent state live} {choice : OpeningChoices p}
    (history : InventoryHistory m past initial choice authority (historic := historic) recent state live) {e}
    (belongs : e ∈ recent) : e.events = e.rows.map ShieldedState.events := by
  induction history with
  | origin => simp at belongs
  | next _ step _ ih =>
    rcases List.mem_cons.mp belongs with rfl | earlier
    · exact step.events
    · exact ih earlier

theorem InventoryHistory.openings {p m past initial authority historic recent state live} {choice : OpeningChoices p}
    (history : InventoryHistory m past initial choice authority (historic := historic) recent state live) {e}
    (belongs : e ∈ recent) : ∃ family, choice.Realized e family := by
  induction history with
  | origin => simp at belongs
  | next _ _ linked ih =>
    rcases List.mem_cons.mp belongs with rfl | earlier
    · exact linked.readback
    · exact ih earlier

theorem InventoryHistory.modernCreator {p m past initial authority historic recent state live} {choice : OpeningChoices p}
    (history : InventoryHistory m past initial choice authority (historic := historic) recent state live) {e n w}
    (belongs : e ∈ recent) (opened : ModernOpening choice e n w) : n ∈ live.creations := by
  obtain ⟨family, fixed⟩ := history.openings belongs
  exact history.creation belongs (opened.allocated (history.events belongs) family fixed)

def InventoryHistory.start {p m past initial authority historic recent state live} {choice : OpeningChoices p}
    (history : InventoryHistory m past initial choice authority (historic := historic) recent state live) :
    { start : HistoricalOpenings m past initial choice authority // start.creators.openingAt = historic } :=
  match history with
  | .origin start _ => ⟨start, rfl⟩
  | .next prior _ _ => prior.start

theorem InventoryHistory.initial_creations {p m past initial authority historic recent state live} {choice : OpeningChoices p}
    (history : InventoryHistory m past initial choice authority (historic := historic) recent state live) {n}
    (member : n ∈ initial.creations) : n ∈ live.creations := by
  induction history with
  | origin => exact member
  | next _ _ _ ih => exact List.mem_append_left _ ih

theorem InventoryHistory.creator_mem {p m past initial authority historic recent state live} {choice : OpeningChoices p}
    (history : InventoryHistory m past initial choice authority (historic := historic) recent state live)
    {n lane w} (creator : CreatorOpening choice past recent choice.boundary historic n lane w) :
    n ∈ live.creations := by
  cases creator with
  | initial member _ =>
    exact history.initial_creations (history.start.val.creators.initialOpening member).1
  | history linked _ =>
    exact history.initial_creations (retained_creator_mem history.start.val.creators (history.start.property.symm ▸ linked))
  | modern member opened => exact history.modernCreator member opened

/-- Turn conditioned source openings into the next installed inventory.
The caller identifies a creator by its original opening and anchor; no
premise about the creator's membership or current unspentness is needed. -/
def InventoryHistory.extend {p m past initial authority historic recent q after before build c w r a trees mmr}
    {choice : OpeningChoices p} (prior : InventoryHistory m past initial choice authority (historic := historic) recent q.before before)
    (step : Transition m q after build c w r a trees mmr)
    (source : SourceLinks m past recent choice authority (historic := historic) (.ofTransition q c w r after)) :
    InventoryHistory m past initial choice authority (historic := historic) (.ofTransition q c w r after :: recent)
      after (before.advance (choice.batch (.ofTransition q c w r after))) :=
  .next prior step ⟨source.readback, fun x mem positive => by
    obtain ⟨n, linked⟩ := source.spends x mem positive
    obtain ⟨_, _, creator⟩ := linked.creator
    exact ⟨n, prior.creator_mem creator, linked⟩⟩

end Zcash.Experimental.NU8.Monetary
