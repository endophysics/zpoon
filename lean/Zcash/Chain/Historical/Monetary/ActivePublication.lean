module

public import Zcash.Chain.Historical.Monetary.Publication
public import Zcash.Chain.Historical.Monetary.ActiveSprout

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Branch Selection
open Zcash.Validation.Historical Zcash.Validation.Historical.MixedBlockValidation
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sprout.Statement

/-- Source geometry for the exact reached edge, with the selected Script
profile. Authorization of its Sprout original proof calls is independent. -/
def SproutReplaySource (p : Interpreters) (script : ScriptLocal.Profile) (edge : Edge) : Prop :=
  SproutAcceptedSource p.sha p.blake edge.before ⟨edge.source.raw, 0, edge.source.raw.size⟩
    edge.source.receivedAt edge.result ∧ script.check edge.result.receipts = true

theorem sproutHistory_of_suffix {p script common fresh tip}
    (prior : SproutHistory p script common) (suffix : Suffix common fresh tip)
    (seen : ∀ e ∈ fresh, SproutReplaySource p script e) : SproutHistory p script tip := by
  induction suffix with
  | here => exact prior
  | next _ ih =>
    have installed := seen _ (List.mem_append_right _ List.mem_cons_self)
    exact .step (ih fun edge mem => seen edge (List.mem_append_left _ mem)) installed.1 installed.2

/-- A proof call whose ordinal is outside the actual retained prefix belongs
in the fresh replay, including when a sibling repeats its raw input bytes. -/
theorem SproutProofAt.fresh {blake common fresh tip i j} (suffix : Suffix common fresh tip)
    (call : SproutProofAt blake tip i j) (afterCut : common.records.reverse.length ≤ i) : call.edge ∈ fresh := by
  have found := call.edgeAt
  rw [suffix.sproutChronology, List.getElem?_append_right afterCut] at found
  exact List.mem_of_getElem? found

/-- Membership scoped to the returned ticket is membership in its actual
replacement. The ticket fixes the ancestor count, and the returned records
fix the suffix once the rewind succeeds. -/
theorem ReplayScope.on_suffix {book key result edge tip common fresh}
    (member : ReplayScope book key result edge) (owned : key = ticket book tip)
    (rewound : rewind book.current.generation book.current.active (handles book tip) = .ok common)
    (suffix : Suffix common fresh result.book.current.active) : edge ∈ fresh := by
  obtain ⟨other, base, replacement, same, otherRewind, otherSuffix, mem⟩ := member
  have ancestor := congrArg Ticket.ancestor (same.symm.trans owned)
  change cut book.current.active other.path = cut book.current.active tip.path at ancestor
  have handlesEq : handles book other = handles book tip := by simp only [handles, ancestor]
  rw [handlesEq] at otherRewind
  have baseEq : base = common := Except.ok.inj (otherRewind.symm.trans rewound)
  subst base
  have freshEq := List.append_cancel_left (otherSuffix.sproutChronology.symm.trans suffix.sproutChronology)
  exact freshEq ▸ mem

/-- The selected witness at a strictly retained ordinal carries its exact
row and assignment, not just an equal value or commitment. -/
structure KeepsSproutAssignments {p script native circuit sha512 previous target common removed fresh}
    (incumbent : SproutInventoryContext p script native circuit sha512 previous)
    (next : SproutInventoryContext p script native circuit sha512 target)
    (old : Suffix common removed previous) (new : Suffix common fresh target) : Prop where
  start : next.start = incumbent.start
  same : ∀ i j (inScope : incumbent.start ≤ i) (original : SproutOriginalAt common i j),
      let prev := incumbent.assignments i j inScope (old.sproutOriginalInTip original)
      let kept := next.assignments i j (start.symm ▸ inScope) (new.sproutOriginalInTip original)
      kept.call.row = prev.call.row ∧ kept.assignment = prev.assignment ∧ kept.witness = prev.witness

/-- Choose only genuinely fresh proof calls. The provider of meanings gets
this occurrence's exact call, not the public certificate being proved. -/
noncomputable def sproutLifecycle_of_suffix {p script native circuit sha512 previous target common removed fresh}
    (incumbent : SproutInventoryContext p script native circuit sha512 previous)
    (old : Suffix common removed previous) (new : Suffix common fresh target)
    (history : SproutHistory p script common)
    (seen : ∀ e ∈ fresh, SproutReplaySource p script e)
    (meaning : ∀ {i j} (call : SproutProofAt p.blake target i j), call.edge ∈ fresh →
      ∃ choice : SproutAssignment native circuit sha512 p.blake target i j, choice.call = call) :
    SproutInventoryContext p script native circuit sha512 target :=
  let built := sproutHistory_of_suffix history new seen
  let selectFresh := fun i j (later : common.records.reverse.length ≤ i) (original : SproutOriginalAt target i j) =>
    let call := Classical.choice (built.proofAt original)
    Classical.choose (meaning call (SproutProofAt.fresh new call later))
  ⟨incumbent.start, built, (incumbent.assignments.restrict old).extend new selectFresh⟩

theorem sproutLifecycle_keeps {p script native circuit sha512 previous target common removed fresh}
    (incumbent : SproutInventoryContext p script native circuit sha512 previous)
    (old : Suffix common removed previous) (new : Suffix common fresh target)
    (history : SproutHistory p script common)
    (seen : ∀ e ∈ fresh, SproutReplaySource p script e)
    (meaning : ∀ {i j} (call : SproutProofAt p.blake target i j), call.edge ∈ fresh →
      ∃ choice : SproutAssignment native circuit sha512 p.blake target i j, choice.call = call) :
    KeepsSproutAssignments incumbent (sproutLifecycle_of_suffix incumbent old new history seen meaning) old new :=
  ⟨rfl, fun _ _ inScope original => (incumbent.assignments.restrict old).extend_retained new _ inScope original⟩

theorem sproutLifecycle_freshCall {p script native circuit sha512 previous target common removed fresh}
    (incumbent : SproutInventoryContext p script native circuit sha512 previous)
    (old : Suffix common removed previous) (new : Suffix common fresh target)
    (history : SproutHistory p script common)
    (seen : ∀ e ∈ fresh, SproutReplaySource p script e)
    (meaning : ∀ {i j} (call : SproutProofAt p.blake target i j), call.edge ∈ fresh →
      ∃ choice : SproutAssignment native circuit sha512 p.blake target i j, choice.call = call)
    {i j} (later : common.records.reverse.length ≤ i) (inScope : incumbent.start ≤ i)
    (original : SproutOriginalAt target i j) :
    let ctx := sproutLifecycle_of_suffix incumbent old new history seen meaning
    (ctx.assignments i j inScope original).call = Classical.choice (ctx.history.proofAt original) := by
  simp only [sproutLifecycle_of_suffix, SproutAssignmentsFrom.extend, dite_eq_right (Nat.not_lt_of_ge later)]
  let call := Classical.choice ((sproutHistory_of_suffix history new seen).proofAt original)
  exact Classical.choose_spec (meaning call (SproutProofAt.fresh new call later))

/-- Neither the worker nor this source refinement receives ghost holdings.
The exact accepted-source geometry and the conditional meanings of its
original proof sites determine one fresh selection. -/
structure SproutReplayRoute (p : Interpreters) (script : ScriptLocal.Profile)
    (native : HistoricalPrimitives) (circuit : JoinSplitPlan.CircuitModel) (sha512 : Ed25519.Sha512)
    (book : Book) (key : Ticket) (result : Result) : Prop where
  seen : ∀ e, ReplayScope book key result e → SproutReplaySource p script e
  meaning : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
    SproutReplaySource p script call.edge → ReplayScope book key result call.edge →
    ∃ choice : SproutAssignment native circuit sha512 p.blake result.book.current.active i j, choice.call = call

/-- The actual replay cut and both source suffixes, not a cut picked by the
accounting caller. Its source witness also scopes every fresh observation. -/
structure SproutReplayCut (book : Book) (key : Ticket) (result : Result)
    (common : Path) (discarded fresh : List Edge) : Prop where
  rewound : ∃ tip, key = ticket book tip ∧
    rewind book.current.generation book.current.active (handles book tip) = .ok common
  old : Suffix common discarded book.current.active
  new : Suffix common fresh result.book.current.active

theorem SproutReplayCut.scope {book key result common discarded fresh}
    (cut : SproutReplayCut book key result common discarded fresh) {edge} (member : edge ∈ fresh) :
    ReplayScope book key result edge := by
  obtain ⟨tip, owned, rewound⟩ := cut.rewound
  exact ⟨tip, common, fresh, owned, rewound, cut.new, member⟩

theorem SproutReplayCut.history {p script book key result common discarded fresh}
    (cut : SproutReplayCut book key result common discarded fresh)
    (old : SproutHistory p script book.current.active) : SproutHistory p script common := by
  obtain ⟨_, _, rewound⟩ := cut.rewound
  exact (old.rewind rewound).1

noncomputable def SproutReplayCut.lifecycle {p script native circuit sha512 book key result common discarded fresh}
    (cut : SproutReplayCut book key result common discarded fresh)
    (incumbent : SproutInventoryContext p script native circuit sha512 book.current.active)
    (route : SproutReplayRoute p script native circuit sha512 book key result) :
    SproutInventoryContext p script native circuit sha512 result.book.current.active :=
  sproutLifecycle_of_suffix incumbent cut.old cut.new (cut.history incumbent.history)
    (fun e mem => route.seen e (cut.scope mem))
    (fun call mem => let scope := cut.scope mem; route.meaning call (route.seen call.edge scope) scope)

theorem SproutReplayCut.keeps {p script native circuit sha512 book key result common discarded fresh}
    (cut : SproutReplayCut book key result common discarded fresh)
    (incumbent : SproutInventoryContext p script native circuit sha512 book.current.active)
    (route : SproutReplayRoute p script native circuit sha512 book key result) :
    KeepsSproutAssignments incumbent (cut.lifecycle incumbent route) cut.old cut.new :=
  sproutLifecycle_keeps incumbent cut.old cut.new (cut.history incumbent.history)
    (fun e mem => route.seen e (cut.scope mem))
    (fun call mem => let scope := cut.scope mem; route.meaning call (route.seen call.edge scope) scope)

/-- Only per-occurrence primitive exclusions and live pre-edge coverage
are supplied: the trace, retained prefix, and fresh assignments are fixed
before these hypotheses are used. -/
def ReplaySproutSecurity {p script native circuit sha512 book key result}
    (old : SproutInventoryContext p script native circuit sha512 book.current.active)
    (route : SproutReplayRoute p script native circuit sha512 book key result)
    (base : Path) (initial : SproutInventory) : Prop :=
  ∀ {common discarded fresh} (replay : SproutReplayCut book key result common discarded fresh)
    {parent before issued source accepted rest}
    (prior : SproutInventory.History (replay.lifecycle old route) base initial parent before)
    (remaining : Suffix ⟨accepted.after, ⟨issued, source, parent.state, accepted⟩ :: parent.records⟩
      rest result.book.current.active),
    (⟨issued, source, parent.state, accepted⟩ : Edge) ∈ fresh →
    (⟨issued, source, parent.state, accepted⟩ : Edge).sproutSites ≠ [] →
    SproutInventory.EdgeSecurity (replay.lifecycle old route) ⟨remaining.sproutLastAt, prior.inScope⟩ before

private theorem sproutSecurity_empty {p script native circuit sha512 path i edge initial}
    {ctx : SproutInventoryContext p script native circuit sha512 path} {atEdge : ctx.EdgeAt i edge}
    (empty : edge.sproutSites = []) : SproutInventory.EdgeSecurity ctx atEdge initial := by
  constructor
  · intro j site atRow
    simp [empty] at atRow
  · intro j site atRow
    simp [empty] at atRow
  · intro j k site producer atRow
    simp [empty] at atRow
  · intro j site tag atRow
    simp [empty] at atRow

/-- Proof-only result for the returned path. Both inventories are exposed
at the exact rewind point, and the selected fresh source trace belongs to
the actual publication. No witness is put in the worker's result. -/
def PublishedOpened {p primitives base notes witnesses subsequent script native circuit sha512}
    {book : Book} {priorEdges priorInventory initialSprout incumbentSprout}
    (key : Ticket) (result : Result)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory)
    {incumbentContext : SproutInventoryContext p script native circuit sha512 book.current.active}
    (_ : SproutInventory.History incumbentContext base initialSprout book.current.active incumbentSprout)
    (route : SproutReplayRoute p script native circuit sha512 book key result)
    (priorAuthorized authorized : ∀ {e}, SelectedFamily p primitives e → Prop) : Prop :=
  ∃ tip common prior removed fresh atCut live atCutSprout liveSprout,
    ∃ (kept : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
          base (Inventory.initial notes) common prior atCut)
      (next : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
          base (Inventory.initial notes) result.book.current.active (prior ++ fresh) live)
      (replay : SproutReplayCut book key result common removed fresh)
      (ctx : SproutInventoryContext p script native circuit sha512 result.book.current.active),
      key = ticket book tip ∧ Greatest book.tips book.limits book.current.active tip ∧
      Matches result.book.current.active tip.path ∧
      rewind book.current.generation book.current.active (handles book tip) = .ok common ∧
      priorEdges = prior ++ removed ∧ fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
      kept.trace = incumbent.trace.take prior.length ∧ next.trace.take prior.length = kept.trace ∧
      (∀ block ∈ next.trace.drop prior.length, authorized block.selected) ∧
      (∀ block ∈ next.trace, priorAuthorized block.selected) ∧
      ctx = replay.lifecycle incumbentContext route ∧
      KeepsSproutAssignments incumbentContext ctx replay.old replay.new ∧
      SproutInventory.History incumbentContext base initialSprout common atCutSprout ∧
      SproutInventory.History ctx base initialSprout common atCutSprout ∧
      OpenedHistory ctx base (Inventory.initial notes) initialSprout (prior ++ fresh) live liveSprout ∧
      FrozenSproutBoundary result.book.current.active.state liveSprout
        (SproutInventory.discrepancy base.state initialSprout) ∧
      openedAssetValue result.book.current.active.state live liveSprout +
        skippedValue (prior ++ fresh) + permittedLoss (prior ++ fresh) =
        openedAssetValue base.state (Inventory.initial notes) initialSprout +
          scheduledIssuance base.state result.book.current.active.state +
          seedCredit base.state result.book.current.active.state

/-- Compose with the existing neutral monetary publication without
re-running the checker, settling a second branch, or looking up old notes
in the discarded suffix. -/
theorem Published.opened {p primitives base notes witnesses subsequent script native circuit sha512}
    {book : Book} {key result priorEdges priorInventory initialSprout incumbentSprout}
    {incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory}
    {incumbentContext : SproutInventoryContext p script native circuit sha512 book.current.active}
    {priorAuthorized authorized : ∀ {e}, SelectedFamily p primitives e → Prop}
    (published : Published key result incumbent priorAuthorized authorized)
    (cut : CertifiedCut p primitives base notes witnesses)
    (old : SproutInventory.History incumbentContext base initialSprout book.current.active incumbentSprout)
    (route : SproutReplayRoute p script native circuit sha512 book key result)
    (security : ReplaySproutSecurity incumbentContext route base initialSprout) :
    PublishedOpened key result incumbent old route priorAuthorized authorized := by
  obtain ⟨tip, common, prior, atCut, removed, fresh, live, kept, next, owned, best, compared, rewound,
    discarded, order, _, suffix, sources, fixed, retained, opens, authorizedNext, _, _⟩ := published
  let replay : SproutReplayCut book key result common removed fresh := ⟨⟨tip, owned, rewound⟩, discarded, suffix⟩
  let ctx := replay.lifecycle incumbentContext route
  have keeps := replay.keeps incumbentContext route
  have inDomain : base.records.reverse.length ≤ common.records.reverse.length := by
    have length := kept.history.suffix.sproutLength
    omega
  obtain ⟨atCutSprout, oldPrefix⟩ := old.at_prefix discarded inDomain
  have newPrefix : SproutInventory.History ctx base initialSprout common atCutSprout :=
    oldPrefix.onPrefix ctx discarded suffix keeps.start (fun {i j} inScope original =>
      let kept := keeps.same i j inScope original
      ⟨kept.1.symm, kept.2.2.symm⟩)
  obtain ⟨liveSprout, nextSprout⟩ := newPrefix.extend suffix .here (by
    intro parent current issued source accepted rest previous remaining member
    by_cases empty : (⟨issued, source, parent.state, accepted⟩ : Edge).sproutSites = []
    · exact sproutSecurity_empty empty
    · exact security replay previous remaining member empty)
  let accounting : OpenedHistory ctx base (Inventory.initial notes) initialSprout (prior ++ fresh) live liveSprout :=
    ⟨next.history, nextSprout⟩
  exact ⟨tip, common, prior, removed, fresh, atCut, live, atCutSprout, liveSprout, kept, next, replay, ctx,
    owned, best, compared, rewound, order, sources, fixed, retained, opens, authorizedNext, rfl, keeps, oldPrefix, newPrefix,
    accounting, nextSprout.frozenBoundary, accounting.conservation cut.openings.valid⟩
end Zcash.Chain.Historical.Monetary
