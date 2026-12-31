module

public import Zcash.Chain.Historical.Monetary.History
public import Zcash.Chain.Historical.Monetary.OpeningMatch
public import Zcash.Chain.Historical.Monetary.AuthorizedFamily
public import Zcash.Chain.Historical.SelectionProofs

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Branch
open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Orchard.Statement (Primitives AuxiliaryInputs)

/-- Keep the source authorization evidence indexed by the very same
ordered opening family used for accounting. Different routes can supply
different original-site predicates, without choosing new accounting rows. -/
structure SelectedFamily (p : Interpreters) (primitives : Primitives) (edge : Edge) where
  SaplingSite : Nat → Transaction → SaplingAuthorization.Witnesses → Prop
  ActionSite : ActionAuthorization.Pool → Nat → ActionAuthorization.Occurrence →
    ActionAuthorization.Plan → List AuxiliaryInputs → Prop
  authorized : AuthorizedFamily edge Pallas.group primitives p.blake SaplingSite ActionSite

/-- An actual installed edge, its one ordered opening family, and the origins
read from that family. These are retained unchanged on rewind. -/
structure OpenedBlock (p : Interpreters) (primitives : Primitives) where
  edge : Edge
  selected : SelectedFamily p primitives edge
  origins : ShieldedPool → Hash32 → Option Occurrence

def OpenedBlock.family {p primitives} (block : OpenedBlock p primitives) :
    BlockOpenings block.edge Pallas.group primitives p.blake :=
  block.selected.authorized.openings

def OpenedBlock.batch {p primitives} (block : OpenedBlock p primitives) : Batch :=
  openedBatch block.edge block.family.rows block.origins

/-- Prior consumptions use the same selected nullifier authority as fresh ones. -/
def OpenedSpends (primitives : Primitives) (authority : Occurrence → InitialWitness)
    (inventory : Inventory) : Prop :=
  ∀ s ∈ inventory.spends, 0 < s.value →
    ∃ n ∈ inventory.creations, OpenedConsumption (fun id => (authority id).key primitives) s n

/-- Before-cut authority is fixed by the certified initial opening, not
chosen a second time when the claimant supplies a suffix. -/
def cutAuthority (notes : List Note) (initial subsequent : Occurrence → InitialWitness)
    (id : Occurrence) : InitialWitness :=
  if id ∈ notes.map Note.occurrence then initial id else subsequent id

/-- The lookup is an index, not an independent claim. Only the exact earlier
families can populate it, one original block slot at a time. -/
inductive ExtractedPrefix (p : Interpreters) (primitives : Primitives)
    (authority : Occurrence → InitialWitness) (base : Path) (initial : Inventory) :
    Path → List Edge → Inventory → OpeningLookup primitives p.blake → Type where
  | here : ExtractedPrefix p primitives authority base initial base [] initial (fun _ => none)
  | next {parent earlier current lookup issued source result}
      (prior : ExtractedPrefix p primitives authority base initial parent earlier current lookup)
      (family : SelectedFamily p primitives ⟨issued, source, parent.state, result⟩)
      (origins : ShieldedPool → Hash32 → Option Occurrence)
      (original : MixedBlockProjection.Source p.sha p.blake ⟨source.raw, 0, source.raw.size⟩
        result.commitments.projection)
      (counts : ∀ pool : ShieldedPool, pool.leafCount parent.state = (pool.commitments (occurrences parent)).length)
      (accepted : CutAncestry p ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩)
      (step : Step ⟨issued, source, parent.state, result⟩ current
        (openedBatch ⟨issued, source, parent.state, result⟩ family.authorized.openings.rows origins))
      (opened : ∀ s ∈ (openedBatch ⟨issued, source, parent.state, result⟩ family.authorized.openings.rows origins).spends,
        0 < s.value → ∃ n ∈ current.creations,
          SelectedConsumption lookup base initial.creations family.authorized.openings parent authority s n) :
      ExtractedPrefix p primitives authority base initial
        ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩
        (earlier ++ [⟨issued, source, parent.state, result⟩])
        (current.advance (openedBatch ⟨issued, source, parent.state, result⟩ family.authorized.openings.rows origins))
        (lookup.push parent.records.length family.authorized.openings)

/-- Selected source history. Each edge has one exact opening family and
each positive consumption refers to the lookup of that edge's own prefix.
In particular, rewinding cannot reassign either creators or spends. -/
structure ExtractedSuffix (p : Interpreters) (primitives : Primitives)
    (authority : Occurrence → InitialWitness) (base : Path) (initial : Inventory)
    (tip : Path) (edges : List Edge) (live : Inventory) where
  openingAt : OpeningLookup primitives p.blake
  certified : ExtractedPrefix p primitives authority base initial tip edges live openingAt

def ExtractedSuffix.here {p primitives authority base initial} :
    ExtractedSuffix p primitives authority base initial base [] initial :=
  ⟨fun _ => none, .here⟩

def ExtractedSuffix.next {p primitives authority base initial parent earlier current issued source result}
    (prior : ExtractedSuffix p primitives authority base initial parent earlier current)
    (family : SelectedFamily p primitives ⟨issued, source, parent.state, result⟩)
    (origins : ShieldedPool → Hash32 → Option Occurrence)
    (original : MixedBlockProjection.Source p.sha p.blake ⟨source.raw, 0, source.raw.size⟩
      result.commitments.projection)
    (counts : ∀ pool : ShieldedPool, pool.leafCount parent.state = (pool.commitments (occurrences parent)).length)
    (accepted : CutAncestry p ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩)
    (step : Step ⟨issued, source, parent.state, result⟩ current
      (openedBatch ⟨issued, source, parent.state, result⟩ family.authorized.openings.rows origins))
    (opened : ∀ s ∈ (openedBatch ⟨issued, source, parent.state, result⟩ family.authorized.openings.rows origins).spends,
      0 < s.value → ∃ n ∈ current.creations,
        SelectedConsumption prior.openingAt base initial.creations family.authorized.openings parent authority s n) :
    ExtractedSuffix p primitives authority base initial
      ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩
      (earlier ++ [⟨issued, source, parent.state, result⟩])
      (current.advance (openedBatch ⟨issued, source, parent.state, result⟩ family.authorized.openings.rows origins)) :=
  ⟨_, .next prior.certified family origins original counts accepted step opened⟩

def ExtractedPrefix.trace {p primitives authority base initial tip edges live lookup}
    (selected : ExtractedPrefix p primitives authority base initial tip edges live lookup) :
    List (OpenedBlock p primitives) :=
  match selected with
  | .here => []
  | .next prior family origins _ _ _ _ _ => prior.trace ++ [⟨_, family, origins⟩]

def ExtractedSuffix.trace {p primitives authority base initial tip edges live}
    (selected : ExtractedSuffix p primitives authority base initial tip edges live) :
    List (OpenedBlock p primitives) :=
  selected.certified.trace

theorem ExtractedSuffix.history {p primitives authority base initial tip edges live}
    (selected : ExtractedSuffix p primitives authority base initial tip edges live) :
    History base initial tip edges live := by
  rcases selected with ⟨lookup, selected⟩
  induction selected with
  | here => exact .here
  | next _ _ _ _ _ _ step _ ih => exact .next ih step

theorem ExtractedSuffix.ancestry {p primitives authority base initial tip edges live}
    (selected : ExtractedSuffix p primitives authority base initial tip edges live)
    (baseAccepted : CutAncestry p base) : CutAncestry p tip := by
  rcases selected with ⟨lookup, selected⟩
  cases selected with
  | here => exact baseAccepted
  | next _ _ _ _ _ accepted _ _ => exact accepted

theorem ExtractedSuffix.openedSpends {p primitives authority base initial tip edges live}
    (selected : ExtractedSuffix p primitives authority base initial tip edges live)
    (prior : OpenedSpends primitives authority initial) : OpenedSpends primitives authority live := by
  rcases selected with ⟨lookup, selected⟩
  induction selected with
  | here => exact prior
  | next _ _ _ _ _ _ _ opened ih =>
    intro s member positive
    rcases List.mem_append.mp member with earlier | current
    · obtain ⟨note, creator, interpreted⟩ := ih s earlier positive
      exact ⟨note, List.mem_append_left _ creator, interpreted⟩
    · obtain ⟨note, creator, linked⟩ := opened s current positive
      exact ⟨note, List.mem_append_left _ creator, linked.opened⟩

private theorem ExtractedPrefix.trace_edges {p primitives authority base initial tip edges live lookup}
    (selected : ExtractedPrefix p primitives authority base initial tip edges live lookup) :
    selected.trace.map OpenedBlock.edge = edges := by
  induction selected with
  | here => rfl
  | next _ _ _ _ _ _ _ _ ih => simp only [trace, List.map_append, List.map_cons, List.map_nil, ih]

theorem ExtractedSuffix.trace_edges {p primitives authority base initial tip edges live}
    (selected : ExtractedSuffix p primitives authority base initial tip edges live) :
    selected.trace.map OpenedBlock.edge = edges :=
  selected.certified.trace_edges

theorem ExtractedSuffix.trace_inventory {p primitives authority base initial tip edges live}
    (selected : ExtractedSuffix p primitives authority base initial tip edges live) :
    selected.trace.foldl (fun inv step => inv.advance step.batch) initial = live := by
  unfold trace
  rcases selected with ⟨lookup, selected⟩
  induction selected with
  | here => rfl
  | next _ _ _ _ _ _ _ _ ih =>
    simp only [ExtractedPrefix.trace, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    rfl

private theorem ExtractedPrefix.recordCount {p primitives authority base initial tip edges live lookup}
    (selected : ExtractedPrefix p primitives authority base initial tip edges live lookup) :
    tip.records.length = base.records.length + selected.trace.length := by
  induction selected with
  | here => simp [trace]
  | next _ _ _ _ _ _ _ _ ih => simp [trace, ih, Nat.add_assoc]

/-- At every original index the retained lookup reads precisely the
corresponding selected family, never an opening from before the cut. -/
theorem ExtractedSuffix.openingAt_trace {p primitives authority base initial tip edges live}
    (selected : ExtractedSuffix p primitives authority base initial tip edges live) (i : Nat) :
    selected.openingAt i = if base.records.length ≤ i then
      (selected.trace[i - base.records.length]?).map (fun b => ⟨b.edge, b.family⟩)
      else none := by
  rcases selected with ⟨lookup, selected⟩
  unfold trace
  induction selected with
  | here => simp [ExtractedPrefix.trace]
  | @next parent earlier current lookup issued source result prior family origins _ _ _ _ _ ih =>
    change lookup.push parent.records.length family.authorized.openings i = _
    change lookup i = _ at ih
    have count := prior.recordCount
    by_cases earlier : i < parent.records.length
    · rw [OpeningLookup.push, ite_eq_right (Nat.ne_of_lt earlier), ih]
      by_cases afterCut : base.records.length ≤ i
      · have idx : i - base.records.length < prior.trace.length := by omega
        simp [ExtractedPrefix.trace, afterCut, List.getElem?_append_left idx]
      · simp [afterCut]
    · have afterCut : base.records.length ≤ i := by omega
      have idx : prior.trace.length ≤ i - base.records.length := by omega
      simp only [ExtractedPrefix.trace, ite_eq_left afterCut, List.getElem?_append_right idx, OpeningLookup.push]
      by_cases last : i = parent.records.length
      · simp [last, count, OpenedBlock.family]
      · have after : 1 ≤ i - base.records.length - prior.trace.length := by omega
        have noEarlier : prior.trace[i - base.records.length]? = none := List.getElem?_eq_none idx
        rw [ite_eq_right last, ih, ite_eq_left afterCut]
        simp only [noEarlier, Option.map_none]
        rw [List.getElem?_eq_none] <;> first | rfl | exact after

/-- Recover any retained positive spend together with the actual earlier
trace used for its creator lookup. The later blocks are not searched. -/
theorem ExtractedSuffix.selectedSpends {p primitives authority base initial tip edges live}
    (selected : ExtractedSuffix p primitives authority base initial tip edges live)
    {s : Spend} (member : s ∈ live.spends) (positive : 0 < s.value) :
    s ∈ initial.spends ∨ ∃ parent earlier current,
      ∃ (prior : ExtractedSuffix p primitives authority base initial parent earlier current)
        (block : OpenedBlock p primitives) (later : List (OpenedBlock p primitives)) (n : Note),
        selected.trace = prior.trace ++ block :: later ∧ s ∈ block.batch.spends ∧ n ∈ current.creations ∧
        SelectedConsumption prior.openingAt base initial.creations block.family parent authority s n := by
  rcases selected with ⟨lookup, selected⟩
  unfold trace
  induction selected with
  | here => exact .inl member
  | @next parent earlier current lookup issued source result prior family origins _ _ _ _ opened ih =>
    let block : OpenedBlock p primitives := ⟨_, family, origins⟩
    rcases List.mem_append.mp member with older | new
    · rcases ih older with old | ⟨parent, earlier, current, retained, hit, later, n, trace, row, creator, linked⟩
      · exact .inl old
      · refine .inr ⟨parent, earlier, current, retained, hit, later ++ [block], n, ?_, row, creator, linked⟩
        rw [ExtractedPrefix.trace, trace, List.append_assoc, List.cons_append]
    · obtain ⟨n, creator, linked⟩ := opened s new positive
      exact .inr ⟨parent, earlier, current, ⟨lookup, prior⟩, block, [], n, rfl, new, creator, linked⟩

/-- Pull back the incumbent's actual source selection along the successful
journal rewind. The returned trace is the original trace with the same
opening families; no different history split is quantified over. -/
theorem ExtractedSuffix.restrict {p primitives authority base initial tip edges live generation handles common}
    (selected : ExtractedSuffix p primitives authority base initial tip edges live)
    (withinCut : handles.length ≤ edges.length)
    (rewound : rewind generation tip handles = .ok common) :
    ∃ prior atCut removed, ∃ kept : ExtractedSuffix p primitives authority base initial common prior atCut,
      Suffix common removed tip ∧ edges = prior ++ removed ∧ removed.length = handles.length ∧
      kept.trace = selected.trace.take prior.length := by
  induction handles generalizing tip edges live with
  | nil =>
    have eq : tip = common := Except.ok.inj rewound
    subst common
    have length := congrArg List.length selected.trace_edges
    exact ⟨edges, live, [], selected, .here, by simp, rfl,
      by simp only [List.length_map] at length; rw [← length, List.take_length]⟩
  | cons handle rest ih =>
    rcases selected with ⟨lookup, selected⟩
    cases selected with
    | here => simp at withinCut
    | @next parent earlier inv lookup issued source result prior family origins original counts accepted step opened =>
      let before : ExtractedSuffix p primitives authority base initial parent earlier inv := ⟨lookup, prior⟩
      let e : Edge := ⟨issued, source, parent.state, result⟩
      by_cases good : applicable generation result.after e handle = true
      · have tail : rewind generation parent rest = .ok common := by
          simpa only [rewind, Zcash.Chain.Retained.rewind, undo, restore, e, good, ↓reduceIte] using rewound
        have inside : rest.length ≤ earlier.length := by simpa using withinCut
        obtain ⟨keptEdges, retained, removed, kept, gone, order, count, trace⟩ := ih before inside tail
        have length := congrArg List.length before.trace_edges
        simp only [List.length_map] at length
        have le : keptEdges.length ≤ prior.trace.length := by
          change keptEdges.length ≤ before.trace.length
          rw [length, order]; simp
        refine ⟨keptEdges, retained, removed ++ [e], kept, .next gone, ?_, by simp [count], ?_⟩
        · simp only [e, order, List.append_assoc]
        · simpa only [ExtractedSuffix.trace, ExtractedPrefix.trace, List.take_append_of_le_length le] using trace
      · simp [rewind, Zcash.Chain.Retained.rewind, undo, e, good] at rewound

-- Moving a zero creation across an empty block preserves all pool deltas
-- and the final inventory, but not the selected inventory at the rewind.
example {p primitives authority base initial tip live generation handle common note}
    {first second : OpenedBlock p primitives}
    (source : ExtractedSuffix p primitives authority base initial tip [first.edge, second.edge] live)
    (trace : source.trace = [first, second]) (zero : note.value = 0)
    (output : first.batch = ⟨[], [note]⟩) (empty : second.batch = ⟨[], []⟩)
    (rewound : rewind generation tip [handle] = .ok common) :
    (∀ pool, first.batch.delta pool = second.batch.delta pool) ∧
    (initial.advance second.batch).advance first.batch = live ∧
    ∃ atCut, ∃ kept : ExtractedSuffix p primitives authority base initial common [first.edge] atCut,
      kept.trace = [first] ∧ atCut.creations ≠ (initial.advance second.batch).creations := by
  refine ⟨?_, ?_, ?_⟩
  · intro pool
    simp [output, empty, Batch.delta, Note.amount, zero]
  · have folded := source.trace_inventory
    simpa [trace, output, empty, Inventory.advance] using folded
  · obtain ⟨prior, atCut, removed, kept, _, order, count, fixed⟩ := source.restrict (by simp) rewound
    have len : prior.length = 1 := by
      have sum := congrArg List.length order
      simp only [List.length_append, List.length_cons, List.length_nil] at count sum
      omega
    have before : kept.trace = [first] := by simp [fixed, trace, len]
    have edges : prior = [first.edge] := by simpa [before] using kept.trace_edges.symm
    subst prior
    refine ⟨atCut, kept, before, ?_⟩
    have inventory := kept.trace_inventory
    rw [before] at inventory
    simp only [List.foldl_cons, List.foldl_nil] at inventory
    rw [← inventory, output, empty]
    intro same
    have sizes := congrArg List.length same
    simp [Inventory.advance] at sizes

-- Rewinding an unrelated tail preserves the positive spend and still
-- resolves it to the selected creator, not an authority-only opening.
example {p primitives authority base tip live generation handle common s}
    {creator spender discarded : OpenedBlock p primitives}
    (source : ExtractedSuffix p primitives authority base (Inventory.initial []) tip
      [creator.edge, spender.edge, discarded.edge] live)
    (trace : source.trace = [creator, spender, discarded])
    (row : s ∈ spender.batch.spends) (positive : 0 < s.value) (notEarlier : s ∉ creator.batch.spends)
    (rewound : rewind generation tip [handle] = .ok common) :
    ∃ atCut, ∃ kept : ExtractedSuffix p primitives authority base (Inventory.initial []) common
        [creator.edge, spender.edge] atCut,
      kept.trace = [creator, spender] ∧ s ∈ atCut.spends ∧
      ∃ n, s.origin = some n.occurrence ∧
        SelectedCreation (OpeningLookup.push (fun _ => none) base.records.length creator.family)
          n (authority n.occurrence) := by
  obtain ⟨edges, atCut, removed, kept, _, order, count, fixed⟩ := source.restrict (by simp) rewound
  have len : edges.length = 2 := by
    have sum := congrArg List.length order
    simp only [List.length_append, List.length_cons, List.length_nil] at count sum
    omega
  have before : kept.trace = [creator, spender] := by simp [fixed, trace, len]
  have edgesEq : edges = [creator.edge, spender.edge] := by simpa [before] using kept.trace_edges.symm
  subst edges
  have member : s ∈ atCut.spends := by
    rw [← kept.trace_inventory, before]
    simpa [Inventory.initial, Inventory.advance] using Or.inr (a := s ∈ creator.batch.spends) row
  refine ⟨atCut, kept, before, member, ?_⟩
  rcases kept.selectedSpends member positive with old | ⟨_, _, _, earlier, block, later, n, split, hit, _, linked⟩
  · simp [Inventory.initial] at old
  · cases h : earlier.trace with
    | nil =>
      rw [before, h, List.nil_append] at split
      exact False.elim (notEarlier ((List.cons.inj split).1.symm ▸ hit))
    | cons first rest =>
      rw [before, h, List.cons_append] at split
      obtain ⟨same, tail⟩ := List.cons.inj split
      have empty : rest = [] := List.length_eq_zero_iff.mp (by
        have sizes := congrArg List.length tail
        simp at sizes
        omega)
      have chosen : earlier.trace = [creator] := by simp [h, empty, ← same]
      have exactLookup : earlier.openingAt =
          OpeningLookup.push (fun _ => none) base.records.length creator.family := by
        funext i
        rw [earlier.openingAt_trace, chosen, OpeningLookup.push]
        by_cases last : i = base.records.length
        · simp [last]
        · by_cases afterCut : base.records.length ≤ i
          · have absent : [creator][i - base.records.length]? = none :=
              List.getElem?_eq_none (by simp; omega)
            simp [last, afterCut, absent]
          · simp [last, afterCut]
      have picked := linked.creation.resolve_left (by simp [Inventory.initial])
      exact ⟨n, linked.opened.matched.1, exactLookup ▸ picked⟩

/-- The actual journal's successful rewind within the secure suffix exposes
an exact prefix of that suffix and its own inventory. Neither the old branch's
outputs nor its claim losses leak into the common inventory. -/
theorem History.restrict {base initial tip edges live generation handles common}
    (history : History base initial tip edges live)
    (withinCut : handles.length ≤ edges.length)
    (rewound : rewind generation tip handles = .ok common) :
    ∃ prior atCut removed, History base initial common prior atCut ∧
      History common atCut tip removed live ∧ edges = prior ++ removed ∧ removed.length = handles.length := by
  induction handles generalizing tip edges live with
  | nil =>
    have eq : tip = common := Except.ok.inj rewound
    subst common
    exact ⟨edges, live, [], history, .here, by simp, rfl⟩
  | cons handle rest ih =>
    cases history with
    | here => simp at withinCut
    | @next parent earlier inv issued source result batch prior accepted =>
      let e : Edge := ⟨issued, source, parent.state, result⟩
      by_cases good : applicable generation result.after e handle = true
      · have tail : rewind generation parent rest = .ok common := by
          simpa only [rewind, Zcash.Chain.Retained.rewind, undo, restore, e, good, ↓reduceIte] using rewound
        have inside : rest.length ≤ earlier.length := by
          simpa using withinCut
        obtain ⟨kept, retained, removed, history, out, order, count⟩ := ih prior inside tail
        exact ⟨kept, retained, removed ++ [e], history, .next out accepted,
          by simp only [e, order, List.append_assoc], by simp [count]⟩
      · simp [rewind, Zcash.Chain.Retained.rewind, undo, e, good] at rewound

/-- Splice the exact checked sibling suffix onto the retained prefix. The
discarded ghost suffix is not used as initial inventory for the sibling. -/
theorem History.replace {base initial incumbent earlier old generation handles common fresh target}
    (history : History base initial incumbent earlier old)
    (withinCut : handles.length ≤ earlier.length)
    (rewound : rewind generation incumbent handles = .ok common)
    (extend : ∀ {prior atCut removed}, History base initial common prior atCut →
      History common atCut incumbent removed old → earlier = prior ++ removed →
      ∃ live, History common atCut target fresh live) :
    ∃ prior atCut removed live, History base initial common prior atCut ∧
      History common atCut incumbent removed old ∧ earlier = prior ++ removed ∧ removed.length = handles.length ∧
      History base initial target (prior ++ fresh) live := by
  obtain ⟨prior, atCut, removed, retained, old, order, count⟩ := history.restrict withinCut rewound
  obtain ⟨live, checked⟩ := extend retained old order
  exact ⟨prior, atCut, removed, live, retained, old, order, count, retained.append checked⟩

/-- The actual rollback/reapply succeeds only with complete consensus equality
with the selected contender. Transport the resulting accounting values across
that equality, retaining the witness family derived on the fresh replay. -/
theorem History.matchedAccounting {base initial replay contender edges live}
    (history : History base initial replay edges live) (same : Selection.Matches replay contender)
    (valid : initial.Valid) :
    PoolAgreement base.state initial contender.state live (skippedValue edges) ∧
    assetValue contender.state live + skippedValue edges + permittedLoss edges =
      assetValue base.state initial + scheduledIssuance base.state contender.state +
        seedCredit base.state contender.state := by
  have actual := history.conservation valid
  have values := assetValue_congr same.2 live
  have heightEq := same.2.2.1
  exact ⟨(history.agreement valid).congr same.2,
    by simpa only [values, scheduledIssuance, seedCredit, heightEq] using actual⟩

end Zcash.Chain.Historical.Monetary
