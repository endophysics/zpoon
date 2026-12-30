module

public import Zcash.Chain.Historical.Monetary.History
public import Zcash.Chain.Historical.Monetary.OpeningSource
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

/-- Selected source history. Unlike `History`, the selected opening and its
exact batch at each edge are recoverable data. In particular a zero creation
cannot be moved to a different edge while preserving this selection. -/
inductive ExtractedSuffix (p : Interpreters) (primitives : Primitives)
    (authority : Occurrence → InitialWitness) (base : Path) (initial : Inventory) :
    Path → List Edge → Inventory → Type where
  | here : ExtractedSuffix p primitives authority base initial base [] initial
  | next {parent earlier current issued source result}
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
        0 < s.value → ∃ n ∈ current.creations, SourceOpenedConsumption family.authorized.openings parent authority s n) :
      ExtractedSuffix p primitives authority base initial
        ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩
        (earlier ++ [⟨issued, source, parent.state, result⟩])
        (current.advance (openedBatch ⟨issued, source, parent.state, result⟩ family.authorized.openings.rows origins))

def ExtractedSuffix.trace {p primitives authority base initial tip edges live}
    (selected : ExtractedSuffix p primitives authority base initial tip edges live) :
    List (OpenedBlock p primitives) :=
  match selected with
  | .here => []
  | .next prior family origins _ _ _ _ _ => prior.trace ++ [⟨_, family, origins⟩]

theorem ExtractedSuffix.history {p primitives authority base initial tip edges live}
    (selected : ExtractedSuffix p primitives authority base initial tip edges live) :
    History base initial tip edges live := by
  induction selected with
  | here => exact .here
  | next _ _ _ _ _ _ step _ ih => exact .next ih step

theorem ExtractedSuffix.ancestry {p primitives authority base initial tip edges live}
    (selected : ExtractedSuffix p primitives authority base initial tip edges live)
    (baseAccepted : CutAncestry p base) : CutAncestry p tip := by
  cases selected with
  | here => exact baseAccepted
  | next _ _ _ _ _ accepted _ _ => exact accepted

theorem ExtractedSuffix.openedSpends {p primitives authority base initial tip edges live}
    (selected : ExtractedSuffix p primitives authority base initial tip edges live)
    (prior : OpenedSpends primitives authority initial) : OpenedSpends primitives authority live := by
  induction selected with
  | here => exact prior
  | next _ _ _ _ _ _ _ opened ih =>
    intro s member positive
    rcases List.mem_append.mp member with earlier | current
    · obtain ⟨note, creator, interpreted⟩ := ih s earlier positive
      exact ⟨note, List.mem_append_left _ creator, interpreted⟩
    · obtain ⟨note, creator, linked⟩ := opened s current positive
      exact ⟨note, List.mem_append_left _ creator, linked.opened⟩

theorem ExtractedSuffix.trace_edges {p primitives authority base initial tip edges live}
    (selected : ExtractedSuffix p primitives authority base initial tip edges live) :
    selected.trace.map OpenedBlock.edge = edges := by
  induction selected with
  | here => rfl
  | next _ _ _ _ _ _ _ _ ih => simp only [trace, List.map_append, List.map_cons, List.map_nil, ih]

theorem ExtractedSuffix.trace_inventory {p primitives authority base initial tip edges live}
    (selected : ExtractedSuffix p primitives authority base initial tip edges live) :
    selected.trace.foldl (fun inv step => inv.advance step.batch) initial = live := by
  induction selected with
  | here => rfl
  | next _ _ _ _ _ _ _ _ ih =>
    simp only [trace, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    rfl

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
    cases selected with
    | here => simp at withinCut
    | @next parent earlier inv issued source result prior family origins original counts accepted step opened =>
      let e : Edge := ⟨issued, source, parent.state, result⟩
      by_cases good : applicable generation result.after e handle = true
      · have tail : rewind generation parent rest = .ok common := by
          simpa only [rewind, Zcash.Chain.Retained.rewind, undo, restore, e, good, ↓reduceIte] using rewound
        have inside : rest.length ≤ earlier.length := by simpa using withinCut
        obtain ⟨keptEdges, retained, removed, kept, gone, order, count, trace⟩ := ih prior inside tail
        have length := congrArg List.length prior.trace_edges
        simp only [List.length_map] at length
        have le : keptEdges.length ≤ prior.trace.length := by
          rw [length, order]; simp
        refine ⟨keptEdges, retained, removed ++ [e], kept, .next gone, ?_, by simp [count], ?_⟩
        · simp only [e, order, List.append_assoc]
        · simpa only [ExtractedSuffix.trace, List.take_append_of_le_length le] using trace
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
    CutAgreement base.state initial contender.state live (skippedValue edges) ∧
    assetValue contender.state live + skippedValue edges + permittedLoss edges =
      assetValue base.state initial + scheduledIssuance base.state contender.state +
        seedCredit base.state contender.state := by
  have actual := history.conservation valid
  have values := assetValue_congr same.2 live
  have heightEq := same.2.2.1
  exact ⟨(history.agreement valid).congr same.2,
    by simpa only [values, scheduledIssuance, seedCredit, heightEq] using actual⟩

end Zcash.Chain.Historical.Monetary
