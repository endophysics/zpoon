module

public import Zcash.Validation.Historical.SproutConstruction
public import Zcash.Validation.Historical.SproutSourceProofs
public import Zcash.Validation.Historical.Exec
public import Zcash.Pools.Sprout.NoteTree.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.SproutConstruction

open Zcash.Pools.Sprout
open Zcash.Primitives.Historical (AnchorTrace)
open Zcash.Types (Hash32)
open SproutSource (Occurrence)

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError throw throwThe MonadExceptOf.throw

abbrev TreeInterprets (tree : TreeState) (leaves : List Hash32) : Prop :=
  NoteTree.Interprets tree.root tree.frontier tree.leafCount leaves

/-- Readability and local root/count agreement, not authenticated ancestry. -/
structure TreeValue.Readback (value : TreeValue) : Prop where
  read : NoteTree.read value.state.frontier = .ok value.tree
  root : NoteTree.root value.tree = value.state.root
  count : NoteTree.count value.tree = value.state.leafCount

/-- Concrete extension from the supplied cache, with exact count/capacity and
independent leaf-sequence refinement for every represented input. -/
structure TreeExtension (input : TreeValue) (leaves : List Hash32) (output : TreeValue) : Prop where
  inputReadback : input.Readback
  encoded : output.state = treeState output.tree
  append : NoteTree.append input.tree leaves = .ok output.tree
  count : output.state.leafCount = input.state.leafCount + leaves.length
  capacity : output.state.leafCount ≤ NoteTree.capacity
  represents : ∀ earlier, NoteTree.Represents input.tree earlier →
    NoteTree.Represents output.tree (earlier ++ leaves)

/-- Eligibility is occurrence-sensitive. A saved tree in this transaction
wins even when the parent also records the same root. -/
inductive Selected (parent : SproutState) (active : Intermediates) (source : Occurrence) :
    InputOrigin → TreeValue → Prop where
  | parent {input : TreeValue} :
      active[source.description.scalars.anchor]? = none →
      parent.anchors[source.description.scalars.anchor]? = some input.state →
      input.state.root = source.description.scalars.anchor → input.Readback →
      Selected parent active source .parent input
  | intermediate {index : Nat} {input : TreeValue} :
      active[source.description.scalars.anchor]? = some (index, input) → input.Readback →
      Selected parent active source (.intermediate index) input

def Intermediates.Readback (saved : Intermediates) : Prop :=
  ∀ (key : Hash32) (index : Nat) (value : TreeValue),
    saved[key]? = some (index, value) → value.state.root = key ∧ value.Readback

/-- Both the ordering and the origin of each row are mandatory. The map is
empty initially, reset at a transaction boundary and updated only by earlier
rows of the same transaction. The registered value is the exact typed output,
not merely its possibly repeated root. -/
inductive TraceSource (parent : SproutState) :
    Option Nat → Intermediates → List Occurrence → List TraceRow → Prop where
  | nil : TraceSource parent tx saved [] []
  | cons {tx saved source sources input origin output rows} :
      Selected parent (activeFor tx source.txIndex saved) source origin input →
      TreeExtension input source.leaves output →
      TraceSource parent (some source.txIndex)
        ((activeFor tx source.txIndex saved).insert output.state.root (source.joinSplitIndex, output)) sources rows →
      TraceSource parent tx saved (source :: sources) (⟨source, origin, input, output⟩ :: rows)

/-- The selected global base is the actual parent's current tree. No-work
blocks preserve even the exact supplied unchanged cache bytes. -/
inductive CurrentSource (before : TreeState) : List Occurrence → TreeState → Prop where
  | unchanged : CurrentSource before [] before
  | extended {source sources input output} :
      input.state = before → TreeExtension input (SproutSource.leaves (source :: sources)) output →
      CurrentSource before (source :: sources) output.state

structure PlanSource (scope : MixedBlockValidation.Prepared) (result : Result) : Prop where
  block : scope.prepared.block = scope.commitments.projection.block
  triples : (SproutSource.fromOriginal scope.commitments.projection).map Occurrence.triple =
    semanticAllJoinSplits scope.prepared.block.transactions
  count : scope.prepared.sproutCommitments = (SproutSource.leaves (SproutSource.fromOriginal
    scope.commitments.projection)).length
  current : CurrentSource scope.prepared.before.sprout.current
    (SproutSource.fromOriginal scope.commitments.projection) result.current
  trace : TraceSource scope.prepared.before.sprout none ∅
    (SproutSource.fromOriginal scope.commitments.projection) result.rows

private theorem checked_readback {state : TreeState} {tree : NoteTree.Tree}
    (ok : readTree state = .ok tree) : (TreeValue.mk state tree).Readback := by
  obtain ⟨read, count, root⟩ := NoteTree.checked_iff.mp ok
  exact ⟨NoteTree.Codec.read_iff.mpr read, root, count⟩

private theorem TreeValue.Readback.checked {value : TreeValue} (meaning : value.Readback) :
    readTree value.state = .ok value.tree := by
  simp [readTree, NoteTree.checked, meaning.read, meaning.root, meaning.count]

private theorem encoded_readback (tree : NoteTree.Tree) : (TreeValue.mk (treeState tree) tree).Readback :=
  ⟨NoteTree.Codec.read_encode tree, rfl, rfl⟩

private theorem extend_sound {input : TreeValue} {leaves : List Hash32} {next : NoteTree.Tree}
    (read : input.Readback) (written : NoteTree.append input.tree leaves = .ok next) :
    TreeExtension input leaves ⟨treeState next, next⟩ := by
  refine ⟨read, rfl, ?_, ?_, ?_, ?_⟩
  · change NoteTree.append input.tree leaves = .ok next
    exact written
  · change NoteTree.count next = input.state.leafCount + leaves.length
    rw [← read.count]
    exact NoteTree.append_count written
  · exact Zcash.Pools.Orchard.NoteTree.Frontier.count_le next
  · intro earlier represented
    exact NoteTree.append_represents represented written

private theorem active_readback {tx : Option Nat} {index : Nat} {saved : Intermediates}
    (read : saved.Readback) : (activeFor tx index saved).Readback := by
  unfold activeFor
  split
  · exact read
  · intro key i value found
    simp at found

private theorem insert_readback {saved : Intermediates} {index : Nat} {value : TreeValue}
    (read : saved.Readback) (next : value.Readback) :
    Intermediates.Readback (saved.insert value.state.root (index, value)) := by
  intro key other input found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · rename_i equal
    obtain rfl := Std.LawfulEqCmp.eq_of_compare equal
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj found)
    exact ⟨rfl, next⟩
  · exact read key other input found

private theorem select_sound {parent : SproutState} {active : Intermediates} {source : Occurrence}
    {origin : InputOrigin} {input : TreeValue} (read : active.Readback)
    (ok : selectInput parent active source = .ok (origin, input)) :
    Selected parent active source origin input := by
  cases found : active[source.description.scalars.anchor]? with
  | some entry =>
      obtain ⟨index, tree⟩ := entry
      have eq : (.intermediate index, tree) = (origin, input) := by
        simpa [selectInput, found] using ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact .intermediate found (read _ _ _ found).2
  | none =>
      cases external : parent.anchors[source.description.scalars.anchor]? with
      | none => simp [selectInput, found, external] at ok
      | some state =>
          by_cases root : state.root = source.description.scalars.anchor
          · cases decoded : readTree state with
            | error error => simp [selectInput, found, external, root, decoded] at ok
            | ok tree =>
                have eq : (InputOrigin.parent, TreeValue.mk state tree) = (origin, input) := by
                  simpa [selectInput, found, external, root, decoded] using ok
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
                exact .parent found external root (checked_readback decoded)
          · simp [selectInput, found, external, root] at ok

theorem Selected.execute {parent active source origin input}
    (selected : Selected parent active source origin input) :
    selectInput parent active source = .ok (origin, input) := by
  cases selected with
  | parent absent found root read =>
      simp [selectInput, absent, found, root, read.checked]
  | intermediate found read => simp [selectInput, found]

/-- Every eligible input with room admits its own two-leaf extension,
regardless of the current tree or other branches in this transaction. -/
theorem Selected.extension_progress {parent active source origin input}
    (selected : Selected parent active source origin input)
    (room : input.state.leafCount + 2 ≤ NoteTree.capacity) :
    ∃ output, TreeExtension input source.leaves output := by
  have read : input.Readback := by cases selected <;> assumption
  have space : NoteTree.count input.tree + source.leaves.length ≤ NoteTree.capacity := by
    rw [read.count]
    exact room
  obtain ⟨next, written, _⟩ := NoteTree.append_progress space
  exact ⟨_, extend_sound read written⟩

/-- Missing anchors have exactly the declared eligibility failure, rather than
being confused with a corrupt existing cache. -/
theorem select_unknown_iff {parent : SproutState} {active : Intermediates} {source : Occurrence} :
    selectInput parent active source = .error (.unknownAnchor source.txIndex source.joinSplitIndex) ↔
      active[source.description.scalars.anchor]? = none ∧
        parent.anchors[source.description.scalars.anchor]? = none := by
  unfold selectInput
  cases a : active[source.description.scalars.anchor]? with
  | some entry => cases entry; simp [a]
  | none =>
      cases h : parent.anchors[source.description.scalars.anchor]? with
      | none => simp [a, h]
      | some state =>
          by_cases root : state.root = source.description.scalars.anchor
          · cases decoded : readTree state <;> simp [a, h, root, decoded]
          · simp [a, h, root]

private theorem trace_sound {parent : SproutState} {tx : Option Nat} {saved : Intermediates}
    {sources : List Occurrence} {rows : List TraceRow} (read : saved.Readback)
    (ok : traceGo parent tx saved sources = .ok rows) : TraceSource parent tx saved sources rows := by
  induction sources generalizing tx saved rows with
  | nil => cases ok; exact .nil
  | cons source sources ih =>
      cases chosen : selectInput parent (activeFor tx source.txIndex saved) source with
      | error error => simp [traceGo, chosen] at ok
      | ok selected =>
          obtain ⟨origin, input⟩ := selected
          have eligible := select_sound (active_readback (tx := tx) (index := source.txIndex) read) chosen
          have inputRead : input.Readback := by cases eligible <;> assumption
          cases written : NoteTree.append input.tree source.leaves with
          | error error => simp [traceGo, chosen, written] at ok
          | ok next =>
              cases tail : traceGo parent (some source.txIndex)
                  ((activeFor tx source.txIndex saved).insert (treeState next).root
                    (source.joinSplitIndex, ⟨treeState next, next⟩)) sources with
              | error error => simp [traceGo, chosen, written, tail] at ok
              | ok rest =>
                  have eq : (⟨source, origin, input, ⟨treeState next, next⟩⟩ :: rest : List TraceRow) = rows := by
                    simpa [traceGo, chosen, written, tail] using ok
                  subst rows
                  exact .cons eligible (extend_sound inputRead written)
                    (ih (insert_readback (active_readback read) (encoded_readback next)) tail)

theorem TraceSource.execute {parent tx saved sources rows} (trace : TraceSource parent tx saved sources rows) :
    traceGo parent tx saved sources = .ok rows := by
  induction trace with
  | nil => rfl
  | cons eligible step _ ih => simp [traceGo, eligible.execute, step.append, ← step.encoded, ih]

theorem appendCurrent_sound {before : TreeState} {sources : List Occurrence} {after : TreeState}
    (ok : appendCurrent before sources = .ok after) : CurrentSource before sources after := by
  cases sources with
  | nil => cases ok; exact .unchanged
  | cons source sources =>
      cases decoded : readTree before with
      | error error => simp [appendCurrent, decoded] at ok
      | ok tree =>
          cases written : NoteTree.append tree (SproutSource.leaves (source :: sources)) with
          | error error => simp [appendCurrent, decoded, written] at ok
          | ok next =>
              have eq : treeState next = after := by simpa [appendCurrent, decoded, written] using ok
              subst after
              exact .extended (input := ⟨before, tree⟩) (output := ⟨treeState next, next⟩) rfl
                (extend_sound (checked_readback decoded) written)

private theorem construct_sound {prepared : Prepared} {projection : MixedBlockProjection.Projection}
    {result : Result} (ok : construct prepared projection = .ok result) :
    (SproutSource.fromOriginal projection).map Occurrence.triple = semanticAllJoinSplits prepared.block.transactions ∧
      prepared.sproutCommitments = (SproutSource.leaves (SproutSource.fromOriginal projection)).length ∧
      CurrentSource prepared.before.sprout.current (SproutSource.fromOriginal projection) result.current ∧
      TraceSource prepared.before.sprout none ∅ (SproutSource.fromOriginal projection) result.rows := by
  let sources := SproutSource.fromOriginal projection
  by_cases fields : SproutSource.fieldsAgree projection.view.transactions prepared.block.transactions = true
  · by_cases size : prepared.sproutCommitments = sources.length * 2
    · cases current : appendCurrent prepared.before.sprout.current sources with
      | error error => simp [construct, fields, ← show sources = SproutSource.fromOriginal projection from rfl,
          size, current] at ok
      | ok tree =>
          cases trace : traceGo prepared.before.sprout none ∅ sources with
          | error error => simp [construct, fields, ← show sources = SproutSource.fromOriginal projection from rfl,
              size, current, trace] at ok
          | ok rows =>
              have eq : (⟨tree, rows⟩ : Result) = result := by
                simpa [construct, fields, ← show sources = SproutSource.fromOriginal projection from rfl,
                  size, current, trace] using ok
              subst result
              exact ⟨SproutSource.triples_of_fieldsAgree fields, by simpa using size, appendCurrent_sound current,
                trace_sound (by intro key index value found; simp at found) trace⟩
    · simp [construct, fields, ← show sources = SproutSource.fromOriginal projection from rfl, size] at ok
  · simp [construct, fields] at ok

theorem plan_sound {sha blake state cursor time scope result}
    (source : MixedBlockValidation.PreparedSource sha blake state cursor time scope)
    (ok : plan scope = .ok result) : PlanSource scope result := by
  obtain ⟨triples, count, current, trace⟩ := construct_sound ok
  exact ⟨source.binding.2.1, triples, count, current, trace⟩

theorem CurrentSource.count {before after : TreeState} {sources : List Occurrence}
    (source : CurrentSource before sources after) :
    after.leafCount = before.leafCount + (SproutSource.leaves sources).length := by
  cases source with
  | unchanged => simp [SproutSource.leaves]
  | extended base step => simpa [base] using step.count

theorem TreeExtension.interprets {input output : TreeValue} {leaves earlier : List Hash32}
    (step : TreeExtension input leaves output) (before : TreeInterprets input.state earlier) :
    TreeInterprets output.state (earlier ++ leaves) := by
  obtain ⟨tree, read, represented⟩ := NoteTree.interprets_iff.mp before
  have eq := Except.ok.inj (read.symm.trans step.inputReadback.checked)
  subst tree
  rw [step.encoded]
  exact NoteTree.encode_interprets (step.represents earlier represented)

theorem CurrentSource.interprets {before after : TreeState} {sources : List Occurrence} {earlier : List Hash32}
    (source : CurrentSource before sources after) (parent : TreeInterprets before earlier) :
    TreeInterprets after (earlier ++ SproutSource.leaves sources) := by
  cases source with
  | unchanged => simpa [SproutSource.leaves] using parent
  | extended base step => exact step.interprets (base.symm ▸ parent)

theorem PlanSource.current_interprets {scope result earlier} (source : PlanSource scope result)
    (parent : TreeInterprets scope.prepared.before.sprout.current earlier) :
    TreeInterprets result.current (earlier ++ SproutSource.leaves
      (SproutSource.fromOriginal scope.commitments.projection)) :=
  source.current.interprets parent

/-- An interpretable current cache with room must append successfully.
Neither a provider result nor an assumed successful append is required. -/
theorem appendCurrent_progress {before : TreeState} {sources : List Occurrence} {earlier : List Hash32}
    (parent : TreeInterprets before earlier)
    (room : before.leafCount + (SproutSource.leaves sources).length ≤ NoteTree.capacity) :
    ∃ after, appendCurrent before sources = .ok after := by
  cases sources with
  | nil => exact ⟨before, rfl⟩
  | cons first sources =>
      obtain ⟨tree, checked, _⟩ := NoteTree.interprets_iff.mp parent
      have read := checked_readback checked
      have capacity : NoteTree.count tree + (SproutSource.leaves (first :: sources)).length ≤ NoteTree.capacity := by
        rw [read.count]
        exact room
      obtain ⟨next, written, _⟩ := NoteTree.append_progress capacity
      exact ⟨treeState next, by simp [appendCurrent, show readTree before = .ok tree from checked, written]⟩

theorem appendCurrent_capacity_iff {before : TreeState} {tree : NoteTree.Tree}
    {head : Occurrence} {tail : List Occurrence} (read : readTree before = .ok tree) :
    appendCurrent before (head :: tail) = .error .globalCapacity ↔
      NoteTree.capacity < before.leafCount + (SproutSource.leaves (head :: tail)).length := by
  have count := (checked_readback read).count
  rw [← count]
  constructor
  · intro failed
    by_cases room : NoteTree.count tree + (SproutSource.leaves (head :: tail)).length ≤ NoteTree.capacity
    · obtain ⟨next, written, _⟩ := NoteTree.append_progress room
      simp [appendCurrent, read, written] at failed
    · exact Nat.lt_of_not_ge room
  · intro overflow
    have failed := (NoteTree.append_error_iff (tree := tree)).mpr overflow
    simp [appendCurrent, read, failed]

theorem PlanSource.current_count {scope result} (source : PlanSource scope result) :
    result.current.leafCount = scope.prepared.before.sprout.current.leafCount + scope.prepared.sproutCommitments := by
  rw [source.current.count, source.count]

theorem CurrentSource.unchanged_eq {before after : TreeState}
    (source : CurrentSource before [] after) : after = before := by
  cases source
  rfl

theorem PlanSource.current_unchanged {scope result} (source : PlanSource scope result)
    (empty : scope.prepared.sproutCommitments = 0) :
    result.current = scope.prepared.before.sprout.current := by
  have none : SproutSource.fromOriginal scope.commitments.projection = [] := by
    have zero := source.count
    rw [empty, SproutSource.leaves_length] at zero
    exact List.length_eq_zero_iff.mp (by omega)
  have current := source.current
  rw [none] at current
  exact current.unchanged_eq

theorem TraceSource.rows_sources {parent tx saved sources rows} (trace : TraceSource parent tx saved sources rows) :
    rows.map TraceRow.source = sources := by
  induction trace with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem PlanSource.rows_sources {scope result} (source : PlanSource scope result) :
    result.rows.map TraceRow.source = SproutSource.fromOriginal scope.commitments.projection :=
  source.trace.rows_sources

theorem TraceSource.each_extension {parent tx saved sources rows} (trace : TraceSource parent tx saved sources rows)
    {row : TraceRow} (member : row ∈ rows) : TreeExtension row.input row.source.leaves row.output := by
  induction trace with
  | nil => simp at member
  | cons _ step _ ih =>
      rcases List.mem_cons.mp member with rfl | inTail
      · exact step
      · exact ih inTail

/-- The trace and global append use the same ordinal in the same source
manifest. There is no assertion that their respective starting trees agree. -/
theorem PlanSource.source_at {scope result} (source : PlanSource scope result)
    {index : Nat} {row : TraceRow} (indexed : result.rows[index]? = some row) :
    (SproutSource.fromOriginal scope.commitments.projection)[index]? = some row.source := by
  rw [← source.rows_sources, List.getElem?_map, indexed]
  rfl

theorem PlanSource.current_leaf_pair {scope result earlier} (source : PlanSource scope result)
    (before : TreeInterprets scope.prepared.before.sprout.current earlier)
    {index : Nat} {row : TraceRow} (indexed : result.rows[index]? = some row) :
    let stream := earlier ++ SproutSource.leaves (SproutSource.fromOriginal scope.commitments.projection)
    let position := scope.prepared.before.sprout.current.leafCount + 2 * index
    TreeInterprets result.current stream ∧
      stream[position]? = some row.source.description.scalars.commitments.1 ∧
      stream[position + 1]? = some row.source.description.scalars.commitments.2 := by
  dsimp only
  have count : scope.prepared.before.sprout.current.leafCount = earlier.length := by
    obtain ⟨_, _, _, _, count⟩ := before
    exact count
  have atLeaf := SproutSource.leaves_at (source.source_at indexed)
  refine ⟨source.current_interprets before, ?_, ?_⟩
  · rw [count, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact atLeaf.1
  · have pos : scope.prepared.before.sprout.current.leafCount + 2 * index + 1 =
        earlier.length + (2 * index + 1) := by omega
    rw [pos, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact atLeaf.2

/-- Actual trace records inherit the exact transaction/JoinSplit location
from the same original prepared block that supplied the global stream. -/
theorem PlanSource.row_wire {sha blake state cursor time scope result}
    (prepared : MixedBlockValidation.PreparedSource sha blake state cursor time scope)
    (source : PlanSource scope result) {row : TraceRow} (member : row ∈ result.rows) :
    ∃ transaction first last,
      scope.commitments.projection.view.transactions[row.source.txIndex]? = some transaction ∧
      (SproutSource.descriptions transaction)[row.source.joinSplitIndex]? = some row.source.description ∧
      Zcash.Transaction.Supported.ViewWireSpec transaction.cursor transaction transaction.next ∧
      row.source.description.Wire first last ∧ first.bytes = cursor.bytes ∧ first.limit = cursor.limit := by
  have atSource : row.source ∈ SproutSource.fromOriginal scope.commitments.projection := by
    rw [← source.rows_sources]
    exact List.mem_map_of_mem member
  exact (SproutSource.mem_fromOriginal_iff.mp atSource).wire
    (SproutSource.mixed_wire prepared.commitments.projection)

private def Projects (saved : Intermediates) (existing : Std.TreeMap Hash32 TreeState) : Prop :=
  ∀ (key : Hash32), (saved[key]?).map (fun entry : Nat × TreeValue => entry.2.state) = existing[key]?

private theorem projects_empty : Projects ∅ ∅ := by
  intro key
  simp

private theorem projects_active {saved : Intermediates} {existing : Std.TreeMap Hash32 TreeState}
    {tx : Option Nat} {index : Nat} (related : Projects saved existing) :
    Projects (activeFor tx index saved) (if tx = some index then existing else ∅) := by
  simp only [activeFor]
  split
  · exact related
  · exact projects_empty

private theorem projects_insert {saved : Intermediates} {existing : Std.TreeMap Hash32 TreeState}
    {value : TreeValue} {index : Nat} (related : Projects saved existing) :
    Projects (saved.insert value.state.root (index, value)) (existing.insert value.state.root value.state) := by
  intro key
  simp only [Std.TreeMap.getElem?_insert]
  split
  · rfl
  · exact related key

private theorem Selected.projects {parent active source origin input}
    (selected : Selected parent active source origin input)
    {existing : Std.TreeMap Hash32 TreeState} (related : Projects active existing) :
    (match existing[source.description.scalars.anchor]? with
    | some chosen => chosen = input.state
    | none => parent.anchors[source.description.scalars.anchor]? = some input.state) := by
  have lookup := related source.description.scalars.anchor
  cases selected with
  | parent absent found root read => simpa [← lookup, absent] using found
  | intermediate found read => simp [← lookup, found]

private theorem TreeExtension.trace_state {row : TraceRow}
    (step : TreeExtension row.input row.source.leaves row.output) :
    ({ root := row.trace.outputRoot
       frontier := row.trace.outputFrontier
       leafCount := row.input.state.leafCount + 2 } : TreeState) = row.output.state := by
  have count : row.output.state.leafCount = row.input.state.leafCount + 2 := step.count
  change TreeState.mk row.output.state.root row.output.state.frontier
    (row.input.state.leafCount + 2) = row.output.state
  rw [← count]

private theorem TraceSource.association_go {state : State} {tx saved sources rows}
    (trace : TraceSource state.sprout tx saved sources rows)
    {existing : Std.TreeMap Hash32 TreeState} (related : Projects saved existing) :
    SourceSproutTraceGo state tx existing (sources.map Occurrence.triple) (rows.map TraceRow.trace) := by
  induction trace generalizing existing with
  | nil => trivial
  | @cons tx saved source sources input origin output rows selected step tail ih =>
      let row : TraceRow := ⟨source, origin, input, output⟩
      change row.trace.txIndex = source.txIndex ∧ row.trace.joinSplitIndex = source.joinSplitIndex ∧
        row.trace.inputRoot = source.description.scalars.anchor ∧ _
      let active : Std.TreeMap Hash32 TreeState := if tx = some source.txIndex then existing else ∅
      refine ⟨rfl, rfl, rfl, input.state, selected.projects (projects_active related), rfl, ?_⟩
      have stored : ({ root := row.trace.outputRoot
                       frontier := row.trace.outputFrontier
                       leafCount := row.input.state.leafCount + 2 } : TreeState) = output.state :=
        step.trace_state (row := row)
      change SourceSproutTraceGo state (some source.txIndex)
        (active.insert output.state.root ⟨row.trace.outputRoot, row.trace.outputFrontier,
          row.input.state.leafCount + 2⟩) (sources.map Occurrence.triple) (rows.map TraceRow.trace)
      rw [stored]
      exact ih (projects_insert (projects_active related))

/-- The locally built rows satisfy the established replacement-map association
without assuming anything about equality of different trees with the same root. -/
theorem PlanSource.association {scope result} (source : PlanSource scope result) :
    SourceSproutTrace scope.prepared.before (semanticAllJoinSplits scope.prepared.block.transactions) result.trace := by
  rw [← source.triples]
  exact source.trace.association_go projects_empty

private theorem checkTrace_go_of_source (state : State) (tx : Option Nat)
    (existing : Std.TreeMap Hash32 TreeState)
    (triples : List (Nat × Nat × JoinSplit)) (traces : List AnchorTrace)
    (source : SourceSproutTraceGo state tx existing triples traces) :
    checkTrace.go state tx existing triples traces = .ok () := by
  induction triples generalizing tx existing traces with
  | nil => cases traces <;> simp_all [SourceSproutTraceGo, checkTrace.go]
  | cons triple triples ih =>
      obtain ⟨txIndex, jsIndex, joinSplit⟩ := triple
      cases traces with
      | nil => simp [SourceSproutTraceGo] at source
      | cons trace traces =>
          obtain ⟨txEq, jsEq, rootEq, input, selected, bytes, tail⟩ := source
          let active : Std.TreeMap Hash32 TreeState := if tx = some txIndex then existing else ∅
          change (match active[trace.inputRoot]? with
            | some chosen => chosen = input
            | none => state.sprout.anchors[trace.inputRoot]? = some input) at selected
          have picked : (match active[trace.inputRoot]? with
            | some tree => some tree
            | none => state.sprout.anchors[trace.inputRoot]?) = some input := by
              cases found : active[trace.inputRoot]? <;> simpa only [found, Option.some.injEq] using selected
          have rest := ih (some txIndex) (active.insert trace.outputRoot
            ⟨trace.outputRoot, trace.outputFrontier, input.leafCount + 2⟩) traces tail
          simp only [checkTrace.go, txEq, jsEq, ← rootEq, bne_self_eq_false, Bool.false_or,
            Bool.false_eq_true, ite_false]
          change (match (match active[trace.inputRoot]? with
            | some tree => some tree
            | none => state.sprout.anchors[trace.inputRoot]?) with
            | none => Except.error RejectReason.unknownAnchor
            | some tree => if tree.frontier != trace.inputFrontier then Except.error RejectReason.receipt
              else checkTrace.go state (some txIndex)
                (active.insert trace.outputRoot ⟨trace.outputRoot, trace.outputFrontier, tree.leafCount + 2⟩)
                  triples traces) = .ok ()
          rw [picked]
          simpa [bytes] using rest

theorem PlanSource.check_trace {scope result} (source : PlanSource scope result) :
    checkTrace scope.prepared.before (semanticAllJoinSplits scope.prepared.block.transactions) result.trace = .ok () :=
  checkTrace_go_of_source _ _ _ _ _ source.association

/-- This source interpretation says nothing about rewinding nullifier state.
The input is either the exactly keyed parent snapshot or an actual earlier
row of this same transaction. -/
def InputEligible (parent : SproutState) (earlier : List TraceRow) (row : TraceRow) : Prop :=
  match row.origin with
  | .parent => parent.anchors[row.source.description.scalars.anchor]? = some row.input.state
  | .intermediate index =>
      ∃ producer ∈ earlier, producer.source.txIndex = row.source.txIndex ∧
        producer.source.joinSplitIndex = index ∧ producer.output.state.root = row.source.description.scalars.anchor ∧
        producer.output = row.input

private def Earlier (tx : Option Nat) (saved : Intermediates) (prior : List TraceRow) : Prop :=
  ∀ key index value, saved[key]? = some (index, value) →
    ∃ row ∈ prior, tx = some row.source.txIndex ∧ row.source.joinSplitIndex = index ∧
      row.output.state.root = key ∧ row.output = value

private theorem Earlier.active {tx : Option Nat} {saved : Intermediates} {prior : List TraceRow}
    (earlier : Earlier tx saved prior) (current : Nat) :
    Earlier (some current) (activeFor tx current saved) prior := by
  by_cases same : tx = some current
  · subst tx
    simpa [activeFor] using earlier
  · intro key i value found
    simp [activeFor, same] at found

private theorem Earlier.insert {current : Nat} {saved : Intermediates} {prior : List TraceRow}
    (earlier : Earlier (some current) saved prior) (row : TraceRow) (same : row.source.txIndex = current) :
    Earlier (some current) (saved.insert row.output.state.root (row.source.joinSplitIndex, row.output))
      (prior ++ [row]) := by
  intro key index value found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · rename_i equal
    obtain rfl := Std.LawfulEqCmp.eq_of_compare equal
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
    exact ⟨row, by simp, congrArg some same.symm, rfl, rfl, rfl⟩
  · obtain ⟨producer, member, props⟩ := earlier key index value found
    exact ⟨producer, List.mem_append_left _ member, props⟩

private theorem eligible_at_go {parent tx saved prior sources rows} {index : Nat} {row : TraceRow}
    (trace : TraceSource parent tx saved sources rows) (earlier : Earlier tx saved prior)
    (indexed : rows[index]? = some row) : InputEligible parent (prior ++ rows.take index) row := by
  induction trace generalizing prior index row with
  | nil => simp at indexed
  | @cons tx saved source sources input origin output rows selected step tail ih =>
      let first : TraceRow := ⟨source, origin, input, output⟩
      have active := earlier.active source.txIndex
      cases index with
      | zero =>
          have eq : first = row := by simpa using indexed
          subst row
          simp only [List.take_zero, List.append_nil]
          cases selected with
          | parent absent found root read => exact found
          | intermediate found read =>
              obtain ⟨producer, member, txEq, jsEq, root, value⟩ := active _ _ _ found
              exact ⟨producer, member, (Option.some.inj txEq).symm, jsEq, root, value⟩
      | succ index =>
          have result := ih (prior := prior ++ [first]) (index := index) (row := row)
            (active.insert first rfl) (by simpa using indexed)
          simpa [List.take_succ_cons, List.append_assoc, first] using result

theorem PlanSource.eligible_at {scope result} (source : PlanSource scope result)
    {index : Nat} {row : TraceRow} (indexed : result.rows[index]? = some row) :
    InputEligible scope.prepared.before.sprout (result.rows.take index) row := by
  have empty : Earlier none ∅ [] := by intro key i value found; simp at found
  simpa using eligible_at_go source.trace empty indexed

/-- Ancestry interpretation of every eligible retained anchor is independent
of both the current tree and its nullifier state. -/
def ParentAnchorsInterpret (parent : SproutState) : Prop :=
  ∀ (root : Hash32) (state : TreeState), parent.anchors[root]? = some state →
    ∃ earlier, TreeInterprets state earlier

private def SavedInterprets (saved : Intermediates) : Prop :=
  ∀ (root : Hash32) (index : Nat) (value : TreeValue), saved[root]? = some (index, value) →
    ∃ earlier, TreeInterprets value.state earlier

private theorem TraceSource.interprets_rows {parent tx saved sources rows}
    (trace : TraceSource parent tx saved sources rows) (parentTrees : ParentAnchorsInterpret parent)
    (savedTrees : SavedInterprets saved) {row : TraceRow} (member : row ∈ rows) :
    ∃ earlier, TreeInterprets row.input.state earlier ∧
      TreeInterprets row.output.state (earlier ++ row.source.leaves) := by
  induction trace generalizing row with
  | nil => simp at member
  | @cons tx saved source sources input origin output rows selected step tail ih =>
      have activeTrees : SavedInterprets (activeFor tx source.txIndex saved) := by
        unfold activeFor
        split
        · exact savedTrees
        · intro key i tree absent
          simp at absent
      have inputKnown : ∃ earlier, TreeInterprets input.state earlier := by
        cases selected with
        | parent absent found root read => exact parentTrees _ _ found
        | intermediate found read => exact activeTrees _ _ _ found
      obtain ⟨earlier, inputMeaning⟩ := inputKnown
      have outputMeaning := step.interprets inputMeaning
      rcases List.mem_cons.mp member with rfl | inTail
      · exact ⟨earlier, inputMeaning, outputMeaning⟩
      · apply ih ?_ inTail
        intro root index value found
        rw [Std.TreeMap.getElem?_insert] at found
        split at found
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj found)
          exact ⟨_, outputMeaning⟩
        · exact activeTrees root index value found

/-- All interstitial rows have an actual represented two-leaf extension on
the interpreted supplied-parent domain, not just inferred roots in a table. -/
theorem PlanSource.row_interprets {scope result} (source : PlanSource scope result)
    (parentTrees : ParentAnchorsInterpret scope.prepared.before.sprout)
    {row : TraceRow} (member : row ∈ result.rows) :
    ∃ earlier, TreeInterprets row.input.state earlier ∧ TreeInterprets row.output.state (earlier ++ row.source.leaves) :=
  source.trace.interprets_rows parentTrees (by intro root index value absent; simp at absent) member

/-- The locally checked Lean map is intermediate-first/latest. These are the
other two observed policies, used only to delimit redundant comparisons. -/
inductive NativeAnchorChoice where
  | firstIntermediate
  | retainedFirst
  deriving DecidableEq

/-- On the common constructed prefix, Zebra's `entry(...).or_insert(...)`
selects the first earlier output. The C++ adapter first selects the retained
tree, when it exists; its omission of retained-root outputs gives no other
difference for keys missing from the retained table. -/
def nativeChoice (policy : NativeAnchorChoice) (parent : SproutState) (earlier : List TraceRow)
    (row : TraceRow) : Option TreeState :=
  let anchor := row.source.description.scalars.anchor
  let retained := parent.anchors[anchor]?
  let intermediate := (earlier.find? fun previous =>
    decide (previous.source.txIndex = row.source.txIndex ∧ previous.output.state.root = anchor)).map
      (·.output.state)
  match policy with
  | .firstIntermediate => intermediate.orElse fun _ => retained
  | .retainedFirst => retained.orElse fun _ => intermediate

/-- Narrow comparison domain: the actual competing choice must decode to
the same represented frontier. Nothing assumes SHA injectivity, and the
local trace remains defined when this fails (including an empty/padded
equal-root alias with unequal leaf counts). -/
def ComparisonChoiceConsistent (policy : NativeAnchorChoice) (parent : SproutState)
    (earlier : List TraceRow) (row : TraceRow) : Prop :=
  ∃ chosen, nativeChoice policy parent earlier row = some chosen ∧ readTree chosen = .ok row.input.tree

/-- On the stated domain, the alternate map choice drives precisely the same
two-leaf append and writer fields. This is not a native execution theorem. -/
theorem PlanSource.comparison_step {scope result} (source : PlanSource scope result)
    {policy : NativeAnchorChoice} {index : Nat} {row : TraceRow}
    (indexed : result.rows[index]? = some row)
    (consistent : ComparisonChoiceConsistent policy scope.prepared.before.sprout (result.rows.take index) row) :
    ∃ selected tree next,
      nativeChoice policy scope.prepared.before.sprout (result.rows.take index) row = some selected ∧
      readTree selected = .ok tree ∧ NoteTree.append tree row.source.leaves = .ok next ∧
      row.nativeTrace = ⟨row.source.txIndex, row.source.joinSplitIndex, row.source.description.scalars.anchor,
        NoteTree.encode tree, NoteTree.root next, NoteTree.encode next⟩ := by
  obtain ⟨chosen, choice, read⟩ := consistent
  have step := source.trace.each_extension (List.mem_of_getElem? indexed)
  refine ⟨chosen, row.input.tree, row.output.tree, choice, read, step.append, ?_⟩
  have outputRoot := congrArg TreeState.root step.encoded
  have outputFrontier := congrArg TreeState.frontier step.encoded
  have eligible := source.eligible_at indexed
  cases origin : row.origin with
  | parent =>
      simp [TraceRow.nativeTrace, TraceRow.trace, origin, outputRoot, outputFrontier, treeState]
  | intermediate i =>
      obtain ⟨producer, member, _, _, _, value⟩ := (show
        ∃ producer ∈ result.rows.take index, producer.source.txIndex = row.source.txIndex ∧
          producer.source.joinSplitIndex = i ∧ producer.output.state.root = row.source.description.scalars.anchor ∧
          producer.output = row.input by simpa [InputEligible, origin] using eligible)
      have made := source.trace.each_extension ((List.take_sublist index result.rows).subset member)
      have inputFrontier := congrArg TreeState.frontier (value ▸ made.encoded)
      simp [TraceRow.nativeTrace, TraceRow.trace, origin, outputRoot, outputFrontier, inputFrontier, treeState]

end Zcash.Validation.Historical.SproutConstruction
