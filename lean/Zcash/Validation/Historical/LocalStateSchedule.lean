module

public import Zcash.Validation.Historical.LocalStateExec
import all Zcash.Validation.Historical.LocalStateExec

@[expose] public section

namespace Zcash.Validation.Historical.LocalState

open Zcash.Primitives.Historical

attribute [local simp] bind pure Functor.map Except.bind Except.pure Except.map Except.mapError

@[simp] theorem Plan.mem_residualJobs {p : Plan} {job : Job} :
    job ∈ p.residualJobs ↔ job ∈ p.jobs ∧ p.mode.owner job.kind = .native := by
  simp [Plan.residualJobs, Mode.external]

theorem Mode.treeOwner (mode : Mode) (kind : JobKind) :
    mode.owner kind = .tree ↔ mode.trees = true ∧ LocalTrees.owns kind = true := by
  rcases mode with ⟨trees, recovery⟩
  cases trees <;> cases recovery <;> cases kind <;> decide

theorem Plan.residual_in_original_order (p : Plan) : p.residualJobs.Sublist p.jobs :=
  List.filter_sublist

/-- Source binding of a producer slot, including the complete original job.
For local recovery the equation is about the computation over the original
ciphertext, not acceptance by a replaying provider. -/
def Slot.Source (p : Plan) (trees : Option (LocalTrees.Result p.scope))
    (job : Job) (slot : Slot) : Prop :=
  slot.job = job ∧
    match p.mode.owner job.kind with
    | .native => slot.localResult = none
    | .tree => ∃ tree row, trees = some tree ∧ tree.receipt job = some row ∧
        slot.localResult = some (.tree row)
    | .saplingRecovery => ∃ w,
        LocalSaplingRecovery.produce p.scope.commitments.projection p.scope.prepared job = .ok w ∧
        slot.localResult = some (.sapling w)
    | .ironwoodRecovery => ∃ w, LocalIronwoodRecovery.produce p.scope job = .ok w ∧
        slot.localResult = some (.ironwood w)

/-- A synchronized traversal retains multiplicity and original ordinals. -/
inductive Slots (p : Plan) (trees : Option (LocalTrees.Result p.scope)) :
    List Job → List Slot → Prop where
  | nil : Slots p trees [] []
  | cons : Slot.Source p trees job slot → Slots p trees jobs slots →
      Slots p trees (job :: jobs) (slot :: slots)

structure Produced.Source (p : Plan) (out : Produced p) : Prop where
  trees : if p.mode.trees then ∃ tree, LocalTrees.produce p.scope = .ok tree ∧ out.trees = some tree
    else out.trees = none
  slots : Slots p out.trees p.jobs out.slots

private theorem produceSlot_source {p trees job slot}
    (made : produceSlot p trees job = .ok slot) : Slot.Source p trees job slot := by
  unfold produceSlot at made
  cases owner : p.mode.owner job.kind with
  | native =>
    simp [owner] at made
    cases made
    exact ⟨rfl, by simp [owner]⟩
  | tree =>
    cases trees with
    | none => simp [owner, throw, throwThe, Option.bind] at made
    | some tree =>
      cases row : tree.receipt job with
      | none => simp [owner, row, throw, throwThe, Option.bind] at made
      | some r =>
        simp [owner, row, Option.bind] at made
        cases made
        exact ⟨rfl, by simpa only [owner] using ⟨tree, r, rfl, row, rfl⟩⟩
  | saplingRecovery =>
    cases result : LocalSaplingRecovery.produce p.scope.commitments.projection p.scope.prepared job with
    | error e => simp [owner, result] at made
    | ok w =>
      simp [owner, result] at made
      cases made
      exact ⟨rfl, by simpa only [owner] using ⟨w, result, rfl⟩⟩
  | ironwoodRecovery =>
    cases result : LocalIronwoodRecovery.produce p.scope job with
    | error e => simp [owner, result] at made
    | ok w =>
      simp [owner, result] at made
      cases made
      exact ⟨rfl, by simpa only [owner] using ⟨w, result, rfl⟩⟩

private theorem produceSlots_source {p trees jobs slots}
    (made : List.mapM (produceSlot p trees) jobs = .ok slots) : Slots p trees jobs slots := by
  induction jobs generalizing slots with
  | nil =>
    simp [List.mapM_nil] at made
    subst slots
    exact .nil
  | cons job jobs ih =>
    rw [List.mapM_cons] at made
    cases head : produceSlot p trees job with
    | error e => simp [head] at made
    | ok slot =>
      cases tail : List.mapM (produceSlot p trees) jobs with
      | error e => simp [head, tail] at made
      | ok rest =>
        simp [head, tail] at made
        subst slots
        exact .cons (produceSlot_source head) (ih tail)

theorem Plan.produce_source {p : Plan} {out} (made : p.produce = .ok out) : Produced.Source p out := by
  have finish (trees : Option (LocalTrees.Result p.scope))
      (ran : (do let slots ← List.mapM (produceSlot p trees) p.jobs; pure (Produced.mk trees slots)) = .ok out) :
      ∃ slots, out = Produced.mk trees slots ∧ Slots p trees p.jobs slots := by
    cases done : List.mapM (produceSlot p trees) p.jobs with
    | error e => simp [done] at ran
    | ok slots =>
      simp [done] at ran
      exact ⟨slots, ran.symm, produceSlots_source done⟩
  unfold Plan.produce at made
  cases selected : p.mode.trees with
  | false =>
    obtain ⟨slots, rfl, source⟩ := finish none (by simpa [selected] using made)
    exact ⟨by simp [selected], source⟩
  | true =>
    cases tree : LocalTrees.produce p.scope with
    | error e => simp [selected, tree] at made
    | ok value =>
      obtain ⟨slots, rfl, source⟩ := finish (some value) (by simpa [selected, tree] using made)
      exact ⟨by simpa only [selected, ↓reduceIte] using ⟨value, tree, rfl⟩, source⟩

theorem Slot.Source.native {p trees job slot} (source : Slot.Source p trees job slot) :
    slot.native = p.mode.external job.kind := by
  rcases source with ⟨same, source⟩
  unfold Slot.native Mode.external
  cases owner : p.mode.owner job.kind <;> simp only [owner] at source ⊢
  · simp [source]
  · obtain ⟨_, _, _, _, found⟩ := source
    simp [found]
  · obtain ⟨_, _, found⟩ := source
    simp [found]
  · obtain ⟨_, _, found⟩ := source
    simp [found]

theorem Slots.native_schedule {p trees jobs slots} (source : Slots p trees jobs slots) :
    (slots.filter Slot.native).map Slot.job = jobs.filter (fun j => p.mode.external j.kind) := by
  induction source with
  | nil => rfl
  | @cons job slot jobs slots head _ ih =>
    rw [List.filter_cons, List.filter_cons, head.native]
    cases p.mode.external job.kind <;> simp [head.1, ih]

theorem Slots.at {p trees jobs slots} (source : Slots p trees jobs slots)
    {index : Nat} {job : Job} (found : jobs[index]? = some job) :
    ∃ slot, slots[index]? = some slot ∧ Slot.Source p trees job slot := by
  induction source generalizing index with
  | nil => simp at found
  | @cons j slot jobs slots head tail ih =>
    cases index with
    | zero =>
      cases Option.some.inj found
      exact ⟨slot, rfl, head⟩
    | succ index => exact ih found

/-- Successful completion has a local or external origin at every slot. No
negative prefix can inhabit this relation. -/
inductive Aligned : List Slot → List Receipt → List Receipt → Prop where
  | nil : Aligned [] [] []
  | owned : slot.localResult = some result → Aligned slots residual rows →
      Aligned (slot :: slots) residual (result.receipt :: rows)
  | native : slot.localResult = none → Aligned slots residual rows →
      Aligned (slot :: slots) (row :: residual) (row :: rows)

private theorem readEnriched_aligned {prepared slots rows residual}
    (read : readEnriched slots rows = some residual)
    (shapes : ExactNativeReceiptShapes prepared (slots.map Slot.job) rows) :
    Aligned slots residual rows := by
  induction slots generalizing rows residual with
  | nil =>
    cases rows with
    | nil => cases Option.some.inj read; exact .nil
    | cons => cases read
  | cons slot slots ih =>
    cases rows with
    | nil => cases read
    | cons row rows =>
      rcases shapes with ⟨head, tail⟩
      cases selected : slot.localResult with
      | some result =>
        by_cases same : row = result.receipt
        · subst row
          exact .owned selected (ih (by simpa [readEnriched, selected] using read) tail)
        · simp [readEnriched, selected, same] at read
      | none =>
        have checked := head.1
        rcases checked with ⟨job, ok, _⟩
        simp only [readEnriched, selected, job, ok, ↓reduceIte] at read
        cases rest : readEnriched slots rows with
        | none => simp [rest] at read
        | some residual' =>
          cases (by simpa [rest] using read : row :: residual' = residual)
          exact .native selected (ih rest tail)

private theorem weave_read {slots rows residual} (made : weave slots residual = .ok rows) :
    readEnriched slots rows = some residual := by
  induction slots generalizing rows residual with
  | nil =>
    cases residual with
    | nil => cases Except.ok.inj made; rfl
    | cons => cases made
  | cons slot slots ih =>
    cases selected : slot.localResult with
    | some result =>
      cases tail : weave slots residual with
      | error err => simp [weave, selected, tail] at made
      | ok rows' =>
        simp [weave, selected, tail] at made
        subst rows
        simp [readEnriched, selected, ih tail]
    | none =>
      cases residual with
      | nil => simp [weave, selected] at made
      | cons row residual =>
        by_cases same : row.job = slot.job
        · cases ok : row.ok with
          | false =>
            cases residual with
            | nil =>
              simp [weave, selected, same, ok] at made
              subst rows
              simp [readEnriched, selected, same, ok]
            | cons => simp [weave, selected, same, ok] at made
          | true =>
            cases tail : weave slots residual with
            | error err => simp [weave, selected, same, ok, tail] at made
            | ok rows' =>
              simp [weave, selected, same, ok, tail] at made
              subst rows
              simp [readEnriched, selected, same, ok, ih tail]
        · simp [weave, selected, same] at made

theorem Plan.materialize_source {p : Plan} {out : Produced p} {residual packet}
    (made : p.materialize out residual = .ok packet) :
    packet.produced = out ∧ packet.residual = residual ∧
      packet.enrichedResidual packet.receipts = some residual := by
  unfold Plan.materialize at made
  cases rows : weave out.slots residual with
  | error err => simp [rows] at made
  | ok rows' =>
    simp [rows] at made
    subst packet
    exact ⟨rfl, rfl, weave_read rows⟩

private theorem read_weave {slots rows residual} (read : readEnriched slots rows = some residual) :
    weave slots residual = .ok rows := by
  induction slots generalizing rows residual with
  | nil =>
    cases rows with
    | nil => cases Option.some.inj read; rfl
    | cons => cases read
  | cons slot slots ih =>
    cases rows with
    | nil => cases read
    | cons row rows =>
      cases selected : slot.localResult with
      | some result =>
        by_cases same : row = result.receipt
        · subst row
          have tail := ih (by simpa [readEnriched, selected] using read)
          simp [weave, selected, tail]
        · simp [readEnriched, selected, same] at read
      | none =>
        by_cases same : row.job = slot.job
        · cases ok : row.ok with
          | false =>
            cases rows with
            | nil =>
              have eq : [row] = residual := by simpa [readEnriched, selected, same, ok] using read
              subst residual
              simp [weave, selected, same, ok]
            | cons => simp [readEnriched, selected, same, ok] at read
          | true =>
            cases tail : readEnriched slots rows with
            | none => simp [readEnriched, selected, same, ok, tail] at read
            | some rest =>
              have eq : row :: rest = residual := by
                simpa [readEnriched, selected, same, ok, tail] using read
              subst residual
              simp [weave, selected, same, ok, ih tail]
        · simp [readEnriched, selected, same] at read

/-- After successful Script enrichment the same producer packet materializes
with the actual enriched residual. The source-owned rows are identical. -/
theorem Materialized.rebind {p : Plan} {packet : Materialized p} {rows}
    (guard : packet.checkEnriched rows = true) :
    ∃ residual revised, p.materialize packet.produced residual = .ok revised ∧ revised.receipts = rows := by
  have reached : (readEnriched packet.produced.slots rows).isSome = true := guard
  obtain ⟨residual, read⟩ := Option.isSome_iff_exists.mp reached
  have woven := read_weave read
  exact ⟨residual, ⟨packet.produced, residual, rows⟩, by simp [Plan.materialize, woven], rfl⟩

theorem Materialized.enrichment_read {p : Plan} {packet : Materialized p} {rows}
    (guard : packet.checkEnriched rows = true) : ∃ rest, packet.enrichedResidual rows = some rest := by
  change (packet.enrichedResidual rows).isSome = true at guard
  exact Option.isSome_iff_exists.mp guard

theorem Aligned.residual_shapes {prepared slots residual rows} (aligned : Aligned slots residual rows)
    (shapes : ExactNativeReceiptShapes prepared (slots.map Slot.job) rows) :
    ExactNativeReceiptShapes prepared ((slots.filter Slot.native).map Slot.job) residual := by
  induction aligned with
  | nil => trivial
  | owned found tail ih =>
    simpa [Slot.native, found] using ih shapes.2
  | native found tail ih =>
    simpa [Slot.native, found, ExactNativeReceiptShapes] using And.intro shapes.1 (ih shapes.2)

theorem Aligned.localAt {slots residual rows} (aligned : Aligned slots residual rows)
    {index : Nat} {slot : Slot} {value : LocalResult}
    (atSlot : slots[index]? = some slot) (owned : slot.localResult = some value) :
    rows[index]? = some value.receipt := by
  induction aligned generalizing index with
  | nil => simp at atSlot
  | owned found tail ih =>
    cases index with
    | zero =>
      cases Option.some.inj atSlot
      cases Option.some.inj (found.symm.trans owned)
      rfl
    | succ index => exact ih atSlot
  | native found tail ih =>
    cases index with
    | zero =>
      cases Option.some.inj atSlot
      cases found.symm.trans owned
    | succ index => exact ih atSlot

theorem Slots.jobs_eq {p trees jobs slots} (source : Slots p trees jobs slots) :
    slots.map Slot.job = jobs := by
  induction source with
  | nil => rfl
  | cons head _ tail => simp [head.1, tail]

theorem Materialized.aligned {p : Plan} {packet : Materialized p} {rows residual}
    (source : Produced.Source p packet.produced) (read : packet.enrichedResidual rows = some residual)
    (shapes : ExactNativeReceiptShapes p.scope.prepared p.jobs rows) :
    Aligned packet.produced.slots residual rows ∧ ExactNativeReceiptShapes p.scope.prepared p.residualJobs residual := by
  rw [← source.slots.jobs_eq] at shapes
  have aligned := readEnriched_aligned read shapes
  refine ⟨aligned, ?_⟩
  simpa only [Plan.residualJobs, ← source.slots.native_schedule] using aligned.residual_shapes shapes

end Zcash.Validation.Historical.LocalState
