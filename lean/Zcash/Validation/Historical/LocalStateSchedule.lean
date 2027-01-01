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
  cases kind <;> simp [Mode.owner, LocalTrees.owns] <;> split <;> simp_all

theorem Plan.residual_in_original_order (p : Plan) : p.residualJobs.Sublist p.jobs :=
  List.filter_sublist

theorem Plan.residual_no_verdicts {p : Plan} (selected : p.mode.verdicts = true)
    {job : Job} (listed : job ∈ p.residualJobs) :
    job.kind ≠ .header ∧ job.kind ≠ .scripts ∧ job.kind ≠ .historyAuthCommitment := by
  have residual := (Plan.mem_residualJobs.mp listed).2
  refine ⟨?_, ?_, ?_⟩ <;> intro k <;> simp [k, Mode.owner, selected] at residual

/-- The append and the combined header commitment are different operations.
Selecting the local verdict does not select history append ownership. -/
theorem Plan.residual_historyAppend {p : Plan} (nativeTrees : p.mode.trees = false)
    {job : Job} (kind : job.kind = .historyAppend) (listed : job ∈ p.jobs) :
    job ∈ p.residualJobs :=
  Plan.mem_residualJobs.mpr ⟨listed, by simp [Mode.owner, kind, nativeTrees]⟩

theorem Plan.residual_no_orchardRecovery {p : Plan} (selected : p.mode.orchardRecovery = true)
    {job : Job} (listed : job ∈ p.residualJobs) : job.kind ≠ .orchardCoinbaseRecovery := by
  intro k
  have residual := (Plan.mem_residualJobs.mp listed).2
  simp [k, Mode.owner, selected] at residual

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
    | .orchardRecovery => ∃ w, LocalOrchardRecovery.produce p.scope job = .ok w ∧
        slot.localResult = some (.orchard w)
    | .header => ∃ w, LocalHeader.produce p.scope job = .ok w ∧
        slot.localResult = some (.header w)
    | .scripts => ∃ w, LocalScript.produce p.scope job = .ok w ∧
        slot.localResult = some (.scripts w)
    | .commitment => ∃ w, LocalCommitment.produce p.scope job = .ok w ∧
        slot.localResult = some (.commitment w)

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
  cases owner : p.mode.owner job.kind
  case native =>
    simp [owner] at made
    cases made
    exact ⟨rfl, by simp [owner]⟩
  case tree =>
    cases trees with
    | none => simp [owner, throw, throwThe, Option.bind] at made
    | some tree =>
      cases row : tree.receipt job with
      | none => simp [owner, row, throw, throwThe, Option.bind] at made
      | some r =>
        simp [owner, row, Option.bind] at made
        cases made
        exact ⟨rfl, by simpa only [owner] using ⟨tree, r, rfl, row, rfl⟩⟩
  case saplingRecovery =>
    cases result : LocalSaplingRecovery.produce p.scope.commitments.projection p.scope.prepared job <;>
      simp [owner, result] at made
    cases made
    exact ⟨rfl, by rw [owner]; exact ⟨_, result, rfl⟩⟩
  case ironwoodRecovery =>
    cases result : LocalIronwoodRecovery.produce p.scope job <;> simp [owner, result] at made
    cases made
    exact ⟨rfl, by rw [owner]; exact ⟨_, result, rfl⟩⟩
  case orchardRecovery =>
    cases result : LocalOrchardRecovery.produce p.scope job <;> simp [owner, result] at made
    cases made
    exact ⟨rfl, by rw [owner]; exact ⟨_, result, rfl⟩⟩
  case header =>
    cases result : LocalHeader.produce p.scope job <;> simp [owner, result] at made
    cases made
    exact ⟨rfl, by rw [owner]; exact ⟨_, result, rfl⟩⟩
  case scripts =>
    cases result : LocalScript.produce p.scope job <;> simp [owner, result] at made
    cases made
    exact ⟨rfl, by rw [owner]; exact ⟨_, result, rfl⟩⟩
  case commitment =>
    cases result : LocalCommitment.produce p.scope job <;> simp [owner, result] at made
    cases made
    exact ⟨rfl, by rw [owner]; exact ⟨_, result, rfl⟩⟩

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

private theorem Slot.Source.produce {p trees job slot} (source : Slot.Source p trees job slot) :
    produceSlot p trees job = .ok slot := by
  rcases source with ⟨same, source⟩
  cases owner : p.mode.owner job.kind <;> rw [owner] at source
  · cases slot
    simp_all [produceSlot]
  · obtain ⟨tree, row, rfl, found, result⟩ := source
    cases slot
    simp_all [produceSlot, Option.bind]
  all_goals
    obtain ⟨w, made, result⟩ := source
    cases slot
    simp_all [produceSlot]

private theorem produceSlots_complete {p trees jobs}
    (source : ∀ job ∈ jobs, ∃ slot, Slot.Source p trees job slot) :
    ∃ slots, List.mapM (produceSlot p trees) jobs = .ok slots := by
  induction jobs with
  | nil => exact ⟨[], rfl⟩
  | cons job jobs ih =>
    obtain ⟨slot, head⟩ := source job (List.mem_cons_self ..)
    obtain ⟨rest, tail⟩ := ih (fun job mem => source job (List.mem_cons_of_mem _ mem))
    exact ⟨slot :: rest, by simp [List.mapM_cons, head.produce, tail]⟩

/-- Assemble the executable schedule from the exact selected tree value and
individually justified original slots. This is the structural step used by
the source-domain completeness theorem. -/
theorem Plan.produce_of_slots {p : Plan} {trees : Option (LocalTrees.Result p.scope)}
    (tree : if p.mode.trees then ∃ value, LocalTrees.produce p.scope = .ok value ∧ trees = some value
      else trees = none)
    (source : ∀ job ∈ p.jobs, ∃ slot, Slot.Source p trees job slot) :
    ∃ out, p.produce = .ok out := by
  obtain ⟨slots, done⟩ := produceSlots_complete source
  refine ⟨⟨trees, slots⟩, ?_⟩
  cases selected : p.mode.trees with
  | false =>
    have absent : trees = none := by simpa [selected] using tree
    subst trees
    simp [Plan.produce, selected, done]
  | true =>
    obtain ⟨value, made, rfl⟩ := by simpa only [selected, ↓reduceIte] using tree
    simp [Plan.produce, selected, made, done]

theorem Slot.Source.native {p trees job slot} (source : Slot.Source p trees job slot) :
    slot.native = p.mode.external job.kind := by
  rcases source with ⟨same, source⟩
  unfold Slot.native Mode.external
  cases owner : p.mode.owner job.kind <;> simp only [owner] at source ⊢
  · simp [source]
  · obtain ⟨_, _, _, _, found⟩ := source
    simp [found]
  all_goals
    obtain ⟨_, _, found⟩ := source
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

private theorem weave_complete {prepared slots residual}
    (shapes : ExactNativeReceiptShapes prepared ((slots.filter Slot.native).map Slot.job) residual) :
    ∃ rows, weave slots residual = .ok rows := by
  induction slots generalizing residual with
  | nil =>
    cases residual with
    | nil => exact ⟨[], rfl⟩
    | cons => exact shapes.elim
  | cons slot slots ih =>
    cases selected : slot.localResult with
    | some result =>
      obtain ⟨rows, made⟩ := ih (by simpa [Slot.native, selected] using shapes)
      exact ⟨result.receipt :: rows, by simp [weave, selected, made]⟩
    | none =>
      cases residual with
      | nil => simp [Slot.native, selected, ExactNativeReceiptShapes] at shapes
      | cons row rest =>
        have shaped : SourceReceiptShape prepared slot.job row ∧
            ExactNativeReceiptShapes prepared ((slots.filter Slot.native).map Slot.job) rest := by
          simpa [Slot.native, selected, ExactNativeReceiptShapes] using shapes
        obtain ⟨rows, made⟩ := ih shaped.2
        exact ⟨row :: rows, by simp [weave, selected, shaped.1.1.1, shaped.1.1.2.1, made]⟩

/-- Every successful, positionally exact residual reply vector can be
materialized; no external receipt is required for a selected local slot. -/
theorem Plan.materialize_complete {p : Plan} {out : Produced p} {residual}
    (produced : p.produce = .ok out)
    (shapes : ExactNativeReceiptShapes p.scope.prepared p.residualJobs residual) :
    ∃ packet, p.materialize out residual = .ok packet := by
  have source := (Plan.produce_source produced).slots
  rw [Plan.residualJobs, ← source.native_schedule] at shapes
  obtain ⟨rows, made⟩ := weave_complete shapes
  exact ⟨⟨out, residual, rows⟩, by simp [Plan.materialize, made]⟩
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

private theorem weave_shapes {p trees jobs slots rows residual}
    (source : Slots p trees jobs slots) (woven : weave slots residual = .ok rows)
    (shapes : ExactNativeReceiptShapes p.scope.prepared
      ((slots.filter Slot.native).map Slot.job) residual)
    (localShape : ∀ {job slot result}, Slot.Source p trees job slot →
      slot.localResult = some result → SourceReceiptShape p.scope.prepared job result.receipt) :
    ExactNativeReceiptShapes p.scope.prepared jobs rows := by
  induction source generalizing residual rows with
  | nil =>
    cases residual with
    | nil => cases Except.ok.inj woven; trivial
    | cons => exact shapes.elim
  | @cons job slot jobs slots head _ ih =>
    cases owned : slot.localResult with
    | some result =>
      have tail : ExactNativeReceiptShapes p.scope.prepared
          ((slots.filter Slot.native).map Slot.job) residual := by
        simpa [Slot.native, owned] using shapes
      cases made : weave slots residual with
      | error error => simp [weave, owned, made] at woven
      | ok rest =>
        have same : result.receipt :: rest = rows := by simpa [weave, owned, made] using woven
        exact same ▸ And.intro (localShape head owned) (ih made tail)
    | none =>
      cases residual with
      | nil => simp [Slot.native, owned, ExactNativeReceiptShapes] at shapes
      | cons row rest =>
        have shaped : SourceReceiptShape p.scope.prepared slot.job row ∧
            ExactNativeReceiptShapes p.scope.prepared ((slots.filter Slot.native).map Slot.job) rest := by
          simpa [Slot.native, owned, ExactNativeReceiptShapes] using shapes
        have echoed := shaped.1.1.1
        have ok := shaped.1.1.2.1
        cases made : weave slots rest with
        | error error => simp [weave, owned, echoed, ok, made] at woven
        | ok tail =>
          have same : row :: tail = rows := by simpa [weave, owned, echoed, ok, made] using woven
          exact same ▸ And.intro (head.1 ▸ shaped.1) (ih made shaped.2)

/-- Successful residual shapes and the selected local producers' own
compatibility shapes suffice for the complete ordered fold input. -/
theorem Plan.materialize_shapes {p : Plan} {out : Produced p} {residual packet}
    (produced : p.produce = .ok out)
    (woven : p.materialize out residual = .ok packet)
    (shapes : ExactNativeReceiptShapes p.scope.prepared p.residualJobs residual)
    (localShape : ∀ {job slot result}, Slot.Source p out.trees job slot →
      slot.localResult = some result → SourceReceiptShape p.scope.prepared job result.receipt) :
    Aligned out.slots residual packet.receipts ∧
      ExactNativeReceiptShapes p.scope.prepared p.jobs packet.receipts := by
  have source := (Plan.produce_source produced).slots
  rw [Plan.residualJobs, ← source.native_schedule] at shapes
  obtain ⟨out_eq, _, read⟩ := Plan.materialize_source woven
  change readEnriched packet.produced.slots packet.receipts = some residual at read
  rw [out_eq] at read
  have all := weave_shapes source (read_weave read) shapes localShape
  refine ⟨readEnriched_aligned (prepared := p.scope.prepared) read ?_, all⟩
  rwa [source.jobs_eq]

theorem Materialized.aligned {p : Plan} {packet : Materialized p} {rows residual}
    (source : Produced.Source p packet.produced) (read : packet.enrichedResidual rows = some residual)
    (shapes : ExactNativeReceiptShapes p.scope.prepared p.jobs rows) :
    Aligned packet.produced.slots residual rows ∧ ExactNativeReceiptShapes p.scope.prepared p.residualJobs residual := by
  rw [← source.slots.jobs_eq] at shapes
  have aligned := readEnriched_aligned read shapes
  refine ⟨aligned, ?_⟩
  simpa only [Plan.residualJobs, ← source.slots.native_schedule] using aligned.residual_shapes shapes

end Zcash.Validation.Historical.LocalState
