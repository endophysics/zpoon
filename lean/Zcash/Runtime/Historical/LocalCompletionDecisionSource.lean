module

public import Zcash.Runtime.Historical.LocalLateDispatch
public import Zcash.Runtime.Historical.LocalSourceReadSlots
public import Zcash.Runtime.Historical.LocalSourceTreeFold
public import Zcash.Runtime.Historical.WorkerCompletionOwnedCommitment
public import Zcash.Runtime.Historical.LocalSourceTreesAgreement
public import Zcash.Runtime.Historical.LocalSourcePreparation
public import Zcash.Runtime.Historical.LocalSourceReadHistory
import Zcash.Runtime.Historical.LocalInactiveCommitments
import all Zcash.Commitments.History.FrontierProofs
import all Zcash.Validation.Historical.HistoryStaged
import all Zcash.Validation.Historical.LocalTrees
import all Zcash.Runtime.Historical.LocalSourceHistory
import all Zcash.Runtime.Historical.LocalSourceReadHistory
import all Zcash.Runtime.Historical.LocalSourceSigops
import all Zcash.Runtime.Historical.WorkerCompletionHistorySource
import all Zcash.Runtime.Historical.WorkerCompletionSource
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.LocalStateSigops
import all Zcash.Runtime.Historical.NoteTreeWire
import all Zcash.Runtime.Historical.LocalCompletionSigops
import all Zcash.Validation.Historical.HistoryExec
import all Zcash.Validation.Historical.HistoryChainProofs
import all Zcash.Validation.Historical.Exec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Upgrades.Historical
open MixedBlockValidation (HeaderChecked HeaderSource SproutReady saplingContext noteContext)

abbrev CompletionDecisionInterpretations : Interpreters :=
  ⟨Sha256.hash, Blake2b256.hash, Sinsemilla.tree, Pedersen.Protocol.tree⟩

private abbrev Concrete := CompletionDecisionInterpretations

private theorem ownedAttachmentFree {p : Plan} {trees job slot value}
    (source : Slot.Source p trees job slot) (owned : slot.localResult = some value) :
    value.receipt.saplingAuthorization = none ∧ value.receipt.saplingV4Authorization = none := by
  have found := source.2
  cases h : p.mode.owner job.kind <;> rw [h] at found
  · cases found.symm.trans owned
  · obtain ⟨tree, row, _, rowAt, eq⟩ := found
    cases Option.some.inj (owned.symm.trans eq)
    cases kind : job.kind <;> simp [LocalTrees.Result.receipt, kind] at rowAt <;>
      try (subst row; exact ⟨rfl,rfl⟩)
    cases hs : tree.history <;> simp [hs] at rowAt
    subst row
    exact ⟨rfl,rfl⟩
  all_goals
    obtain ⟨w, _, eq⟩ := found
    cases Option.some.inj (owned.symm.trans eq)
    exact ⟨rfl,rfl⟩

private theorem attachmentFree {p : Plan} {trees jobs slots rows residual}
    (source : Slots p trees jobs slots) (aligned : LocalState.Aligned slots residual rows)
    (clean : ∀ row ∈ residual, row.saplingAuthorization = none ∧ row.saplingV4Authorization = none) :
    ∀ row ∈ rows, row.saplingAuthorization = none ∧ row.saplingV4Authorization = none := by
  induction aligned generalizing jobs with
  | nil => simp
  | owned owned later ih =>
    cases source with
    | cons h tail =>
      intro r mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ownedAttachmentFree h owned
      · exact ih tail clean r rest
  | native native later ih =>
    cases source with
    | cons h tail =>
      intro r mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact clean _ (List.mem_cons_self ..)
      · exact ih tail (fun r mem => clean r (List.mem_cons_of_mem _ mem)) r rest

private theorem wovenAlignment {check sdk p parent input scope}
    (selected : LocalSelection check (.local sdk) p)
    (prep : LocalSource.Preparation parent input scope) (rows : LocalOriginalRows.Realization p scope) :
    SigopsAlignment scope := by
  let plan := LocalOriginalRows.coveredPlan scope
  obtain ⟨out, produced⟩ : ∃ out : Produced plan, Produced.Source plan out := by
    have source := Plan.produce_source rows.produce
    have owns : ∃ out : Produced (LocalOriginalRows.selectedPlan p scope),
        Produced.Source (LocalOriginalRows.selectedPlan p scope) out := ⟨_, source⟩
    rw [LocalOriginalRows.selectedPlan_eq selected] at owns
    exact owns
  let original := prep.original
  have sources := LocalOriginalRows.statePrimitive_of_produced original produced
  have same := original.binding.2.1
  have occurrences := original.commitments.projection.occurrence_lengths
  refine ⟨(LocalSource.contextCount prep.fold).trans occurrences.symm, ?_⟩
  intro i view coins atView atCoins
  have bound : i < scope.prepared.block.transactions.length := by
    rw [same, ← occurrences]
    exact List.getElem?_eq_some_iff.mp atView |>.choose
  have inRange : i ∈ List.range' 0 scope.prepared.block.transactions.length := by
    simp [List.mem_range', bound]
  have listed : (JobKind.scripts, i) ∈ (plan.jobs.filter (counted ∘ Job.kind)).map site := by
    rw [schedule_sites original.binding.2.2.2]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem inRange)
  obtain ⟨job, jobIn, key⟩ := List.mem_map.mp listed
  have kind : job.kind = .scripts := congrArg Prod.fst key
  have index : job.txIndex = i := congrArg Prod.snd key
  have slot := sources.slot job (List.mem_filter.mp jobIn).1
  rw [show plan.mode.owner job.kind = .scripts by simp [plan, LocalOriginalRows.coveredPlan,
    Mode.owner, kind, AuthorizationMode.covered]] at slot
  obtain ⟨tx, previous, site, _, valid⟩ := slot.input
  have viewEq := Option.some.inj (atView.symm.trans (index ▸ site.occurrence))
  have coinsEq := Option.some.inj (atCoins.symm.trans (index ▸ site.coinsAt))
  by_cases coinbase : i = 0 <;>
    simpa [ScriptExecution.spends, index, ← viewEq, ← coinsEq, coinbase] using LocalSource.validInputs_count valid

private theorem headerChecked {checked : HeaderChecked} (source : HeaderSource Blake2b256.hash checked) :
    MixedBlockValidation.checkHeader Blake2b256.hash checked.scope = .ok checked :=
  WorkerCompletion.HeaderSource.checked source

set_option maxHeartbeats 1800000 in
private theorem beforeHistory_of_rows {check sdk p parent input scope job noteJob ready}
    (selected : LocalSelection check (.local sdk) p)
    (prep : LocalSource.Preparation parent input scope)
    (noteInitial : NoteTreeValidation.InitialRootAgreement CompletionDecisionInterpretations.sinsemilla)
    (rows : LocalOriginalRows.Realization p scope)
    (sprouted : MixedBlockValidation.prepareSprout scope = .ok ready)
    (treeABI : noteJob < NoteTree.Wire.jobBound) :
    ∃ (tree : LocalTrees.Result scope) (completed : Completion)
      (prior : BeforeHistory CompletionDecisionInterpretations p.receiptMode job noteJob scope rows.finishedRows ready completed),
      LocalTrees.Source scope tree ∧ completed = tree.install rows.fold ∧
      CheckedHistory.selectWindows scope.prepared = .ok prior.notes.selected ∧
      HeaderSource Blake2b256.hash prior.header ∧
      prior.header.combined.all (fun value => completed.blockCommitment == some value) = true := by
  let plan := LocalOriginalRows.selectedPlan p scope
  let original := prep.original
  have canon := original.binding.2.2.2
  have verdicts : plan.mode.verdicts = true := by change p.state.verdicts = true; rw [selected.state]; rfl
  have trees : plan.mode.trees = true := by change p.state.trees = true; rw [selected.state]; rfl
  have recovery : plan.mode.recovery = true := by change p.state.recovery = true; rw [selected.state]; rfl
  have orchardRecovery : plan.mode.orchardRecovery = true := by
    change p.state.orchardRecovery = true; rw [selected.state]; rfl
  have produced := Plan.produce_source rows.produce
  have actual := produced.trees
  change (if plan.mode.trees then ∃ tree, LocalTrees.produce scope = .ok tree ∧ rows.produced.trees = some tree else _) at actual
  simp only [trees, ↓reduceIte] at actual
  obtain ⟨tree, made, picked⟩ := actual
  have source := LocalTrees.produce_sound original made
  have stages := LocalTrees.produce_steps made
  have sameReady : ready = tree.sproutReady := by
    apply Option.some.inj
    exact Plan.sproutBinding rows.produce (fun _ => rfl) (by simp [sprouted, Functor.map, Except.map]) picked
  subst ready
  have owned := LocalSource.treeSlots produced picked rows.aligned rows.shapes trees
  obtain ⟨sprout, trace, sapling, orchard, ironwood, history⟩ :=
    LocalSource.treeFoldExact (p := plan) canon source rows.folded owned
  let completed := tree.install rows.fold
  have completionEq : completed = { rows.fold with sprout := tree.sprout.current, trace := tree.sprout.trace } := by
    simp [completed, LocalTrees.Result.install, ← sapling, ← orchard, ← ironwood, ← history]
  have selectedSprout : MixedBlockValidation.selectSprout (some tree.sproutReady) rows.fold = .ok completed := by
    rw [completionEq]
    exact (LocalSource.treeSproutAgreement tree rows.fold sprout trace).checked
  obtain ⟨sRecovery, ⟨prim, iRecovery⟩, _⟩ := WorkerCompletion.LocalSourceRecovery.ofProduced original
    recovery orchardRecovery rows.produce rows.materialize rows.folded (fun row mem => rows.toSchedules.cleanRecovery mem)
  have align := wovenAlignment selected prep rows
  have counts := plan.materialize_sigops original verdicts align.build rows.produce rows.aligned rows.shapes rows.zeroSigops
  have countAgreement := (SigopsEvidence.owned align.build counts).checked
  obtain ⟨⟨headerScope, combined⟩, sameScope, sourceHeader, agreement⟩ :=
    materializedHeader verdicts original canon rows.produce rows.aligned rows.folded
  change headerScope = scope at sameScope
  subst headerScope
  let header : HeaderChecked := ⟨scope, combined⟩
  let ideal := Blake2b256.Batch.ideal Concrete.blake
  have truthful := Blake2b256.Batch.ideal_truthful Concrete.blake
  have headerOk : MixedBlockValidation.checkHeaderM (m := Id) ideal job scope = .ok header := by
    rw [MixedBlockValidation.checkHeaderM_truthful Concrete.blake _ truthful]
    exact headerChecked sourceHeader
  have script := (ScriptExecution.checkM_eq_pure Concrete.blake ideal truthful job
    scope.commitments.projection scope.prepared rows.finishedRows).trans rows.scripts.checked
  obtain ⟨inventory, joined⟩ := (rows.joinSplit (m := Concrete) rfl original.commitments.projection).checked
  have blockSize := original.admission.shape.1
  have joins := (JoinSplitPlan.checkM_eq_pure Sha256.hash Concrete.blake MixedBlockValidation.joinSplitSha ideal
    (Sha256.Batch.ideal_truthful _) truthful job scope.prepared scope.commitments.projection rows.finishedRows
    (JoinSplitPlan.budget_of_source Concrete.blake original.commitments.projection blockSize)).trans joined
  obtain ⟨inputs, notePrepare, orchardBuilt, ironwoodBuilt⟩ := stages.action
  let merge := Zcash.Pools.Orchard.NoteTree.combine Concrete.sinsemilla
  let empty := Zcash.Pools.Orchard.NoteTree.Plan.eval merge NoteTreeValidation.emptyRoots
  have root : Zcash.Pools.Orchard.Statement.encodeBase empty.root = Zcash.Pools.Orchard.Historical.emptyRoot := by
    rw [(NoteTreeValidation.emptyRoots_correct Concrete.sinsemilla).root]
    exact noteInitial
  have orchardEval : Zcash.Pools.Orchard.NoteTree.Plan.eval merge
      (NoteTreeValidation.usePool empty rows.fold.orchard inputs.orchard) = .ok rows.fold.orchard := by
    cases a : inputs.orchard with
    | none => simp [NoteTreeValidation.usePool]
    | some i => simpa only [a, NoteTreeValidation.usePool, orchard] using orchardBuilt
  have ironwoodEval : Zcash.Pools.Orchard.NoteTree.Plan.eval merge
      (NoteTreeValidation.usePool empty rows.fold.ironwood inputs.ironwood) = .ok rows.fold.ironwood := by
    cases b : inputs.ironwood with
    | none => simp [NoteTreeValidation.usePool]
    | some i => simpa only [b, NoteTreeValidation.usePool, ironwood] using ironwoodBuilt
  have noteEval : Zcash.Pools.Orchard.NoteTree.Plan.eval merge (NoteTreeValidation.plan inputs rows.fold) =
      .ok rows.fold := by
    by_cases absent : inputs.orchard.isNone && inputs.ironwood.isNone
    · simp [NoteTreeValidation.plan, absent]
    · have compare : NoteTreeValidation.compareTrees rows.fold rows.fold.orchard rows.fold.ironwood = .ok rows.fold := by
        cases rows.fold
        simp [NoteTreeValidation.compareTrees]
      dsimp only [empty] at root orchardEval ironwoodEval
      simpa [NoteTreeValidation.plan, absent, root, orchardEval, ironwoodEval] using compare
  obtain ⟨windows, _, _, _, windowsOk, _, _, _, _⟩ := source.history
  let notes : MixedBlockValidation.NoteFinalization := ⟨windows, inputs, rows.fold⟩
  obtain ⟨folded, notFailed⟩ := rows.folded.finishFacts
  have sCheck : SaplingRecovery.check scope.commitments.projection scope.prepared rows.finishedRows
      rows.fold.recovered = .ok () := sRecovery.checked
  have iCheck : IronwoodRecovery.check scope.commitments.projection scope.prepared rows.finishedRows
      rows.fold.ironwoodRecovered = .ok () := iRecovery.checked
  have notePlan : NotesBeforeInstall p.receiptMode scope rows.finishedRows notes := by
    change MixedBlockValidation.planNotesFor p.receiptMode scope rows.finishedRows = .ok notes
    cases last : rows.finishedRows.getLast? <;>
      simp [MixedBlockValidation.planNotesFor, windowsOk, notePrepare, NoteTreeValidation.failedAppendFor,
        MixedBlockValidation.saplingRefusedFor, last, notFailed, CheckedHistory.readCompletionFor, folded,
        countAgreement, sCheck, iCheck, notes, bind, Except.bind, pure, Except.pure, Except.mapError]
  obtain ⟨sInput, sPrepared, _, _⟩ := SaplingTreeValidation.plan_success stages.sapling
  have saplingRun := SaplingTreeValidation.prepare_run_ideal Concrete.pedersen (saplingContext noteJob scope)
    treeABI scope.prepared scope.commitments.projection sInput sPrepared
  rw [stages.sapling] at saplingRun
  have noteRun := NoteTreeValidation.prepare_run_ideal Concrete.sinsemilla (noteContext noteJob scope)
    treeABI scope.prepared scope.commitments.projection inputs rows.fold notePrepare
  rw [noteEval] at noteRun
  have clean := attachmentFree produced.slots rows.aligned (fun r mem => rows.toSchedules.cleanAuthorization mem)
  have modern : p.receiptMode.localSapling = true := by rw [selected.receiptMode]; rfl
  have cmp : MixedBlockValidation.compareSapling rows.fold tree.sapling = .ok rows.fold := by
    rw [← sapling]
    cases rows.fold
    simp [MixedBlockValidation.compareSapling]
  exact ⟨tree, completed, ⟨header,notes,tree.sapling,inventory,rows.fold,rows.fold,
    headerOk,saplingRun,notePlan,modern,
    List.all_eq_true.mpr (fun r mem => by simp [(clean r mem).1]),
    List.all_eq_true.mpr (fun r mem => by simp [(clean r mem).2]),
    script,joins,noteRun,cmp,selectedSprout,rfl⟩, source,rfl,windowsOk,sourceHeader,agreement⟩

section History

open Zcash.Commitments.History Zcash.Commitments.Historical
open CheckedHistory (Selection PoolRoots retainedPlan candidateLeaf candidateLeafForRoots nextPlan)
open HistoryStaged (PlanGeometry)

private theorem occupiedCount_eq_popCountAux (fuel n : Nat) (bound : n < 2 ^ fuel) :
    occupiedCount n = popCountAux fuel n := by
  induction fuel generalizing n with
  | zero =>
    have zero : n = 0 := by simpa using bound
    simp [zero, occupiedCount, popCountAux]
  | succ k ih =>
    by_cases zero : n = 0
    · subst n
      have tail := ih 0 (Nat.two_pow_pos k)
      simpa [occupiedCount, popCountAux] using tail
    · have half : n / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at bound
        omega
      rw [occupiedCount, ite_eq_right zero, popCountAux, ih _ half]

private theorem layoutPositions {start base ends count layouts}
    (exactLayout : ExactLayout start base layouts ends count) :
    (layouts.map PeakLayout.position).Pairwise (· < ·) ∧
      ∀ p ∈ layouts, base ≤ p.position ∧ p.position < count := by
  induction exactLayout with
  | nil => simp
  | @cons start level base rest ends count _ ih =>
    have positive : 0 < perfectNodes level := by
      have := Nat.two_pow_pos level
      unfold perfectNodes
      omega
    have le : base + perfectNodes level ≤ count := by
      have grows {s b ls e n} (next : ExactLayout s b ls e n) : b ≤ n := by
        induction next with
        | nil => rfl
        | cons _ ih => exact Nat.le_trans (Nat.le_add_right ..) ih
      exact grows (by assumption)
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons]
    refine ⟨⟨?_, ih.1⟩, ?_⟩
    · intro n found
      obtain ⟨peak, listed, rfl⟩ := List.mem_map.mp found
      have := (ih.2 peak listed).1
      omega
    · rintro p (rfl | listed)
      · dsimp only
        omega
      · obtain ⟨lo,hi⟩ := ih.2 p listed
        exact ⟨by omega,hi⟩

private theorem cachePeaksFacts {format start wires peaks}
    (source : SourceCachePeaks format start wires peaks) :
    wires.map HistoryPeak.index = peaks.map (PeakLayout.position ∘ Peak.layout) ∧
      ∀ wire ∈ wires, ∃ peak ∈ peaks, wire.index = peak.layout.position ∧ wire.entry.size = format.entryBytes := by
  induction source with
  | nil => simp
  | cons first _ ih =>
    refine ⟨by simp [first.index, ih.1], ?_⟩
    intro w mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,List.mem_cons_self ..,first.index,first.width⟩
    · obtain ⟨p,hit,idx,width⟩ := ih.2 _ later
      exact ⟨p,List.mem_cons_of_mem _ hit,idx,width⟩

private theorem noDuplicate_of_pairwise {values : List Nat} (ordered : values.Pairwise (· < ·)) :
    noDuplicateIndices values = true := by
  induction ordered with
  | nil => rfl
  | @cons a values prior _ ih =>
    have absent : a ∉ values := fun member => Nat.lt_irrefl _ (prior _ member)
    simp [noDuplicateIndices, ih, absent]

private theorem orderedPeaks_of_pairwise {peaks : List HistoryPeak} (previous : Option Nat)
    (ordered : (peaks.map HistoryPeak.index).Pairwise (· < ·))
    (above : ∀ a, previous = some a → ∀ peak ∈ peaks, a < peak.index) :
    orderedPeaks previous peaks = true := by
  induction peaks generalizing previous with
  | nil => cases previous <;> rfl
  | cons p rest ih =>
    obtain ⟨next, tail⟩ := List.pairwise_cons.mp ordered
    have remaining := ih (some p.index) tail (fun a h peak mem =>
      Option.some.inj h ▸ next _ (List.mem_map_of_mem mem))
    cases previous with
    | none => exact remaining
    | some a => simp [orderedPeaks, remaining, above a rfl p (List.mem_cons_self ..)]

private theorem cacheWellFormed {epoch start last h frontier} (cache : SourceCache epoch start last h frontier) :
    wellFormed h = true := by
  obtain ⟨indices, encoded⟩ := cachePeaksFacts cache.entries
  rw [← List.map_map, cache.layout] at indices
  obtain ⟨ordered, spans⟩ := layoutPositions (peakLayout_exact h.leafCount)
  have indicesOrdered := indices.symm ▸ ordered
  have bound : h.leafCount < 2 ^ 64 := by
    have small := cache.nativeNodeCount_le
    have enough := persistentNodes_ge_leaves h.leafCount
    rw [cache.persistent] at small
    omega
  have pop : popCount h.leafCount = (peakLayout h.leafCount).length := by
    rw [popCount, ← occupiedCount_eq_popCountAux 64 _ bound, peakLayout_length]
    exact (occupiedLevelsFrom_length _ _).symm
  have sameLength := congrArg List.length indices
  simp only [List.length_map, Array.length_toList] at sameLength
  simp only [wellFormed, expectedNodes, pop, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine ⟨cache.nonempty, cache.persistent.trans (by rw [persistentNodes_eq, peakLayout_length]),
    sameLength, sameLength.trans_le ((peakLayout_space cache.capacity).trans (by decide)),
    noDuplicate_of_pairwise indicesOrdered, orderedPeaks_of_pairwise none indicesOrdered (by simp), ?_⟩
  apply List.all_eq_true.mpr
  intro wire hit
  obtain ⟨peak, listed, idx, width⟩ := encoded wire hit
  have inLayout : peak.layout ∈ peakLayout h.leafCount := cache.layout ▸ List.mem_map_of_mem listed
  simp [idx, cache.persistent, (spans _ inLayout).2, cache.branch, cache.branchWidth, width]

set_option maxHeartbeats 1300000 in
private theorem historyShapeAndGeometry {parent input scope windows fold} {tree : LocalTrees.Result scope}
    (prep : LocalSource.Preparation parent input scope) (domain : LocalSource.HistoryReadDomain parent input)
    (read : LocalTrees.HistorySource scope.prepared tree.roots tree.history)
    (selected : CheckedHistory.selectWindows scope.prepared = .ok windows) :
    ∃ (old : Zcash.Commitments.History.Plan Frontier) (candidate : Option (CheckedHistory.Window × Node))
      (retained : Frontier),
      retainedPlan scope.prepared.before windows.retained = .ok old ∧
      Zcash.Commitments.History.Plan.eval Blake2b256.hash old = .ok retained ∧
      candidateLeaf scope.prepared (tree.install fold) windows.next = .ok candidate ∧
      Zcash.Commitments.History.Plan.eval Blake2b256.hash
        (nextPlan (scope.prepared.before.height + 1) retained candidate) = .ok tree.history ∧
      completedHistory scope.prepared (tree.install fold) = .ok tree.history ∧
      PlanGeometry Blake2b256.hash .parent HistoryStaged.maxRounds old ∧
      PlanGeometry Blake2b256.hash .next HistoryStaged.maxRounds
        (nextPlan (scope.prepared.before.height + 1) retained candidate) := by
  let p := scope.prepared
  have bound : p.before = parent := prep.original.binding.1
  subst parent
  obtain ⟨selectedWindows, old, candidate, retained, choice, oldPlan, imported, made, advanced⟩ := read
  cases Except.ok.inj (selected.symm.trans choice)
  obtain ⟨blocks, ancestry, geometry⟩ := domain
  obtain ⟨policy, prior, next, required, roles⟩ := CheckedHistory.selectWindows_sound choice
  have windowEq : windows = sourceWindows p := by
    cases windows
    simp only [sourceWindows, Selection.mk.injEq]
    exact ⟨prior,next⟩
  obtain ⟨leaves, frontier, before⟩ := LocalSource.retained_of_domain (scope := scope) ancestry geometry
  have indexed : RetainedHistory Blake2b256.hash p blocks windows.retained leaves frontier := by
    rw [windowEq]
    exact before
  have same := LocalSource.retained_eq indexed oldPlan imported
  subst frontier
  refine ⟨old,candidate,retained,oldPlan,imported,made,advanced,?_,LocalSource.retainedGeometry indexed oldPlan,?_⟩
  · cases nextWindow : windows.next with
    | none =>
      have absent : candidate = none := by
        simpa [candidateLeafForRoots, nextWindow, pure, Except.pure] using made.symm
      subst candidate
      have empty : tree.history = none := by simpa [nextPlan] using advanced.symm
      have off : p.effective.history.required = false := by rw [required, nextWindow]; rfl
      unfold completedHistory
      rw [off, show (tree.install fold).history = tree.history from rfl, empty]
      rfl
    | some w =>
      rw [nextWindow] at made roles
      obtain ⟨leaf,rfl⟩ := CheckedHistory.candidateLeafForRoots_active made
      obtain ⟨extended,root,stored,append,_,exported,history⟩ := CheckedHistory.nextPlan_active advanced
      obtain ⟨_,_,_,cache⟩ := exportHistory_sound exported
      let base := if w.start = p.before.height + 1 then Frontier.empty else retained
      have cap : cacheCapacity (base.leafCount + 1) = true := LocalSource.appendCapacity append
      have advanceCount : extended.leafCount = base.leafCount + 1 := by
        change Plan.eval Blake2b256.hash (appendPlan w.epoch base leaf) = .ok extended at append
        simp only [appendPlan, cap, Bool.not_true, Bool.false_eq_true, ite_false] at append
        obtain ⟨⟨_,_⟩,_,eq⟩ := (eval_bind_ok _ _ _ _).mp append
        exact (Except.ok.inj eq) ▸ rfl
      have resetCount : (if p.effective.history.reset then decide (stored.leafCount = 1)
          else match p.before.history with | none => false | some prev => decide (stored.leafCount = prev.leafCount + 1)) = true := by
        by_cases first : w.start = p.before.height + 1
        · have reset : p.effective.history.reset = true := roles.2.1.mpr first
          simp only [reset, ite_true, ← cache.leaves, advanceCount, base, first, Frontier.empty, decide_true]
        · have reset : p.effective.history.reset = false :=
            Bool.eq_false_iff.mpr (fun go => first (roles.2.1.mp go))
          have active := roles.2.2 first
          rw [active] at indexed
          cases indexed with
          | active present _ _ _ oldCache _ =>
            simp only [reset, Bool.false_eq_true, ite_false, present, ← cache.leaves, advanceCount, base,
              first, oldCache.leaves, decide_true]
      have expected : expectedHistory scope.prepared stored = true := by
        change (decide (stored.branchId = p.effective.history.branch) && wellFormed stored && _) = true
        have branch : decide (stored.branchId = p.effective.history.branch) = true :=
          decide_eq_true (cache.branch.trans roles.1)
        rw [branch, cacheWellFormed cache]
        exact resetCount
      have on : p.effective.history.required = true := by rw [required, nextWindow]; rfl
      unfold completedHistory
      rw [on, show (tree.install fold).history = tree.history from rfl, history]
      simp only [ite_true, expected]
  · cases nextWindow : windows.next with
    | none =>
      have absent : candidate = none := by
        simpa [candidateLeafForRoots, nextWindow, pure, Except.pure] using made.symm
      rw [absent]
      exact .done
    | some w =>
      rw [nextWindow] at made roles
      obtain ⟨leaf,rfl⟩ := CheckedHistory.candidateLeafForRoots_active made
      obtain ⟨_,_,_,append,_,_,_⟩ := CheckedHistory.nextPlan_active advanced
      let base := if w.start = p.before.height + 1 then Frontier.empty else retained
      have cap : cacheCapacity (base.leafCount + 1) = true := LocalSource.appendCapacity append
      have geometryFor {ys} (source : SourceFrontier Blake2b256.hash w.epoch ys base)
          (baseCap : cacheCapacity base.leafCount = true) :
          PlanGeometry Blake2b256.hash .next HistoryStaged.maxRounds
            (nextPlan (p.before.height+1) retained (some (w,leaf))) := by
        change PlanGeometry Blake2b256.hash .next (32 + 32) ((appendPlan w.epoch base leaf).bind _)
        refine LocalSource.geometryBind (n := 32) (m := 32)
          (LocalSource.geometryWeaken (LocalSource.appendGeometry source cap) (source.peakSpace baseCap)) ?_
        intro ext evaluated
        have tree := appendPlan_sound source evaluated
        have extCap : cacheCapacity ext.leafCount = true := by
          simpa only [tree.leafCount, List.length_append, List.length_singleton, source.leafCount] using cap
        exact LocalSource.geometryBind (m := 0)
          (LocalSource.geometryWeaken (LocalSource.rootGeometry (phase := .next) tree extCap)
            (tree.peakSpace extCap)) fun _ _ =>
              LocalSource.geometryBind (m := 0) (LocalSource.pureGeometry _) (fun _ _ => .done)
      by_cases first : w.start = p.before.height + 1
      · apply geometryFor (ys := [])
        · simpa only [base, first, ↓reduceIte] using SourceFrontier.empty Blake2b256.hash w.epoch
        · simp [base, first, LocalSource.emptyCapacity]
      · rw [roles.2.2 first] at indexed
        have baseCap := LocalSource.retainedCapacity indexed
        cases indexed with
        | active _ _ priorTree _ _ _ =>
          exact geometryFor (by simpa only [base, first, ↓reduceIte] using priorTree)
            (by simpa only [base, first, ↓reduceIte] using baseCap)

end History

private theorem noteInstallShape {scope pool built}
    (source : LocalTrees.ActionSource pool scope built)
    (inactive : NoteTreeValidation.Pool.active pool scope.prepared = false →
      NoteTreeValidation.Pool.commitments pool scope.prepared = 0) :
    (NoteTreeValidation.Pool.commitments pool scope.prepared = 0 →
      built = (NoteTreeValidation.Pool.parent pool scope.prepared.before).current) ∧
    built.leafCount = (NoteTreeValidation.Pool.parent pool scope.prepared.before).current.leafCount +
      NoteTreeValidation.Pool.commitments pool scope.prepared := by
  cases active : NoteTreeValidation.Pool.active pool scope.prepared with
  | false =>
    have kept : built = (NoteTreeValidation.Pool.parent pool scope.prepared.before).current := by
      simpa only [LocalTrees.ActionSource, active, Bool.false_eq_true, ite_false] using source
    exact ⟨fun _ => kept, by rw [kept, inactive active, Nat.add_zero]⟩
  | true =>
    have count := (source.cache active).choose_spec.choose_spec.2.1
    refine ⟨?_,count⟩
    intro zero
    obtain ⟨input, origin, computed⟩ := (show ∃ input, _ from by
      simpa only [LocalTrees.ActionSource, active, ite_true] using source)
    have nil : input.leaves = [] := List.length_eq_zero_iff.mp (origin.needed.trans zero)
    let merge := Zcash.Pools.Orchard.NoteTree.combine LocalTrees.sinsemilla
    let empty := Zcash.Pools.Orchard.NoteTree.Plan.eval merge NoteTreeValidation.emptyRoots
    let root := Zcash.Pools.Orchard.NoteTree.Plan.eval merge
      (Zcash.Pools.Orchard.NoteTree.Frontier.root (NoteTreeStaged.Site.parent input.pool
        (input.frontier.count - 1)) empty input.frontier)
    have rootAt : Zcash.Pools.Orchard.NoteTree.Plan.eval merge
      (Zcash.Pools.Orchard.NoteTree.Frontier.root (NoteTreeStaged.Site.parent input.pool
        (input.frontier.count - 1)) empty input.frontier) = root := rfl
    dsimp only [merge, empty] at rootAt
    have rootEq : Zcash.Pools.Orchard.Statement.encodeBase root = input.parent.root := by
      by_contra different
      simp [NoteTreeValidation.buildPool, nil, rootAt, different] at computed
    have same : input.parent = built := by
      simpa [NoteTreeValidation.buildPool, nil, rootAt, rootEq] using computed
    exact same.symm.trans origin.parent

private theorem sproutInstallShape {scope} {tree : LocalTrees.Result scope} (source : LocalTrees.Source scope tree)
    (fold : Completion) : sproutCompletionChecks scope.prepared (tree.install fold) = .ok () := by
  by_cases zero : scope.prepared.sproutCommitments = 0
  · simp [sproutCompletionChecks, LocalTrees.Result.install, zero, source.sprout.current_unchanged zero, require]
  · simpa only [sproutCompletionChecks, ite_eq_right zero, LocalTrees.Result.install,
      allJoinSplits_matches_source] using source.sprout.check_trace

private theorem saplingInstallShape {scope built} (source : LocalTrees.SaplingSource scope built)
    (zero : scope.prepared.saplingCommitments = 0) : built = scope.prepared.before.sapling.current := by
  obtain ⟨input,origin,computed⟩ := source
  have empty : input.leaves = [] := List.length_eq_zero_iff.mp (origin.needed.trans zero)
  exact (SaplingTreeValidation.build_empty empty computed).trans origin.parent

private abbrev ConsensusCompletionReason (r : RejectReason) : Prop :=
  r ≠ .receipt ∧ r ≠ .nativeInvalid ∧ r ≠ .profile ∧ r ≠ .parent

private def SemanticErrors (x : Except RejectReason α) : Prop :=
  ∀ r, x = .error r → ConsensusCompletionReason r

private theorem SemanticErrors.pure (x : α) : SemanticErrors (.ok x) := by
  intro _ impossible
  cases impossible

private theorem SemanticErrors.bind {first : Except RejectReason α} {next : α → Except RejectReason β}
    (firstSafe : SemanticErrors first) (tail : ∀ a, SemanticErrors (next a)) :
    SemanticErrors (first >>= next) := by
  intro r stopped
  cases first with
  | ok a => exact tail a r stopped
  | error bad =>
    change (Except.error bad : Except RejectReason β) = .error r at stopped
    cases Except.error.inj stopped
    exact firstSafe r rfl

private theorem semanticRequire {guard : Bool} {reason : RejectReason} (semantic : ConsensusCompletionReason reason) :
    SemanticErrors (require guard reason) := by
  intro r stopped
  cases guard <;> simp [require] at stopped
  exact stopped ▸ semantic

private theorem semanticCoinbase {p : Prepared} : SemanticErrors (completionCoinbase p) := by
  intro r stopped
  cases found : p.block.transactions.head? <;> simp [completionCoinbase, found] at stopped
  subst r
  decide

private theorem semanticTurnstile {p : Prepared} {sprout sapling : Int} :
    SemanticErrors (turnstileChecks p sprout sapling) := by
  unfold turnstileChecks
  split
  · apply SemanticErrors.bind (semanticRequire (by decide))
    intro _
    split
    · split
      · exact semanticRequire (by decide)
      · split
        · exact semanticRequire (by decide)
        · exact SemanticErrors.pure ()
    · exact semanticRequire (by decide)
  · exact SemanticErrors.pure ()

private theorem okBind {value : α} {next : α → Except RejectReason β} :
    (Except.ok value >>= next) = next value := rfl

set_option maxHeartbeats 600000 in
private theorem installerSemantic {parent input scope tree fold}
    (prep : LocalSource.Preparation parent input scope) (source : LocalTrees.Source scope tree)
    (commitment : expectedCommitment scope.prepared (tree.install fold).sapling.root
      (tree.install fold).blockCommitment = true)
    (history : completedHistory scope.prepared (tree.install fold) = .ok tree.history) :
    SemanticErrors (acceptPrepared scope.prepared (tree.install fold)) := by
  obtain ⟨orchardInactive,ironwoodInactive⟩ := prep.inactiveCommitments
  obtain ⟨orchardKept,orchardCount⟩ := noteInstallShape source.orchard orchardInactive
  obtain ⟨ironwoodKept,ironwoodCount⟩ := noteInstallShape source.ironwood ironwoodInactive
  let placed := tree.install fold
  have s : (if scope.prepared.saplingCommitments = 0 then
    placed.sapling.root = scope.prepared.before.sapling.current.root &&
      placed.sapling.frontier = scope.prepared.before.sapling.current.frontier else true) = true := by
    split
    · rename_i zero
      have same : placed.sapling = scope.prepared.before.sapling.current := saplingInstallShape source.sapling zero
      rw [same]
      simp
    · rfl
  have o : (if scope.prepared.orchardCommitments = 0 then
      decide (placed.orchard = scope.prepared.before.orchard.current) else true) = true := by
    split
    · rename_i zero
      exact decide_eq_true (orchardKept zero)
    · rfl
  have i : (if scope.prepared.ironwoodCommitments = 0 then
      decide (placed.ironwood = scope.prepared.before.ironwood.current) else true) = true := by
    split
    · rename_i zero
      exact decide_eq_true (ironwoodKept zero)
    · rfl
  have sprout := sproutInstallShape source fold
  have oc : placed.orchard.leafCount =
      scope.prepared.before.orchard.current.leafCount + scope.prepared.orchardCommitments := orchardCount
  have ic : placed.ironwood.leafCount =
      scope.prepared.before.ironwood.current.leafCount + scope.prepared.ironwoodCommitments := ironwoodCount
  change sproutCompletionChecks scope.prepared placed = .ok () at sprout
  change completedHistory scope.prepared placed = .ok tree.history at history
  change expectedCommitment scope.prepared placed.sapling.root placed.blockCommitment = true at commitment
  change SemanticErrors (acceptPrepared scope.prepared placed)
  simp only [acceptPrepared, s, o, i, oc, ic, commitment, history, sprout, decide_true, okBind,
    show (require true .receipt : Except RejectReason Unit) = .ok () from rfl,
    show (require true .commitment : Except RejectReason Unit) = .ok () from rfl]
  refine SemanticErrors.bind (semanticRequire (by decide)) fun _ =>
    SemanticErrors.bind semanticCoinbase fun _ => ?_
  refine SemanticErrors.bind (semanticRequire (by decide)) fun _ =>
    SemanticErrors.bind (semanticRequire (by decide)) fun _ =>
    SemanticErrors.bind (semanticRequire (by decide)) fun _ =>
    SemanticErrors.bind (semanticRequire (by decide)) fun _ =>
    SemanticErrors.bind semanticTurnstile fun _ => ?_
  refine SemanticErrors.bind (semanticRequire (by decide)) fun _ =>
    SemanticErrors.bind (semanticRequire (by decide)) fun _ =>
    SemanticErrors.bind (semanticRequire (by decide)) fun _ =>
    SemanticErrors.bind (semanticRequire (by decide)) fun _ =>
    SemanticErrors.bind (semanticRequire (by decide)) fun _ => SemanticErrors.pure _

set_option maxHeartbeats 1300000 in
/-- Once earlier original checks have produced the woven vector, the same
staged completion either installs its derived state or rejects an original
completion obligation. Receipt, profile and parent faults are not modeled
as consensus rejection. -/
theorem completion_of_rows {check sdk p parent input scope}
    (selected : LocalSelection check (.local sdk) p)
    (prep : LocalSource.Preparation parent input scope)
    (noteInitial : NoteTreeValidation.InitialRootAgreement CompletionDecisionInterpretations.sinsemilla)
    (ancestry : LocalSource.HistoryReadDomain parent input)
    (retained : scope.prepared.effective.headerRoot = .parentHistory →
      scope.prepared.before.history.isSome = true)
    (rows : LocalOriginalRows.Realization p scope) (ready : SproutReady scope) (job noteJob : Nat)
    (sprouted : MixedBlockValidation.prepareSprout scope = .ok ready)
    (historyABI : job < HistoryStaged.jobBound) (treeABI : noteJob < NoteTree.Wire.jobBound) :
    ScriptExecution.checkM (m := Id)
      (Blake2b256.Batch.ideal CompletionDecisionInterpretations.blake) job
      scope.commitments.projection scope.prepared rows.finishedRows = .ok () ∧
    ((∃ bound, boundModel CompletionDecisionInterpretations p.receiptMode job noteJob scope rows.finishedRows
      (some ready) = .ok bound) ∨ ∃ reason,
      boundModel CompletionDecisionInterpretations p.receiptMode job noteJob scope rows.finishedRows (some ready) =
        .error (.completion reason) ∧
      reason ≠ .receipt ∧ reason ≠ .nativeInvalid ∧ reason ≠ .profile ∧ reason ≠ .parent) := by
  obtain ⟨tree,completed,prior,source,completionEq,windows,header,agreement⟩ :=
    beforeHistory_of_rows (job := job) selected prep noteInitial rows sprouted treeABI
  refine ⟨prior.script, ?_⟩
  cases commitment : expectedCommitment scope.prepared completed.sapling.root completed.blockCommitment with
  | false =>
    have historical : scope.prepared.effective.headerRoot ≠ .historyAndAuthorization := by
      intro modern
      have rule : prior.header.scope.selected.headerRoot = .historyAndAuthorization := by
        rw [prior.scopeBound, ← prep.original.effectivePolicy]
        exact modern
      unfold HeaderSource at header
      rw [rule] at header
      obtain ⟨history,combined,present,combinedAt,_,blockAt⟩ := header
      rw [combinedAt] at agreement
      have exactCombined : completed.blockCommitment = some combined := eq_of_beq agreement
      rw [prior.scopeBound] at present blockAt
      rw [expectedCommitment, modern] at commitment
      simp [Zcash.Commitments.Historical.HeaderRoot.accepts, present, blockAt, exactCombined] at commitment
    have bad : OriginalCommitmentMismatch scope.prepared completed.sapling.root :=
      .of_check historical retained commitment
    exact .inr ⟨.commitment,prior.commitment_refuses agreement bad,by decide⟩
  | true =>
    subst completed
    obtain ⟨old,candidate,parentFrontier,oldPlan,oldEval,leaf,newEval,shape,parentFit,nextFit⟩ :=
      historyShapeAndGeometry (fold := rows.fold) prep ancestry source.history windows
    let completed := tree.install rows.fold
    let finish (f : Zcash.Commitments.History.Frontier) :=
      (CheckedHistory.nextPlan (scope.prepared.before.height + 1) f candidate).bind
        (fun built => .done (CheckedHistory.install scope.prepared completed built))
    let outer := old.bind (fun f => .done (finish f))
    have planned : CheckedHistory.planCompleted scope.prepared prior.notes.selected completed
        prior.header.combined = .ok outer := by
      simp [CheckedHistory.planCompleted, agreement, commitment, shape, oldPlan, leaf, outer, finish,
        require, bind, Except.bind, pure, Except.pure, Except.mapError, completed]
    have first : Zcash.Commitments.History.Plan.eval Blake2b256.hash outer = .ok (finish parentFrontier) := by
      change Zcash.Commitments.History.Plan.eval Blake2b256.hash (old >>= fun f => .done (finish f)) = _
      rw [Zcash.Commitments.History.Plan.eval_bind, oldEval]
      rfl
    have staged : HistoryBeforeInstall Concrete scope prior.notes.selected prior.header.combined completed := by
      refine ⟨old,parentFrontier,candidate,agreement,commitment,shape,oldPlan,oldEval,leaf,newEval,?_,?_⟩
      · intro plan eq
        cases Except.ok.inj (planned.symm.trans eq)
        exact LocalSource.geometryBind (m := 0) parentFit (fun _ _ => .done)
      · intro plan next eq run
        cases Except.ok.inj (planned.symm.trans eq)
        cases Except.ok.inj (first.symm.trans run)
        exact LocalSource.geometryBind (m := 0) nextFit (fun _ _ => .done)
    have finishEq := prior.boundModel_install staged historyABI
    cases checked : acceptPrepared scope.prepared completed with
    | ok child =>
      exact .inl ⟨_, by rw [finishEq, checked]; rfl⟩
    | error reason =>
      have semantic := installerSemantic prep source commitment shape reason checked
      exact .inr ⟨reason, by rw [finishEq, checked]; rfl, semantic⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion
