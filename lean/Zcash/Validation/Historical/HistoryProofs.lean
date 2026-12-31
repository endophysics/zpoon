module
import all Zcash.Validation.Historical.HistoryExec

public import Zcash.Block.Supported.Proofs
public import Zcash.Chain.Historical.AcceptanceProofs
public import Zcash.Commitments.History.NodeProofs
public import Zcash.Validation.Historical.HistoryExec

@[expose] public section

namespace Zcash.Validation.Historical.CheckedHistory

open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Primitives.Historical Zcash.Commitments.History
open Zcash.Chain.Historical

private theorem bind_ok {ε α β : Type} (action : Except ε α) (next : α → Except ε β)
    (value : β) : (action >>= next) = .ok value ↔
      ∃ result, action = .ok result ∧ next result = .ok value := by
  cases action <;> simp [bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {action : Except ε α} {f : ε → δ} {value : α} :
    action.mapError f = .ok value ↔ action = .ok value := by
  cases action <;> simp [Except.mapError]

private theorem require_ok {ε : Type} (condition : Bool) (error : ε) :
    require condition error = .ok () ↔ condition = true := by
  cases condition <;> simp [require]

private theorem require_bind_ok {ε α : Type} (condition : Bool) (error : ε)
    (next : Except ε α) (value : α) :
    (require condition error >>= fun _ => next) = .ok value ↔
      condition = true ∧ next = .ok value := by
  cases condition <;> simp [require, bind, Except.bind]

private theorem exists_unit (p : Unit → Prop) : (∃ x, p x) ↔ p () := by
  constructor
  · rintro ⟨⟨⟩, h⟩; exact h
  · exact fun h => ⟨(), h⟩

private def addActivity (a : Activity) (c : Counts) : Counts :=
  ⟨c.sapling + (if a.sapling then 1 else 0), c.orchard + (if a.orchard then 1 else 0),
    c.ironwood + (if a.ironwood then 1 else 0)⟩

private theorem count_fold_eq {α : Type} (activity : α → Activity) (txs : List α) (start : Counts) :
    txs.foldl (fun c tx => addActivity (activity tx) c) start =
      ⟨start.sapling + (sourceCounts activity txs).sapling,
        start.orchard + (sourceCounts activity txs).orchard,
        start.ironwood + (sourceCounts activity txs).ironwood⟩ := by
  induction txs generalizing start with
  | nil => cases start <;> simp [sourceCounts]
  | cons tx rest ih =>
    rw [List.foldl_cons, ih]
    simp [addActivity, sourceCounts, List.countP_cons, Nat.add_assoc, Nat.add_comm]

theorem countActivities_eq_sourceCounts {α : Type} (activity : α → Activity) (txs : List α) :
    countActivities activity txs = sourceCounts activity txs := by
  change List.foldl (fun c tx => addActivity (activity tx) c) ⟨0, 0, 0⟩ txs = _
  rw [count_fold_eq]
  cases sourceCounts activity txs <;> simp

theorem activitiesMatch_iff (views : List Zcash.Transaction.Supported.View) (txs : List Transaction) :
    activitiesMatch views txs = true ↔ views.map wireActivity = txs.map projectedActivity := by
  induction views generalizing txs with
  | nil => cases txs <;> simp [activitiesMatch]
  | cons view rest ih => cases txs <;> simp [activitiesMatch, ih]

theorem checkRawFields_iff (headerId fingerprint : ByteArray → Hash32) (raw : ByteArray)
    (block : Block) : checkRawFields headerId fingerprint raw block = .ok () ↔
      SourceRawFields headerId fingerprint raw block := by
  simp only [checkRawFields, bind_ok, mapError_ok, require_ok, Bool.and_eq_true,
    decide_eq_true_eq, activitiesMatch_iff, SourceRawFields]
  simp only [Zcash.Block.Supported.decodeExact_view_iff]

/-- The narrow raw check implies the exact header fields and equal counts
from actual serialized occurrences, not merely a native total. -/
theorem sourceRawFields_header_counts {headerId fingerprint : ByteArray → Hash32} {raw : ByteArray}
    {block : Block} (source : SourceRawFields headerId fingerprint raw block) :
    ∃ view : Zcash.Block.Supported.View,
      Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ view ⟨raw, raw.size, raw.size⟩ ∧
      RawHeaderMatches headerId fingerprint raw view.header block ∧
      sourceCounts wireActivity view.transactions = sourceCounts projectedActivity block.transactions := by
  obtain ⟨view, wire, header, occurrenceActivity⟩ := source
  refine ⟨view, wire, header, ?_⟩
  have factor {α : Type} (activity : α → Activity) (txs : List α) :
      sourceCounts activity txs = sourceCounts id (txs.map activity) := by
    simp [sourceCounts, List.countP_map, Function.comp_def]
  rw [factor wireActivity, factor projectedActivity, occurrenceActivity]

theorem windowAt_eq_source (consensus : Consensus) (height : Nat) :
    windowAt consensus height = sourceWindowAt consensus height := by
  simp [windowAt, sourceWindowAt, eraAt_matches_source]

theorem window_some {activations : Activations} {h : Nat} {era : Era} {selected : Window}
    (chosen : window activations h era = some selected) :
    historyFormat era = some selected.epoch.format ∧
      historyActivation activations era = some selected.start ∧
      selected.epoch.branch = UInt32.ofNat (branchId era) ∧ 0 < selected.start ∧ selected.start ≤ h := by
  cases fmt : historyFormat era with
  | none => simp [window, fmt] at chosen
  | some format =>
    cases act : historyActivation activations era with
    | none => simp [window, fmt, act] at chosen
    | some start =>
      by_cases active : 0 < start ∧ start ≤ h
      · have same : (⟨⟨format, UInt32.ofNat (branchId era)⟩, start⟩ : Window) = selected := by
          simpa [window, fmt, act, active] using chosen
        subst selected
        exact ⟨rfl, rfl, rfl, active⟩
      · simp [window, fmt, act, active] at chosen

theorem sourceWindowAt_bounds {consensus : Consensus} {height : Nat} {selected : Window}
    (chosen : sourceWindowAt consensus height = some selected) :
    0 < selected.start ∧ selected.start ≤ height := by
  unfold sourceWindowAt at chosen
  cases era : sourceEraAt consensus height with
  | none => simp [era] at chosen
  | some name =>
    exact (window_some (by simpa [era] using chosen :
      window consensus.activations height name = some selected)).2.2.2

/-- The two windows refer to the predecessor and the successor separately.
The verified reset bit is equivalent to being at the selected start height;
otherwise the predecessor belongs to the same epoch. -/
theorem selectWindows_sound {prepared : Prepared} {selected : Selection}
    (chosen : selectWindows prepared = .ok selected) :
    let c := prepared.before.profile.consensus
    let h := prepared.before.height + 1
    selectAt c ⟨⟨prepared.before.height⟩, h⟩ = .selected prepared.effective ∧
      selected.retained = sourceWindowAt c prepared.before.height ∧
      selected.next = sourceWindowAt c h ∧
      prepared.effective.history.required = selected.next.isSome ∧
      match selected.next with
      | none => selected.retained = none
      | some candidate =>
        candidate.epoch.branch.toNat = prepared.effective.history.branch ∧
        (prepared.effective.history.reset = true ↔ candidate.start = h) ∧
        (candidate.start ≠ h → selected.retained = some candidate) := by
  simp only [selectWindows, require_bind_ok, pure, Except.pure, Except.ok.injEq,
    decide_eq_true_eq] at chosen
  obtain ⟨policyEq, agrees, same⟩ := chosen
  change (⟨_, _⟩ : Selection) = selected at same
  have retained := congrArg Selection.retained same
  have next := congrArg Selection.next same
  rw [same] at agrees
  simp only [windowsAgree, Bool.and_eq_true] at agrees
  refine ⟨policyEq, retained.symm.trans (windowAt_eq_source _ _),
    next.symm.trans (windowAt_eq_source _ _), ?_, ?_⟩
  · exact eq_of_beq agrees.1
  · have effects := agrees.2
    cases active : selected.next with
    | none =>
      simpa [active] using effects
    | some candidate =>
      simp only [active, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, and_assoc] at effects
      obtain ⟨branch, reset, append⟩ := effects
      refine ⟨branch, by rw [reset]; simp [beq_iff_eq], ?_⟩
      exact fun different => append.resolve_left (by simpa using different)

private theorem checked_candidate_era {prepared : Prepared}
    (selected : selectAt prepared.before.profile.consensus
      ⟨⟨prepared.before.height⟩, prepared.before.height + 1⟩ = .selected prepared.effective) :
    eraAt prepared.before.profile.consensus (prepared.before.height + 1) = some prepared.era := by
  rw [selectAt_next] at selected
  cases active : eraAt prepared.before.profile.consensus (prepared.before.height + 1) with
  | none =>
    simp [active] at selected
    split at selected <;> contradiction
  | some era =>
    cases era <;> simp [active, Prepared.effective] at selected <;>
      first | contradiction | exact congrArg (fun policy => some policy.era) selected

theorem candidateWindow_format {prepared : Prepared} {selected : Selection} {candidate : Window}
    (chosen : selectWindows prepared = .ok selected) (active : selected.next = some candidate) :
    historyFormat prepared.era = some candidate.epoch.format := by
  have relation := selectWindows_sound chosen
  have era := checked_candidate_era relation.1
  have actual := (windowAt_eq_source prepared.before.profile.consensus (prepared.before.height + 1)).trans
    (relation.2.2.1.symm.trans active)
  rw [windowAt, era] at actual
  exact (window_some actual).1

theorem readCompletionFor_ok {prepared : Prepared} {jobs : List Job} {receipts : List Receipt}
    {completed : Completion} (read : readCompletionFor prepared jobs receipts = .ok completed) :
    exactFailedPrefix prepared jobs receipts = false ∧
      completeReceipts prepared jobs receipts 0 = .ok completed := by
  cases failed : exactFailedPrefix prepared jobs receipts
  · exact ⟨rfl, mapError_ok.mp (by
      simpa only [readCompletionFor, failed, Bool.false_eq_true, ↓reduceIte] using read)⟩
  · simp only [readCompletionFor, failed, ↓reduceIte] at read
    split at read <;> contradiction

theorem readCompletion_ok {prepared : Prepared} {receipts : List Receipt} {completed : Completion}
    (read : readCompletion prepared receipts = .ok completed) :
    exactFailedPrefix prepared prepared.jobs receipts = false ∧
      completeReceipts prepared prepared.jobs receipts 0 = .ok completed :=
  readCompletionFor_ok read

/-- Once receipt association and the header check pass, malformed redundant
history stops execution before either construction plan can run. -/
theorem prepareFinalization_nativeHistoryShape {prepared : Prepared} {receipts : List Receipt}
    {selected : Selection} {completed : Completion}
    (policy : selectWindows prepared = .ok selected)
    (folded : readCompletion prepared receipts = .ok completed)
    (header : expectedCommitment prepared completed.sapling.root completed.blockCommitment = true)
    (malformed : completedHistory prepared completed = .error .history) :
    prepareFinalization prepared receipts = .error .nativeHistoryShape := by
  simp [prepareFinalization, planFinalization, planCompleted, Option.all, policy, folded, header, malformed,
    require, bind, Except.bind, Except.mapError]

/-- Local construction failure takes precedence over comparing the two outputs. -/
theorem install_constructedHistoryShape {prepared : Prepared} {completed : Completion}
    {built : Option Zcash.Commitments.Historical.History} {reason : RejectReason}
    (malformed : completedHistory prepared { completed with history := built } = .error reason) :
    install prepared completed built = .error .constructedHistoryShape := by
  simp [install, malformed, bind, Except.bind, Except.mapError]

private theorem install_ok {prepared : Prepared} {completed : Completion}
    {built : Option Zcash.Commitments.Historical.History} {after : State}
    (installed : install prepared completed built = .ok after) :
    completed.history = built ∧ acceptPrepared prepared completed = .ok after := by
  simp only [install, bind_ok, mapError_ok] at installed
  obtain ⟨_, _, installed⟩ := installed
  split at installed
  · rename_i agree
    exact ⟨agree, by simpa [← agree] using mapError_ok.mp installed⟩
  · contradiction

/-- The mixed consumer's added combined-value guard does not change the
ordinary checked construction, receipt fold, or installation it selects. -/
theorem planFinalization_success {prepared : Prepared} {receipts : List Receipt}
    {required : Option Hash32} {completed : Completion} {parent : Plan (Plan (Except Error State))}
    (planned : planFinalization prepared receipts required = .ok (completed, parent)) :
    completeReceipts prepared prepared.jobs receipts 0 = .ok completed ∧
      required.all (fun value => completed.blockCommitment == some value) = true ∧
      prepareFinalization prepared receipts = .ok parent := by
  simp only [planFinalization, bind_ok, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at planned
  obtain ⟨selected, chosen, folded, read, phases, phasesOk, rfl, rfl⟩ := planned
  simp only [planCompleted, bind_ok, require_ok, mapError_ok, exists_unit,
    pure, Except.pure, Except.ok.injEq] at phasesOk
  obtain ⟨combined, header, history, completedOk, old, retained, candidate, candidateOk, rfl⟩ := phasesOk
  exact ⟨(readCompletion_ok read).2, combined, by
    simp [prepareFinalization, planFinalization, planCompleted, bind, Except.bind, pure, Except.pure, Except.mapError,
      chosen, read, require, header, completedOk, retained, candidateOk]⟩

/-- Invert the two history phases independently of the source of the already
checked completion. This binds installation to the exact selected leaf. -/
theorem planCompleted_success_stages {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {prepared : Prepared} {selected : Selection} {completed : Completion} {required : Option Hash32}
    {parent : Plan (Plan (Except Error State))} {next : Plan (Except Error State)} {after : State}
    (planned : planCompleted prepared selected completed required = .ok parent)
    (first : Plan.eval hash parent = .ok next) (last : Plan.eval hash next = .ok (.ok after)) :
    ∃ old candidate retained built,
      required.all (fun value => completed.blockCommitment == some value) = true ∧
      expectedCommitment prepared completed.sapling.root completed.blockCommitment = true ∧
      retainedPlan prepared.before selected.retained = .ok old ∧
      candidateLeaf prepared completed selected.next = .ok candidate ∧
      Plan.eval hash old = .ok retained ∧
      Plan.eval hash (nextPlan (prepared.before.height + 1) retained candidate) = .ok built ∧
      install prepared completed built = .ok after := by
  simp only [planCompleted, bind_ok, require_ok, mapError_ok, exists_unit,
    pure, Except.pure, Except.ok.injEq] at planned
  obtain ⟨combined, header, _, _, old, oldOk, candidate, candidateOk, rfl⟩ := planned
  simp only [Plan.eval_bind, Plan.eval, bind_ok, Except.ok.injEq] at first
  obtain ⟨retained, previous, rfl⟩ := first
  simp only [Plan.eval_bind, Plan.eval, bind_ok, Except.ok.injEq] at last
  obtain ⟨built, advanced, installed⟩ := last
  exact ⟨old, candidate, retained, built, combined, header, oldOk, candidateOk, previous, advanced, installed⟩

/-- Successful pure execution exposes the concrete receipt fold, ancestor
reconstruction and next construction passed through the exact installation
check. None of these is an arbitrary callback result. -/
theorem finalize_success_stages {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (accepted : finalize hash prepared receipts = .ok after) :
    ∃ selected completed old candidate retained built,
      selectWindows prepared = .ok selected ∧ readCompletion prepared receipts = .ok completed ∧
      expectedCommitment prepared completed.sapling.root completed.blockCommitment = true ∧
      retainedPlan prepared.before selected.retained = .ok old ∧
      candidateLeaf prepared completed selected.next = .ok candidate ∧
      Plan.eval hash old = .ok retained ∧
      Plan.eval hash (nextPlan (prepared.before.height + 1) retained candidate) = .ok built ∧
      install prepared completed built = .ok after := by
  simp only [finalize, bind_ok, mapError_ok] at accepted
  obtain ⟨outer, staged, inner, parentRun, result, nextRun, accepted⟩ := accepted
  change (planFinalization prepared receipts none >>= fun pair => .ok pair.2) = .ok outer at staged
  obtain ⟨paired, phasePlan, outerEq⟩ := (bind_ok _ _ _).mp staged
  simp only [planFinalization, bind_ok, pure, Except.pure, Except.ok.injEq] at phasePlan
  obtain ⟨selected, selectedOk, completed, completedOk, phases, phasesOk, rfl⟩ := phasePlan
  cases outerEq
  obtain ⟨old, candidate, retained, built, _, commitment, oldOk, candidateOk, parentRun, nextRun, installed⟩ :=
    planCompleted_success_stages phasesOk parentRun (nextRun.trans (congrArg Except.ok accepted))
  exact ⟨selected, completed, old, candidate, retained, built, selectedOk, completedOk,
    commitment, oldOk, candidateOk, parentRun, nextRun, installed⟩

/-- All the pre-existing pure admission and state-effect proofs apply to a
checked acceptance: the redundant receipt must agree exactly with Lean. -/
theorem finalize_refines {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (accepted : finalize hash prepared receipts = .ok after) : finalizePrepared prepared receipts = .ok after := by
  obtain ⟨_, _, _, _, _, _, _, completed, _, _, _, _, _, installed⟩ := finalize_success_stages accepted
  obtain ⟨notFailed, coverage⟩ := readCompletion_ok completed
  simp [finalizePrepared, notFailed, coverage, (install_ok installed).2, bind, Except.bind]

theorem finalize_success_completion {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (accepted : finalize hash prepared receipts = .ok after) :
    ∃ completed, completeReceipts prepared prepared.jobs receipts 0 = .ok completed ∧
      acceptPrepared prepared completed = .ok after := by
  obtain ⟨_, completed, _, _, _, _, _, read, _, _, _, _, _, installed⟩ := finalize_success_stages accepted
  exact ⟨completed, (readCompletion_ok read).2, (install_ok installed).2⟩

private theorem completedHistory_exact {prepared : Prepared} {completed : Completion}
    {history : Option Zcash.Commitments.Historical.History}
    (accepted : completedHistory prepared completed = .ok history) : history = completed.history := by
  unfold completedHistory at accepted
  split at accepted <;> cases given : completed.history <;>
    simp_all [require, bind, Except.bind, pure, Except.pure]
  split at accepted <;> simp_all

theorem acceptance_installs_history {prepared : Prepared} {completed : Completion} {after : State}
    (accepted : acceptPrepared prepared completed = .ok after) : after.history = completed.history := by
  simp only [acceptPrepared, bind_ok, require_ok, pure, Except.pure, exists_unit, Except.ok.injEq] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, history, h, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  exact completedHistory_exact h

theorem install_sound {prepared : Prepared} {completed : Completion}
    {built : Option Zcash.Commitments.Historical.History} {after : State}
    (installed : install prepared completed built = .ok after) :
    after.history = built ∧ acceptPrepared prepared completed = .ok after := by
  have accepted := install_ok installed
  exact ⟨(acceptance_installs_history accepted.2).trans accepted.1, accepted.2⟩

/-- Header rules see `prepared.before.history`; the full pool and non-history
state effects are the unchanged `acceptPrepared` effects. -/
theorem finalize_success_installation {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (accepted : finalize hash prepared receipts = .ok after) :
    ∃ completed, SourceReceiptCompletion prepared prepared.jobs receipts 0 completed ∧
      SourceHeaderCommitment prepared completed.sapling.root completed.blockCommitment ∧
      SourceCompletionEffects prepared completed after ∧ SourceOrchardEffects prepared completed after ∧
      SourceIronwoodEffects prepared completed after := by
  obtain ⟨_, _, _, _, _, _, _, read, _, _, _, _, _, installed⟩ := finalize_success_stages accepted
  have effects := (install_sound installed).2
  exact ⟨_, completeReceipts_success_source_completion _ _ _ _ _ (readCompletion_ok read).2,
    acceptPrepared_success_header_commitment _ _ _ effects,
    acceptPrepared_success_completion_effects _ _ _ effects,
    (acceptPrepared_success_orchard _ _ _ effects).1, (acceptPrepared_success_ironwood _ _ _ effects).1⟩

theorem candidateLeafForRoots_sound {prepared : Prepared} {roots : PoolRoots} {next : Window} {leaf : Node}
    (formed : candidateLeafForRoots prepared roots (some next) = .ok (some (next, leaf))) :
    SourceLeaf next.epoch.format
      (sourceLeafFields next.epoch.format (prepared.before.height + 1) prepared.block roots) leaf := by
  simp only [candidateLeafForRoots, bind_ok, exists_unit, require_ok, mapError_ok,
    pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq, true_and] at formed
  obtain ⟨_, _, encoded, rfl⟩ := formed
  exact makeLeaf_eq_ok_iff.mp (by simpa [sourceLeafFields, countActivities_eq_sourceCounts] using encoded)

theorem candidateLeaf_sound {prepared : Prepared} {completed : Completion} {next : Window} {leaf : Node}
    (formed : candidateLeaf prepared completed (some next) = .ok (some (next, leaf))) :
    SourceLeaf next.epoch.format
      (sourceLeafFields next.epoch.format (prepared.before.height + 1) prepared.block (PoolRoots.ofCompletion completed))
      leaf :=
  candidateLeafForRoots_sound formed

theorem candidateLeaf_work {prepared : Prepared} {completed : Completion} {next : Window} {leaf : Node}
    (formed : candidateLeaf prepared completed (some next) = .ok (some (next, leaf))) :
    Zcash.Header.Compact.workFor prepared.block.nBits = some leaf.work :=
  (Zcash.Header.Compact.workFor_eq_some_iff _ _).mpr (candidateLeaf_sound formed).work

theorem accepted_leaf_roots {prepared : Prepared} {completed : Completion} {after : State} {format : Format}
    (installed : acceptPrepared prepared completed = .ok after)
    (orchardActive : format ≠ .v1 → prepared.era.hasOrchard = true)
    (ironwoodActive : format = .v3 → prepared.era.hasIronwood = true) :
    sourceLeafFields format (prepared.before.height + 1) prepared.block (PoolRoots.ofCompletion completed) =
      sourceLeafFields format (prepared.before.height + 1) prepared.block (PoolRoots.ofState after) := by
  have effects := acceptPrepared_success_completion_effects _ _ _ installed
  rcases effects with ⟨_, _, _, _, _, _, _, _, _, _, _, sapling, _⟩
  have orchard (active : format ≠ .v1) : after.orchard.current = completed.orchard := by
    have modern := (acceptPrepared_success_orchard _ _ _ installed).1.2.2
    simp only [orchardActive active, ↓reduceIte] at modern
    exact modern.2.1
  have ironwood (active : format = .v3) : after.ironwood.current = completed.ironwood := by
    have modern := (acceptPrepared_success_ironwood _ _ _ installed).1.2.2
    simp only [ironwoodActive active, ↓reduceIte] at modern
    exact modern.2.1
  cases format with
  | v1 =>
    simp [sourceLeafFields, leafFields, PoolRoots.ofCompletion, PoolRoots.ofState, sapling]
  | v2 =>
    simp [sourceLeafFields, leafFields, PoolRoots.ofCompletion, PoolRoots.ofState, sapling, orchard (by decide)]
  | v3 =>
    simp [sourceLeafFields, leafFields, PoolRoots.ofCompletion, PoolRoots.ofState,
      sapling, orchard (by decide), ironwood rfl]

theorem finalize_prepared_step {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {before : State} {block : Block} {receivedAt : Nat} {prepared : Prepared}
    {receipts : List Receipt} {after : State} (reachable : AcceptedHistory before)
    (preparedOk : prepareBlock before block receivedAt = .ok prepared)
    (accepted : finalize hash prepared receipts = .ok after) :
    SourcePreparedStep before block receivedAt prepared receipts after ∧ StateInvariant after :=
  acceptedStep_prepared_sound _ _ _ _ _ _ reachable preparedOk (finalize_refines accepted)

end Zcash.Validation.Historical.CheckedHistory
