module

public import Zcash.Commitments.History.CacheProofs
public import Zcash.Commitments.History.FrontierProofs
public import Zcash.Validation.Historical.HistoryChainSpec
public import Zcash.Validation.Historical.HistoryProofs
public import Zcash.Validation.Historical.HistoryStagedProofs

@[expose] public section

namespace Zcash.Validation.Historical.CheckedHistory

open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Primitives.Historical Zcash.Commitments.History Zcash.Chain.Historical
open Zcash.Primitives.Blake2b256 (Interpretation)

private theorem bind_ok {ε α β : Type} (action : Except ε α) (next : α → Except ε β)
    (value : β) : (action >>= next) = .ok value ↔
      ∃ result, action = .ok result ∧ next result = .ok value := by
  cases action <;> simp [bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {action : Except ε α} {f : ε → δ} {value : α} :
    action.mapError f = .ok value ↔ action = .ok value := by
  cases action <;> simp [Except.mapError]

theorem EpochLeaves.append {format : Format} {old new : List AcceptedOccurrence} {left right : List Node}
    (earlier : EpochLeaves format old left) (later : EpochLeaves format new right) :
    EpochLeaves format (old ++ new) (left ++ right) := by
  induction earlier with
  | nil => exact later
  | cons leaf _ ih => exact .cons leaf ih

theorem EpochLeaves.length_eq {format : Format} {occurrences : List AcceptedOccurrence} {leaves : List Node}
    (related : EpochLeaves format occurrences leaves) : leaves.length = occurrences.length := by
  induction related with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem EpochLeaves.firstHeight {format : Format} {occurrences : List AcceptedOccurrence} {leaves : List Node}
    (related : EpochLeaves format occurrences leaves) :
    leaves.head?.map Node.firstHeight = occurrences.head?.map AcceptedOccurrence.height := by
  cases related with
  | nil => rfl
  | cons leaf _ => exact congrArg (fun n => some n.firstHeight) leaf.fields

private theorem Chronological.push {blocks : List AcceptedOccurrence} {occurrence : AcceptedOccurrence}
    (ordered : Chronological blocks) (height : occurrence.height = blocks.length + 1) :
    Chronological (blocks ++ [occurrence]) := by
  intro index found loc
  by_cases earlier : index < blocks.length
  · rw [List.getElem?_append_left earlier] at loc
    exact ordered index found loc
  · rw [List.getElem?_append_right (Nat.le_of_not_gt earlier), List.getElem?_singleton] at loc
    split at loc <;> simp only [Option.some.injEq, reduceCtorEq] at loc
    subst found
    omega

private theorem exported_interpretation {hash : Interpretation} {selected : Window} {height : Nat}
    {blocks : List AcceptedOccurrence} {leaves : List Node} {frontier : Frontier} {root : Hash32}
    {history : Zcash.Commitments.Historical.History}
    (length : blocks.length = height) (ordered : Chronological blocks)
    (positive : 0 < selected.start) (active : selected.start ≤ height)
    (segment : EpochLeaves selected.epoch.format (blocks.drop (selected.start - 1)) leaves)
    (source : SourceFrontier hash selected.epoch leaves frontier)
    (rooted : SourceRoot hash selected.epoch frontier root)
    (exported : exportHistory selected.epoch frontier root = .ok history) :
    InterpretedCache hash selected height leaves history := by
  have index : selected.start - 1 < blocks.length := by omega
  have location := List.getElem?_eq_getElem index
  have heightEq := ordered (selected.start - 1) _ location
  have first : frontier.peaks.head?.map (·.node.firstHeight) = some selected.start := by
    rw [source.firstHeight, segment.firstHeight, List.head?_drop, location]
    simp only [Option.map_some, Option.some.injEq]
    omega
  have count : frontier.leafCount = height - selected.start + 1 := by
    rw [source.leafCount, segment.length_eq, List.length_drop, length]
    omega
  have exportOk := exportHistory_sound_at exported first ⟨active, count⟩
  exact ⟨frontier, source, exportOk.1 ▸ rooted, exportOk.2⟩

theorem candidateLeafForRoots_active {prepared : Prepared} {roots : PoolRoots} {selected : Window}
    {candidate : Option (Window × Node)}
    (result : candidateLeafForRoots prepared roots (some selected) = .ok candidate) :
    ∃ leaf, candidate = some (selected, leaf) := by
  unfold candidateLeafForRoots at result
  simp only [bind_ok, mapError_ok, pure, Except.pure, Except.ok.injEq] at result
  obtain ⟨_, _, leaf, _, rfl⟩ := result
  exact ⟨leaf, rfl⟩

theorem nextPlan_active {hash : Interpretation} {height : Nat} {retained : Frontier}
    {selected : Window} {leaf : Node} {built : Option Zcash.Commitments.Historical.History}
    (result : Plan.eval hash (nextPlan height retained (some (selected, leaf))) = .ok built) :
    ∃ advanced root history,
      Plan.eval hash (appendPlan selected.epoch (if selected.start = height then Frontier.empty else retained) leaf) =
        .ok advanced ∧
      Plan.eval hash (rootPlan selected.epoch advanced) = .ok root ∧
      exportHistory selected.epoch advanced root = .ok history ∧ built = some history := by
  simp only [nextPlan, Plan.eval_bind, Plan.eval_pure, Plan.eval_ofExcept, bind_ok, Except.ok.injEq] at result
  obtain ⟨advanced, appended, root, rooted, history, exported, rfl⟩ := result
  exact ⟨advanced, root, history, appended, rooted, exported, rfl⟩

/-- When supplied peaks have an independent ordered ancestry interpretation,
rechecking the claimed root and canonical bytes retains precisely that
frontier. The ancestry premise is not established by cache reconstruction. -/
theorem retainedPlan_interpreted {hash : Interpretation} {parent : State} {selected : Window}
    {history : Zcash.Commitments.Historical.History} {old : Plan Frontier} {frontier : Frontier}
    {leaves : List Node} (present : parent.history = some history)
    (meaning : InterpretedCache hash selected parent.height leaves history)
    (prepared : retainedPlan parent (some selected) = .ok old)
    (reconstructed : Plan.eval hash old = .ok frontier) :
    SourceFrontier hash selected.epoch leaves frontier ∧
    SourceCache selected.epoch selected.start parent.height history frontier := by
  have oldEq : importPlan selected.epoch selected.start parent.height history = old := by
    simpa [retainedPlan, present] using prepared
  rw [← oldEq] at reconstructed
  obtain ⟨decoded, _⟩ := importPlan_sound reconstructed
  obtain ⟨expected, tree, _, encoded⟩ := meaning
  have same := Except.ok.inj (decoded.importPeaks.symm.trans encoded.importPeaks)
  exact ⟨same.symm ▸ tree, decoded⟩

private theorem formatUsesOrchard {era : Era} {format : Format}
    (selected : historyFormat era = some format) (modern : format ≠ .v1) : era.hasOrchard = true := by
  cases era <;> simp_all [historyFormat, Era.hasOrchard]

private theorem formatUsesIronwood {era : Era}
    (selected : historyFormat era = some .v3) : era.hasIronwood = true := by
  cases era <;> simp_all [historyFormat, Era.hasIronwood]

/-- Contextual MMR step, conditional on a supplied parent's actual ancestry.
The header is checked against that retained state. The leaf uses the pool
results of this completion, which are exactly the roots installed for every
represented pool. The only history hash meaning is `hash`. -/
theorem completed_epoch_step {hash : Interpretation} {prepared : Prepared} {completed : Completion}
    {after : State} {blocks : List AcceptedOccurrence} {selected : Selection}
    {old : Plan Frontier} {candidate : Option (Window × Node)} {retained : Frontier}
    {built : Option Zcash.Commitments.Historical.History} (raw : ByteArray)
    (prior : HistoryOf hash blocks prepared.before)
    (choice : selectWindows prepared = .ok selected)
    (oldPlan : retainedPlan prepared.before selected.retained = .ok old)
    (made : candidateLeaf prepared completed selected.next = .ok candidate)
    (reconstructed : Plan.eval hash old = .ok retained)
    (newRun : Plan.eval hash (nextPlan (prepared.before.height + 1) retained candidate) = .ok built)
    (stored : after.history = built)
    (installed : acceptPrepared prepared completed = .ok after) :
    HistoryOf hash (blocks ++ [⟨raw, prepared.block, prepared.before.height + 1, PoolRoots.ofState after⟩]) after := by
  have effects := acceptPrepared_success_completion_effects _ _ _ installed
  have policy := selectWindows_sound choice
  obtain ⟨length, ordered, prior⟩ := prior
  let occurrence : AcceptedOccurrence := ⟨raw, prepared.block, prepared.before.height + 1, PoolRoots.ofState after⟩
  have grownLength : (blocks ++ [occurrence]).length = prepared.before.height + 1 := by simp [length]
  have grownOrder := ordered.push (show occurrence.height = blocks.length + 1 by simp [occurrence, length])
  refine ⟨grownLength.trans effects.2.1.symm, grownOrder, ?_⟩
  rw [effects.1, effects.2.1, ← policy.2.2.1]
  cases active : selected.next with
  | none =>
    have absent : candidate = none := by
      simpa [candidateLeaf, candidateLeafForRoots, active, pure, Except.pure] using made.symm
    subst candidate
    have noHistory : built = none := by simpa [nextPlan] using newRun.symm
    exact stored.trans noHistory
  | some window =>
    rw [active] at made
    obtain ⟨leaf, rfl⟩ := candidateLeafForRoots_active made
    obtain ⟨advanced, root, history, appended, rooted, exported, rfl⟩ := nextPlan_active newRun
    have format := candidateWindow_format choice active
    have binding := candidateLeaf_sound made
    rw [accepted_leaf_roots installed (formatUsesOrchard format)
      (fun same => formatUsesIronwood (same ▸ format))] at binding
    have singleton : EpochLeaves window.epoch.format [occurrence] [leaf] := .cons binding .nil
    have bounds := sourceWindowAt_bounds (policy.2.2.1.symm.trans active)
    have cache (nodes : List Node)
        (segment : EpochLeaves window.epoch.format ((blocks ++ [occurrence]).drop (window.start - 1)) nodes)
        (tree : SourceFrontier hash window.epoch nodes advanced) :
        InterpretedCache hash window (prepared.before.height + 1) nodes history :=
      exported_interpretation grownLength grownOrder bounds.1 bounds.2 segment tree
        (rootPlan_sound rooted) exported
    rw [active] at policy
    change ∃ v nodes, after.history = some v ∧
      EpochLeaves window.epoch.format ((blocks ++ [occurrence]).drop (window.start - 1)) nodes ∧
      InterpretedCache hash window (prepared.before.height + 1) nodes v
    by_cases first : window.start = prepared.before.height + 1
    · have range : window.start - 1 = blocks.length := by omega
      have segment : EpochLeaves window.epoch.format ((blocks ++ [occurrence]).drop (window.start - 1)) [leaf] := by
        simpa only [range, List.drop_append_length] using singleton
      have tree : SourceFrontier hash window.epoch [leaf] advanced := by
        simpa using appendPlan_sound (SourceFrontier.empty hash window.epoch)
          (by simpa only [first, ↓reduceIte] using appended)
      exact ⟨history, [leaf], stored, segment, cache [leaf] segment tree⟩
    · have sameWindow := policy.2.2.2.2.2.2 first
      have parentSelected : sourceWindowAt prepared.before.profile.consensus prepared.before.height = some window :=
        policy.2.1.symm.trans sameWindow
      rw [parentSelected] at prior
      obtain ⟨parentHistory, oldLeaves, present, segment, ancestry⟩ := prior
      rw [sameWindow] at oldPlan
      have oldTree := (retainedPlan_interpreted present ancestry oldPlan reconstructed).1
      have tree := appendPlan_sound oldTree (by simpa only [first, ↓reduceIte] using appended)
      have startBound := (sourceWindowAt_bounds parentSelected).2
      have fits : window.start - 1 ≤ blocks.length := by omega
      have grown : EpochLeaves window.epoch.format ((blocks ++ [occurrence]).drop (window.start - 1))
          (oldLeaves ++ [leaf]) := by
        simpa only [List.drop_append_of_le_length fits] using segment.append singleton
      exact ⟨history, oldLeaves ++ [leaf], stored, grown, cache _ grown tree⟩

/-- Both checked MMR phases extend the actual parent interpretation, whether
the completion used native or local Sapling authorization. -/
theorem planCompleted_epoch_step {hash : Interpretation} {prepared : Prepared} {completed : Completion}
    {after : State} {blocks : List AcceptedOccurrence} {selected : Selection} {required : Option Hash32}
    {parent : Plan (Plan (Except Error State))} {next : Plan (Except Error State)} (raw : ByteArray)
    (prior : HistoryOf hash blocks prepared.before)
    (choice : selectWindows prepared = .ok selected)
    (planned : planCompleted prepared selected completed required = .ok parent)
    (first : Plan.eval hash parent = .ok next) (last : Plan.eval hash next = .ok (.ok after)) :
    HistoryOf hash (blocks ++ [⟨raw, prepared.block, prepared.before.height + 1, PoolRoots.ofState after⟩]) after := by
  obtain ⟨_, _, _, _, _, _, oldPlan, made, reconstructed, newRun, installOk⟩ :=
    planCompleted_success_stages planned first last
  obtain ⟨stored, installed⟩ := install_sound installOk
  exact completed_epoch_step raw prior choice oldPlan made reconstructed newRun stored installed

theorem finalize_epoch_step {hash : Interpretation} {prepared : Prepared} {receipts : List Receipt}
    {after : State} {blocks : List AcceptedOccurrence} (raw : ByteArray)
    (prior : HistoryOf hash blocks prepared.before)
    (accepted : finalize hash prepared receipts = .ok after) :
    HistoryOf hash (blocks ++ [⟨raw, prepared.block, prepared.before.height + 1, PoolRoots.ofState after⟩]) after := by
  obtain ⟨_, _, _, _, _, _, choice, _, _, oldPlan, made, reconstructed, newRun, installOk⟩ :=
    finalize_success_stages accepted
  obtain ⟨stored, installed⟩ := install_sound installOk
  exact completed_epoch_step raw prior choice oldPlan made reconstructed newRun stored installed

/-- Ordered observation of the actual checked route. This is not a second
chain transition rule: it records successful initialization, the existing
preparation, and observed checked finalization, with residual assumptions. -/
inductive ExecutionHistory (hash : Interpretation) (primitives : HistoricalPrimitives) :
    List AcceptedOccurrence → State → Prop where
  | genesis (raw : ByteArray) (profile : Profile) (block : Block) (receipt : Receipt) (state : State) :
      initializeGenesis profile block receipt = .ok state → FaithfulBlockProjection primitives raw block →
      SourceHeaderPrimitive primitives (genesisNativeContext raw profile block) receipt →
      ExecutionHistory hash primitives [] state
  | step (raw : ByteArray) (blocks : List AcceptedOccurrence) (before : State) (block : Block)
      (receivedAt : Nat) (prepared : Prepared) (receipts : List Receipt) (after : State) :
      ExecutionHistory hash primitives blocks before → prepareBlock before block receivedAt = .ok prepared →
      finalize hash prepared receipts = .ok after → FaithfulBlockProjection primitives raw block →
      RemainingNativeContract primitives raw prepared receipts →
      ExecutionHistory hash primitives
        (blocks ++ [⟨raw, block, before.height + 1, PoolRoots.ofState after⟩]) after

/-- Genesis initializes no positive-height occurrence and no selected epoch. -/
theorem initialize_history {hash : Interpretation} {profile : Profile} {block : Block}
    {receipt : Receipt} {state : State} (initialized : initializeGenesis profile block receipt = .ok state) :
    HistoryOf hash [] state := by
  have origin := initializeGenesis_success_origin profile block receipt state initialized
  refine ⟨origin.2.1.symm, by simp [Chronological], ?_⟩
  rw [origin.2.1]
  have inactive : sourceWindowAt state.profile.consensus 0 = none := by
    cases active : sourceWindowAt state.profile.consensus 0 with
    | none => rfl
    | some window => have bounds := sourceWindowAt_bounds active; omega
  rw [inactive]
  have fields := origin.2.2.2.2.2.2.2
  rcases fields with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, history, _⟩
  exact history

/-- The parent-interpretation premise is discharged by genesis and only the
observed checked transitions. The old opaque history interpreter is not
required for any step, even where an old receipt is compared. -/
theorem executionHistory_sound {hash : Interpretation} {primitives : HistoricalPrimitives}
    {blocks : List AcceptedOccurrence} {state : State}
    (observation : ExecutionHistory hash primitives blocks state) :
    AcceptedHistory state ∧ HistoryOf hash blocks state := by
  induction observation with
  | genesis raw profile block receipt state initialized _ _ =>
    exact ⟨.genesis profile block receipt state initialized, initialize_history initialized⟩
  | step raw blocks before block receivedAt prepared receipts after _ preparedOk accepted _ _ ih =>
    obtain ⟨reachable, interpreted⟩ := ih
    have binding := prepareBlock_success_binding before block receivedAt prepared preparedOk
    have meaning := finalize_epoch_step raw (binding.1.symm ▸ interpreted) accepted
    exact ⟨.step before block receivedAt prepared receipts after reachable preparedOk (finalize_refines accepted),
      by simpa only [binding.1, binding.2.1] using meaning⟩

/-- Remaining per-kind interpretation of the exact native schedule, skipping
only history algorithm correctness. -/
theorem exactRemainingNativeMeanings (primitives : HistoricalPrimitives) (raw : ByteArray)
    (prepared : Prepared) (receipts : List Receipt) (provider : RemainingNativeContract primitives raw prepared receipts)
    (shapes : ExactNativeReceiptShapes prepared prepared.jobs receipts) :
    ExactRemainingNativeMeanings primitives
      (nextNativeContext raw prepared.before prepared.block prepared.era) prepared prepared.jobs receipts := by
  have bindJobs (jobs : List Job) (provided : List Receipt) (valid : ExactNativeReceiptShapes prepared jobs provided)
      (required : ∀ job ∈ jobs, job ∈ prepared.jobs) (present : ∀ receipt ∈ provided, receipt ∈ receipts) :
      ExactRemainingNativeMeanings primitives
        (nextNativeContext raw prepared.before prepared.block prepared.era) prepared jobs provided := by
    induction jobs generalizing provided with
    | nil => cases provided <;> simp_all [ExactNativeReceiptShapes, ExactRemainingNativeMeanings]
    | cons job jobs ih =>
      cases provided with
      | nil => simp [ExactNativeReceiptShapes] at valid
      | cons receipt tail =>
        exact ⟨valid.1, provider job receipt (required job (by simp)) (present receipt (by simp)) valid.1.1,
          ih tail valid.2 (fun j mem => required j (List.mem_cons_of_mem _ mem))
            (fun r mem => present r (List.mem_cons_of_mem _ mem))⟩
  exact bindJobs prepared.jobs receipts shapes (fun _ h => h) (fun _ h => h)

/-- Raw projected-step composition. `FaithfulBlockProjection` and the
non-history native verification and pool operations remain explicit. -/
theorem finalize_raw_step_sound {hash : Interpretation} {primitives : HistoricalPrimitives}
    {blocks : List AcceptedOccurrence} {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {after : State} (raw : ByteArray)
    (reachable : AcceptedHistory before)
    (ancestry : HistoryOf hash blocks before)
    (preparedOk : prepareBlock before block receivedAt = .ok prepared)
    (accepted : finalize hash prepared receipts = .ok after)
    (projection : FaithfulBlockProjection primitives raw block)
    (native : RemainingNativeContract primitives raw prepared receipts) :
    FaithfulBlockProjection primitives raw block ∧
      SourcePreparedStep before block receivedAt prepared receipts after ∧ StateInvariant after ∧
      ExactRemainingNativeMeanings primitives
        (nextNativeContext raw before block prepared.era) prepared prepared.jobs receipts ∧
      HistoryOf hash (blocks ++ [⟨raw, block, before.height + 1, PoolRoots.ofState after⟩]) after := by
  obtain ⟨step, invariant⟩ := finalize_prepared_step reachable preparedOk accepted
  have binding := step.binding
  have meaning := finalize_epoch_step raw (binding.1.symm ▸ ancestry) accepted
  refine ⟨projection, step, invariant, ?_, by simpa only [binding.1, binding.2.1] using meaning⟩
  simpa only [binding.1, binding.2.1] using exactRemainingNativeMeanings _ _ _ _ native step.exactReceiptShapes

theorem finalizeRaw_sound {hash : Interpretation} {headerId fingerprint : ByteArray → Hash32}
    {raw : ByteArray} {prepared : Prepared} {receipts : List Receipt} {after : State}
    (accepted : finalizeRaw hash headerId fingerprint raw prepared receipts = .ok after) :
    SourceRawFields headerId fingerprint raw prepared.block ∧ finalize hash prepared receipts = .ok after := by
  obtain ⟨⟨⟩, fields, installed⟩ := (bind_ok _ _ _).mp accepted
  exact ⟨(checkRawFields_iff _ _ _ _).mp fields, installed⟩

/-- The two truthful reply traces of a staged success refine the same pure
checked finalization. Echo validation is not a substitute for truthfulness. -/
theorem truthful_stages_finalize {hash : Interpretation} {prepared : Prepared}
    {receipts : List Receipt} {job : Nat} {after : State}
    {old : Plan (Plan (Except Error State))} {next : Plan (Except Error State)}
    {parentRounds nextRounds : List (List Zcash.Primitives.Blake2b256.Batch.Reply)}
    (plan : prepareFinalization prepared receipts = .ok old)
    (parentTruth : HistoryStaged.TruthfulTrace hash job .parent HistoryStaged.maxRounds old parentRounds)
    (parentRun : HistoryStaged.replay job .parent old parentRounds = .ok next)
    (nextTruth : HistoryStaged.TruthfulTrace hash job .next HistoryStaged.maxRounds next nextRounds)
    (nextRun : HistoryStaged.replay job .next next nextRounds = .ok (.ok after)) :
    finalize hash prepared receipts = .ok after := by
  have parentEval := mapError_ok.mp ((HistoryStaged.replay_eq_eval parentTruth).symm.trans parentRun)
  have nextEval := mapError_ok.mp ((HistoryStaged.replay_eq_eval nextTruth).symm.trans nextRun)
  simp [finalize, plan, parentEval, nextEval, bind, Except.bind, Except.mapError]

end Zcash.Validation.Historical.CheckedHistory
