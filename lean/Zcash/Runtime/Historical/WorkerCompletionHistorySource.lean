module

import all Zcash.Validation.Historical.Spec
import all Zcash.Validation.Historical.Exec
import all Zcash.Accounting.Historical.Exec
public import Zcash.Validation.Historical.CompletionProofs
public import Zcash.Accounting.Historical.Proofs

import all Zcash.Validation.Historical.HistoryExec
public import Zcash.Validation.Historical.HistoryChainProofs
public import Zcash.Validation.Historical.MixedBlockValidationSpec

import all Zcash.Validation.Historical.HistoryStaged
public import Zcash.Validation.Historical.HistoryStagedProofs

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Types Zcash.Primitives.Historical Zcash.Commitments.Historical Zcash.Upgrades.Historical

private theorem require_ok {p : Bool} (h : p = true) (cause : RejectReason) :
    require p cause = .ok () := by simp [require, h]

private theorem sourceCommitment_checked {prepared : Prepared} {saplingRoot : Hash32} {combined : Option Hash32}
    (source : SourceHeaderCommitment prepared saplingRoot combined) :
    expectedCommitment prepared saplingRoot combined = true := by
  cases era : prepared.era with
  | sprout | overwinter => simp [expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era]
  | sapling | blossom => simpa [SourceHeaderCommitment, expectedCommitment, Prepared.effective,
      policy, HeaderRoot.accepts, era] using source
  | heartwood =>
    by_cases first : prepared.before.profile.consensus.activations.heartwood = some (prepared.before.height + 1)
    · simpa [SourceHeaderCommitment, expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, first] using source
    · obtain ⟨prior, present, root⟩ := by simpa [SourceHeaderCommitment, era, first] using source
      simp [expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, first, present, root]
  | canopy =>
    obtain ⟨prior, present, root⟩ := by simpa [SourceHeaderCommitment, era] using source
    simp [expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, present, root]
  | nu5 | nu6 | nu6_1 | nu6_2 | nu6_3 | nu7 | unsupportedNu7 =>
    simp only [SourceHeaderCommitment, era] at source
    obtain ⟨prior, present, root⟩ := source
    simp [expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, present, root]

theorem SourceHeaderCommitment.checked {prepared : Prepared} {saplingRoot : Hash32} {combined : Option Hash32}
    (source : SourceHeaderCommitment prepared saplingRoot combined) :
    expectedCommitment prepared saplingRoot combined = true := sourceCommitment_checked source

private theorem trace_checked (state : State) (triples : List (Nat × Nat × Zcash.Pools.Sprout.JoinSplit))
    (traces : List AnchorTrace) (source : SourceSproutTrace state triples traces) :
    checkTrace state triples traces = .ok () := by
  unfold checkTrace SourceSproutTrace at *
  generalize (none : Option Nat) = current at *
  generalize (∅ : Std.TreeMap Hash32 TreeState compare) = trees at *
  induction triples generalizing current trees traces with
  | nil => cases traces <;> first | rfl | cases source
  | cons row rest ih =>
    cases traces with
    | nil => cases row with | mk i tail => cases tail; cases source
    | cons trace traces =>
      obtain ⟨i, j, js⟩ := row
      obtain ⟨tx, index, root, input, picked, inputBytes, later⟩ := source
      simp only [checkTrace.go, tx, index, root, bne, beq_self_eq_true, Bool.not_true, Bool.or_self]
      generalize h : (if current = some i then trees else ∅)[js.anchor]? = prev at *
      cases prev with
      | none =>
        simp only [root, h] at picked
        rw [picked]
        simpa [inputBytes] using ih traces (some i) _ later
      | some found =>
        simp only [root, h] at picked
        subst found
        simpa [inputBytes] using ih traces (some i) _ later

private theorem sprout_checked {prepared completion} (source : SourceSproutCompletion prepared completion) :
    sproutCompletionChecks prepared completion = .ok () := by
  by_cases zero : prepared.sproutCommitments = 0
  · obtain ⟨root, frontier⟩ := source.1 zero
    simp [sproutCompletionChecks, zero, root, frontier, require]
  · simp only [sproutCompletionChecks, ite_eq_right zero, allJoinSplits_matches_source]
    exact trace_checked _ _ _ (source.2 zero)

private theorem turnstile_checked {prepared} (source : SourceTurnstile prepared) :
    turnstileChecks prepared (prepared.before.sprout.valueBalance + prepared.sproutDelta)
      (prepared.before.sapling.valueBalance + prepared.saplingDelta) = .ok () := by
  by_cases enabled : prepared.before.profile.consensus.exceptions.zip209Enabled = true
  · obtain ⟨sapling, sprout⟩ := source enabled
    simp only [turnstileChecks, enabled, ↓reduceIte, require, sapling, decide_true, bind, Except.bind]
    cases checkpoint : prepared.before.profile.consensus.exceptions.sproutBalanceCheckpoint with
    | none => simpa [checkpoint, require] using sprout
    | some cp =>
      simp only [checkpoint] at sprout ⊢
      by_cases equal : cp.height = prepared.before.height + 1
      · simp only [equal, ↓reduceIte] at sprout ⊢
        exact require_ok (by simp [sprout.1, sprout.2]) .amount
      · by_cases past : cp.height < prepared.before.height + 1
        · simp only [equal, past, ↓reduceIte] at sprout ⊢
          exact require_ok (by simp [sprout]) .amount
        · simp [equal, past, pure, Except.pure]
  · simp [turnstileChecks, enabled]

private theorem consume_complete {pred : CoinbaseOutputObligation → Bool}
    {eligible : CoinbaseOutputObligation → Prop} (matching : ∀ a, pred a = true ↔ eligible a)
    {before after : List CoinbaseOutputObligation} (source : SourceConsumeCoinbaseOutput eligible before after) :
    consumeCoinbaseOutputMatch pred before = after := by
  induction before generalizing after with
  | nil => exact source.symm
  | cons obligation rest ih =>
    rcases source with ⟨first, rfl⟩ | ⟨no, restAfter, later, rfl⟩
    · simp [consumeCoinbaseOutputMatch, consumeCoinbaseOutputMatch.remove, (matching _).mpr first]
    · have off : pred obligation = false := Bool.eq_false_iff.mpr (fun pos => no ((matching _).mp pos))
      have tail := ih later
      unfold consumeCoinbaseOutputMatch at tail ⊢
      rw [consumeCoinbaseOutputMatch.remove, off]
      cases picked : consumeCoinbaseOutputMatch.remove pred rest <;> simp_all

private theorem fund_fold {pred : α → CoinbaseOutputObligation → Bool}
    {eligible : α → CoinbaseOutputObligation → Prop} (matching : ∀ a b, pred a b = true ↔ eligible a b)
    {rows : List α} {before after} (source : SourceConsumeCoinbaseOutputs eligible rows before after) :
    rows.foldl (fun rem a => consumeCoinbaseOutputMatch (pred a) rem) before = after := by
  induction rows generalizing before with
  | nil => exact source.symm
  | cons a rest ih =>
    obtain ⟨middle, first, tail⟩ := source
    simp only [List.foldl_cons, consume_complete (matching a) first]
    exact ih tail

private theorem funding_checked {consensus height subsidy coinbase recovered}
    (source : SourceFundingSatisfied consensus height subsidy coinbase recovered) :
    fundingSatisfied (rewardsAt consensus height) consensus height subsidy coinbase recovered = true := by
  obtain ⟨middle, _, shielded, transparent, rfl⟩ := source
  have s := fund_fold (pred := shieldedCoinbaseOutputMatch) (by intro a b; cases b <;>
    simp [shieldedCoinbaseOutputMatch, SourceShieldedCoinbaseOutputMatch, shieldedFundingMatch,
      SourceShieldedFundingMatch, and_assoc]) shielded
  have t := fund_fold (pred := transparentCoinbaseOutputMatch) (by intro a b; cases b <;>
    simp [transparentCoinbaseOutputMatch, SourceTransparentCoinbaseOutputMatch, transparentFundingMatch,
      SourceTransparentFundingMatch, and_assoc]) transparent
  simp [fundingSatisfied, activeCoinbaseOutputObligations_matches_source, s, t]

private theorem historyWellFormed_complete {h : History} (source : SourceHistoryWellFormed h) :
    wellFormed h = true := by
  obtain ⟨nonempty, nodes, count, bound, unique, ordered, entries⟩ := source
  simp only [wellFormed, expectedNodes, popCount, source_popCount,
    source_history_entry_bytes, Bool.and_eq_true, decide_eq_true_eq, source_orderedPeaks, and_assoc]
  exact ⟨nonempty, nodes, count, bound, unique, ordered,
    List.all_eq_true.mpr (fun p mem => by simpa using entries p mem)⟩

/-- The selected history is both the completion receipt value and the value
installed in the child. Structural acceptance is independent of MMR replay. -/
theorem SourceHistoryHandoff.checked {prepared completion after}
    (source : SourceHistoryHandoff prepared after) (same : completion.history = after.history) :
    completedHistory prepared completion = .ok after.history := by
  unfold SourceHistoryHandoff at source
  cases active : historyRequired prepared.before.profile.consensus (prepared.before.height + 1) with
  | false =>
    have absent : after.history = none := by simpa only [active, Bool.false_eq_true, ↓reduceIte] using source
    simp [completedHistory, active, same, absent, require, bind, Except.bind, pure, Except.pure]
  | true =>
    obtain ⟨h, present, branch, cache, handed⟩ := by simpa only [active, ↓reduceIte] using source
    have ok : expectedHistory prepared h = true := by
      simp only [expectedHistory, HistoryRule.accepts, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      refine ⟨branch, historyWellFormed_complete cache, ?_⟩
      cases reset : historyResets prepared.before.profile.consensus (prepared.before.height + 1) with
      | false =>
        obtain ⟨prior, retained, leaves⟩ := by simpa only [reset, Bool.false_eq_true, ↓reduceIte] using handed
        simp [reset, retained, leaves]
      | true => simpa [reset] using handed
    simp [completedHistory, active, same, present, ok]

private theorem recovered_checked {v} {rows : List RecoveredOutput} {consensus}
    (source : ∀ output ∈ rows, SourceMoney consensus output.value ∧ output.plaintextVersion = v) :
    recoveredOutputsWellFormed consensus v rows = true := by
  apply List.all_eq_true.mpr
  intro output member
  simpa [moneyRange, SourceMoney] using source output member

set_option maxHeartbeats 1500000 in
/-- All completion guards and the whole installed state are recovered from the
independent, field-level relation, not from an observed successful acceptance. -/
theorem SourceCompletionRules.checked {prepared : Prepared} {completion : Completion} {after : State}
    (source : SourceCompletionRules prepared completion after)
    (same : completion.history = after.history) : acceptPrepared prepared completion = .ok after := by
  obtain ⟨sigops, sprout, sapling, header, history, _, recovered, funding, turnstile, installed,
    orchard, orchardAmount, deferred, pools, orchardRecovered, _, ironwood, ironwoodAmount,
    ironwoodRecovered, nsm⟩ := source
  have s : (if prepared.saplingCommitments = 0 then
    completion.sapling.root = prepared.before.sapling.current.root &&
      completion.sapling.frontier = prepared.before.sapling.current.frontier else true) = true := by
    split <;> rename_i zero
    · simp [(sapling zero).1, (sapling zero).2]
    · rfl
  have o : (if prepared.orchardCommitments = 0 then decide (completion.orchard = prepared.before.orchard.current)
      else true) = true := by split <;> simp_all only [orchard.2.1, decide_true]
  have i : (if prepared.ironwoodCommitments = 0 then decide (completion.ironwood = prepared.before.ironwood.current)
      else true) = true := by split <;> simp_all only [ironwood.2.1, decide_true]
  have recoveredOK := recovered_checked (v := prepared.effective.sapling.plaintextVersion) (fun x mem =>
    show SourceMoney prepared.before.profile.consensus x.value ∧
      x.plaintextVersion = prepared.effective.sapling.plaintextVersion from recovered x mem)
  obtain ⟨cb, cbAt, cbFunded⟩ := funding
  have reward : fundingSatisfied prepared.effective.rewards prepared.before.profile.consensus
      (prepared.before.height + 1) prepared.totalSubsidy cb completion.recovered = true := funding_checked cbFunded
  have checks : (!checkedChainPoolsAt prepared.before.profile (prepared.before.height + 1) ||
    (moneyRange prepared.before.profile.consensus (prepared.before.transparentValueBalance + prepared.transparentDelta) &&
      moneyRange prepared.before.profile.consensus (prepared.before.sprout.valueBalance + prepared.sproutDelta) &&
      moneyRange prepared.before.profile.consensus (prepared.before.sapling.valueBalance + prepared.saplingDelta) &&
      prepared.before.transparentValueBalance + prepared.transparentDelta +
        (prepared.before.sprout.valueBalance + prepared.sproutDelta) +
        (prepared.before.sapling.valueBalance + prepared.saplingDelta) +
        (prepared.before.orchard.valueBalance + prepared.orchardDelta) +
        (prepared.before.ironwood.valueBalance + prepared.ironwoodDelta) +
        (prepared.before.deferredValueBalance + prepared.deferredNetChange) ≤
        prepared.before.profile.consensus.subsidy.maxMoney)) = true := by
    cases active : checkedChainPoolsAt prepared.before.profile (prepared.before.height + 1) with
    | false => rfl
    | true =>
      obtain ⟨t, r, s, _, _, _, sum⟩ := pools ((checkedChainPoolsAt_source _ _).mp active)
      simp [moneyRange, SourceMoney] at t r s ⊢
      exact ⟨⟨⟨⟨t.1, t.2⟩, r.1, r.2⟩, s.1, s.2⟩, sum⟩
  have h := history.checked same
  have money {v} (good : SourceMoney prepared.before.profile.consensus v) :
      moneyRange prepared.before.profile.consensus v = true := by simpa [SourceMoney, moneyRange] using good
  simp only [acceptPrepared, require_ok (decide_eq_true sigops), sprout_checked sprout,
    require_ok s, require_ok o, require_ok (decide_eq_true orchard.1),
    require_ok i, require_ok (decide_eq_true ironwood.1), require_ok header.checked,
    h, completionCoinbase, cbAt, require_ok recoveredOK, require_ok (recovered_checked orchardRecovered),
    require_ok (recovered_checked ironwoodRecovered), require_ok reward, turnstile_checked turnstile,
    require_ok (money orchardAmount), require_ok (money ironwoodAmount), require_ok (money deferred),
    require_ok (money nsm), require_ok checks, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  obtain ⟨profile, height, tip, work, headers, utxos, sproutTree, sproutAnchors, sproutNullifiers, sproutAmount,
    saplingActive, saplingTree, saplingAnchors, saplingNullifiers, saplingAmount, transparent, deferredAmount,
    prefixes, nsmAmount⟩ := installed
  have orchardState : after.orchard = (if prepared.effective.orchard then
      ⟨true, completion.orchard, prepared.before.orchard.anchors.insert completion.orchard.root completion.orchard.root,
        prepared.candidateOrchardNullifiers, prepared.before.orchard.valueBalance + prepared.orchardDelta⟩
      else prepared.before.orchard) := by
    have effect := orchard.2.2
    change after.orchard = (if prepared.era.hasOrchard then _ else _)
    cases active : prepared.era.hasOrchard <;> simp only [active, Bool.false_eq_true, ↓reduceIte] at effect ⊢
    · exact effect
    · obtain ⟨a, c, anchors, nulls, funds⟩ := effect
      cases fields : after.orchard
      rw [fields] at a c anchors nulls funds
      simp only [NotePoolState.mk.injEq]
      exact ⟨a, c, anchors, nulls, funds⟩
  have ironwoodState : after.ironwood = (if prepared.effective.ironwood then
      ⟨true, completion.ironwood, prepared.before.ironwood.anchors.insert completion.ironwood.root completion.ironwood.root,
        prepared.candidateIronwoodNullifiers, prepared.before.ironwood.valueBalance + prepared.ironwoodDelta⟩
      else prepared.before.ironwood) := by
    have effect := ironwood.2.2
    change after.ironwood = (if prepared.era.hasIronwood then _ else _)
    cases active : prepared.era.hasIronwood <;> simp only [active, Bool.false_eq_true, ↓reduceIte] at effect ⊢
    · exact effect
    · obtain ⟨a, c, anchors, nulls, funds⟩ := effect
      cases fields : after.ironwood
      rw [fields] at a c anchors nulls funds
      simp only [NotePoolState.mk.injEq]
      exact ⟨a, c, anchors, nulls, funds⟩
  have sproutState : after.sprout =
      ⟨completion.sprout, prepared.before.sprout.anchors.insert completion.sprout.root completion.sprout,
        prepared.candidateSproutNullifiers, prepared.before.sprout.valueBalance + prepared.sproutDelta⟩ := by
    cases fields : after.sprout
    rw [fields] at sproutTree sproutAnchors sproutNullifiers sproutAmount
    simp only [SproutState.mk.injEq]
    exact ⟨sproutTree, sproutAnchors, sproutNullifiers, sproutAmount⟩
  have saplingState : after.sapling =
      ⟨prepared.effective.sapling.active, completion.sapling,
        prepared.before.sapling.anchors.insert completion.sapling.root completion.sapling.root,
        prepared.candidateSaplingNullifiers, prepared.before.sapling.valueBalance + prepared.saplingDelta⟩ := by
    change after.sapling.active = prepared.effective.sapling.active at saplingActive
    cases fields : after.sapling
    rw [fields] at saplingActive saplingTree saplingAnchors saplingNullifiers saplingAmount
    simp only [NotePoolState.mk.injEq]
    exact ⟨saplingActive, saplingTree, saplingAnchors, saplingNullifiers, saplingAmount⟩
  have retained : after.headers = Zcash.Header.Historical.retainHeaders prepared.before.headers
      ⟨prepared.block.hash, prepared.block.time, prepared.block.nBits, (workFor prepared.block.nBits).getD 0⟩ := by
    by_cases small : prepared.before.headers.size < Zcash.Header.Historical.historicalHeaderCapacity
    all_goals simpa [Zcash.Header.Historical.retainHeaders, small] using headers
  cases after
  simp only [State.mk.injEq]
  exact ⟨profile.symm, height.symm, tip.symm, work.symm, retained.symm, utxos.symm, sproutState.symm,
    saplingState.symm, orchardState.symm, ironwoodState.symm, trivial, transparent.symm,
    deferredAmount.symm, nsmAmount.symm, prefixes.symm⟩

end Zcash.Validation.Historical

namespace Zcash.Validation.Historical.HistoryStaged

open Zcash.Commitments.History (HashCall Plan)
open Zcash.Primitives.Blake2b256

/-- Geometry of a history call: its leaf range, epoch node widths, and role.
The job allocation is checked separately, once for the two phases. -/
def CallGeometry (phase : Phase) (call : HashCall) : Prop :=
  let nodes := if call.role = .root then 1 else 2
  0 < call.leaves ∧ call.start + call.leaves < 2 ^ 32 ∧
    nodes * call.epoch.format.nodeMinBytes ≤ call.message.size ∧
    call.message.size ≤ nodes * call.epoch.format.nodeMaxBytes ∧
    ¬ (phase = .parent ∧ call.role = .carry)

/-- Bounds only the calls along pure evaluation. No request, reply, or
successful history value is part of this certificate. -/
inductive PlanGeometry (hash : Interpretation) (phase : Phase) : Nat → Plan α → Prop where
  | done {remaining value} : PlanGeometry hash phase remaining (.done value)
  | fail {remaining error} : PlanGeometry hash phase remaining (.fail error)
  | hash {remaining call resume} : CallGeometry phase call →
      PlanGeometry hash phase remaining (resume (hash call.epoch.personalization call.message)) →
      PlanGeometry hash phase (remaining + 1) (.hash call resume)

private theorem checkedCall {job phase call} (owner : job < jobBound)
    (geometry : CallGeometry phase call) :
    ∃ request, checkedRequest job phase call = .ok request ∧
      request.personalization = call.epoch.personalization ∧ request.input = call.message := by
  have within : withinLimits job phase call = true := by
    cases phase <;> simpa [CallGeometry, withinLimits, Bool.and_eq_true, owner, and_assoc] using geometry
  simp [checkedRequest, within]

/-- The modeled History provider exchanges a single associated digest. -/
def idealExchange (hash : Interpretation) (_ : HashCall) (request : Batch.Request) : Except Error (List Batch.Reply) :=
  .ok (Batch.ideal hash [request])

private theorem runLoop_ideal {hash job phase remaining} {plan : Plan α}
    (owner : job < jobBound) (geometry : PlanGeometry hash phase remaining plan) :
    runLoop (m := Id) (idealExchange hash) job phase remaining plan =
      (Plan.eval hash plan).mapError Error.history := by
  induction geometry with
  | done => rw [runLoop, Plan.eval]; rfl
  | fail => rw [runLoop, Plan.eval]; rfl
  | @hash remaining call resume bounds _ ih =>
    obtain ⟨request, requestOk, person, input⟩ := checkedCall owner bounds
    have digest := checkReply_truthful (Batch.ideal_truthful hash [request])
    rw [person, input] at digest
    simp only [runLoop, requestOk, idealExchange, bind,
      Except.bind, digest, Plan.eval]
    exact ih

/-- The guarded history evaluator agrees with pure evaluation under the
per-call geometry and the actual phase round budget. -/
theorem run_ideal {hash job phase} {plan : Plan α} (owner : job < jobBound)
    (geometry : PlanGeometry hash phase maxRounds plan) :
    run (m := Id) (idealExchange hash) job phase plan =
      (Plan.eval hash plan).mapError Error.history :=
  runLoop_ideal owner geometry

end Zcash.Validation.Historical.HistoryStaged

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

open Zcash.Validation.Historical Zcash.Validation.Historical.CheckedHistory
open Zcash.Commitments.History Zcash.Primitives.Blake2b256
open Zcash.Types

private theorem evalBind (hash : Interpretation) (plan : Plan α) (next : α → Plan β) :
    Plan.eval hash (Plan.bind plan next) =
      Except.bind (Plan.eval hash plan) (fun a => Plan.eval hash (next a)) :=
  Plan.eval_bind hash plan next

/-- The selected next window must agree with the historical deployment's
required/branch/reset policy. Both windows come from the source selector. -/
def sourceWindows (p : Prepared) : Selection :=
  ⟨sourceWindowAt p.before.profile.consensus p.before.height,
    sourceWindowAt p.before.profile.consensus (p.before.height + 1)⟩

structure WindowSource (p : Prepared) : Prop where
  selected : Zcash.Upgrades.Historical.selectAt p.before.profile.consensus
    ⟨⟨p.before.height⟩, p.before.height + 1⟩ = .selected p.effective
  required : p.effective.history.required = (sourceWindows p).next.isSome
  roles : match (sourceWindows p).next with
    | none => (sourceWindows p).retained = none
    | some w => w.epoch.branch.toNat = p.effective.history.branch ∧
        (p.effective.history.reset = true ↔ w.start = p.before.height + 1) ∧
        (w.start ≠ p.before.height + 1 → (sourceWindows p).retained = some w)

private theorem WindowSource.checked {p} (source : WindowSource p) :
    selectWindows p = .ok (sourceWindows p) := by
  have agree : windowsAgree p (sourceWindows p) = true := by
    change (_ == _ && _) = true
    rw [source.required, beq_self_eq_true, Bool.true_and]
    have roles := source.roles
    cases picked : (sourceWindows p).next with
    | none => rw [picked] at roles; rw [roles]; rfl
    | some w =>
      rw [picked] at roles
      obtain ⟨branch, reset, append⟩ := roles
      by_cases first : w.start = p.before.height + 1
      · have go := reset.mpr first
        simp only [branch, first, go, beq_self_eq_true, Bool.true_and, Bool.true_or]
      · have go : p.effective.history.reset = false := Bool.eq_false_iff.mpr (fun active => first (reset.mp active))
        have different : (w.start == p.before.height + 1) = false :=
          Bool.eq_false_iff.mpr (fun e => first (eq_of_beq e))
        simp only [branch, go, append first, beq_self_eq_true, Bool.true_and, decide_true,
          Bool.or_true, different]
  have same : (⟨windowAt p.before.profile.consensus p.before.height,
      windowAt p.before.profile.consensus (p.before.height + 1)⟩ : Selection) = sourceWindows p := by
    simp [windowAt_eq_source, sourceWindows]
  simp [selectWindows, source.selected, same, agree, require, bind, Except.bind, pure, Except.pure]

private theorem SourceBag.unique {hash epoch input peaks a b}
    (first : SourceBag hash epoch input peaks a) (second : SourceBag hash epoch input peaks b) : a = b := by
  induction first with
  | nil => cases second; rfl
  | cons _ ih => cases second with | cons tail => exact ih tail

private theorem sourceRoot_exact {hash epoch frontier root}
    (source : SourceRoot hash epoch frontier root)
    (fits : ∀ first rest, frontier.peaks = first :: rest → BagFits hash epoch first.node rest) :
    Plan.eval hash (rootPlan epoch frontier) = .ok root := by
  obtain ⟨first, rest, node, peaks, bag, rfl⟩ := source
  obtain ⟨root, ran, first', rest', node', peaks', bag', rfl⟩ := rootPlan_complete peaks (fits first rest peaks)
  obtain ⟨rfl, rfl⟩ := List.cons.inj (peaks.symm.trans peaks')
  rw [SourceBag.unique bag bag']
  exact ran

/-- An empty window uses no cache. An active retained window authenticates
its exact bytes against its chronological source leaves and root. -/
inductive RetainedHistory (hash : Interpretation) (p : Prepared) (blocks : List AcceptedOccurrence) :
    Option Window → List Node → Frontier → Prop where
  | empty : p.before.history = none → RetainedHistory hash p blocks none [] Frontier.empty
  | active {w leaves frontier history} : p.before.history = some history →
      EpochLeaves w.epoch.format (blocks.drop (w.start - 1)) leaves →
      SourceFrontier hash w.epoch leaves frontier →
      SourceRoot hash w.epoch frontier history.root →
      SourceCache w.epoch w.start p.before.height history frontier →
      (∀ first rest, frontier.peaks = first :: rest → BagFits hash w.epoch first.node rest) →
      RetainedHistory hash p blocks (some w) leaves frontier

/-- Interpret the cache of the actual chronological parent without assuming
success of its import. Geometry covers bagging the retained source peaks. -/
theorem RetainedHistory.ofHistoryOf {hash} {p : Prepared} {blocks}
    (parent : HistoryOf hash blocks p.before)
    (fits : ∀ w leaves frontier, (sourceWindows p).retained = some w →
      SourceFrontier hash w.epoch leaves frontier →
      ∀ first rest, frontier.peaks = first :: rest → BagFits hash w.epoch first.node rest) :
    ∃ leaves frontier, RetainedHistory hash p blocks (sourceWindows p).retained leaves frontier := by
  obtain ⟨_, _, parent⟩ := parent
  change (match (sourceWindows p).retained with | none => _ | some _ => _) at parent
  cases picked : (sourceWindows p).retained with
  | none => exact ⟨[], Frontier.empty, .empty (by simpa only [picked] using parent)⟩
  | some w =>
    rw [picked] at parent
    obtain ⟨history, leaves, present, segment, frontier, tree, root, cache⟩ := parent
    exact ⟨leaves, frontier, .active present segment tree root cache (fits w leaves frontier picked tree)⟩

private theorem RetainedHistory.planned {hash p blocks w leaves frontier}
    (source : RetainedHistory hash p blocks w leaves frontier) :
    ∃ program, retainedPlan p.before w = .ok program ∧ Plan.eval hash program = .ok frontier := by
  cases source with
  | empty absent => exact ⟨.done Frontier.empty, by simp [retainedPlan, absent]; rfl, rfl⟩
  | @active w ys fr history present _ _ root cache fits =>
    refine ⟨importPlan w.epoch w.start p.before.height history, by simp [retainedPlan, present], ?_⟩
    exact importPlan_eq_ok_iff.mpr ⟨cache.importPeaks, sourceRoot_exact root fits⟩

/-- A new leaf uses installed pool roots and the exact source occurrence
counts. The source cache supplies exact native bytes and root at the next
height, rather than a successful evaluator result. -/
structure AppendSource (hash : Interpretation) (p : Prepared) (completion : Completion) (w : Window)
    (base : Frontier) (leaves : List Node) (after : State) : Prop where
  leaf : ∃ leaf,
    SourceLeaf w.epoch.format (sourceLeafFields w.epoch.format (p.before.height + 1) p.block
      (PoolRoots.ofCompletion completion)) leaf ∧
    cacheCapacity (p.before.height + 1 - w.start + 1) = true ∧
    cacheCapacity (base.leafCount + 1) = true ∧
    (∀ peak ∈ base.peaks, Node.Fits w.epoch.format peak.node) ∧
    AppendFits hash w.epoch leaves leaf ∧
    (∀ extended, SourceFrontier hash w.epoch (leaves ++ [leaf]) extended →
      ∃ history, after.history = some history ∧ SourceRoot hash w.epoch extended history.root ∧
        SourceCache w.epoch w.start (p.before.height + 1) history extended ∧
        ∀ first rest, extended.peaks = first :: rest → BagFits hash w.epoch first.node rest)

private theorem AppendSource.planned {hash p completion w base leaves after retained}
    (source : AppendSource hash p completion w base leaves after)
    (prior : SourceFrontier hash w.epoch leaves base)
    (baseEq : (if w.start = p.before.height + 1 then Frontier.empty else retained) = base) :
    ∃ candidate, candidateLeaf p completion (some w) = .ok candidate ∧
      Plan.eval hash (nextPlan (p.before.height + 1) retained candidate) = .ok after.history := by
  obtain ⟨leaf, fields, count, bound, oldFits, appendFits, result⟩ := source.leaf
  obtain ⟨ext, appended, tree⟩ := appendPlan_complete prior bound oldFits appendFits
  obtain ⟨history, same, root, cache, fits⟩ := result ext tree
  have made : makeLeaf w.epoch.format
      (leafFields w.epoch.format (p.before.height + 1) p.block
        (sourceCounts projectedActivity p.block.transactions) (PoolRoots.ofCompletion completion)) = .ok leaf :=
    makeLeaf_eq_ok_iff.mpr fields
  refine ⟨some (w, leaf), ?_, ?_⟩
  · simp [candidateLeaf, candidateLeafForRoots, count, countActivities_eq_sourceCounts,
      made, require, bind, Except.bind, Except.mapError, pure, Except.pure]
  · change Plan.eval hash
      ((appendPlan w.epoch (if w.start = p.before.height + 1 then Frontier.empty else retained) leaf).bind
        (fun advanced => (rootPlan w.epoch advanced).bind (fun root =>
          (Plan.ofExcept (exportHistory w.epoch advanced root)).bind (fun h => .done (some h))))) = _
    rw [baseEq, evalBind, appended]
    change Plan.eval hash ((rootPlan w.epoch ext).bind _) = _
    rw [evalBind, sourceRoot_exact root fits]
    change Plan.eval hash ((Plan.ofExcept (exportHistory w.epoch ext history.root)).bind _) = _
    rw [evalBind, Plan.eval_ofExcept, cache.exportHistory, same]
    rfl

/-- Pure constructive history for one selected edge, including the independent
contextual admission/installation conditions. History geometry never grants a
provider the right to supply the installed cache or choose its epoch. -/
structure HistorySource (hash : Interpretation) (scope : MixedBlockValidation.Prepared) (result : MixedBlockValidation.Accepted) : Prop where
  windows : WindowSource scope.prepared
  completion : SourceCompletionRules scope.prepared result.completion result.after
  stored : result.completion.history = result.after.history
  combined : ∀ h, result.checked.combined = some h → result.completion.blockCommitment = some h
  transition : ∃ blocks leaves front,
    RetainedHistory hash scope.prepared blocks (sourceWindows scope.prepared).retained leaves front ∧
    match (sourceWindows scope.prepared).next with
    | none => result.after.history = none
    | some w =>
      if w.start = scope.prepared.before.height + 1 then
        AppendSource hash scope.prepared result.completion w Frontier.empty [] result.after
      else SourceFrontier hash w.epoch leaves front ∧
        AppendSource hash scope.prepared result.completion w front leaves result.after
  parentGeometry : ∀ parent, CheckedHistory.planCompleted scope.prepared (sourceWindows scope.prepared)
      result.completion result.checked.combined = .ok parent →
    HistoryStaged.PlanGeometry hash .parent 64 parent
  nextGeometry : ∀ parent next, CheckedHistory.planCompleted scope.prepared (sourceWindows scope.prepared)
      result.completion result.checked.combined = .ok parent →
    Plan.eval hash parent = .ok next →
    HistoryStaged.PlanGeometry hash .next 64 next

set_option maxHeartbeats 1000000 in
/-- Derive both successful plan evaluations and the exact installed poststate.
The last step lowers the independent completion effects to the real installer. -/
theorem HistorySource.plans {hash scope result} (source : HistorySource hash scope result) :
    ∃ windows parent next,
      selectWindows scope.prepared = .ok windows ∧
      planCompleted scope.prepared windows result.completion result.checked.combined = .ok parent ∧
      Plan.eval hash parent = .ok next ∧
      Plan.eval hash next = .ok (.ok result.after) ∧
      HistoryStaged.PlanGeometry hash .parent 64 parent ∧
      HistoryStaged.PlanGeometry hash .next 64 next := by
  obtain ⟨blocks, leaves, front, old, edge⟩ := source.transition
  obtain ⟨oldPlan, oldMade, oldRun⟩ := old.planned
  let p := scope.prepared
  let completion := result.completion
  let windows := sourceWindows p
  have choose : selectWindows p = .ok windows := source.windows.checked
  have agreement : result.checked.combined.all (fun expected => completion.blockCommitment == some expected) = true := by
    cases picked : result.checked.combined with
    | none => rfl
    | some h => simpa only [Option.all_some, beq_iff_eq] using source.combined h picked
  have commitment := source.completion.2.2.2.1.checked
  have shape := source.completion.2.2.2.2.1.checked source.stored
  have installed := source.completion.checked source.stored
  have advance : ∃ candidate, candidateLeaf p completion windows.next = .ok candidate ∧
      Plan.eval hash (nextPlan (p.before.height + 1) front candidate) = .ok result.after.history := by
    change (match windows.next with | none => _ | some _ => _) at edge
    cases picked : windows.next with
    | none =>
      rw [picked] at edge
      exact ⟨none, by simp [candidateLeaf, candidateLeafForRoots, pure, Except.pure],
        by rw [edge]; rfl⟩
    | some w =>
      rw [picked] at edge
      change (if w.start = p.before.height + 1 then AppendSource hash p completion w Frontier.empty [] result.after
        else SourceFrontier hash w.epoch leaves front ∧ AppendSource hash p completion w front leaves result.after) at edge
      by_cases first : w.start = p.before.height + 1
      · have start : AppendSource hash p completion w Frontier.empty [] result.after := by simpa only [first, ↓reduceIte] using edge
        exact start.planned (SourceFrontier.empty hash w.epoch) (by simp [first])
      · obtain ⟨ancestry, append⟩ := (show SourceFrontier hash w.epoch leaves front ∧
            AppendSource hash p completion w front leaves result.after by simpa only [first, ↓reduceIte] using edge)
        exact append.planned ancestry (by simp [first])
  obtain ⟨candidate, made, ran⟩ := advance
  let tail (retained : Frontier) : Plan (Except CheckedHistory.Error State) :=
    (nextPlan (p.before.height + 1) retained candidate).bind (fun history => .done (install p completion history))
  let next := tail front
  let parent := oldPlan.bind (fun retained => .done (tail retained))
  have planned : planCompleted p windows completion result.checked.combined = .ok parent := by
    simp [planCompleted, p, completion, windows, agreement, commitment, shape, oldMade, made,
      require, bind, Except.bind, Except.mapError, pure, Except.pure, parent, tail]
  have first : Plan.eval hash parent = .ok next := by
    rw [show parent = oldPlan.bind (fun retained => .done (tail retained)) from rfl, evalBind, oldRun]
    rfl
  have installation : install p completion result.after.history = .ok result.after := by
    have same := source.stored
    change completion.history = result.after.history at same
    have unchanged : {completion with history := result.after.history} = completion := by rw [← same]
    have shape' : completedHistory p completion = .ok result.after.history := shape
    have installed' : acceptPrepared p completion = .ok result.after := installed
    unfold install
    rw [unchanged]
    simp [shape', same, installed', bind, Except.bind, Except.mapError]
  have last : Plan.eval hash next = .ok (.ok result.after) := by
    change Plan.eval hash ((nextPlan (p.before.height + 1) front candidate).bind _) = _
    rw [evalBind, ran]
    change Except.ok (install p completion result.after.history) = _
    rw [installation]
  exact ⟨windows, parent, next, choose, planned, first, last, source.parentGeometry parent planned,
    source.nextGeometry parent next planned first⟩

/-- Extend the chronological meaning for an actual reachable mixed-mode
parent, including the first leaf of a reset epoch. No legacy-native execution
history is needed. -/
theorem HistorySource.epochStep {hash scope result blocks} (source : HistorySource hash scope result)
    (raw : ByteArray) (prior : HistoryOf hash blocks scope.prepared.before) :
    HistoryOf hash (blocks ++
      [⟨raw, scope.prepared.block, scope.prepared.before.height + 1, PoolRoots.ofState result.after⟩]) result.after := by
  obtain ⟨_, _, _, choice, planned, first, last, _, _⟩ := source.plans
  exact planCompleted_epoch_step raw prior choice planned first last

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion
