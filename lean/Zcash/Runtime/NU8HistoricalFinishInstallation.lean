module

import all Zcash.Validation.Historical.Spec
import all Zcash.Validation.Historical.Exec
import all Zcash.Accounting.Historical.Exec
public import Zcash.Validation.Historical.CompletionProofs
public import Zcash.Accounting.Historical.Proofs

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
