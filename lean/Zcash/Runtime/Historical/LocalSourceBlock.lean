module

public import Zcash.Runtime.Historical.LocalSourcePreparation
public import Zcash.Runtime.Historical.LocalSourceCanonicalFold
public import Zcash.Runtime.Historical.LocalSourceRewards
import all Zcash.Validation.Historical.AdmissionProofs
import all Zcash.Validation.Historical.StateInvariant
import all Zcash.Validation.Historical.Proofs
import all Zcash.Network.Historical

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Accounting.Historical Zcash.Types
open Zcash.Network.Historical
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Orchard.Historical (actionCount hasInputs)
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical

private theorem vacancy_checked {table : UtxoTable} {txs : List Transaction}
    (source : SourceVacantTransactions table txs) : noBip30Overwrite table txs = true := by
  apply List.all_eq_true.mpr
  intro tx member
  let low : OutPoint := ⟨tx.hash, 0⟩
  change (match table.getEntryGE? low with
    | none => true | some (point, _) => point.hash != tx.hash) = true
  cases found : table.getEntryGE? low with
  | none => rfl
  | some entry =>
    obtain ⟨point, value⟩ := entry
    by_cases sameHash : point.hash = tx.hash
    · rw [utxoEntryGE_find] at found
      have onList := List.mem_of_find?_eq_some found
      have stored := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp onList
      have absent := source tx member point.index
      have eq : (⟨tx.hash, point.index⟩ : OutPoint) = point := by cases point; simp_all
      rw [eq, stored] at absent
      cases absent
    · exact bne_iff_ne.mpr sameHash

private theorem shape_checked {block : Block} (source : SourceBlockShape block) :
    (block.rawSize ≤ Zcash.Types.maxBlockBytes && !block.transactions.isEmpty &&
      block.transactions.length ≤ Zcash.Types.maxBlockBytes &&
      noDuplicates (block.transactions.map Transaction.hash)) = true := by
  rw [← source_no_duplicates_matches, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    source_no_duplicates_iff]
  have nonempty : block.transactions.isEmpty = false := by
    cases h : block.transactions with
    | nil => exact False.elim (source.2.1 h)
    | cons => rfl
  simpa only [decide_eq_true_eq, Bool.not_eq_true'] using
    And.intro (And.intro (And.intro source.1 nonempty) source.2.2.1) source.2.2.2

private theorem budget_checked {block : Block} {era : Era}
    (source : era = .nu7 → SourceNu7ShieldedBudget block.transactions) :
    (era != .nu7 || checkNu7ShieldedBudget block.transactions) = true := by
  cases era <;> first
    | rfl
    | simpa only [show (Era.nu7 != Era.nu7) = false from rfl, Bool.false_or] using
        (checkNu7ShieldedBudget_iff_source _).mpr (source rfl)

private theorem coinbase_checked {tx : Transaction} (source : SourceCoinbaseShape tx) :
    coinbaseShape tx = true := by
  obtain ⟨input, inputs, point, index, lower, upper⟩ := source
  simp [coinbaseShape, isCoinbase, OutPoint.isNull, inputs, point, Hash32.zero, index, lower, upper]

private theorem height_checked {height : Nat} {tx : Transaction} (source : SourceBip34 height tx) :
    bip34 height tx = true := by
  obtain ⟨input, inputs, size, bytes⟩ := source
  simp [bip34, hasPrefix, inputs, size, bytes]

private theorem founders_checked {consensus : Consensus} {height : Nat} {tx : Transaction}
    (source : SourceFoundersPayment consensus height tx) :
    founderSatisfied (rewardsAt consensus height) consensus.subsidy height tx = true := by
  rw [SourceFoundersPayment, source_founders_payment_matches] at source
  cases payment : foundersPayment (rewardsAt consensus height) consensus.subsidy height with
  | none => simp [founderSatisfied, payment]
  | some out =>
    simp only [payment] at source
    simp only [founderSatisfied, payment]
    exact List.any_eq_true.mpr ⟨out, source, by simp⟩

/-- The selected source excludes invalid deployment parameters independently
  of transaction validation. -/
theorem Preparation.deployment {parent input scope} (source : Preparation parent input scope) :
    validDeployment parent.profile = true := by
  cases h : validDeployment parent.profile with
  | true => rfl
  | false =>
    have selected := source.original.selectedPolicy
    simp [selectPolicy, checkDeployment, h] at selected

set_option maxHeartbeats 1500000 in
/-- Run actual historical preparation from the contextual source, ordered
  input and pool effects, checked reward semantics and exact original frame. -/
theorem Preparation.ordinary {parent input scope} (source : Preparation parent input scope) :
    prepareBlock parent scope.commitments.projection.block input.receivedAt = .ok scope.prepared := by
  let block := scope.commitments.projection.block
  let p := scope.prepared
  let consensus := parent.profile.consensus
  let height := parent.height + 1
  let era := p.era
  let selected := policy consensus height era
  have src : SourceBlockAdmission parent block input.receivedAt era p.feeTotal p.deferredNetChange
      p.totalSubsidy p.nextNsmValueBalance := source.original.admission
  have layout : PreparationBinding parent block p := source.original.binding
  have assigned : eraAt consensus height = some era := (eraAt_matches_source _ _).trans src.eraSelected
  have supported := src.supportedNext.1
  have stage : selectAt consensus ⟨⟨parent.height⟩, height⟩ = .selected selected := by
    rw [selectAt_next, assigned]
    cases h : era <;> simp_all [selected, height]
  have txs : ∀ tx ∈ block.transactions, SourceTransactionAdmission consensus era height block.time tx :=
    fun tx mem => SourceTransactionAdmission.of_selected src.eraSelected (source.transactions tx mem)
  obtain ⟨coinbase, rest, utxos, added, orchardNf, ironwoodNf, folded, ordered, output, orchardAnchor,
    orchardFresh, ironwoodAnchor, ironwoodFresh, poolBound, ordinary, outUtxos, outSprout, outSapling,
    outOrchard, outIronwood, outContexts, fees, sproutDelta, saplingDelta, orchardDelta, ironwoodDelta,
    transparentDelta, sproutCount, saplingCount, orchardCount, ironwoodCount⟩ := source.fold
  obtain ⟨cb, txRest, cbLayout, cbShape, cbHeight, cbBundles, cbFounders, cbValue, amount, claim⟩ := src.coinbase
  rw [ordered] at cbLayout
  obtain ⟨rfl, rfl⟩ := List.cons.inj cbLayout
  have cbAdmitted := transactionChecks_of_source (txs coinbase (by rw [ordered]; simp))
  have checkedOrdinaries := applyOrdinaries_of_source (fun tx mem => txs tx (by rw [ordered]; simp [mem])) ordinary
  have cbInsert := addOutputs_of_source output (by simpa using coinbase.outputsBounded)
  have cbOrchard := addOrchardNullifiers_of_source orchardFresh
  have cbIronwood := addOrchardNullifiers_of_source ironwoodFresh
  have treeOrchard := knownOrchardAnchor_of_source orchardAnchor
  have treeIronwood := knownIronwoodAnchor_of_source ironwoodAnchor
  have poolPrefix := blockPoolPrefixInRange_of_source poolBound
  have reward := checkedCoinbaseClaimAndDelta_complete source.deployment claim
  rw [← src.totalSubsidy_eq, ← src.deferredNetChange_eq, ← src.nextNsm_eq, fees] at reward
  have cbValueEq := (source_coinbase_output_value_matches consensus coinbase).symm.trans amount
  have noLegacy : (coinbase.joinSplits.isEmpty && coinbase.saplingSpends.isEmpty) = true :=
    by simp [cbBundles.1, cbBundles.2.1]
  obtain ⟨_, cbSpends, notes, noOrchardSpends, orchardAbsent, noIronwoodSpends⟩ := cbBundles
  have noShieldedSpends : (!hasInputs coinbase.orchard && (!selected.ironwood || coinbase.orchard.isNone) &&
      coinbase.ironwood.all (fun bundle => !bundle.enableSpends)) = true := by
    have orchard : (!selected.ironwood || coinbase.orchard.isNone) = true := by
      change (!era.hasIronwood || coinbase.orchard.isNone) = true
      cases h : era.hasIronwood <;> simp [h, orchardAbsent]
    have ironwood : (coinbase.ironwood.all fun bundle => !bundle.enableSpends) = true := by
      cases h : coinbase.ironwood <;> simp [h, noIronwoodSpends]
    simp [noOrchardSpends, orchard, ironwood]
  have allowedNotes : (selected.sapling.coinbaseNotes || !hasSaplingBundle coinbase) = true := by
    rcases notes with inHeartwood | inCanopy | inOrchard | empty
    · simp [selected, inHeartwood, policy]
    · simp [selected, inCanopy, policy]
    · cases h : era <;> simp_all [selected, policy, Era.hasOrchard]
    · simp [hasSaplingBundle, Zcash.Pools.Sapling.hasBundle, cbSpends, empty]
  have cbKnown := coinbase_checked cbShape
  have bip := height_checked cbHeight
  have founders : founderSatisfied selected.rewards parent.profile.consensus.subsidy (parent.height + 1) coinbase = true :=
    founders_checked cbFounders
  have headers := headerChecks_of_source src.header
  have vacant : noBip30Overwrite parent.utxos block.transactions = true := vacancy_checked source.vacant
  have shape := shape_checked src.shape
  have budget : (selected.era != .nu7 || checkNu7ShieldedBudget block.transactions) = true :=
    budget_checked src.shieldedBudget
  have orchardCapacity : (!selected.orchard || decide (parent.orchard.current.leafCount +
      block.transactions.foldl (fun n tx => n + actionCount tx.orchard) 0 ≤ 2 ^ 32)) = true := by
    simpa only [selected, policy, Bool.or_eq_true, decide_eq_true_eq, SourceOrchardTreeCapacity] using
      src.orchardCapacity
  have ironwoodCapacity : (!selected.ironwood || decide (parent.ironwood.current.leafCount +
      block.transactions.foldl (fun n tx => n + actionCount tx.ironwood) 0 ≤ 2 ^ 32)) = true := by
    simpa only [selected, policy, Bool.or_eq_true, decide_eq_true_eq, SourceIronwoodTreeCapacity] using
      src.ironwoodCapacity
  have init : ordinaryFoldAfterCoinbase parent coinbase utxos added orchardNf ironwoodNf =
      sourceCoinbaseFold parent coinbase utxos added orchardNf ironwoodNf := rfl
  rw [← init] at poolPrefix checkedOrdinaries
  change transactionChecks parent.profile.consensus selected (parent.height + 1) block.time coinbase = .ok () at cbAdmitted
  change applyOrdinaries parent selected (parent.height + 1) block.time
    (ordinaryFoldAfterCoinbase parent coinbase utxos added orchardNf ironwoodNf) rest = .ok folded at checkedOrdinaries
  change coinbaseOutputValue parent.profile.consensus coinbase = some cbValue at cbValueEq
  change checkedCoinbaseClaimAndDelta selected.rewards parent.profile.consensus (parent.height + 1)
    cbValue folded.fees parent.nsmValueBalance = some ⟨true, p.deferredNetChange, p.totalSubsidy, p.nextNsmValueBalance⟩ at reward
  have canonical : p.jobs = buildJobs parent block selected folded.contextsRev.reverse := by
    rw [layout.2.2.2, layout.1, layout.2.1, ← buildJobs_matches_canonical_plan]
    rw [outContexts]
  change prepareBlock parent block input.receivedAt = .ok p
  unfold prepareBlock
  dsimp only
  rw [show selectAt parent.profile.consensus ⟨⟨parent.height⟩, parent.height + 1⟩ = .selected selected from stage]
  simp only [shape, budget, headers, vacant, require, bind, Except.bind, ↓reduceIte]
  rw [ordered]
  have orchardFits := ordered ▸ orchardCapacity
  have ironwoodFits := ordered ▸ ironwoodCapacity
  simp only [cbAdmitted, cbKnown, bip, noLegacy, noShieldedSpends, allowedNotes, founders,
    cbOrchard, treeOrchard, cbIronwood, treeIronwood, cbInsert, poolPrefix, checkedOrdinaries,
    cbValueEq, reward, orchardFits, ironwoodFits, pure, Except.pure,
    Except.mapError, ↓reduceIte, Except.ok.injEq]
  have countSprout := sproutCount.trans (by rw [← allJoinSplits_matches_source, ordered])
  have countSapling := saplingCount.trans (saplingCommitments_sum block.transactions).symm
  have countOrchard := orchardCount.trans (orchardCommitments_sum block.transactions).symm
  have countIronwood := ironwoodCount.trans (ironwoodCommitments_sum block.transactions).symm
  rw [ordered] at countSapling countOrchard countIronwood
  change _ = (⟨p.block, p.before, p.era, p.candidateUtxos, p.candidateSproutNullifiers, p.candidateSaplingNullifiers,
    p.scriptContexts, p.feeTotal, p.deferredNetChange, p.sproutDelta, p.saplingDelta, p.transparentDelta,
    p.sproutCommitments, p.saplingCommitments, p.jobs, p.candidateOrchardNullifiers, p.orchardDelta,
    p.orchardCommitments, p.candidateIronwoodNullifiers, p.ironwoodDelta, p.ironwoodCommitments,
    p.totalSubsidy, p.nextNsmValueBalance⟩ : Prepared)
  simp only [Prepared.mk.injEq]
  exact ⟨layout.2.1.symm, layout.1.symm, rfl, outUtxos.symm, outSprout.symm, outSapling.symm,
    outContexts.symm, fees.symm, trivial, sproutDelta.symm, saplingDelta.symm, transparentDelta.symm,
    countSprout.symm, countSapling.symm, canonical.symm, outOrchard.symm, orchardDelta.symm,
    countOrchard.symm, outIronwood.symm, ironwoodDelta.symm, countIronwood.symm, trivial, trivial⟩

/-- Produce the exact maintained historical `prepare` result from source
  framing and the full independent admission/transition domain. -/
theorem Preparation.prepare {parent input scope} (source : Preparation parent input scope) :
    MixedBlockValidation.prepare Sha256.hash Blake2b256.hash parent (cursor input) input.receivedAt = .ok scope :=
  source.assemble source.ordinary

end Zcash.Runtime.Historical.BranchProbe.LocalSource
