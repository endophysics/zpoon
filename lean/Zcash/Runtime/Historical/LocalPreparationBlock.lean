module

public import Zcash.Runtime.Historical.LocalPreparationOrdinary
public import Zcash.Runtime.Historical.LocalDecisionDomainPreparation
import all Zcash.Accounting.Historical.Proofs
import all Zcash.Runtime.Historical.LocalSourceBlock
import all Zcash.Runtime.Historical.LocalSourceRewards
import all Zcash.Validation.Historical.AdmissionProofs
import all Zcash.Validation.Historical.Proofs
import all Zcash.Validation.Historical.StateInvariant

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Accounting.Historical Zcash.Chain.Historical.Branch Zcash.Network.Historical
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Types Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open Zcash.Header.Historical (SourceMedianTime SourceDifficulty medianTimePast medianTimePast_source
  expectedBitsAt expectedBitsAt_complete)
open Zcash.Pools.Orchard.Historical (hasInputs)

/-- The non-operational header rules. The two time and two difficulty guards
are distinguished even though their returned error codes coincide. -/
inductive HeaderPreparationFault (parent : State) (block : Block) : RejectReason → Prop where
  | version : ¬ 4 ≤ block.version → HeaderPreparationFault parent block .headerVersion
  | timeWindow {median : Nat} : SourceMedianTime parent.headers.toList median →
      ¬ (block.time < 2 ^ 32 ∧ median < block.time) → HeaderPreparationFault parent block .headerTime
  | medianFuture {median first : Nat} : SourceMedianTime parent.headers.toList median →
      parent.profile.consensus.exceptions.mtpFutureFirstHeight = some first →
      ¬ (parent.height + 1 < first ∨
        block.time ≤ median + parent.profile.consensus.exceptions.mtpFutureSeconds) →
      HeaderPreparationFault parent block .headerTime
  | canonicalTarget : ¬ SourceCanonicalTarget block.nBits → HeaderPreparationFault parent block .difficulty
  | expectedDifficulty :
      ¬ SourceDifficulty parent.profile.consensus ⟨parent.height, parent.headers.toList, block.time⟩
        (some block.nBits) → HeaderPreparationFault parent block .difficulty

/-- The Action-bundle rules on the coinbase, separate from the legacy
shielded-spend prohibition and the Sapling output-note activation. -/
def SourceCoinbaseActionFlags (era : Era) (tx : Transaction) : Prop :=
  hasInputs tx.orchard = false ∧ (era.hasIronwood = true → tx.orchard = none) ∧
    ∀ bundle, tx.ironwood = some bundle → bundle.enableSpends = false

inductive CoinbasePreparationFault (parent : State) (era : Era) (time : Nat)
    (tx : Transaction) : RejectReason → Prop where
  | transaction {reason} :
      TransactionFault parent.profile.consensus (policy parent.profile.consensus (parent.height + 1) era)
        (parent.height + 1) time tx reason → CoinbasePreparationFault parent era time tx reason
  | shape : ¬ SourceCoinbaseShape tx → CoinbasePreparationFault parent era time tx .coinbase
  | height : ¬ SourceBip34 (parent.height + 1) tx → CoinbasePreparationFault parent era time tx .bip34
  | legacySpends : ¬ (tx.joinSplits = [] ∧ tx.saplingSpends = []) →
      CoinbasePreparationFault parent era time tx .coinbase
  | actionFlags : ¬ SourceCoinbaseActionFlags era tx → CoinbasePreparationFault parent era time tx .coinbase
  | saplingNotes : ¬ (era = .heartwood ∨ era = .canopy ∨ era.hasOrchard ∨ tx.saplingCommitments = []) →
      CoinbasePreparationFault parent era time tx .coinbase
  | founders : ¬ SourceFoundersPayment parent.profile.consensus (parent.height + 1) tx →
      CoinbasePreparationFault parent era time tx .founders
  | orchardNullifiers {reason} : SourceTransaction parent.profile.consensus era (parent.height + 1) time tx →
      OrchardInsertFault parent.orchard.nullifiers tx.orchard reason → CoinbasePreparationFault parent era time tx reason
  | orchardAnchor : ¬ SourceOrchardBundleAnchor parent tx.orchard →
      CoinbasePreparationFault parent era time tx .unknownAnchor
  | ironwoodNullifiers {reason} : SourceTransaction parent.profile.consensus era (parent.height + 1) time tx →
      OrchardInsertFault parent.ironwood.nullifiers tx.ironwood reason → CoinbasePreparationFault parent era time tx reason
  | ironwoodAnchor : ¬ SourceIronwoodBundleAnchor parent tx.ironwood →
      CoinbasePreparationFault parent era time tx .unknownAnchor

/-- The independently specified coinbase step before the running pool bound.
The ordinary prefix starts with these exact output and nullifier effects. -/
structure CoinbasePreparationPrefix (parent : State) (era : Era) (time : Nat)
    (coinbase : Transaction) (start : Fold) : Prop where
  transaction : SourceTransaction parent.profile.consensus era (parent.height + 1) time coinbase
  shape : SourceCoinbaseShape coinbase
  height : SourceBip34 (parent.height + 1) coinbase
  bundles : SourceCoinbaseBundles era coinbase
  founders : SourceFoundersPayment parent.profile.consensus (parent.height + 1) coinbase
  orchardAnchor : SourceOrchardBundleAnchor parent coinbase.orchard
  ironwoodAnchor : SourceIronwoodBundleAnchor parent coinbase.ironwood
  installed : ∃ table amount orchard ironwood,
    SourceOutputInsertion coinbase (parent.height + 1) true 0 parent.utxos 0 coinbase.outputs table amount ∧
    SourceFreshEntries parent.orchard.nullifiers (SourceOrchardNullifiers coinbase.orchard) orchard ∧
    SourceFreshEntries parent.ironwood.nullifiers (SourceOrchardNullifiers coinbase.ironwood) ironwood ∧
    start = sourceCoinbaseFold parent coinbase table amount orchard ironwood

/-- The arithmetic part of source rewards does not assert that the claimed
reward was accepted. An arithmetic stop and an incorrect claim are distinct. -/
def SourceCoinbaseArithmetic (consensus : Consensus) (height : Nat)
    (value fees reserve : Int) : Prop :=
  let total := sourceTotalBlockSubsidy consensus height reserve
  let delta := sourceDeferredNetChange consensus height total
  SourceNsmAccounting consensus height fees reserve total (sourceNsmExpectedChange consensus height fees reserve) ∧
    SourceCheckedDeferredNetChange consensus height total ∧ SourceSignedMoney consensus value ∧
    SourceSignedMoney consensus delta ∧ SourceSignedMoney consensus (value + delta) ∧
    SourceMoney consensus (total + sourceMinerFees consensus height fees)

/-- Context-sensitive failures carry a successful *source* transaction
admission. In particular a contextual nullifier conflict is distinct from a
transaction-local duplicate in a selected pool. -/
inductive OrdinaryPreparationFault (parent : State) (era : Era) (time : Nat)
    (reached : Fold) (tx : Transaction) : RejectReason → Prop where
  | transaction {reason} :
      TransactionFault parent.profile.consensus (policy parent.profile.consensus (parent.height + 1) era)
        (parent.height + 1) time tx reason → OrdinaryPreparationFault parent era time reached tx reason
  | contextual {reason} : SourceTransaction parent.profile.consensus era (parent.height + 1) time tx →
      OrdinaryContextFault parent (parent.height + 1) reached tx reason →
      OrdinaryPreparationFault parent era time reached tx reason

/-- Aggregate failures after all transactions completed their preparation. -/
inductive PublicationPreparationFault (parent : State) (era : Era) (block : Block)
    (coinbase : Transaction) (folded : Fold) : RejectReason → Prop where
  | coinbaseValue : sourceCoinbaseOutputValue parent.profile.consensus coinbase = none →
      PublicationPreparationFault parent era block coinbase folded .amount
  | rewardArithmetic {value : Int} : sourceCoinbaseOutputValue parent.profile.consensus coinbase = some value →
      ¬ SourceCoinbaseArithmetic parent.profile.consensus (parent.height + 1) value folded.fees parent.nsmValueBalance →
      PublicationPreparationFault parent era block coinbase folded .amount
  | subsidy {value : Int} : sourceCoinbaseOutputValue parent.profile.consensus coinbase = some value →
      SourceCoinbaseArithmetic parent.profile.consensus (parent.height + 1) value folded.fees parent.nsmValueBalance →
      ¬ SourceCoinbaseClaim parent.profile.consensus (parent.height + 1) value folded.fees parent.nsmValueBalance →
      PublicationPreparationFault parent era block coinbase folded .subsidy
  | orchardCapacity {value : Int} : sourceCoinbaseOutputValue parent.profile.consensus coinbase = some value →
      SourceCheckedCoinbaseClaim parent.profile.consensus (parent.height + 1) value folded.fees parent.nsmValueBalance →
      ¬ SourceOrchardTreeCapacity parent era block → PublicationPreparationFault parent era block coinbase folded .amount
  | ironwoodCapacity {value : Int} : sourceCoinbaseOutputValue parent.profile.consensus coinbase = some value →
      SourceCheckedCoinbaseClaim parent.profile.consensus (parent.height + 1) value folded.fees parent.nsmValueBalance →
      SourceOrchardTreeCapacity parent era block → ¬ SourceIronwoodTreeCapacity parent era block →
      PublicationPreparationFault parent era block coinbase folded .amount

/-- Each failure uses the deployed policy and the chronological original
transaction list. In `ordinary`, the failed whole-block ordinal is
`earlier.length + 1`, after the coinbase and exactly the admitted prefix.
`transaction` faults on an occurrence address its transaction-local rules;
nullifier insertion faults instead address the appropriate accumulated map. -/
inductive BlockPreparationFault (parent : State) (block : Block) (era : Era) : RuleError → Prop where
  | shape : ¬ SourceBlockShape block → BlockPreparationFault parent block era (.rejected .prepare .blockShape)
  | shieldedBudget : era = .nu7 → ¬ SourceNu7ShieldedBudget block.transactions →
      BlockPreparationFault parent block era (.rejected .prepare .shieldedBudget)
  | header {reason} : HeaderPreparationFault parent block reason →
      BlockPreparationFault parent block era (.rejected .prepare reason)
  | bip30 {earlier later : List Transaction} {tx : Transaction} {index : UInt32} {utxo : Utxo} :
      block.transactions = earlier ++ tx :: later → SourceVacantTransactions parent.utxos earlier →
      parent.utxos[({ hash := tx.hash, index } : OutPoint)]? = some utxo →
      BlockPreparationFault parent block era (.rejected .prepare .bip30)
  | coinbase {tx : Transaction} {rest : List Transaction} {reason} :
      block.transactions = tx :: rest → CoinbasePreparationFault parent era block.time tx reason →
      BlockPreparationFault parent block era (.rejected .prepare reason)
  | coinbasePoolPrefix {coinbase : Transaction} {rest : List Transaction} {start : Fold} :
      block.transactions = coinbase :: rest → CoinbasePreparationPrefix parent era block.time coinbase start →
      ¬ SourceBlockPoolPrefix parent.profile (parent.height + 1) start →
      BlockPreparationFault parent block era (.rejected .prepare .amount)
  | ordinary {coinbase tx : Transaction} {earlier suffix : List Transaction} {start reached : Fold} {reason} :
      block.transactions = coinbase :: (earlier ++ tx :: suffix) →
      CoinbasePreparationPrefix parent era block.time coinbase start →
      SourceBlockPoolPrefix parent.profile (parent.height + 1) start →
      SourceOrdinaries parent (parent.height + 1) start earlier reached →
      (∀ passed ∈ earlier, SourceTransaction parent.profile.consensus era (parent.height + 1) block.time passed) →
      OrdinaryPreparationFault parent era block.time reached tx reason →
      BlockPreparationFault parent block era (.rejected .prepare reason)
  | publication {coinbase : Transaction} {rest : List Transaction} {start folded : Fold} {reason} :
      block.transactions = coinbase :: rest → CoinbasePreparationPrefix parent era block.time coinbase start →
      SourceBlockPoolPrefix parent.profile (parent.height + 1) start →
      SourceOrdinaries parent (parent.height + 1) start rest folded →
      (∀ passed ∈ rest, SourceTransaction parent.profile.consensus era (parent.height + 1) block.time passed) →
      PublicationPreparationFault parent era block coinbase folded reason →
      BlockPreparationFault parent block era (.rejected .prepare reason)

/-- Negative preparation evidence over the actual parent and authenticated
original projection. Unsupported deployments and parent/cache/clock failures
are outside this relation, rather than relabelled consensus rejections. -/
inductive PreparationFault (parent : State) (input : Input) (commitments : MixedBlockCommitments.Result) :
    MixedBlockValidation.Error → Prop where
  | transactionRoot : MixedBlockCommitments.Source Sha256.hash Blake2b256.hash (cursor input) commitments →
      commitments.transactionTree.root ≠ commitments.projection.block.merkleRoot →
      PreparationFault parent input commitments .transactionRoot
  | block {era : Era} {reason : RuleError} :
      MixedBlockCommitments.Source Sha256.hash Blake2b256.hash (cursor input) commitments →
      sourceEraAt parent.profile.consensus (parent.height + 1) = some era →
      commitments.transactionTree.root = commitments.projection.block.merkleRoot →
      BlockPreparationFault parent commitments.projection.block era reason →
      PreparationFault parent input commitments (.prepare reason)

/-- Any transaction ordinal furnished by the failure's list decomposition
also identifies the original parsed occurrence and its format-specific role. -/
theorem PreparationFault.originalTransactionAt {parent input commitments reason ordinal tx}
    (fault : PreparationFault parent input commitments reason)
    (atOrdinal : commitments.projection.block.transactions[ordinal]? = some tx) :
    ∃ view planned, commitments.projection.view.transactions[ordinal]? = some view ∧ planned.view = view ∧
      MixedBlockProjection.TransactionSource Sha256.hash Blake2b256.hash ordinal [planned] [tx] := by
  have original : MixedBlockCommitments.Source Sha256.hash Blake2b256.hash (cursor input) commitments := by
    cases fault with
    | transactionRoot original _ => exact original
    | block original _ _ _ => exact original
  have bound : ordinal < commitments.projection.view.transactions.length := by
    rw [original.projection.occurrence_lengths]
    exact (List.getElem?_eq_some_iff.mp atOrdinal).1
  obtain ⟨planned, projected, matchView, projectedAt, role⟩ :=
    original.projection.transaction_at_role (List.getElem?_eq_getElem bound)
  have same := Option.some.inj (projectedAt.symm.trans atOrdinal)
  subst projected
  exact ⟨_, planned, List.getElem?_eq_getElem bound, matchView, role⟩

private theorem guardCases {ε α : Type} {check reason : ε} {guard : Bool} {next : Unit → Except ε α}
    (failed : (require guard check >>= next) = .error reason) :
    (guard ≠ true ∧ reason = check) ∨ (guard = true ∧ next () = .error reason) := by
  cases guard <;> simp_all [require, bind, Except.bind]

private theorem guardFailure {ε : Type} {check reason : ε} {guard : Bool}
    (failed : require guard check = .error reason) : guard ≠ true ∧ reason = check := by
  cases guard <;> simp_all [require]

private theorem stepCases {ε α β : Type} {action : Except ε α} {next : α → Except ε β} {reason : ε}
    (failed : (action >>= next) = .error reason) :
    action = .error reason ∨ ∃ value, action = .ok value ∧ next value = .error reason := by
  cases action <;> simp_all [bind, Except.bind]

private theorem mappedCases {ε δ α β : Type} {action : Except ε α} {translate : ε → δ}
    {next : α → Except δ β} {reason : δ}
    (failed : (action.mapError translate >>= next) = .error reason) :
    (∃ error, action = .error error ∧ reason = translate error) ∨
      ∃ value, action = .ok value ∧ next value = .error reason := by
  cases action <;> simp_all [Except.mapError, bind, Except.bind]

private theorem headerPreparationFault {parent block time reason}
    (same : block.parentHash = parent.tip)
    (clock : SourceLocalFuture block.time time parent.profile.consensus.exceptions.localFutureSeconds)
    (failed : headerChecks parent block time = .error reason) :
    ∃ r, reason = .rejected .prepare r ∧ HeaderPreparationFault parent block r := by
  rcases guardCases (show headerChecks parent block time = .error reason from failed) with
    ⟨wrong, _⟩ | ⟨_, failed⟩
  · exact (wrong (decide_eq_true same)).elim
  rcases guardCases failed with ⟨wrong, rfl⟩ | ⟨_, failed⟩
  · exact ⟨_, rfl, .version fun version => wrong (decide_eq_true version)⟩
  rcases guardCases failed with ⟨wrong, rfl⟩ | ⟨_, failed⟩
  · exact ⟨_, rfl, .timeWindow (medianTimePast_source parent.headers) fun window => by
      apply wrong
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true window.1, decide_eq_true window.2⟩⟩
  rcases guardCases failed with ⟨wrong, rfl⟩ | ⟨_, failed⟩
  · cases activation : parent.profile.consensus.exceptions.mtpFutureFirstHeight with
    | none => exact (wrong (by simp [activation])).elim
    | some first =>
      exact ⟨_, rfl, .medianFuture (medianTimePast_source parent.headers) activation (by simpa [activation] using wrong)⟩
  rcases guardCases failed with ⟨wrong, _⟩ | ⟨_, failed⟩
  · exact (wrong (decide_eq_true clock)).elim
  rcases guardCases failed with ⟨wrong, rfl⟩ | ⟨_, failed⟩
  · refine ⟨_, rfl, .canonicalTarget ?_⟩
    rintro ⟨target, decoded, encoded⟩
    exact wrong (by simp [Zcash.Header.Compact.canonicalBits, decoded, encoded])
  obtain ⟨wrong, rfl⟩ := guardFailure failed
  exact ⟨_, rfl, .expectedDifficulty fun source => wrong (decide_eq_true (expectedBitsAt_complete _ _ _ _ source))⟩

private theorem bip30Occurrence {table : UtxoTable} {txs : List Transaction}
    (wrong : noBip30Overwrite table txs ≠ true) :
    ∃ (earlier : List Transaction) (tx : Transaction) (later : List Transaction) (index : UInt32) (utxo : Utxo),
      txs = earlier ++ tx :: later ∧ SourceVacantTransactions table earlier ∧
      table[({ hash := tx.hash, index } : OutPoint)]? = some utxo := by
  induction txs with
  | nil => exact (wrong rfl).elim
  | cons head rest ih =>
    have together : noBip30Overwrite table (head :: rest) =
        (noBip30Overwrite table [head] && noBip30Overwrite table rest) := by
      simp only [noBip30Overwrite, List.all_cons, List.all_nil, Bool.and_true]
    by_cases first : noBip30Overwrite table [head] = true
    · have failed : noBip30Overwrite table rest ≠ true := by simpa [together, first] using wrong
      obtain ⟨earlier, tx, later, index, utxo, layout, prefixVacant, occupied⟩ := ih failed
      refine ⟨head :: earlier, tx, later, index, utxo, congrArg (head :: ·) layout, ?_, occupied⟩
      intro candidate member output
      rcases List.mem_cons.mp member with rfl | inPrefix
      · exact noBip30Overwrite_success_vacant table [candidate] first candidate (by simp) output
      · exact prefixVacant candidate inPrefix output
    · let start : OutPoint := ⟨head.hash, 0⟩
      cases found : table.getEntryGE? start with
      | none => exact (first (by simp [noBip30Overwrite, ← show start = ⟨head.hash, 0⟩ from rfl, found])).elim
      | some entry =>
        obtain ⟨point, utxo⟩ := entry
        have same : point.hash = head.hash := by
          simpa [noBip30Overwrite, ← show start = ⟨head.hash, 0⟩ from rfl, found] using first
        rw [utxoEntryGE_find] at found
        have occupied := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some found)
        refine ⟨[], head, rest, point.index, utxo, rfl, by simp [SourceVacantTransactions], ?_⟩
        have key : (⟨head.hash, point.index⟩ : OutPoint) = point := by cases point; simp_all
        rw [key]
        exact occupied

private theorem coinbaseFlags_checked {parent : State} {era : Era} {tx : Transaction}
    (source : SourceCoinbaseActionFlags era tx) :
    (!hasInputs tx.orchard && (!(policy parent.profile.consensus (parent.height + 1) era).ironwood ||
      tx.orchard.isNone) && tx.ironwood.all (fun bundle => !bundle.enableSpends)) = true := by
  have orchard : (!era.hasIronwood || tx.orchard.isNone) = true := by
    cases active : era.hasIronwood <;> simp [active, source.2.1]
  have ironwood : (tx.ironwood.all fun bundle => !bundle.enableSpends) = true := by
    cases present : tx.ironwood <;> simp [present, source.2.2]
  simpa only [policy, source.1, Bool.not_false, Bool.true_and, orchard] using ironwood

private theorem coinbaseNotes_checked {parent : State} {era : Era} {tx : Transaction}
    (noSpends : tx.saplingSpends = [])
    (source : era = .heartwood ∨ era = .canopy ∨ era.hasOrchard ∨ tx.saplingCommitments = []) :
    ((policy parent.profile.consensus (parent.height + 1) era).sapling.coinbaseNotes || !hasSaplingBundle tx) = true := by
  rcases source with rfl | rfl | orchard | empty
  · rfl
  · rfl
  · cases era <;> simp_all [policy, Era.hasOrchard]
  · simp [hasSaplingBundle, Zcash.Pools.Sapling.hasBundle, noSpends, empty]

private theorem amountSome_of_source {profile : Profile} {height : Nat} {value fees reserve : Int}
    (deployment : validDeployment profile = true)
    (source : SourceCoinbaseArithmetic profile.consensus height value fees reserve) :
    ∃ reward, checkedCoinbaseClaimAndDelta (rewardsAt profile.consensus height) profile.consensus height
      value fees reserve = some reward := by
  obtain ⟨maximum, parameters⟩ := deployment_reward_parameters deployment
  obtain ⟨nsm, deferred, coinbaseBound, deltaBound, claimedBound, availableBound⟩ := source
  obtain ⟨accounting, totalBound, minerBound⟩ := checkedNsmAccounting_complete parameters
    (sourceBlockSubsidy_bounded profile.consensus height maximum) nsm availableBound
  have available := checkedAdd_complete totalBound minerBound availableBound
  simp [checkedCoinbaseClaimAndDelta, accounting, checkedDeferredNetChange_complete deferred,
    checkedSignedAdd_complete coinbaseBound deltaBound claimedBound, available]

private theorem amountSome_source {consensus : Consensus} {height : Nat} {value fees reserve : Int}
    {reward : CheckedReward}
    (success : checkedCoinbaseClaimAndDelta (rewardsAt consensus height) consensus height value fees reserve = some reward) :
    SourceCoinbaseArithmetic consensus height value fees reserve ∧
      (reward.claim = true ↔ SourceCoinbaseClaim consensus height value fees reserve) := by
  unfold checkedCoinbaseClaimAndDelta at success
  cases account : checkedNsmAccounting (rewardsAt consensus height) consensus height fees reserve with
  | none => simp [account] at success
  | some result =>
    obtain ⟨total, change⟩ := result
    cases delta : checkedDeferredNetChange (rewardsAt consensus height) consensus height total with
    | none => simp [account, delta] at success
    | some deferred =>
      cases signed : checkedSignedAdd consensus value deferred with
      | none => simp [account, delta, signed] at success
      | some claimed =>
        cases sum : checkedAdd consensus total change.minerFees with
        | none => simp [account, delta, sum] at success
        | some available =>
          simp only [account, delta, signed, sum, bind, Option.bind, Option.some.injEq] at success
          subst reward
          have nsm := checkedNsmAccounting_source consensus height fees reserve account
          have totalEq := nsm.totalSubsidy_eq
          have changeEq := nsm.change_eq
          obtain ⟨deltaEq, debit⟩ := checkedDeferredNetChange_source consensus height total deferred delta
          rw [totalEq] at deltaEq debit
          obtain ⟨valueBound, deferredBound, claimBound, claimEq⟩ := checkedSignedAdd_source signed
          obtain ⟨_, _, availableBound, availableEq⟩ := checkedAdd_source sum
          have minerEq : change.minerFees = sourceMinerFees consensus height fees :=
            congrArg NsmChange.minerFees changeEq
          exact ⟨⟨by simpa only [totalEq, changeEq] using nsm, debit, valueBound,
            deltaEq ▸ deferredBound, by simpa only [claimEq, deltaEq] using claimBound,
            by simpa only [availableEq, totalEq, minerEq] using availableBound⟩,
            by simpa only [totalEq, minerEq] using coinbaseClaim_source consensus height value fees reserve⟩

private theorem preparedSelection {parent block receivedAt era prepared}
    (selected : selectAt parent.profile.consensus ⟨⟨parent.height⟩, parent.height + 1⟩ =
      .selected (policy parent.profile.consensus (parent.height + 1) era))
    (passed : prepareBlock parent block receivedAt = .ok prepared) :
    prepared.era = era ∧ prepared.effective = policy parent.profile.consensus (parent.height + 1) era := by
  obtain ⟨before,_,_,_⟩ := prepareBlock_success_binding parent block receivedAt prepared passed
  have admission := prepareBlock_success_admission parent block receivedAt prepared passed
  have actual := (eraAt_matches_source parent.profile.consensus (parent.height + 1)).trans admission.eraSelected
  have chosen : selectAt parent.profile.consensus ⟨⟨parent.height⟩, parent.height + 1⟩ =
      .selected (policy parent.profile.consensus (parent.height + 1) prepared.era) := by
    rw [selectAt_next, actual]
    have supported := admission.supportedNext.1
    cases h : prepared.era <;> first | rfl | exact (supported h).elim
  have policyEq := PolicySelection.selected.inj (chosen.symm.trans selected)
  exact ⟨congrArg Policy.era policyEq, by rw [Prepared.effective, before, policyEq]⟩

set_option maxHeartbeats 900000 in
private theorem prepareBlockFault {parent : State} {block : Block} {receivedAt : Nat} {era : Era} {reason}
    (selected : selectAt parent.profile.consensus ⟨⟨parent.height⟩, parent.height + 1⟩ =
      .selected (policy parent.profile.consensus (parent.height + 1) era))
    (valid : StateInvariant parent) (same : block.parentHash = parent.tip)
    (clock : SourceLocalFuture block.time receivedAt parent.profile.consensus.exceptions.localFutureSeconds)
    (failed : prepareBlock parent block receivedAt = .error reason) : BlockPreparationFault parent block era reason := by
  simp only [prepareBlock, selected] at failed
  rcases guardCases failed with ⟨bad, rfl⟩ | ⟨_, failed⟩
  · exact .shape fun source => bad (shape_checked source)
  rcases guardCases failed with ⟨bad, rfl⟩ | ⟨_, failed⟩
  · have nu7 : era = .nu7 := by
      by_contra outside
      exact bad (budget_checked (fun inEra => (outside inEra).elim))
    exact .shieldedBudget nu7 fun source => bad (budget_checked fun _ => source)
  rcases stepCases failed with failed | ⟨_, _, failed⟩
  · obtain ⟨r, rfl, header⟩ := headerPreparationFault same clock failed
    exact .header header
  rcases guardCases failed with ⟨bad, rfl⟩ | ⟨_, failed⟩
  · obtain ⟨earlier, tx, later, index, utxo, layout, vacant, occupied⟩ := bip30Occurrence bad
    exact .bip30 layout vacant occupied
  cases txs : block.transactions with
  | nil =>
    simp only [txs, Except.error.injEq] at failed
    subst reason
    exact .shape fun source => source.2.1 txs
  | cons coinbase rest =>
    simp only [txs] at failed
    rcases mappedCases failed with ⟨r, hit, rfl⟩ | ⟨_, checked, failed⟩
    · exact .coinbase txs (.transaction (transactionFault hit))
    have coinbaseTransaction := transaction_checks_source parent.profile.consensus era (parent.height + 1)
      block.time coinbase checked
    rcases guardCases failed with ⟨bad, rfl⟩ | ⟨shape, failed⟩
    · exact .coinbase txs (.shape fun source => bad (coinbase_checked source))
    rcases guardCases failed with ⟨bad, rfl⟩ | ⟨height, failed⟩
    · exact .coinbase txs (.height fun source => bad (height_checked source))
    rcases guardCases failed with ⟨bad, rfl⟩ | ⟨legacy, failed⟩
    · exact .coinbase txs (.legacySpends fun ⟨joins, spends⟩ => bad (by simp [joins, spends]))
    rcases guardCases failed with ⟨bad, rfl⟩ | ⟨flags, failed⟩
    · exact .coinbase txs (.actionFlags fun source => bad (coinbaseFlags_checked source))
    rcases guardCases failed with ⟨bad, rfl⟩ | ⟨notes, failed⟩
    · have noSpends : coinbase.saplingSpends = [] := by
        rw [Bool.and_eq_true] at legacy
        simpa using legacy.2
      exact .coinbase txs (.saplingNotes fun source => bad (coinbaseNotes_checked noSpends source))
    rcases guardCases failed with ⟨bad, rfl⟩ | ⟨founders, failed⟩
    · exact .coinbase txs (.founders fun source => bad (founders_checked source))
    rcases mappedCases failed with ⟨r, hit, rfl⟩ | ⟨orchard, orchardFresh, failed⟩
    · exact .coinbase txs (.orchardNullifiers coinbaseTransaction (orchardInsertFault hit))
    rcases guardCases failed with ⟨bad, rfl⟩ | ⟨orchardKnown, failed⟩
    · exact .coinbase txs (.orchardAnchor fun source => bad (knownOrchardAnchor_of_source source))
    rcases mappedCases failed with ⟨r, hit, rfl⟩ | ⟨ironwood, ironwoodFresh, failed⟩
    · exact .coinbase txs (.ironwoodNullifiers coinbaseTransaction (orchardInsertFault hit))
    rcases guardCases failed with ⟨bad, rfl⟩ | ⟨ironwoodKnown, failed⟩
    · exact .coinbase txs (.ironwoodAnchor fun source => bad (knownIronwoodAnchor_of_source source))
    let inserted := addOutputs coinbase (parent.height + 1) true 0 parent.utxos 0 coinbase.outputs
      (by simpa using coinbase.outputsBounded)
    let start := sourceCoinbaseFold parent coinbase inserted.1 inserted.2 orchard ironwood
    have commenced : CoinbasePreparationPrefix parent era block.time coinbase start := by
      refine ⟨coinbaseTransaction, coinbase_shape_success_source _ shape, bip34_success_source _ _ height,
        coinbase_bundles_success_source era coinbase legacy flags ?_, founder_satisfied_source _ _ _ founders,
        ?_, ?_, ⟨inserted.1, inserted.2, orchard, ironwood, addOutputs_source_insertion _ _ _ _ _ _ _ _,
          addOrchardNullifiers_source _ _ _ orchardFresh, addOrchardNullifiers_source _ _ _ ironwoodFresh, rfl⟩⟩
      · cases era <;> simp [policy, Era.hasOrchard] at notes ⊢ <;> exact notes
      · cases present : coinbase.orchard with
        | none => simp [SourceOrchardBundleAnchor]
        | some => simpa [SourceOrchardBundleAnchor, SourceKnownOrchardBundleAnchor, present] using orchardKnown
      · cases present : coinbase.ironwood with
        | none => simp [SourceIronwoodBundleAnchor]
        | some => simpa [SourceIronwoodBundleAnchor, SourceKnownIronwoodBundleAnchor, present] using ironwoodKnown
    rcases guardCases failed with ⟨bad, rfl⟩ | ⟨pool, failed⟩
    · exact .coinbasePoolPrefix txs commenced fun source => bad (blockPoolPrefixInRange_of_source source)
    have initial : FoldInvariant parent.profile (parent.height + 1) start :=
      ⟨addOutputs_preserves_sourceUtxoIndex _ _ _ _ _ _ _ _ valid.indexed,
        addOutputs_preserves_storedMoney _ _ _ _ _ _ _ _ _ valid.storedMoney
          (transactionChecks_output_money _ _ _ _ _ checked),
        ⟨Int.le_refl 0, profile_maxMoney_nonnegative parent.profile valid.profile⟩,
        blockPoolPrefixInRange_source _ _ _ pool⟩
    rcases mappedCases failed with ⟨r, hit, rfl⟩ | ⟨folded, completed, failed⟩
    · obtain ⟨earlier, tx, suffix, reached, layout, passed, step⟩ := ordinaryFault hit
      have prefixFold := (applyOrdinaries_success_source_and_invariant parent era (parent.height + 1)
        block.time start earlier reached initial passed).1
      refine .ordinary (txs.trans (congrArg (coinbase :: ·) layout)) commenced initial.poolPrefix prefixFold
        (apply_ordinaries_source _ _ _ _ _ _ _ passed) ?_
      cases step with
      | transaction source => exact .transaction source
      | contextual checked context => exact .contextual (transaction_checks_source _ _ _ _ _ checked) context
    have full := (applyOrdinaries_success_source_and_invariant parent era (parent.height + 1)
      block.time start rest folded initial completed).1
    have passed := apply_ordinaries_source _ _ _ _ _ _ _ completed
    have publication {r : RejectReason} : PublicationPreparationFault parent era block coinbase folded r →
        BlockPreparationFault parent block era (.rejected .prepare r) :=
      .publication txs commenced initial.poolPrefix full passed
    cases amount : coinbaseOutputValue parent.profile.consensus coinbase with
    | none =>
      simp only [amount, bind, Except.bind, Except.error.injEq] at failed
      subst reason
      exact publication (.coinbaseValue ((source_coinbase_output_value_matches _ _).trans amount))
    | some value =>
      simp only [amount, bind, Except.bind] at failed
      have sourceAmount := (source_coinbase_output_value_matches _ _).trans amount
      cases reward : checkedCoinbaseClaimAndDelta (rewardsAt parent.profile.consensus (parent.height + 1))
          parent.profile.consensus (parent.height + 1) value folded.fees parent.nsmValueBalance with
      | none =>
        simp only [policy, reward, Except.error.injEq] at failed
        subst reason
        refine publication (.rewardArithmetic sourceAmount fun source => ?_)
        obtain ⟨result, someReward⟩ := amountSome_of_source valid.profile source
        rw [reward] at someReward
        cases someReward
      | some checkedReward =>
        simp only [policy, reward] at failed
        obtain ⟨arithmetic, claim⟩ := amountSome_source reward
        rcases guardCases failed with ⟨bad, rfl⟩ | ⟨paid, failed⟩
        · exact publication (.subsidy sourceAmount arithmetic fun source => bad (claim.mpr source))
        have sourceReward : SourceCheckedCoinbaseClaim parent.profile.consensus (parent.height + 1)
            value folded.fees parent.nsmValueBalance := by
          obtain ⟨nsm, deferred, bound, deltaBound, claimedBound, availableBound⟩ := arithmetic
          exact ⟨nsm.1, nsm, deferred, bound, deltaBound, claimedBound, availableBound, claim.mp paid⟩
        rcases guardCases failed with ⟨bad, rfl⟩ | ⟨orchardCapacity, failed⟩
        · exact publication (.orchardCapacity sourceAmount sourceReward fun source => bad (by
            simpa [SourceOrchardTreeCapacity, txs, List.foldl_cons] using source))
        rcases guardCases failed with ⟨bad, rfl⟩ | ⟨_, failed⟩
        · have sourceOrchard : SourceOrchardTreeCapacity parent era block := by
            simpa [SourceOrchardTreeCapacity, txs, List.foldl_cons] using orchardCapacity
          exact publication (.ironwoodCapacity sourceAmount sourceReward sourceOrchard fun source => bad (by
            simpa [SourceIronwoodTreeCapacity, txs, List.foldl_cons] using source))
        cases failed

/-- Every reached preparation failure on the supported decision domain
identifies the corresponding independent source obligation. -/
theorem LocalDecisionDomain.preparationFault {sdk parent input era commitments reason}
    (domain : LocalDecisionDomain sdk parent input era commitments) (valid : StateInvariant parent)
    (failed : MixedBlockValidation.prepareFromResult parent commitments input.receivedAt = .error reason) :
    PreparationFault parent input commitments reason := by
  obtain ⟨selected, next, early⟩ := header_policy_of_source valid.profile domain.deployment.1 domain.deployment.2.1.1
  by_cases root : commitments.transactionTree.root = commitments.projection.block.merkleRoot
  · cases ran : prepareBlock parent commitments.projection.block input.receivedAt with
    | error err =>
      simp [MixedBlockValidation.prepareFromResult, early, root, next, domain.geometry.check, ran,
        bind, Except.bind, Except.mapError] at failed
      subst reason
      exact .block domain.original domain.deployment.1 root
        (prepareBlockFault selected valid domain.parentHash domain.clock ran)
    | ok prepared =>
      obtain ⟨eraEq, policyEq⟩ := preparedSelection selected ran
      simp [MixedBlockValidation.prepareFromResult, early, root, next, domain.geometry.check, ran,
        eraEq, policyEq, bind, Except.bind, pure, Except.pure, Except.mapError] at failed
  · simp [MixedBlockValidation.prepareFromResult, early, root, bind, Except.bind] at failed
    subst reason
    exact .transactionRoot domain.original root

end Zcash.Runtime.Historical.BranchProbe.LocalSource
