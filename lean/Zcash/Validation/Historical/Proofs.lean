module
import all Zcash.Transaction.Historical

public import Zcash.Validation.Historical.Exec
public import Zcash.Validation.Historical.Spec

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Commitments.Historical
open Zcash.Primitives.Historical
attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError

private theorem except_bind_success {ε α β : Type} (action : Except ε α)
    (next : α → Except ε β) (result : β) :
    (action >>= next) = .ok result ↔ ∃ value, action = .ok value ∧ next value = .ok result := by
  cases action <;> simp [bind, Except.bind]

private theorem except_mapError_success {ε δ α : Type} (action : Except ε α)
    (translate : ε → δ) (result : α) :
    action.mapError translate = .ok result ↔ action = .ok result := by
  cases action <;> simp [Except.mapError]

private theorem except_pure_success {ε α : Type} (value result : α) :
    (pure value : Except ε α) = .ok result ↔ value = result := by
  simp [pure, Except.pure]

private theorem require_success {ε : Type} (condition : Bool) (reason : ε) :
    require condition reason = .ok () ↔ condition = true := by
  cases condition <;> simp [require]

private theorem require_bind_success {ε α : Type} (condition : Bool) (reason : ε)
    (next : Except ε α) (result : α) :
    (require condition reason >>= fun _ => next) = .ok result ↔ condition = true ∧ next = .ok result := by
  cases condition <;> simp [require, bind, Except.bind]

private theorem option_error_success {ε α : Type} (value : Option α) (error : ε) (result : α) :
    (match value with | none => .error error | some item => .ok item) = (Except.ok result : Except ε α) ↔
      value = some result := by
  cases value <;> simp

private theorem if_error_success {ε α : Type} (condition : Prop) [Decidable condition]
    (error : ε) (next : Except ε α) (result : α) :
    (if condition then .error error else next) = .ok result ↔ ¬condition ∧ next = .ok result := by
  by_cases condition <;> simp_all

private theorem exists_unit (predicate : Unit → Prop) :
    (∃ value, predicate value) ↔ predicate () := by
  constructor
  · rintro ⟨⟨⟩, provided⟩
    exact provided
  · intro provided
    exact ⟨(), provided⟩

private theorem no_duplicates_iff [BEq α] [LawfulBEq α] (values : List α) :
    noDuplicates values = true ↔ values.Nodup := by
  induction values with
  | nil => simp [noDuplicates]
  | cons value values tail =>
      simp [noDuplicates, tail, List.nodup_cons]

/-- The executable nullifier check enforces the independently stated source
rule, including Orchard's era-specific applicability. -/
theorem uniqueNullifiers_iff_source (era : Era) (transaction : Transaction) :
    uniqueNullifiers era.hasOrchard transaction = true ↔ SourceNullifierDomain era transaction := by
  cases orchardApplicable : era.hasOrchard <;>
    cases orchard : transaction.orchard <;> cases ironwood : transaction.ironwood <;>
      simp [uniqueNullifiers, SourceNullifierDomain, orchardApplicable, orchard, ironwood,
        no_duplicates_iff, and_assoc]



private theorem join_split_proofs_match (state : State) (block : Block) (era : Era)
    (txIndex index : Nat) (joinSplits : List Zcash.Pools.Sprout.JoinSplit) :
    joinSplitProofJobs state block (policy state.profile.consensus (state.height + 1) era).sprout.proof txIndex index joinSplits =
      semanticJoinSplitProofJobs state block era txIndex index joinSplits := by
  induction joinSplits generalizing index with
  | nil => rfl
  | cons joinSplit rest induction =>
      simp only [joinSplitProofJobs, semanticJoinSplitProofJobs, induction]
      cases era <;> rfl

private theorem join_split_jobs_match (state : State) (block : Block) (era : Era)
    (txIndex : Nat) (transaction : Transaction) :
    joinSplitJobs state block (policy state.profile.consensus (state.height + 1) era).sprout.proof txIndex transaction =
      semanticJoinSplitJobs state block era txIndex transaction := by
  cases splits : transaction.joinSplits <;>
    simp [joinSplitJobs, semanticJoinSplitJobs, splits, baseJob, semanticBaseJob, join_split_proofs_match]

/-- Exact equivalence for the era-selected header and Sapling format check,
not a converse for transaction or block admission. -/
theorem validTransactionFormat_iff_source (consensus : Consensus) (era : Era) (height : Nat)
    (transaction : Transaction) :
    validTransactionFormat (policy consensus height era).format (policy consensus height era).sapling.active
      transaction = true ↔ SourceTransactionFormat era transaction := by
  cases era <;> simp [validTransactionFormat, SourceTransactionFormat, policy,
    Zcash.Transaction.Historical.Format.acceptsVersion, and_assoc, or_assoc]

/-- Exact equivalence for the flagged authorization layout and active branch. -/
theorem validBranch_iff_source (era : Era) (transaction : Transaction) :
    validBranch (branchId era) transaction = true ↔ SourceBranchAuthorization era transaction := by
  have family := usesModernAuthorization_iff_source transaction
  by_cases modern : SourceModernAuthorization transaction
  · simp [validBranch, SourceBranchAuthorization, modern, family.mpr modern, and_assoc]
  · have notFlagged : transaction.usesModernAuthorization ≠ true := fun h => modern (family.mp h)
    simp [validBranch, SourceBranchAuthorization, modern, notFlagged, and_assoc]

private theorem transaction_jobs_match (state : State) (block : Block) (era : Era)
    (contexts : List (List Output)) (index : Nat) (transactions : List Transaction) :
    transactionJobs state block (policy state.profile.consensus (state.height + 1) era) contexts index transactions =
      semanticTransactionJobs state block era contexts index transactions := by
  induction transactions generalizing contexts index with
  | nil => rfl
  | cons transaction rest induction =>
      simp only [transactionJobs, semanticTransactionJobs, join_split_jobs_match,
        semanticHasSaplingBundle, hasSaplingBundle, Zcash.Pools.Sapling.hasBundle,
        usesModernAuthorization_iff_source, induction]
      cases era <;> rfl

private theorem join_split_coordinates_match (txIndex index : Nat) (joinSplits : List Zcash.Pools.Sprout.JoinSplit) :
    allJoinSplits.forTransaction txIndex index joinSplits =
      semanticAllJoinSplits.forTransaction txIndex index joinSplits := by
  induction joinSplits generalizing index with
  | nil => rfl
  | cons joinSplit rest induction =>
      simp [allJoinSplits.forTransaction, semanticAllJoinSplits.forTransaction, induction]

private theorem transaction_coordinates_match (index : Nat) (transactions : List Transaction) :
    allJoinSplits.go index transactions = semanticAllJoinSplits.go index transactions := by
  induction transactions generalizing index with
  | nil => rfl
  | cons transaction rest induction =>
      simp [allJoinSplits.go, semanticAllJoinSplits.go, join_split_coordinates_match, induction]

private theorem all_join_splits_match (transactions : List Transaction) :
    allJoinSplits transactions = semanticAllJoinSplits transactions :=
  transaction_coordinates_match 0 transactions

/-- The executable plan and the independently-spelled source plan have the
same order, multiplicity, and candidate bindings. -/
theorem buildJobs_matches_canonical_plan (state : State) (block : Block) (era : Era)
    (contexts : List (List Output)) :
    buildJobs state block (policy state.profile.consensus (state.height + 1) era) contexts =
      CanonicalNativePlan state block era contexts := by
  simp only [buildJobs, CanonicalNativePlan, all_join_splits_match, transaction_jobs_match]
  cases era with
  | heartwood =>
      by_cases activation : state.profile.consensus.activations.heartwood = some (state.height + 1) <;>
        simp [semanticBaseJob, baseJob, semanticAnchorTreesFor, anchorTreesFor, policy, activation] <;> rfl
  | sprout | overwinter | sapling | blossom | canopy | nu5 | nu6 | nu6_1 | nu6_2 | nu6_3 | nu7 | unsupportedNu7 =>
      simp [semanticBaseJob, baseJob, semanticAnchorTreesFor, anchorTreesFor, policy] <;> rfl

/-- The executable constructor refines the independently stated complete
source state once its compact target has yielded a work value. -/
private theorem genesisState_sourceGenesisState (profile : Profile) (block : Block) (work : Nat)
    (validWork : workFor block.nBits = some work) :
    SourceGenesisState profile block (genesisState profile block work) := by
  unfold SourceGenesisState genesisState
  refine ⟨work, validWork, ?_⟩
  simp [emptyOrchardState]

private theorem genesisState_origin (profile : Profile) (block : Block) (work : Nat)
    (deployment : validDeployment profile = true)
    (identity : block.hash = profile.consensus.genesis.blockHash ∧
      block.rawSha256 = profile.consensus.genesis.rawSha256 ∧ block.parentHash = Hash32.zero)
    (validWork : workFor block.nBits = some work) :
    GenesisOrigin profile block (genesisState profile block work) :=
  ⟨rfl, rfl, rfl, identity.1, identity.2.1, identity.2.2, deployment,
    genesisState_sourceGenesisState profile block work validWork⟩

/-- Initialization can only materialize the local profile-bound genesis state.
The statement contains no imported-state premise. -/
theorem initializeGenesis_success_origin (profile : Profile) (block : Block) (receipt : Receipt)
    (state : State) (accepted : initializeGenesis profile block receipt = .ok state) :
    GenesisOrigin profile block state := by
  simp only [initializeGenesis, require, bind, Except.bind, pure, Except.pure] at accepted
  repeat (any_goals (split at accepted <;> simp_all))
  all_goals subst_vars
  exact genesisState_origin profile block _ (by assumption) (by assumption) (by assumption)


/-- Successful initialization is the sole base case of accepted provenance. -/
theorem initializeGenesis_success_derivation (profile : Profile) (block : Block) (receipt : Receipt)
    (state : State) (accepted : initializeGenesis profile block receipt = .ok state) :
    GenesisDerived profile state :=
  .genesis block state (initializeGenesis_success_origin profile block receipt state accepted)

/-- Genesis initializes deferred funding locally at zero; it is never imported
from a snapshot or provider response. -/
theorem initializeGenesis_deferred_zero (profile : Profile) (block : Block) (receipt : Receipt)
    (state : State) (accepted : initializeGenesis profile block receipt = .ok state) :
    state.deferredValueBalance = 0 := by
  obtain ⟨_, _, _, _, _, _, _, sourceState⟩ :=
    initializeGenesis_success_origin profile block receipt state accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, deferred, _⟩ := sourceState
  exact deferred

theorem prepareBlock_no_era {state : State} {block : Block} {receivedAt : Nat} {prepared : Prepared}
    (accepted : prepareBlock state block receivedAt = .ok prepared)
    (missing : eraAt state.profile.consensus (state.height + 1) = none) : False := by
  by_cases boundary : validActivations state.profile.consensus.activations = true ∧
      activeAt state.profile.consensus.activations.nu8 (state.height + 1) = true <;>
    simp [prepareBlock, selectAt_next, missing, boundary] at accepted

/-- The preparation result retains the actual parent state, candidate block,
era selection, and the complete canonical primitive plan. -/
theorem prepareBlock_success_binding (state : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (accepted : prepareBlock state block receivedAt = .ok prepared) :
    PreparationBinding state block prepared := by
  cases activation : eraAt state.profile.consensus (state.height + 1) with
  | none => exact (prepareBlock_no_era accepted activation).elim
  | some era =>
    have supported : era ≠ .unsupportedNu7 := by
      intro unsupported
      subst era
      simp [prepareBlock, selectAt_next, activation] at accepted
    cases transactions : block.transactions with
    | nil => simp [prepareBlock, selectAt_next, activation, transactions, require] at accepted
    | cons coinbase ordinary =>
      simp only [prepareBlock, selectAt_next, activation, transactions, except_bind_success,
        except_mapError_success, exists_unit] at accepted
      rcases accepted with ⟨shape, _, headers, bip30, checked, coinbaseShape, height,
        shielded, coinbaseFlags, bundle, founders, orchardNullifiers, orchardAdded, orchardKnown,
        ironwoodNullifiers, ironwoodAdded, ironwoodKnown, _, folded, ordinaryChecked, remaining⟩
      cases amount : coinbaseOutputValue state.profile.consensus coinbase with
      | none => simp [amount] at remaining
      | some value =>
          simp only [amount, except_bind_success, Except.ok.injEq] at remaining
          cases claim : checkedCoinbaseClaimAndDelta
              (policy state.profile.consensus (state.height + 1) era).rewards
              state.profile.consensus (state.height + 1) value folded.fees state.nsmValueBalance with
          | none => simp [claim] at remaining
          | some result =>
              rcases result with ⟨checkedClaim, delta, totalSubsidy, nextReserve⟩
              cases checkedClaim with
              | false => simp [claim, require] at remaining
              | true =>
                  by_cases orchardCapacity : (policy state.profile.consensus (state.height + 1) era).orchard = false ∨
                    state.orchard.current.leafCount +
                      ordinary.foldl (fun count tx => count + Zcash.Pools.Orchard.Historical.actionCount tx.orchard)
                        (Zcash.Pools.Orchard.Historical.actionCount coinbase.orchard) ≤ 2 ^ 32
                  · by_cases ironwoodCapacity : (policy state.profile.consensus (state.height + 1) era).ironwood = false ∨
                      state.ironwood.current.leafCount +
                        ordinary.foldl (fun count tx => count + Zcash.Pools.Orchard.Historical.actionCount tx.ironwood)
                          (Zcash.Pools.Orchard.Historical.actionCount coinbase.ironwood) ≤ 2 ^ 32
                    · simp [claim, require, orchardCapacity, ironwoodCapacity] at remaining
                      subst prepared
                      simp_all [PreparationBinding, CanonicalPlan, buildJobs_matches_canonical_plan]
                    · simp [claim, require, orchardCapacity, ironwoodCapacity] at remaining
                  · simp [claim, require, orchardCapacity] at remaining

/-- These private bridges expose the actual preparation reductions without
turning executable checks into the source specification. -/
private abbrev EngineFold := Fold

private def engineTransactionChecks (consensus : Consensus) (era : Era) (height time : Nat)
    (transaction : Transaction) : Except RejectReason Unit :=
  transactionChecks consensus (policy consensus height era) height time transaction

private def engineApplyOrdinary (state : State) (era : Era) (height time : Nat) (fold : EngineFold)
    (transaction : Transaction) : Except RejectReason EngineFold :=
  applyOrdinary state (policy state.profile.consensus height era) height time fold transaction

private def engineApplyOrdinaries (state : State) (era : Era) (height time : Nat) :
    EngineFold → List Transaction → Except RejectReason EngineFold :=
  applyOrdinaries state (policy state.profile.consensus height era) height time

private theorem source_checked_add_matches (consensus : Consensus) (left right : Int) :
    sourceCheckedAdd consensus left right = checkedAdd consensus left right := by
  simp [sourceCheckedAdd, checkedAdd, moneyRange, Bool.and_assoc]

private theorem source_sum_money_matches (consensus : Consensus) (values : List Int) :
    sourceSumMoney consensus values = sumMoney consensus values := by
  induction values with
  | nil => rfl
  | cons value values induction => simp [sourceSumMoney, sumMoney, induction, source_checked_add_matches]

private theorem source_value_out_matches (consensus : Consensus) (transaction : Transaction) :
    sourceValueOut consensus transaction = transactionValueOut consensus transaction := by
  simp [sourceValueOut, transactionValueOut, outputValue, source_sum_money_matches,
    source_checked_add_matches] <;> rfl

private theorem source_shielded_in_matches (consensus : Consensus) (transaction : Transaction) :
    sourceShieldedIn consensus transaction = transactionShieldedIn consensus transaction := by
  simp [sourceShieldedIn, transactionShieldedIn, source_sum_money_matches,
    source_checked_add_matches] <;> rfl

private theorem source_utxo_index_erase (table : UtxoTable) (point : OutPoint)
    (indexed : SourceUtxoIndex table) : SourceUtxoIndex (table.erase point) := by
  intro key utxo found
  simp only [Std.TreeMap.getElem?_erase] at found
  split at found
  · contradiction
  · exact indexed key utxo found

/-- Every resolved input in an actual successful spend has its retained origin,
source maturity, lookup/removal order, and exact checked value contribution. -/
theorem spendInputs_success_source (consensus : Consensus) (height : Nat)
    (transaction : Transaction) (table after : UtxoTable) (inputs : List TxInput)
    (previous : List Output) (total : Int) (spentCoinbase : Bool)
    (indexed : SourceUtxoIndex table)
    (accepted : spendInputs consensus height transaction table inputs =
      .ok (after, previous, total, spentCoinbase)) :
    SourceSpentInputs consensus height table inputs after previous total := by
  induction inputs generalizing table after previous total spentCoinbase with
  | nil =>
      simp only [spendInputs, Except.ok.injEq, Prod.mk.injEq] at accepted
      rcases accepted with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
  | cons input inputs induction =>
      cases found : table[input.point]? with
      | none => simp [spendInputs, found] at accepted
      | some utxo =>
          simp only [spendInputs, found, bind, Except.bind, pure, Except.pure] at accepted
          split at accepted
          · contradiction
          · rename_i mature
            cases recursive : spendInputs consensus height transaction
                (table.erase input.point) inputs with
            | error reason => simp [recursive] at accepted
            | ok resolved =>
                rcases resolved with ⟨later, previousTail, priorTotal, tailCoinbase⟩
                cases added : checkedAdd consensus utxo.output.value priorTotal with
                | none => simp [recursive, added] at accepted
                | some sum =>
                    simp only [recursive, added, Except.ok.injEq, Prod.mk.injEq] at accepted
                    rcases accepted with ⟨rfl, rfl, rfl, rfl⟩
                    refine ⟨utxo, later, previousTail, priorTotal, ?_, ?_,
                      induction _ later previousTail priorTotal tailCoinbase
                        (source_utxo_index_erase table input.point indexed)
                        recursive, ?_, rfl, rfl⟩
                    · exact ⟨found, indexed _ utxo found⟩
                    · change utxo.coinbase = false ∨
                        utxo.originHeight + consensus.subsidy.coinbaseMaturity ≤ height
                      cases flag : utxo.coinbase with
                      | false => exact Or.inl rfl
                      | true => exact Or.inr (by simpa [flag] using mature)
                    · simpa only [source_checked_add_matches] using added

/-- Actual ordinary-transaction acceptance implies source conservation and
shielding policy for the exact resolved previous outputs and fee increment. -/
theorem applyOrdinary_success_value_flow (state : State) (era : Era) (height time : Nat)
    (fold : Fold) (transaction : Transaction) (next : Fold)
    (indexed : SourceUtxoIndex fold.utxos) (priorFees : 0 ≤ fold.fees)
    (accepted : applyOrdinary state (policy state.profile.consensus height era) height time fold transaction = .ok next) :
    ∃ spent previous transparentInputs spentCoinbase fee,
      SourceSpentInputs state.profile.consensus height fold.utxos transaction.inputs
        spent previous transparentInputs ∧
      SourceShieldedSpendPolicy state.profile.consensus spentCoinbase transaction ∧
      SourceConservation state.profile.consensus transparentInputs transaction fee ∧
      next.fees = fold.fees + fee ∧
      (∀ spend ∈ transaction.saplingSpends, SourceKnownSaplingAnchor state spend.anchor) ∧
        (∀ bundle, transaction.orchard = some bundle → SourceKnownOrchardBundleAnchor state bundle) := by
  simp only [applyOrdinary, except_bind_success,
    exists_unit, Prod.exists] at accepted
  rcases accepted with ⟨checked, ordinary, anchors, orchardAnchors, ironwoodAnchors, spent, previous, transparentInputs,
    spentCoinbase,
    resolved, shielding, remaining⟩
  simp only [require_success] at anchors orchardAnchors shielding
  cases shieldedChecked : transactionShieldedIn state.profile.consensus transaction with
  | none => simp [shieldedChecked] at remaining
  | some shieldedIn =>
      simp only [shieldedChecked, except_bind_success, Except.ok.injEq] at remaining
      rcases remaining with ⟨shieldedAlias, shieldedEqual, remaining⟩
      subst shieldedAlias
      cases valueInChecked : checkedAdd state.profile.consensus transparentInputs shieldedIn with
      | none => simp [valueInChecked] at remaining
      | some valueIn =>
          simp only [valueInChecked, except_bind_success, Except.ok.injEq] at remaining
          rcases remaining with ⟨valueInAlias, valueInEqual, remaining⟩
          subst valueInAlias
          cases valueOutChecked : transactionValueOut state.profile.consensus transaction with
          | none => simp [valueOutChecked] at remaining
          | some valueOut =>
              simp only [valueOutChecked, except_bind_success, Except.ok.injEq] at remaining
              rcases remaining with ⟨valueOutAlias, valueOutEqual, remaining⟩
              subst valueOutAlias
              simp only [except_pure_success,
                require_success, exists_unit] at remaining
              rcases remaining with ⟨conservation, feeMoney, sproutNullifiers, sproutChecked,
                saplingNullifiers, saplingChecked, orchardNullifiers, orchardChecked,
                ironwoodNullifiers, ironwoodChecked, _, equal⟩
              subst next
              have conserved : valueOut ≤ valueIn := by simpa using conservation
              have feeBounds : SourceMoney state.profile.consensus (valueIn - valueOut) := by
                simp only [moneyRange, Bool.and_eq_true, decide_eq_true_eq] at feeMoney
                constructor <;> omega
              refine ⟨spent, previous, transparentInputs, spentCoinbase, valueIn - valueOut,
                spendInputs_success_source state.profile.consensus height transaction fold.utxos spent
                  transaction.inputs previous transparentInputs spentCoinbase indexed resolved, ?_, ?_, rfl, ?_, ?_⟩
              · cases policy : state.profile.consensus.subsidy.coinbaseMustBeShielded <;>
                  cases spentFlag : spentCoinbase <;> simp_all [SourceShieldedSpendPolicy]
              · exact ⟨shieldedIn, valueIn, valueOut,
                  by simpa only [source_shielded_in_matches] using shieldedChecked,
                  by simpa only [source_checked_add_matches] using valueInChecked,
                  by simpa only [source_value_out_matches] using valueOutChecked,
                  conserved, rfl, feeBounds⟩
              · simpa [knownSaplingAnchors, SourceKnownSaplingAnchor, List.all_eq_true] using anchors
              · intro bundle found
                cases selected : transaction.orchard with
                | none => simp [selected] at found
                | some actual =>
                    have same : actual = bundle := by simpa [selected] using found
                    subst bundle
                    simpa [selected, SourceKnownOrchardBundleAnchor] using orchardAnchors

private theorem transaction_checks_source (consensus : Consensus) (era : Era) (height time : Nat)
    (transaction : Transaction) (checked : engineTransactionChecks consensus era height time transaction = .ok ()) :
    SourceTransaction consensus era height time transaction := by
  simp only [engineTransactionChecks, transactionChecks, orchardCrossAddressCheck,
    require_bind_success, require_success] at checked
  rcases checked with ⟨shape, inputs, outputs, format, branch, size, outputMoney, joinSplitMoney, balance,
    actionBundles, orchardFlags, proofLength, ironwoodProofLength, saplingCounts, unique,
    nullifiers, values, expiry, finality, deposits, restriction, nonnegativeOrchard⟩
  have sourceFormat := (validTransactionFormat_iff_source consensus era height transaction).mp format
  have sourceAuthorization := (validBranch_iff_source era transaction).mp branch
  clear format branch
  have sourceNullifiers : SourceNullifierDomain era transaction := by
    rw [← uniqueNullifiers_iff_source]
    simpa [policy] using nullifiers
  have noActions : SourceOrchardRestriction consensus height →
      Zcash.Pools.Orchard.Historical.actionCount transaction.orchard = 0 := by
    intro restricted
    have disabled := (orchardActionsDisabled_source consensus height).mpr restricted
    simpa [policy, disabled] using restriction
  have sourceContext : SourceTransactionContext consensus height transaction := by
    constructor
    · intro active
      apply (Zcash.Pools.Orchard.Historical.canonicalProofLengthValid_iff transaction.orchard).mp
      simpa [policy, active] using proofLength
    · refine ⟨(Zcash.Pools.Orchard.Historical.canonicalProofLengthValid_iff transaction.ironwood).mp
        ironwoodProofLength, ?_⟩
      intro active
      simpa [active] using nonnegativeOrchard
  have sourceFlags : ∀ bundle, transaction.orchard = some bundle → bundle.enableCrossAddress = false := by
    cases h : transaction.orchard <;> simp_all
  refine ⟨sourceContext, ?_⟩
  cases era <;>
    simp_all [Era.hasOrchard, SourceExpiry,
      SourceSaplingBalance, SourceOrchardBundle, SourceIronwoodBundle, SourceTransactionInputs, SourceTransactionOutputs,
      SourceSaplingComponentBounds, SourceJoinSplitMoney, SourceMoney,
      source_value_out_matches, source_shielded_in_matches, transactionShape, shieldedInputs,
      shieldedOutputs,
      Zcash.Pools.Orchard.Historical.validBundle_iff, Zcash.Pools.Orchard.Historical.SourceBundle,
      Zcash.Pools.Orchard.Historical.hasInputs, Zcash.Pools.Orchard.Historical.hasOutputs,
      Zcash.Pools.Sapling.validBalance, Zcash.Pools.Sprout.validJoinSplit,
      Zcash.Pools.Sprout.DepositPolicy.accepts, Zcash.Transaction.Historical.expiryHeightInRange,
      Zcash.Transaction.Historical.expired,
      Zcash.Transaction.Historical.Format.enforcesExpiry, Zcash.Transaction.Historical.Format.maxBytes,
      policy, lockTimeFinal, moneyRange, or_assoc, and_assoc]
  all_goals first | exact expiry | exact joinSplitMoney | exact ⟨expiry, joinSplitMoney⟩

private theorem apply_ordinary_checks (state : State) (era : Era) (height time : Nat)
    (fold : EngineFold) (transaction : Transaction) (next : EngineFold)
    (applied : engineApplyOrdinary state era height time fold transaction = .ok next) :
    engineTransactionChecks state.profile.consensus era height time transaction = .ok () := by
  change applyOrdinary state (policy state.profile.consensus height era) height time fold transaction = .ok next at applied
  change transactionChecks state.profile.consensus (policy state.profile.consensus height era) height time transaction = .ok ()
  cases checked : transactionChecks state.profile.consensus (policy state.profile.consensus height era) height time transaction with
  | error reason => simp [applyOrdinary, checked] at applied
  | ok value => cases value; rfl

private theorem apply_ordinaries_source (state : State) (era : Era) (height time : Nat) :
    ∀ (fold : EngineFold) (transactions : List Transaction) (next : EngineFold),
      engineApplyOrdinaries state era height time fold transactions = .ok next →
        ∀ transaction ∈ transactions, SourceTransaction state.profile.consensus era height time transaction := by
  intro fold transactions
  induction transactions generalizing fold with
  | nil =>
      intro next accepted
      simp
  | cons transaction transactions tail =>
      intro next accepted
      change applyOrdinaries state (policy state.profile.consensus height era) height time fold (transaction :: transactions) = .ok next at accepted
      cases applied : applyOrdinary state (policy state.profile.consensus height era) height time fold transaction with
      | error reason => simp [applyOrdinaries, applied] at accepted
      | ok folded =>
          have rest : engineApplyOrdinaries state era height time folded transactions = .ok next := by
            change applyOrdinaries state (policy state.profile.consensus height era) height time folded transactions = .ok next
            simpa [applyOrdinaries, applied] using accepted
          intro current member
          rcases List.mem_cons.mp member with same | member
          · subst current
            exact transaction_checks_source state.profile.consensus era height time transaction
              (apply_ordinary_checks state era height time fold transaction folded applied)
          · exact tail folded next rest current member

/-- All transaction fields retained in a successful actual preparation satisfy
the independently stated source format, expiry, money, and nullifier-domain
rules. -/
theorem prepareBlock_success_transactions (state : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (accepted : prepareBlock state block receivedAt = .ok prepared) :
    ∀ transaction ∈ prepared.block.transactions, SourceTransaction state.profile.consensus prepared.era
      (state.height + 1) block.time transaction := by
  obtain ⟨_, sameBlock, sameEra, _⟩ := prepareBlock_success_binding state block receivedAt prepared accepted
  rw [sameBlock, sameEra]
  cases activation : eraAt state.profile.consensus (state.height + 1) with
  | none => exact (prepareBlock_no_era accepted activation).elim
  | some era =>
    simp only [Option.getD_some]
    have supported : era ≠ .unsupportedNu7 := by
      intro unsupported
      subst era
      simp [prepareBlock, selectAt_next, activation] at accepted
    cases transactions : block.transactions with
    | nil => simp [prepareBlock, selectAt_next, activation, transactions, require] at accepted
    | cons coinbase ordinary =>
      simp only [prepareBlock, selectAt_next, activation, transactions, except_bind_success,
        except_mapError_success, exists_unit] at accepted
      rcases accepted with ⟨shape, _, headers, bip30, checked, coinbaseShape, height,
        shielded, coinbaseFlags, bundle, founders, orchardNullifiers, orchardAdded, orchardKnown,
        ironwoodNullifiers, ironwoodAdded, ironwoodKnown, _, folded, ordinaryChecked, remaining⟩
      intro transaction member
      rcases List.mem_cons.mp member with same | member
      · subst transaction
        simpa using transaction_checks_source state.profile.consensus era
          (state.height + 1) block.time coinbase checked
      · simpa using apply_ordinaries_source state era (state.height + 1) block.time
          _ ordinary folded ordinaryChecked transaction member

private abbrev EngineCompletion := Completion

private def engineComplete (prepared : Prepared) (jobs : List Job) (receipts : List Receipt)
    (sigops : Nat) : Except RejectReason EngineCompletion :=
  completeReceipts prepared jobs receipts sigops

private def engineAccept (prepared : Prepared) (completion : EngineCompletion) :
    Except RejectReason State :=
  acceptPrepared prepared completion

private def engineExpectedCommitment (prepared : Prepared) (saplingRoot : Hash32)
    (combined : Option Hash32) : Bool :=
  expectedCommitment prepared saplingRoot combined

private def engineExpectedHistory (prepared : Prepared) (history : History) : Bool :=
  expectedHistory prepared history

private theorem engine_accept_history_result (prepared : Prepared) (completion : EngineCompletion)
    (after : State) (required : historyRequired prepared.before.profile.consensus
      (prepared.before.height + 1) = true)
    (accepted : engineAccept prepared completion = .ok after) :
    ∃ history, after.history = some history ∧ engineExpectedHistory prepared history = true := by
  simp only [engineAccept, acceptPrepared, except_bind_success,
    except_pure_success, exists_unit] at accepted
  rcases accepted with ⟨sigops, sprout, sapling, orchard, orchardLeaves, ironwood, ironwoodLeaves,
    commitment, historyReturned, history, coinbaseKnown, coinbase, recovered, orchardRecovered,
    ironwoodRecovered, funding, turnstile, orchardBalance, ironwoodBalance, deferredBalance, _, _, equal⟩
  cases present : completion.history with
  | none => simp [completedHistory, required, present] at history
  | some result =>
      by_cases expected : expectedHistory prepared result = true
      · have installed : some result = historyReturned := by
          simpa [completedHistory, required, present, expected] using history
        subst historyReturned
        subst after
        exact ⟨result, rfl, expected⟩
      · simp [completedHistory, required, present, expected] at history

private theorem engine_accept_expected_commitment (prepared : Prepared) (completion : EngineCompletion)
    (after : State) (accepted : engineAccept prepared completion = .ok after) :
    engineExpectedCommitment prepared completion.sapling.root completion.blockCommitment = true := by
  simp only [engineAccept, acceptPrepared, except_bind_success,
    except_pure_success, exists_unit] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, commitment, _⟩
  exact (require_success _ _).mp commitment

def engineReceiptSuccess (prepared : Prepared) (job : Job) (receipt : Receipt) : Bool :=
  successfulReceiptFor prepared job receipt

private theorem finalize_success_decomposes (prepared : Prepared) (receipts : List Receipt)
    (after : State) (accepted : finalizePrepared prepared receipts = .ok after) :
    ∃ completion, engineComplete prepared prepared.jobs receipts 0 = .ok completion ∧
      engineAccept prepared completion = .ok after := by
  unfold finalizePrepared at accepted
  split at accepted
  · simp_all
  · cases completed : completeReceipts prepared prepared.jobs receipts 0 with
    | error reason => simp [completed] at accepted
    | ok completion =>
      refine ⟨completion, completed, ?_⟩
      change acceptPrepared prepared completion = .ok after
      simpa [completed] using accepted

/-- Every successful installation extends the prepared parent and atomically
installs the prepared indexes, including when completion was locally checked. -/
theorem acceptPrepared_success_state_effects (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    ParentExtension prepared.before after prepared.block ∧ AtomicIndexEffects prepared after := by
  simp only [acceptPrepared, except_bind_success,
    except_pure_success, exists_unit] at accepted
  rcases accepted with ⟨sigops, sprout, sapling, orchard, orchardLeaves, ironwood, ironwoodLeaves,
    commitment, historyReturned, history, coinbaseKnown, coinbase, recovered, orchardRecovered,
    ironwoodRecovered, funding, turnstile, orchardBalance, ironwoodBalance, deferredBalance, _, _, equal⟩
  subst after
  cases era : prepared.era <;>
    simp [Era.hasOrchard, ParentExtension, AtomicIndexEffects, Prepared.effective, policy, era]

/-- Public refinement of the executable worker transition. The UTXO and both
nullifier indexes are installed atomically only after the exact receipt path
has produced an accepted state. -/
theorem finalizePrepared_success_state_effects (prepared : Prepared) (receipts : List Receipt)
    (after : State) (accepted : finalizePrepared prepared receipts = .ok after) :
    ParentExtension prepared.before after prepared.block ∧ AtomicIndexEffects prepared after := by
  obtain ⟨completion, _, completed⟩ := finalize_success_decomposes prepared receipts after accepted
  exact acceptPrepared_success_state_effects prepared completion after completed

/-- At Canopy, the accepted header commits the retained Heartwood history root
before finalization installs the reset epoch. -/
theorem finalizePrepared_canopy_uses_pre_reset_root (prepared : Prepared) (receipts : List Receipt)
    (after : State) (oldHistory : History) (era : prepared.era = .canopy)
    (prior : prepared.before.history = some oldHistory)
    (accepted : finalizePrepared prepared receipts = .ok after) :
    prepared.block.commitment = oldHistory.root := by
  obtain ⟨completion, _, completed⟩ := finalize_success_decomposes prepared receipts after accepted
  have commitment := engine_accept_expected_commitment prepared completion after completed
  simpa [engineExpectedCommitment, expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, prior] using commitment

/-- The same successful Canopy transition starts a one-leaf V1 history epoch
only after the old-root commitment check has succeeded. -/
theorem finalizePrepared_canopy_resets_history (prepared : Prepared) (receipts : List Receipt)
    (after : State) (required : historyRequired prepared.before.profile.consensus
      (prepared.before.height + 1) = true)
    (reset : historyResets prepared.before.profile.consensus (prepared.before.height + 1) = true)
    (era : prepared.era = .canopy)
    (accepted : finalizePrepared prepared receipts = .ok after) :
    ∃ history, after.history = some history ∧ history.branchId = branchId .canopy ∧ history.leafCount = 1 := by
  obtain ⟨completion, _, completed⟩ := finalize_success_decomposes prepared receipts after accepted
  obtain ⟨history, installed, expected⟩ :=
    engine_accept_history_result prepared completion after required completed
  have decoded : (history.branchId = branchId .canopy ∧ wellFormed history = true) ∧ history.leafCount = 1 := by
    simpa [engineExpectedHistory, expectedHistory, HistoryRule.accepts, reset, era, Bool.and_eq_true] using expected
  exact ⟨history, installed, decoded.1.1, decoded.2⟩

/-- A genesis-derived predecessor remains genesis-derived after a real
successful finalization; this is the transitive provenance induction step. -/
theorem finalizePrepared_preserves_genesis_derivation (profile : Profile) (prepared : Prepared)
    (receipts : List Receipt) (after : State) (derived : GenesisDerived profile prepared.before)
    (accepted : finalizePrepared prepared receipts = .ok after) : GenesisDerived profile after := by
  exact .extend prepared.before after prepared.block derived
    (finalizePrepared_success_state_effects prepared receipts after accepted).1


private theorem recovered_indices_source (index : Nat) (outputs : List RecoveredOutput) :
    consecutiveRecoveredIndices index outputs = true ↔ SourceRecoveredIndices index outputs := by
  induction outputs generalizing index with
  | nil => simp [consecutiveRecoveredIndices, SourceRecoveredIndices]
  | cons output outputs tail =>
      simp [consecutiveRecoveredIndices, SourceRecoveredIndices, tail]

theorem successful_receipt_shape (prepared : Prepared) (job : Job) (receipt : Receipt)
    (success : engineReceiptSuccess prepared job receipt = true) :
    SourceReceiptShape prepared job receipt := by
  cases kind : job.kind <;>
    simp_all [engineReceiptSuccess, successfulReceiptFor, emptyReceiptData, noTreeResult,
      actionSignatureData, SourceActionSignatureData, noModernTrees, zeroCryptoCounts,
      SourceReceiptShape, SuccessfulNativeReceipt, SourceEmptyReceiptData,
      SourceNoTreeResult, SourceNoModernResult, SourceZeroCryptoCounts,
      Zcash.Pools.Orchard.Historical.actionCount]
  all_goals
    cases lookup : prepared.block.transactions[job.txIndex]? with
    | none => simp_all
    | some transaction =>
        cases orchard : transaction.orchard <;> cases ironwood : transaction.ironwood <;>
          simp_all [recovered_indices_source, SourceRecoveredIndices]

theorem SourceReceiptShape.successful {prepared : Prepared} {job : Job} {receipt : Receipt}
    (shape : SourceReceiptShape prepared job receipt) :
    successfulReceiptFor prepared job receipt = true := by
  cases kind : job.kind <;>
    simp_all [successfulReceiptFor, emptyReceiptData, noTreeResult,
      actionSignatureData, SourceActionSignatureData, noModernTrees, zeroCryptoCounts,
      SourceReceiptShape, SuccessfulNativeReceipt, SourceEmptyReceiptData,
      SourceNoTreeResult, SourceNoModernResult, SourceZeroCryptoCounts,
      Zcash.Pools.Orchard.Historical.actionCount]
  all_goals
    cases lookup : prepared.block.transactions[job.txIndex]? with
    | none => simp_all
    | some transaction =>
        cases orchard : transaction.orchard <;> cases ironwood : transaction.ironwood <;>
          simp_all [recovered_indices_source, SourceRecoveredIndices]

/-- Completion checks each exact request before it recurses to the remaining
requests. Consequently a successful completion cannot omit, reorder, replace,
or weaken the per-kind receipt shape required by a native job. -/
private theorem complete_receipts_exact (prepared : Prepared) :
    ∀ (jobs : List Job) (receipts : List Receipt) (sigops : Nat) (completion : EngineCompletion),
      engineComplete prepared jobs receipts sigops = .ok completion →
        ExactNativeReceiptShapes prepared jobs receipts := by
  intro jobs
  induction jobs with
  | nil =>
      intro receipts sigops completion success
      cases receipts <;> simp [engineComplete, completeReceipts, ExactNativeReceiptShapes] at success ⊢
  | cons job jobs tail =>
      intro receipts sigops completion success
      cases receipts with
      | nil => simp [engineComplete, completeReceipts] at success
      | cons receipt receipts =>
          by_cases checked : engineReceiptSuccess prepared job receipt = true
          · change successfulReceiptFor prepared job receipt = true at checked
            cases remainder : completeReceipts prepared jobs receipts (sigops + receipt.sigops) with
            | error reason =>
                cases kind : job.kind <;>
                  simp [engineComplete, completeReceipts, kind, checked, remainder] at success
                all_goals repeat (any_goals (split at success <;> simp_all))
            | ok next =>
                exact ⟨successful_receipt_shape prepared job receipt checked,
                  tail receipts (sigops + receipt.sigops) next remainder⟩
          · change successfulReceiptFor prepared job receipt ≠ true at checked
            simp [engineComplete, completeReceipts, checked] at success

/-- Finalization success itself supplies exact per-kind successful coverage.
This binds Sapling proof/spend/binding counts to each requested transaction
and cannot be replaced by a provider-reported aggregate. -/
theorem finalizePrepared_success_exact_shapes (prepared : Prepared) (receipts : List Receipt)
    (after : State) (accepted : finalizePrepared prepared receipts = .ok after) :
    ExactNativeReceiptShapes prepared prepared.jobs receipts := by
  obtain ⟨completion, complete, _⟩ := finalize_success_decomposes prepared receipts after accepted
  exact complete_receipts_exact prepared prepared.jobs receipts 0 completion complete

private theorem shaped_receipts_successful : ∀ (prepared : Prepared) (jobs : List Job)
    (receipts : List Receipt), ExactNativeReceiptShapes prepared jobs receipts →
      ExactSuccessfulReceipts jobs receipts := by
  intro prepared jobs receipts shaped
  induction jobs generalizing receipts with
  | nil =>
      cases receipts <;> simp [ExactNativeReceiptShapes, ExactSuccessfulReceipts] at shaped ⊢
  | cons job jobs tail =>
      cases receipts with
      | nil => simp [ExactNativeReceiptShapes] at shaped
      | cons receipt receipts =>
          rcases shaped with ⟨head, rest⟩
          exact ⟨head.1, tail receipts rest⟩

/-- The generic per-job coverage projection is retained for callers that need
only job identity and success; `finalizePrepared_success_exact_shapes` is the
stronger receipt contract. -/
theorem finalizePrepared_success_exact_coverage (prepared : Prepared) (receipts : List Receipt)
    (after : State) (accepted : finalizePrepared prepared receipts = .ok after) :
    ExactSuccessfulReceipts prepared.jobs receipts := by
  exact shaped_receipts_successful prepared prepared.jobs receipts
    (finalizePrepared_success_exact_shapes prepared receipts after accepted)

private theorem exact_shapes_cover : ∀ (prepared : Prepared) (jobs : List Job) (receipts : List Receipt),
    ExactNativeReceiptShapes prepared jobs receipts →
      ∀ job, job ∈ jobs → ∃ receipt ∈ receipts, SourceReceiptShape prepared job receipt := by
  intro prepared jobs receipts shaped job member
  induction jobs generalizing receipts with
  | nil => simp at member
  | cons head tail induction =>
      cases receipts with
      | nil => simp [ExactNativeReceiptShapes] at shaped
      | cons receipt receipts =>
          simp only [ExactNativeReceiptShapes] at shaped
          simp only [List.mem_cons] at member
          rcases shaped with ⟨headShaped, tailShaped⟩
          rcases member with same | member
          · subst job
            exact ⟨receipt, by simp, headShaped⟩
          · obtain ⟨found, received, shape⟩ := induction receipts tailShaped member
            exact ⟨found, List.mem_cons_of_mem receipt received, shape⟩

private theorem exact_receipts_cover : ∀ (jobs : List Job) (receipts : List Receipt),
    ExactSuccessfulReceipts jobs receipts →
      ∀ job, job ∈ jobs → ∃ receipt ∈ receipts, SuccessfulNativeReceipt job receipt := by
  intro jobs receipts covered job member
  induction jobs generalizing receipts with
  | nil => simp at member
  | cons head tail induction =>
      cases receipts with
      | nil => simp [ExactSuccessfulReceipts] at covered
      | cons receipt receipts =>
          simp only [ExactSuccessfulReceipts] at covered
          simp only [List.mem_cons] at member
          rcases covered with ⟨headCovered, tailCovered⟩
          rcases member with same | member
          · subst job
            exact ⟨receipt, by simp, headCovered⟩
          · obtain ⟨found, received, successful⟩ := induction receipts tailCovered member
            exact ⟨found, List.mem_cons_of_mem receipt received, successful⟩

/-- Crypto is never proved by Lean here. Under an explicit per-job provider
premise, the actual exact completion path carries that provider meaning for
every required primitive request. -/
theorem finalized_jobs_have_provider_meaning (meaning : Job → Receipt → Prop)
    (prepared : Prepared) (receipts : List Receipt) (after : State)
    (accepted : finalizePrepared prepared receipts = .ok after)
    (provider : CryptoProvider meaning prepared receipts) :
    ∀ job, job ∈ prepared.jobs → ∃ receipt ∈ receipts,
      SuccessfulNativeReceipt job receipt ∧ meaning job receipt := by
  intro job required
  obtain ⟨receipt, received, successful⟩ := exact_receipts_cover prepared.jobs receipts
    (finalizePrepared_success_exact_coverage prepared receipts after accepted) job required
  exact ⟨receipt, received, successful, provider job receipt required received successful⟩

/-- The stronger coverage form retains exact receipt shape (including per-job
Sapling counts) while adding only an explicit external crypto-provider premise. -/
theorem finalized_jobs_have_shaped_provider_meaning (meaning : Job → Receipt → Prop)
    (prepared : Prepared) (receipts : List Receipt) (after : State)
    (accepted : finalizePrepared prepared receipts = .ok after)
    (provider : CryptoProvider meaning prepared receipts) :
    ∀ job, job ∈ prepared.jobs → ∃ receipt ∈ receipts,
      SourceReceiptShape prepared job receipt ∧ meaning job receipt := by
  intro job required
  obtain ⟨receipt, received, shaped⟩ := exact_shapes_cover prepared prepared.jobs receipts
    (finalizePrepared_success_exact_shapes prepared receipts after accepted) job required
  exact ⟨receipt, received, shaped, provider job receipt required received shaped.1⟩

/-- Preparation and finalization failures have no hidden state transition: the
worker retains either the accepted state or, for a malformed receipt vector,
the same pending certificate. -/
theorem prepare_rejection_nonmutation (state : State) (block : Block) (receivedAt : Nat)
    (stage : Stage) (reason : RejectReason)
    (failed : prepareBlock state block receivedAt = .error (.rejected stage reason)) :
    (workerPrepare (.ready state none) block receivedAt).1 = .ready state none := by
  simp [workerPrepare, failed]

theorem finalize_protocol_nonmutation (state : State) (prepared : Prepared) (receipts : List Receipt)
    (failed : finalizePrepared prepared receipts = .error .receipt) :
    (workerFinalize (.ready state (some prepared)) receipts).1 = .ready state (some prepared) := by
  simp [workerFinalize, failed]

theorem finalize_rejection_nonmutation (state : State) (prepared : Prepared) (receipts : List Receipt)
    (reason : RejectReason) (notReceipt : reason ≠ .receipt)
    (failed : finalizePrepared prepared receipts = .error reason) :
    (workerFinalize (.ready state (some prepared)) receipts).1 = .ready state none := by
  cases reason <;> simp_all [workerFinalize]

end Zcash.Validation.Historical
