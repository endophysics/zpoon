module

public import Zcash.Pools.Offline.Exec
public import Zcash.Pools.Transparent.Offline.Proofs

@[expose] public section

namespace Zcash.Pools.Offline

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

theorem freshNullifiers_nil_iff (before after : DigestSet) :
    FreshNullifiers before [] after ↔ after = before := by
  constructor
  · intro meaning
    cases meaning
    rfl
  · intro equality
    subst after
    exact .nil before

/-- Complete nullifier-set refinement, including duplicates within one bundle,
between transactions, and against the explicitly supplied prior-chain set. -/
theorem addNullifiers_success_iff (before : DigestSet) (nullifiers : List Zcash.Types.Hash32)
    (after : DigestSet) :
    addNullifiers before nullifiers = .ok after ↔ FreshNullifiers before nullifiers after := by
  induction nullifiers generalizing before after with
  | nil => simp [addNullifiers, freshNullifiers_nil_iff, eq_comm]
  | cons nullifier nullifiers ih =>
      constructor
      · intro execution
        by_cases absent : before[nullifier.toNat]? = none
        · simp [addNullifiers, absent] at execution
          exact .cons absent ((ih _ _).mp execution)
        · simp [addNullifiers, absent] at execution
      · intro meaning
        cases meaning with
        | cons absent later => simp [addNullifiers, absent, (ih _ _).mpr later]

/-- The membership step preserves all parent anchor sets and consumes every
nullifier in the exact pool, even for disabled-spend dummy actions. -/
theorem updateMembership_success_iff (before after : Indices) (tx : Transaction) :
    updateMembership before tx = .ok after ↔ Membership before after tx := by
  constructor
  · intro execution
    by_cases saplingAnchor : KnownAnchors before.sapling.anchors ((saplingSpends tx).map Sapling.Spend.anchor)
    · by_cases orchardAnchor : KnownActionAnchor before.orchard.anchors tx.orchard
      · by_cases ironwoodAnchor : KnownActionAnchor before.ironwood.anchors tx.ironwood
        · cases sapling : addNullifiers before.sapling.nullifiers ((saplingSpends tx).map Sapling.Spend.nullifier) with
          | error error => simp [updateMembership, saplingAnchor, orchardAnchor, ironwoodAnchor, sapling] at execution
          | ok saplingSet =>
              cases orchard : addNullifiers before.orchard.nullifiers (actionNullifiers tx.orchard) with
              | error error => simp [updateMembership, saplingAnchor, orchardAnchor, ironwoodAnchor, sapling, orchard] at execution
              | ok orchardSet =>
                  cases ironwood : addNullifiers before.ironwood.nullifiers (actionNullifiers tx.ironwood) with
                  | error error => simp [updateMembership, saplingAnchor, orchardAnchor, ironwoodAnchor, sapling, orchard, ironwood] at execution
                  | ok ironwoodSet =>
                      simp [updateMembership, saplingAnchor, orchardAnchor, ironwoodAnchor, sapling, orchard, ironwood] at execution
                      subst after
                      exact ⟨saplingAnchor, orchardAnchor, ironwoodAnchor,
                        (addNullifiers_success_iff _ _ _).mp sapling,
                        (addNullifiers_success_iff _ _ _).mp orchard,
                        (addNullifiers_success_iff _ _ _).mp ironwood, rfl, rfl, rfl⟩
        · simp [updateMembership, ironwoodAnchor] at execution
      · simp [updateMembership, orchardAnchor] at execution
    · simp [updateMembership, saplingAnchor] at execution
  · rintro ⟨saplingAnchor, orchardAnchor, ironwoodAnchor, sapling, orchard, ironwood,
      saplingRoots, orchardRoots, ironwoodRoots⟩
    have hs := (addNullifiers_success_iff _ _ _).mpr sapling
    have ho := (addNullifiers_success_iff _ _ _).mpr orchard
    have hi := (addNullifiers_success_iff _ _ _).mpr ironwood
    have eta : Indices.mk
        ⟨before.sapling.anchors, after.sapling.nullifiers⟩
        ⟨before.orchard.anchors, after.orchard.nullifiers⟩
        ⟨before.ironwood.anchors, after.ironwood.nullifiers⟩ = after := by
      rw [← saplingRoots, ← orchardRoots, ← ironwoodRoots]
    simpa only [updateMembership, saplingAnchor, orchardAnchor, ironwoodAnchor, not_true_eq_false,
      ite_false, hs, ho, hi, bind, Except.bind, pure, Except.pure]
      using congrArg Except.ok eta

/-- Every signed pool prefix is retained; a later offsetting transfer cannot
rescue an intermediate pool sum outside the amount domain. -/
theorem sumPools_success_iff (before after : Pools) (inputTotal outputTotal : Int) (tx : Transaction) :
    sumPools before inputTotal outputTotal tx = .ok after ↔ PoolSumStep before after inputTotal outputTotal tx := by
  unfold sumPools PoolSumStep
  dsimp only
  simp only [bind, Except.bind, pure, Except.pure]
  split
  · rename_i invalid
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨valid, rfl⟩
      exact False.elim (invalid valid)
  · rename_i notInvalid
    have valid := Classical.byContradiction notInvalid
    constructor
    · intro equality
      simp at equality
      subst after
      exact ⟨valid, rfl⟩
    · rintro ⟨_, rfl⟩
      rfl

/-- A complete ordinary step includes shape/time, exact ordered UTXO semantics,
all prior anchors/nullifiers, every checked pool prefix, and aggregate fee bounds. -/
theorem prepareOrdinary_success_iff (height time : UInt32) (owners : Std.TreeMap Nat Nat)
    (index : Nat) (before after : FoldState) (tx : Transaction) :
    prepareOrdinary height time owners index before tx = .ok after ↔
      OrdinaryStep height time owners index before after tx := by
  constructor
  · intro execution
    by_cases shape : Shape tx
    · by_cases inputs : OrdinaryInputs tx.core.inputs
      · by_cases timing : Timing false height time tx
        · cases resolved : Zcash.Pools.Transparent.Offline.prepareTransaction {
            height := height.toNat
            maturity := Zcash.Network.Offline.coinbaseMaturity
            allowUnshieldedCoinbase := Zcash.Network.Offline.allowUnshieldedCoinbaseSpends
            hasTransparentOutputs := !tx.core.outputs.isEmpty
            transactionIndex := index
            blockOutputOwners := owners
          } tx.core.id tx.core.inputs tx.core.outputs (flow tx) before.utxo with
          | error error => simp [prepareOrdinary, shape, inputs, timing, resolved] at execution
          | ok prepared =>
              cases membership : updateMembership before.indices tx with
              | error error => simp [prepareOrdinary, shape, inputs, timing, resolved, membership] at execution
              | ok indices =>
                  cases pools : sumPools before.sums prepared.inputTotal prepared.outputTotal tx with
                  | error error => simp [prepareOrdinary, shape, inputs, timing, resolved, membership, pools] at execution
                  | ok sums =>
                      by_cases fees : Zcash.Accounting.ValidAmount false (before.fees + prepared.fee)
                      · simp [prepareOrdinary, shape, inputs, timing, resolved, membership, pools, fees] at execution
                        subst after
                        exact ⟨shape, inputs, timing, prepared.previousOutputs, prepared.fee,
                          prepared.inputTotal, prepared.outputTotal,
                          (Zcash.Pools.Transparent.Offline.prepareTransaction_success_iff _ _ _ _ _ _ _).mp resolved,
                          (updateMembership_success_iff _ _ _).mp membership,
                          (sumPools_success_iff _ _ _ _ _).mp pools, fees, rfl, rfl⟩
                      · simp [prepareOrdinary, shape, inputs, timing, resolved, membership, pools, fees] at execution
        · simp [prepareOrdinary, shape, inputs, timing] at execution
      · simp [prepareOrdinary, shape, inputs] at execution
    · simp [prepareOrdinary, shape] at execution
  · rintro ⟨shape, inputs, timing, previous, fee, inputTotal, outputTotal, resolved,
      membership, pools, feeRange, fees, contexts⟩
    let prepared : Zcash.Pools.Transparent.Offline.PreparedTransaction := ⟨after.utxo, previous, fee, inputTotal, outputTotal⟩
    have hr := (Zcash.Pools.Transparent.Offline.prepareTransaction_success_iff _ _ _ _ _ _ prepared).mpr resolved
    have hm := (updateMembership_success_iff _ _ _).mpr membership
    have hp := (sumPools_success_iff _ _ _ _ _).mpr pools
    have eta : FoldState.mk after.utxo after.indices after.sums (before.fees + fee)
        ({ txIndex := UInt32.ofNat index, previousOutputs := previous } :: before.contextsRev) = after := by
      rw [← fees, ← contexts]
    simpa only [prepareOrdinary, shape, inputs, timing, not_true_eq_false, ite_false,
      hr, Except.mapError, bind, Except.bind, hm, hp, pure, Except.pure, prepared, feeRange]
      using congrArg Except.ok eta

theorem ordinaryTransactions_nil_iff (height time : UInt32) (owners : Std.TreeMap Nat Nat)
    (index : Nat) (before after : FoldState) :
    OrdinaryTransactions height time owners index before [] after ↔ after = before := by
  constructor
  · intro meaning
    cases meaning
    rfl
  · intro equality
    subst after
    exact .nil index before

/-- End-to-end sequential transaction-fold soundness and supported-domain
completeness, not merely an envelope or a checker-equality semantic definition. -/
theorem prepareOrdinaryTransactions_success_iff (height time : UInt32) (owners : Std.TreeMap Nat Nat)
    (index : Nat) (before : FoldState) (transactions : List Transaction) (after : FoldState) :
    prepareOrdinaryTransactions height time owners index before transactions = .ok after ↔
      OrdinaryTransactions height time owners index before transactions after := by
  induction transactions generalizing index before after with
  | nil => simp [prepareOrdinaryTransactions, ordinaryTransactions_nil_iff, eq_comm]
  | cons tx transactions ih =>
      constructor
      · intro execution
        cases first : prepareOrdinary height time owners index before tx with
        | error error => simp [prepareOrdinaryTransactions, first] at execution
        | ok middle =>
            simp [prepareOrdinaryTransactions, first] at execution
            exact .cons ((prepareOrdinary_success_iff _ _ _ _ _ _ _).mp first)
              ((ih _ _ _).mp execution)
      · intro meaning
        cases meaning with
        | cons first later =>
            have hfirst := (prepareOrdinary_success_iff _ _ _ _ _ _ _).mpr first
            have hlater := (ih _ _ _).mpr later
            simp [prepareOrdinaryTransactions, hfirst, hlater]

theorem coinbaseForm_iff (height : UInt32) (tx : Transaction) :
    CoinbaseForm height tx ↔ Coinbase height tx := by
  cases inputs : tx.core.inputs with
  | nil => simp [CoinbaseForm, Coinbase, inputs]
  | cons input remaining =>
      cases remaining with
      | nil => simp [CoinbaseForm, Coinbase, inputs]
      | cons next rest => simp [CoinbaseForm, Coinbase, inputs]

/-- The shared seeded output trace is exactly the specified transparent arithmetic,
not a new silently weaker accumulation convention. -/
theorem outputPrefixes_match (running total : Int) (outputs : List Zcash.Pools.Transparent.Output) :
    Zcash.Pools.Transparent.OutputPrefixTotal running outputs total ↔
      Zcash.Accounting.TransparentStages running (outputs.map Zcash.Pools.Transparent.Output.value) total := by
  induction outputs generalizing running with
  | nil => simp [Zcash.Pools.Transparent.OutputPrefixTotal, Zcash.Accounting.TransparentStages]
  | cons output outputs ih =>
      simp [Zcash.Pools.Transparent.OutputPrefixTotal, Zcash.Accounting.TransparentStages, ih]

theorem outputPrefix_final_range (running total : Int) (outputs : List Zcash.Pools.Transparent.Output)
    (meaning : Zcash.Pools.Transparent.OutputPrefixTotal running outputs total) :
    Zcash.Accounting.ValidAmount false total := by
  induction outputs generalizing running with
  | nil =>
      rcases meaning with ⟨valid, equality⟩
      simpa only [equality] using valid
  | cons output outputs ih => exact ih _ meaning.2.2.2

/-- Every accepted coinbase trace includes the exact source-ordered signed
prefixes already protected by the frozen accounting model. -/
theorem coinbaseStep_outputStages (height time : UInt32) (before after : FoldState)
    (tx : Transaction) (transparentTotal outputValue fees : Int) (parentNsm : Nat)
    (meaning : CoinbaseStep height time before after tx transparentTotal outputValue) :
    Zcash.Accounting.OutputStages (accountingInput height fees parentNsm tx) transparentTotal outputValue := by
  rcases meaning with ⟨_, _, _, prefixes, numbers, _⟩
  rcases numbers with ⟨signedTotal, sapling, orchard, ironwood, afterSapling, afterOrchard, afterIronwood, value⟩
  exact ⟨(outputPrefixes_match 0 transparentTotal tx.core.outputs).mp prefixes,
    outputPrefix_final_range 0 transparentTotal tx.core.outputs prefixes,
    signedTotal, sapling, orchard, ironwood, by change Zcash.Accounting.ValidAmount true 0; decide,
    afterSapling, afterOrchard, afterIronwood, by simpa [accountingInput] using afterIronwood,
    by simpa [accountingInput] using value⟩

/-- Complete coinbase refinement includes exact layout, all output prefixes,
prior-chain membership, and the complete ordered state journal. -/
theorem prepareCoinbase_success_iff (height time : UInt32) (before : FoldState)
    (tx : Transaction) (result : PreparedCoinbase) :
    prepareCoinbase height time before tx = .ok result ↔
      CoinbaseStep height time before result.state tx result.transparentTotal result.outputValue := by
  constructor
  · intro execution
    by_cases shape : Shape tx
    · by_cases coinbase : CoinbaseForm height tx
      · by_cases timing : Timing true height time tx
        · cases total : Zcash.Pools.Transparent.Offline.outputTotal tx.core.outputs with
          | error error => simp [prepareCoinbase, shape, coinbase, timing, total] at execution
          | ok value =>
              by_cases numbers : CoinbaseNumbers value tx
                  (value - saplingBalance tx - actionBalance tx.orchard - actionBalance tx.ironwood)
              · cases created : Zcash.Pools.Transparent.Offline.createOutputs height true tx.core.id 0 before.utxo tx.core.outputs with
                | error error => simp [prepareCoinbase, shape, coinbase, timing, total, numbers, created] at execution
                | ok utxo =>
                    cases membership : updateMembership before.indices tx with
                    | error error => simp [prepareCoinbase, shape, coinbase, timing, total, numbers, created, membership] at execution
                    | ok indices =>
                        cases pools : sumPools before.sums 0 value tx with
                        | error error => simp [prepareCoinbase, shape, coinbase, timing, total, numbers, created, membership, pools] at execution
                        | ok sums =>
                            simp [prepareCoinbase, shape, coinbase, timing, total, numbers, created, membership, pools] at execution
                            subst result
                            exact ⟨shape, (coinbaseForm_iff height tx).mp coinbase, timing,
                              (Zcash.Pools.Transparent.Offline.outputTotal_success_iff _ _).mp total, numbers,
                              (Zcash.Pools.Transparent.Offline.createOutputs_success_iff _ _ _ _ _ _ _).mp created,
                              (updateMembership_success_iff _ _ _).mp membership,
                              (sumPools_success_iff _ _ _ _ _).mp pools, rfl, rfl⟩
              · simp [prepareCoinbase, shape, coinbase, timing, total, numbers] at execution
        · simp [prepareCoinbase, shape, coinbase, timing] at execution
      · simp [prepareCoinbase, shape, coinbase] at execution
    · simp [prepareCoinbase, shape] at execution
  · rintro ⟨shape, coinbase, timing, total, numbers, created, membership, pools, fees, contexts⟩
    have form := (coinbaseForm_iff height tx).mpr coinbase
    have ht := (Zcash.Pools.Transparent.Offline.outputTotal_success_iff _ _).mpr total
    have hc := (Zcash.Pools.Transparent.Offline.createOutputs_success_iff _ _ _ _ _ _ _).mpr created
    have hm := (updateMembership_success_iff _ _ _).mpr membership
    have hp := (sumPools_success_iff _ _ _ _ _).mpr pools
    have value := numbers.2.2.2.2.2.2.2
    have numeric : CoinbaseNumbers result.transparentTotal tx
        (result.transparentTotal - saplingBalance tx - actionBalance tx.orchard - actionBalance tx.ironwood) := by
      simpa only [← value] using numbers
    have stateEta : FoldState.mk result.state.utxo result.state.indices result.state.sums
        before.fees before.contextsRev = result.state := by rw [← fees, ← contexts]
    have eta : PreparedCoinbase.mk
        (FoldState.mk result.state.utxo result.state.indices result.state.sums before.fees before.contextsRev)
        result.transparentTotal
        (result.transparentTotal - saplingBalance tx - actionBalance tx.orchard - actionBalance tx.ironwood) = result := by
      rw [stateEta, ← value]
    simpa only [prepareCoinbase, shape, form, timing, not_true_eq_false, ite_false,
      ht, Except.mapError, bind, Except.bind, numeric, hc, hm, hp, pure, Except.pure]
      using congrArg Except.ok eta

end Zcash.Pools.Offline
