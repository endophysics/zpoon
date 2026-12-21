module

public import Zcash.Validation.Historical.Exec
public import Zcash.Validation.Historical.AdmissionSpec
public import Zcash.Header.Historical.Proofs
public import Zcash.Accounting.Historical.Proofs
public import Zcash.Validation.Historical.Proofs

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Header.Historical (medianTimePast medianTimePast_source expectedBitsAt expectedBitsAt_sound)
open Zcash.Primitives.Historical

attribute [local simp] bind pure Functor.map Except.bind Except.pure Except.mapError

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

private theorem exists_unit (predicate : Unit → Prop) :
    (∃ value, predicate value) ↔ predicate () := by
  constructor
  · rintro ⟨⟨⟩, provided⟩
    exact provided
  · intro provided
    exact ⟨(), provided⟩


private theorem source_no_duplicates_matches [BEq α] (values : List α) :
    sourceNoDuplicates values = noDuplicates values := by
  induction values with
  | nil => rfl
  | cons value values tail => simp [sourceNoDuplicates, noDuplicates, tail]


private theorem source_no_duplicates_iff [BEq α] [LawfulBEq α] (values : List α) :
    sourceNoDuplicates values = true ↔ values.Nodup := by
  induction values with
  | nil => simp [sourceNoDuplicates]
  | cons value values tail =>
      simp [sourceNoDuplicates, tail, List.nodup_cons]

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

private theorem source_checked_signed_sub_matches (consensus : Consensus) (left right : Int) :
    sourceCheckedSignedSub consensus left right = checkedSignedSub consensus left right := by
  simp [sourceCheckedSignedSub, checkedSignedSub, signedMoneyRange, Bool.and_assoc]

private theorem source_coinbase_output_value_matches (consensus : Consensus) (coinbase : Transaction) :
    sourceCoinbaseOutputValue consensus coinbase = coinbaseOutputValue consensus coinbase := by
  simp [sourceCoinbaseOutputValue, coinbaseOutputValue, outputValue, source_sum_money_matches,
    source_checked_signed_sub_matches]


private theorem canonical_bits_success_source (bits : Nat)
    (accepted : Zcash.Header.Compact.canonicalBits bits = true) :
    SourceCanonicalTarget bits := by
  cases decoded : Zcash.Header.Compact.decodeCompact bits with
  | none => simp [Zcash.Header.Compact.canonicalBits, decoded] at accepted
  | some target =>
      exact ⟨target, decoded, by simpa [Zcash.Header.Compact.canonicalBits, decoded] using accepted⟩

theorem localFuture_mono (time now later allowance : Nat)
    (ok : SourceLocalFuture time now allowance) (h : now ≤ later) :
    SourceLocalFuture time later allowance :=
  Nat.le_trans ok (Nat.add_le_add_right h allowance)

/-- After the preceding header guards pass, the clock error occurs exactly when
the independent local-clock condition fails, irrespective of later checks. -/
theorem headerChecks_localFuture_iff (state : State) (block : Block) (receivedAt : Nat)
    (parent : block.parentHash = state.tip)
    (version : 4 ≤ block.version)
    (window : block.time < 2 ^ 32 ∧ medianTimePast state.headers < block.time)
    (mtp : match state.profile.consensus.exceptions.mtpFutureFirstHeight with
      | none => True
      | some first => state.height + 1 < first ∨
          block.time ≤ medianTimePast state.headers + state.profile.consensus.exceptions.mtpFutureSeconds) :
    headerChecks state block receivedAt = .error .localFuture ↔
      ¬ SourceLocalFuture block.time receivedAt state.profile.consensus.exceptions.localFutureSeconds := by
  have mtpBool :
      (match state.profile.consensus.exceptions.mtpFutureFirstHeight with
      | none => true
      | some first => state.height + 1 < first ||
          block.time ≤ medianTimePast state.headers + state.profile.consensus.exceptions.mtpFutureSeconds) = true := by
    cases h : state.profile.consensus.exceptions.mtpFutureFirstHeight with
    | none => rfl
    | some first => simpa [h] using mtp
  by_cases localOk : SourceLocalFuture block.time receivedAt state.profile.consensus.exceptions.localFutureSeconds <;>
    by_cases canonical : Zcash.Header.Compact.canonicalBits block.nBits = true <;>
    by_cases difficulty : expectedBitsAt state.profile.consensus state.height state.headers block.time = some block.nBits <;>
    simp only [SourceLocalFuture] at localOk <;>
    cases h : state.profile.consensus.exceptions.mtpFutureFirstHeight <;>
    simp_all [headerChecks, require, bind, Except.bind, SourceLocalFuture]
  all_goals simp [Nat.not_le_of_gt localOk]

/-- Successful execution establishes parent binding, relational median time,
canonical target, and the chronological difficulty relation. -/
theorem headerChecks_success_source (state : State) (block : Block) (receivedAt : Nat)
    (accepted : headerChecks state block receivedAt = .ok ()) :
    SourceHeaderContext state block receivedAt := by
  simp only [headerChecks, require_bind_success, require_success] at accepted
  rcases accepted with ⟨parent, version, timeWindow, mtpFuture, localFuture, canonical, difficulty⟩
  have sourceCanonical := canonical_bits_success_source block.nBits canonical
  let parentMedian := medianTimePast state.headers
  have sourceTimeWindow : block.time < 2 ^ 32 ∧ parentMedian < block.time := by
    simpa [parentMedian] using timeWindow
  have sourceMtpFuture :
      match state.profile.consensus.exceptions.mtpFutureFirstHeight with
      | none => True
      | some first => state.height + 1 < first ∨
        block.time ≤ parentMedian + state.profile.consensus.exceptions.mtpFutureSeconds := by
    cases first : state.profile.consensus.exceptions.mtpFutureFirstHeight with
    | none => trivial
    | some height => simpa [first, parentMedian] using mtpFuture
  have bits : expectedBitsAt state.profile.consensus state.height state.headers block.time = some block.nBits :=
    of_decide_eq_true difficulty
  exact ⟨by simpa using parent, by simpa using version, parentMedian, medianTimePast_source state.headers,
    sourceTimeWindow, sourceMtpFuture, by simpa [SourceLocalFuture] using localFuture, sourceCanonical,
    bits ▸ expectedBitsAt_sound state.profile.consensus state.height state.headers block.time⟩

private theorem coinbase_shape_success_source (coinbase : Transaction)
    (accepted : coinbaseShape coinbase = true) : SourceCoinbaseShape coinbase := by
  cases inputs : coinbase.inputs with
  | nil => simp [coinbaseShape, isCoinbase, inputs] at accepted
  | cons input rest =>
      cases rest with
      | nil =>
          have shape : input.point.hash = Hash32.zero ∧ input.point.index = 0xffffffff ∧
              2 ≤ input.scriptSig.size ∧ input.scriptSig.size ≤ 100 := by
            simp [coinbaseShape, isCoinbase, OutPoint.isNull, inputs, and_assoc] at accepted
            exact accepted
          exact ⟨input, inputs, shape⟩
      | cons next tail => simp [coinbaseShape, isCoinbase, inputs] at accepted

private theorem bip34_success_source (height : Nat) (coinbase : Transaction)
    (accepted : bip34 height coinbase = true) : SourceBip34 height coinbase := by
  cases inputs : coinbase.inputs with
  | nil => simp [bip34, inputs] at accepted
  | cons input rest =>
      cases rest with
      | nil =>
          have scriptPrefix : (bip34Prefix height).size ≤ input.scriptSig.size ∧
              input.scriptSig.extract 0 (bip34Prefix height).size = bip34Prefix height := by
            simpa [bip34, hasPrefix, inputs] using accepted
          exact ⟨input, inputs, scriptPrefix⟩
      | cons next tail => simp [bip34, inputs] at accepted

private theorem coinbase_bundles_success_source (era : Era) (coinbase : Transaction)
    (emptyBundles : coinbase.joinSplits.isEmpty && coinbase.saplingSpends.isEmpty = true)
    (coinbaseFlags : (!Zcash.Pools.Orchard.Historical.hasInputs coinbase.orchard &&
      (!era.hasIronwood || coinbase.orchard.isNone) &&
      coinbase.ironwood.all (fun bundle => !bundle.enableSpends)) = true)
    (permitted : ((era = .heartwood || era = .canopy) || era.hasOrchard) ||
      !hasSaplingBundle coinbase = true) :
    SourceCoinbaseBundles era coinbase := by
  simp only [Bool.and_eq_true] at coinbaseFlags
  have noOrchardInputs : Zcash.Pools.Orchard.Historical.hasInputs coinbase.orchard = false := by
    simpa using coinbaseFlags.1.1
  have noOrchard : era.hasIronwood = true → coinbase.orchard = none := by
    intro active
    simpa [active] using coinbaseFlags.1.2
  have noIronwoodSpends : ∀ bundle, coinbase.ironwood = some bundle → bundle.enableSpends = false := by
    have flags := coinbaseFlags.2
    cases present : coinbase.ironwood <;> simp_all
  cases joins : coinbase.joinSplits <;> cases spends : coinbase.saplingSpends <;>
    simp [joins, spends] at emptyBundles
  cases commitments : coinbase.saplingCommitments <;> cases era <;>
    simp [Era.hasOrchard, SourceCoinbaseBundles, joins, spends, commitments, hasSaplingBundle,
      Zcash.Pools.Sapling.hasBundle, noOrchardInputs, noOrchard, noIronwoodSpends] at permitted ⊢
    <;> exact ⟨noOrchard, noIronwoodSpends⟩

private theorem founder_satisfied_source (consensus : Consensus) (height : Nat) (coinbase : Transaction)
    (accepted : founderSatisfied (rewardsAt consensus height) consensus.subsidy height coinbase = true) :
    SourceFoundersPayment consensus height coinbase := by
  rw [SourceFoundersPayment, source_founders_payment_matches]
  cases payment : foundersPayment (rewardsAt consensus height) consensus.subsidy height with
  | none => trivial
  | some required =>
      have paid : coinbase.outputs.any (fun output => decide (output = required)) = true := by
        simpa [founderSatisfied, payment] using accepted
      obtain ⟨output, member, same⟩ := List.any_eq_true.mp paid
      simpa [(of_decide_eq_true same)] using member

/-- Successful preparation establishes the supported successor, header,
block-shape, coinbase and aggregate-reward admissions. UTXO vacancy is a separate result
about the indexed BIP30 check. -/
theorem prepareBlock_success_admission (state : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (accepted : prepareBlock state block receivedAt = .ok prepared) :
    SourceBlockAdmission state block receivedAt prepared.era prepared.feeTotal
      prepared.deferredNetChange prepared.totalSubsidy prepared.nextNsmValueBalance := by
  have binding := prepareBlock_success_binding state block receivedAt prepared accepted
  have transactionsSource := prepareBlock_success_transactions state block receivedAt prepared accepted
  cases activation : eraAt state.profile.consensus (state.height + 1) with
  | none => exact (prepareBlock_no_era accepted activation).elim
  | some era =>
    have supported : era ≠ .unsupportedNu7 := by
      intro unsupported
      subst era
      simp [prepareBlock, selectAt_next, activation] at accepted
    have domain : SourceSupportedNext state.profile.consensus state.height era := by
      refine ⟨supported, ?_⟩
      cases schedule : state.profile.consensus.activations.nu7 with
      | none => exact True.intro
      | some cutoff =>
        cases parameters : state.profile.consensus.nu7 with
        | some _ => exact True.intro
        | none =>
          apply Nat.lt_of_not_ge
          intro tooLate
          have active : activeAt state.profile.consensus.activations.nu7 (state.height + 1) = true := by
            simp [activeAt, schedule, tooLate]
          cases valid : validActivations state.profile.consensus.activations
          · simp [eraAt, valid] at activation
          · cases nu8 : activeAt state.profile.consensus.activations.nu8 (state.height + 1)
            · exact supported (by simpa [eraAt, valid, nu8, active, parameters] using activation.symm)
            · simp [eraAt, valid, nu8] at activation
    cases transactions : block.transactions with
    | nil => simp [prepareBlock, selectAt_next, activation, supported, transactions, require] at accepted
    | cons coinbase ordinary =>
      simp only [prepareBlock, selectAt_next, activation, supported, transactions, require_bind_success, except_bind_success,
        except_mapError_success, option_error_success, except_pure_success, exists_unit,
        Except.ok.injEq, exists_eq_left] at accepted
      rcases accepted with ⟨shape, budget, headers, bip30, checked,
        coinbaseChecked, bip34Checked, emptyBundles, coinbaseFlags, permittedBundles, founders,
        orchardNullifiers, orchardAdded, orchardKnown, ironwoodNullifiers, ironwoodAdded,
        ironwoodKnown, _, folded, ordinaryChecked, remaining⟩
      cases amount : coinbaseOutputValue state.profile.consensus coinbase with
      | none => simp [amount] at remaining
      | some value =>
          simp only [amount, require_bind_success, except_bind_success, except_pure_success,
            require_success, exists_unit, Except.ok.injEq, exists_eq_left, exists_eq_right] at remaining
          cases reward : checkedCoinbaseClaimAndDelta
              (policy state.profile.consensus (state.height + 1) era).rewards
              state.profile.consensus (state.height + 1) value folded.fees state.nsmValueBalance with
          | none => simp [reward] at remaining
          | some result =>
              rcases result with ⟨claim, deferredNetChange, totalSubsidy, nextReserve⟩
              cases claim with
              | false => simp [reward, require] at remaining
              | true =>
                  by_cases orchardCapacity : (policy state.profile.consensus (state.height + 1) era).orchard = false ∨
                    state.orchard.current.leafCount +
                      ordinary.foldl (fun count tx => count + Zcash.Pools.Orchard.Historical.actionCount tx.orchard)
                        (Zcash.Pools.Orchard.Historical.actionCount coinbase.orchard) ≤ 2 ^ 32
                  · by_cases ironwoodCapacity : (policy state.profile.consensus (state.height + 1) era).ironwood = false ∨
                      state.ironwood.current.leafCount +
                        ordinary.foldl (fun count tx => count + Zcash.Pools.Orchard.Historical.actionCount tx.ironwood)
                          (Zcash.Pools.Orchard.Historical.actionCount coinbase.ironwood) ≤ 2 ^ 32
                    · simp [reward, require, orchardCapacity, ironwoodCapacity] at remaining
                      subst prepared
                      have sourceShape : SourceBlockShape block := by
                        rw [SourceBlockShape, ← source_no_duplicates_iff, source_no_duplicates_matches]
                        simpa [transactions, and_assoc] using (require_success _ _).mp shape
                      have sourceBudget : era = .nu7 → SourceNu7ShieldedBudget block.transactions := by
                        intro inEra
                        apply (checkNu7ShieldedBudget_iff_source _).mp
                        simpa [inEra, transactions, show (Era.nu7 != Era.nu7) = false by decide]
                          using (require_success _ _).mp budget
                      have sourceHeader := headerChecks_success_source state block receivedAt headers
                      have sourceCoinbase := coinbase_shape_success_source coinbase
                        ((require_success _ _).mp coinbaseChecked)
                      have sourceBip34 := bip34_success_source (state.height + 1) coinbase
                        ((require_success _ _).mp bip34Checked)
                      have permittedBundles' :
                          ((era = .heartwood || era = .canopy) || era.hasOrchard) ||
                            !hasSaplingBundle coinbase = true := by
                        cases era <;> simpa [Era.hasOrchard, policy] using
                          (require_success _ _).mp permittedBundles
                      have sourceBundles := coinbase_bundles_success_source era coinbase
                        ((require_success _ _).mp emptyBundles)
                        (by simpa [policy] using (require_success _ _).mp coinbaseFlags)
                        permittedBundles'
                      have sourceFounders := founder_satisfied_source state.profile.consensus (state.height + 1) coinbase
                        ((require_success _ _).mp founders)
                      obtain ⟨sourceDelta, sourceSubsidy, sourceReserve, sourceClaim⟩ :=
                        checkedCoinbaseClaimAndDelta_source state.profile.consensus (state.height + 1)
                          value folded.fees state.nsmValueBalance (by simpa [policy] using reward)
                      have contexts : ∀ transaction ∈ block.transactions,
                          SourceTransactionContext state.profile.consensus (state.height + 1) transaction := by
                        intro transaction member
                        exact (transactionsSource transaction member).1
                      refine ⟨(eraAt_matches_source _ _).symm.trans activation, domain,
                        sourceHeader, sourceShape, sourceBudget, contexts,
                        by rw [sourceSubsidy]; exact sourceDelta, sourceSubsidy, sourceReserve,
                        ⟨coinbase, ordinary, transactions, sourceCoinbase, sourceBip34, sourceBundles,
                          sourceFounders, value, ?_, sourceClaim⟩, ?_, ?_⟩
                      · simpa only [source_coinbase_output_value_matches] using amount
                      · simpa [SourceOrchardTreeCapacity, policy, transactions] using orchardCapacity
                      · simpa [SourceIronwoodTreeCapacity, policy, transactions] using ironwoodCapacity
                    · simp [reward, require, orchardCapacity, ironwoodCapacity] at remaining
                  · simp [reward, require, orchardCapacity] at remaining

end Zcash.Validation.Historical
