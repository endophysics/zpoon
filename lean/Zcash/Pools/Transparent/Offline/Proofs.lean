module

public import Zcash.Pools.Transparent.Offline.Exec
public import Zcash.Pools.Transparent.Proofs

@[expose] public section

namespace Zcash.Pools.Transparent.Offline

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

/-- Empty and nonempty traces are inverted without mentioning an executable. -/
theorem loads_nil_iff (parent : Nat) (before after : Zcash.Pools.Transparent.UtxoTable) :
    Loads parent before [] after ↔ after = before := by
  constructor
  · intro meaning
    cases meaning
    rfl
  · intro equality
    subst after
    exact .nil before

/-- Every loaded row has its independent meaning, and every such trace executes. -/
theorem loadRows_success_iff (parent : Nat) (before : Zcash.Pools.Transparent.UtxoTable)
    (entries : List Zcash.Pools.Transparent.ReadEntry) (after : Zcash.Pools.Transparent.UtxoTable) :
    loadRows parent before entries = .ok after ↔ Loads parent before entries after := by
  induction entries generalizing before after with
  | nil => simp [loadRows, loads_nil_iff, eq_comm]
  | cons entry entries ih =>
      constructor
      · intro execution
        by_cases valid : EntryValid parent entry
        · by_cases absent : before[entry.point.key]? = none
          · have later := execution
            simp [loadRows, valid, absent] at later
            exact .cons ⟨valid, by simpa using absent, rfl⟩ ((ih _ _).mp later)
          · simp [loadRows, valid, absent] at execution
        · simp [loadRows, valid] at execution
      · intro meaning
        cases meaning with
        | cons step later =>
            rcases step with ⟨valid, absent, rfl⟩
            simp only [Std.TreeMap.get?_eq_getElem?] at absent
            simp [loadRows, valid, absent, (ih _ _).mpr later]

/-- Input resolution is exact in both directions, including full prior outputs
and all state/journal effects, rather than merely an output-arity envelope. -/
theorem spendOne_success_iff (policy : Policy) (before : State) (input : Zcash.Pools.Transparent.TxInput)
    (after : State) (previous : Zcash.Pools.Transparent.Output) :
    spendOne policy before input = .ok (after, previous) ↔
      SpendStep policy before after input previous := by
  classical
  by_cases null : input.point.isNull = false
  · by_cases coinbase : input.coinbaseHeight = none
    · by_cases order : CreationPrecedesSpend policy input.point
      · by_cases spent : before.spent[input.point.key]? = none
        · cases row : before.rows[input.point.key]? with
          | none => simp [spendOne, SpendStep, null, coinbase, order, spent, row]
          | some entry =>
              cases entry with
              | mk point value =>
                  by_cases same : point = input.point
                  · subst point
                    cases value with
                    | none => simp [spendOne, SpendStep, null, coinbase, order, spent, row]
                    | some utxo =>
                        by_cases domain : SourceSpendDomain policy utxo
                        · by_cases allowed : Spendable policy utxo
                          · simp [spendOne, SpendStep, null, coinbase, order, spent, row,
                              domain, allowed, eq_comm, and_comm]
                          · simp [spendOne, SpendStep, null, coinbase, order, spent, row,
                              domain, allowed]
                        · simp [spendOne, SpendStep, null, coinbase, order, spent, row, domain]
                  · simp [spendOne, SpendStep, null, coinbase, order, spent, row, same]
        · simp [spendOne, SpendStep, null, coinbase, order, spent]
      · simp [spendOne, SpendStep, null, coinbase, order]
    · simp [spendOne, SpendStep, null, coinbase]
  · simp [spendOne, SpendStep, null]

theorem spends_nil_iff (policy : Policy) (before : State) (result : Resolved) :
    Spends policy before [] result ↔ result = { state := before, previousOutputs := [] } := by
  constructor
  · intro meaning
    cases meaning
    rfl
  · intro equality
    subst result
    exact .nil before

/-- The full ordered input relation is both sound and complete. -/
theorem spendInputs_success_iff (policy : Policy) (before : State)
    (inputs : List Zcash.Pools.Transparent.TxInput) (result : Resolved) :
    spendInputs policy before inputs = .ok result ↔ Spends policy before inputs result := by
  induction inputs generalizing before result with
  | nil => simp [spendInputs, spends_nil_iff, eq_comm]
  | cons input inputs ih =>
      constructor
      · intro execution
        cases first : spendOne policy before input with
        | error error => simp [spendInputs, first] at execution
        | ok pair =>
            rcases pair with ⟨middle, previous⟩
            cases rest : spendInputs policy middle inputs with
            | error error => simp [spendInputs, first, rest] at execution
            | ok later =>
                simp [spendInputs, first, rest] at execution
                subst result
                exact .cons ((spendOne_success_iff policy before input middle previous).mp first)
                  ((ih _ _).mp rest)
      · intro meaning
        cases meaning with
        | cons first rest =>
            have one := (spendOne_success_iff policy _ _ _ _).mpr first
            have later := (ih _ _).mpr rest
            simp [spendInputs, one, later]

/-- Output creation preserves the actual before-image; no unproved global
transaction-hash injectivity or invented parent-vacancy rule is used. -/
theorem createOne_success_iff (height : UInt32) (coinbase : Bool)
    (transactionId : Zcash.Types.Hash32) (index : Nat) (before : State)
    (output : Zcash.Pools.Transparent.Output) (after : State) :
    createOne height coinbase transactionId index before output = .ok after ↔
      CreateStep height coinbase transactionId index before after output := by
  classical
  by_cases bound : index ≤ 4294967295
  · cases row : before.rows[(OutputPoint transactionId index).key]? with
    | none => simp [createOne, CreateStep, bound, row]
    | some entry =>
        cases entry with
        | mk point value =>
            by_cases same : point = OutputPoint transactionId index
            · subst point
              simp [createOne, CreateStep, bound, row, eq_comm]
            · simp [createOne, CreateStep, bound, row, same]
  · simp [createOne, CreateStep, bound]

theorem creates_nil_iff (height : UInt32) (coinbase : Bool) (transactionId : Zcash.Types.Hash32)
    (index : Nat) (before after : State) :
    Creates height coinbase transactionId index before [] after ↔ after = before := by
  constructor
  · intro meaning
    cases meaning
    rfl
  · intro equality
    subst after
    exact .nil index before

/-- Every output is created in its original position, with no skipped trace edges. -/
theorem createOutputs_success_iff (height : UInt32) (coinbase : Bool)
    (transactionId : Zcash.Types.Hash32) (index : Nat) (before : State)
    (outputs : List Zcash.Pools.Transparent.Output) (after : State) :
    createOutputs height coinbase transactionId index before outputs = .ok after ↔
      Creates height coinbase transactionId index before outputs after := by
  induction outputs generalizing index before after with
  | nil => simp [createOutputs, creates_nil_iff, eq_comm]
  | cons output outputs ih =>
      constructor
      · intro execution
        cases first : createOne height coinbase transactionId index before output with
        | error error => simp [createOutputs, first] at execution
        | ok middle =>
            simp [createOutputs, first] at execution
            exact .cons ((createOne_success_iff height coinbase transactionId index before output middle).mp first)
              ((ih _ _ _).mp execution)
      · intro meaning
        cases meaning with
        | cons first rest =>
            have one := (createOne_success_iff height coinbase transactionId _ _ _ _).mpr first
            have later := (ih _ _ _).mpr rest
            simp [createOutputs, one, later]

/-- Completeness for the shared frozen accumulator strengthens its previous
soundness-only use without changing the frozen executable. -/
theorem checkedOutputPrefix_complete (running total : Int) (outputs : List Zcash.Pools.Transparent.Output)
    (meaning : Zcash.Pools.Transparent.OutputPrefixTotal running outputs total) :
    Zcash.Pools.Transparent.checkedOutputPrefix running outputs = .ok total := by
  induction outputs generalizing running with
  | nil =>
      rcases meaning with ⟨valid, rfl⟩
      rw [Zcash.Pools.Transparent.checkedOutputPrefix]
      simp [Zcash.Pools.Transparent.checkedNonnegative, valid]
  | cons output outputs ih =>
      rcases meaning with ⟨valid, value, next, later⟩
      rw [Zcash.Pools.Transparent.checkedOutputPrefix]
      simp [Zcash.Pools.Transparent.checkedNonnegative, valid, value, next, ih _ later]

theorem outputTotal_success_iff (outputs : List Zcash.Pools.Transparent.Output) (total : Int) :
    outputTotal outputs = .ok total ↔ Zcash.Pools.Transparent.OutputPrefixTotal 0 outputs total := by
  constructor
  · intro execution
    cases original : Zcash.Pools.Transparent.checkedOutputPrefix 0 outputs with
    | error error => simp [outputTotal, original] at execution
    | ok value =>
        simp [outputTotal, original] at execution
        subst value
        apply Zcash.Pools.Transparent.checkedOutputPrefix_sound
        all_goals first | exact original | decide
  · intro meaning
    simp [outputTotal, checkedOutputPrefix_complete 0 total outputs meaning]

/-- Exact arithmetic, including signed intermediate bounds, is independently
specified rather than reduced to equality with a checker-success proposition. -/
theorem feeFromTotals_success_iff (inputTotal outputTotal : Int) (flow : ShieldedFlow) (fee : Int) :
    feeFromTotals inputTotal outputTotal flow = .ok fee ↔ NumericFee inputTotal outputTotal flow fee := by
  by_cases sapling : Zcash.Accounting.ValidAmount true flow.sapling <;>
    by_cases orchard : Zcash.Accounting.ValidAmount true flow.orchard <;>
    by_cases ironwood : Zcash.Accounting.ValidAmount true flow.ironwood <;>
    by_cases transparent : Zcash.Accounting.ValidAmount true (inputTotal - outputTotal) <;>
    by_cases withSapling : Zcash.Accounting.ValidAmount true (inputTotal - outputTotal + flow.sapling) <;>
    by_cases withOrchard : Zcash.Accounting.ValidAmount true (inputTotal - outputTotal + flow.sapling + flow.orchard) <;>
    by_cases finalAmount : Zcash.Accounting.ValidAmount false
      (inputTotal - outputTotal + flow.sapling + flow.orchard + flow.ironwood) <;>
    simp [feeFromTotals, NumericFee, sapling, orchard, ironwood, transparent,
      withSapling, withOrchard, finalAmount, eq_comm]

/-- A complete ordinary transaction theorem: spend selection/order, exact script
context, every checked fee prefix, and every state creation/journal edge. -/
theorem prepareTransaction_success_iff (policy : Policy) (transactionId : Zcash.Types.Hash32)
    (inputs : List Zcash.Pools.Transparent.TxInput) (outputs : List Zcash.Pools.Transparent.Output) (flow : ShieldedFlow)
    (before : State) (result : PreparedTransaction) :
    prepareTransaction policy transactionId inputs outputs flow before = .ok result ↔
      Transaction policy transactionId inputs outputs flow before result.state result.previousOutputs result.fee
        result.inputTotal result.outputTotal := by
  constructor
  · intro execution
    cases spent : spendInputs policy before inputs with
    | error error => simp [prepareTransaction, spent] at execution
    | ok resolved =>
        cases inputsTotal : outputTotal resolved.previousOutputs with
        | error error => simp [prepareTransaction, spent, inputsTotal] at execution
        | ok inputTotal =>
            cases createdTotal : outputTotal outputs with
            | error error => simp [prepareTransaction, spent, inputsTotal, createdTotal] at execution
            | ok outputTotal =>
                cases fee : feeFromTotals inputTotal outputTotal flow with
                | error error => simp [prepareTransaction, spent, inputsTotal, createdTotal, fee] at execution
                | ok value =>
                    cases created : createOutputs (UInt32.ofNat policy.height) false transactionId 0 resolved.state outputs with
                    | error error => simp [prepareTransaction, spent, inputsTotal, createdTotal, fee, created] at execution
                    | ok after =>
                        simp [prepareTransaction, spent, inputsTotal, createdTotal, fee, created] at execution
                        subst result
                        exact ⟨resolved, (spendInputs_success_iff policy before inputs resolved).mp spent,
                          rfl, (outputTotal_success_iff resolved.previousOutputs inputTotal).mp inputsTotal,
                          (outputTotal_success_iff outputs outputTotal).mp createdTotal,
                          (feeFromTotals_success_iff inputTotal outputTotal flow value).mp fee,
                          (createOutputs_success_iff (UInt32.ofNat policy.height) false transactionId 0
                            resolved.state outputs after).mp created⟩
  · rintro ⟨resolved, spent, previous, inputTotal, outputTotal, fee, created⟩
    have hs := (spendInputs_success_iff policy before inputs resolved).mpr spent
    have hi := (outputTotal_success_iff resolved.previousOutputs result.inputTotal).mpr inputTotal
    have ho := (outputTotal_success_iff outputs result.outputTotal).mpr outputTotal
    have hf := (feeFromTotals_success_iff result.inputTotal result.outputTotal flow result.fee).mpr fee
    have hc := (createOutputs_success_iff (UInt32.ofNat policy.height) false transactionId 0
      resolved.state outputs result.state).mpr created
    have eta : PreparedTransaction.mk result.state resolved.previousOutputs result.fee
        result.inputTotal result.outputTotal = result := by rw [← previous]
    simpa only [prepareTransaction, hs, hi, ho, hf, hc, bind, Except.bind, pure, Except.pure]
      using congrArg Except.ok eta

end Zcash.Pools.Transparent.Offline
