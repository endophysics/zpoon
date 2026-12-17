module
import all Zcash.Pools.Transparent.Exec

public import Lean.Elab.Tactic.Omega
public import Zcash.Pools.Transparent.Exec

@[expose] public section

namespace Zcash.Pools.Transparent

open Zcash.Types
open Zcash.Accounting.Seeded (RegtestSubsidy)

def maturity100 : MaturityPolicy :=
  { coinbaseMaturity := fun _ => 100 }

/-- The executable fixed subsidy is the declared configured-regtest schedule. -/
theorem blockSubsidy_refines_rule (height : UInt32) :
    blockSubsidy height = RegtestSubsidy height := by
  rfl

/-- The selected parent has the initial subsidy and the documented first halving boundary. -/
theorem blockSubsidy_configured_regtest_boundaries :
    blockSubsidy 1 = 625000000 ∧
      blockSubsidy 286 = 625000000 ∧
        blockSubsidy 287 = 312500000 := by
  decide

def singleCoinbaseOutputPoint : OutPoint :=
  { hash := 1, index := 0 }

def singleCoinbaseTransaction : Transaction :=
  { id := 1, raw := ByteArray.empty, version := 4, branch := 0,
    lockTime := 0, expiry := 1,
    sproutCount := 0, saplingSpendCount := 0, saplingOutputCount := 0,
    orchardActionCount := 0, ironwoodActionCount := 0,
    saplingBalance := 0, orchardBalance := 0, ironwoodBalance := 0,
    inputs := [{
      point := { hash := 0, index := 0xffffffff }, script := ByteArray.empty,
      sequence := 0xffffffff, coinbaseHeight := some 1
    }],
    outputs := [{ value := 0, script := ByteArray.empty }] }

def singleCoinbasePreparation : PreparationInput :=
  { snapshot := {
      identity := { network := 2, blockHash := 0, height := 0, commitment := 0, generation := 0 },
      entries := [{ point := singleCoinbaseOutputPoint, value := none }]
    },
    block := { id := 2, parentHash := 0, time := 0, transactions := [singleCoinbaseTransaction] },
    package := 0, profileId := 0, packageId := 0, inputId := 0 }

/-- Concrete acceptance witness: height-one coinbase creation consumes an explicit
vacancy and returns its ordered creation journal under an explicitly supplied
transparent policy. -/
theorem prepareState_single_coinbase_witness :
    prepareState maturity100 singleCoinbasePreparation = .ok {
      height := 1, fees := 0, subsidy := 625000000,
      changes := [{
        point := singleCoinbaseOutputPoint, before := none,
        after := some { output := { value := 0, script := ByteArray.empty }, height := 1, coinbase := true }
      }],
      contexts := []
    } := by
  rfl

def fiveZatOutput : Output := { value := 5, script := ByteArray.empty }

def transparentSpendTransaction (id : Hash32) (point : OutPoint) : Transaction :=
  { id := id, raw := ByteArray.empty, version := 4, branch := 0,
    lockTime := 0, expiry := 0,
    sproutCount := 0, saplingSpendCount := 0, saplingOutputCount := 0,
    orchardActionCount := 0, ironwoodActionCount := 0,
    saplingBalance := 0, orchardBalance := 0, ironwoodBalance := 0,
    inputs := [{ point := point, script := ByteArray.empty, sequence := 0xffffffff, coinbaseHeight := none }],
    outputs := [fiveZatOutput] }

def orderedSpendPreparation : PreparationInput :=
  let parentPoint : OutPoint := { hash := 9, index := 0 }
  let firstCreated : OutPoint := { hash := 10, index := 0 }
  let secondCreated : OutPoint := { hash := 11, index := 0 }
  { snapshot := {
      identity := { network := 2, blockHash := 0, height := 1, commitment := 0, generation := 0 },
      entries := [
        { point := parentPoint,
          value := some { output := fiveZatOutput, height := 1, coinbase := false } },
        { point := singleCoinbaseOutputPoint, value := none },
        { point := firstCreated, value := none },
        { point := secondCreated, value := none }
      ]
    },
    block := {
      id := 3, parentHash := 0, time := 0,
      transactions := [
        { singleCoinbaseTransaction with expiry := 2, inputs := [{ point := { hash := 0, index := 0xffffffff }, script := ByteArray.empty, sequence := 0xffffffff, coinbaseHeight := some 2 }] },
        transparentSpendTransaction 10 parentPoint,
        transparentSpendTransaction 11 firstCreated
      ]
    },
    package := 0, profileId := 0, packageId := 0, inputId := 0 }

/-- Concrete ordered-execution witness: the second ordinary transaction spends
the output created by the first in the same block, yielding two exact contexts. -/
theorem prepareState_earlier_same_block_output_witness :
    (prepareState maturity100 orderedSpendPreparation).map (fun prepared => (prepared.fees, prepared.contexts)) =
      .ok (0, [
        { txIndex := 1, previousOutputs := [fiveZatOutput] },
        { txIndex := 2, previousOutputs := [fiveZatOutput] }
      ]) := by
  rfl

/-- Swapping a journal edge twice preserves every exact before/after payload. -/
theorem change_inverse_involutive (change : Change) :
    change.inverse.inverse = change := by
  cases change
  rfl

/-- Reversing an undo journal twice restores its ordered execution trace. -/
theorem reverseChanges_involutive (changes : List Change) :
    reverseChanges (reverseChanges changes) = changes := by
  induction changes with
  | nil => rfl
  | cons change changes inductionHypothesis =>
      simp [reverseChanges, List.map_map, Function.comp_def,
        change_inverse_involutive, inductionHypothesis]

/-- A single extensional row rewrite has the exact reverse rewrite. -/
theorem journalStep_reverse {before after : List ReadEntry} {change : Change} :
    JournalStep before after change → JournalStep after before change.inverse := by
  rintro ⟨initialRows, entry, suffix, beforeEq, pointEq, valueEq, afterEq⟩
  have entryEq : entry = { point := change.point, value := change.before } := by
    cases entry with
    | mk point value =>
        cases pointEq
        cases valueEq
        rfl
  refine ⟨initialRows, { point := change.point, value := change.after }, suffix, afterEq, rfl, rfl, ?_⟩
  simpa [Change.inverse, entryEq] using beforeEq

/-- Sequential journal interpretations compose without changing their intermediate rows. -/
theorem journalApplies_append {start middle finish : List ReadEntry}
    {first second : List Change} :
    JournalApplies start first middle → JournalApplies middle second finish →
      JournalApplies start (first ++ second) finish := by
  intro appliedFirst appliedSecond
  induction appliedFirst with
  | nil => simpa using appliedSecond
  | cons step remaining inductionHypothesis =>
      exact JournalApplies.cons step (inductionHypothesis appliedSecond)

/-- One executable tree-map update succeeds exactly for the independent
extensional table-step relation. -/
theorem applyJournalChange_ok_iff (table after : UtxoTable) (change : Change) :
    applyJournalChange table change = .ok after ↔ TableJournalStep table after change := by
  unfold applyJournalChange TableJournalStep
  cases found : table.get? change.point.key with
  | none =>
      constructor
      · intro accepted
        simp [found] at accepted
      · rintro ⟨entry, lookup, _, _, _⟩
        simp [found] at lookup
  | some entry =>
      by_cases matchingPoint : entry.point = change.point
      · by_cases matchingBefore : entry.value = change.before
        · constructor
          · intro accepted
            have afterEq : after =
                table.insert change.point.key { point := change.point, value := change.after } := by
              simpa [matchingPoint, matchingBefore] using accepted.symm
            exact ⟨entry, rfl, matchingPoint, matchingBefore, afterEq⟩
          · rintro ⟨other, lookup, pointEq, beforeEq, afterEq⟩
            have sameEntry : other = entry := (Option.some.inj lookup).symm
            subst other
            simpa [matchingPoint, matchingBefore] using afterEq.symm
        · constructor
          · intro accepted
            simp [matchingPoint, matchingBefore] at accepted
          · rintro ⟨other, lookup, pointEq, beforeEq, _⟩
            have sameEntry : other = entry := (Option.some.inj lookup).symm
            subst other
            exact False.elim (matchingBefore beforeEq)
      · constructor
        · intro accepted
          simp [matchingPoint] at accepted
        · rintro ⟨other, lookup, pointEq, _, _⟩
          have sameEntry : other = entry := (Option.some.inj lookup).symm
          subst other
          exact False.elim (matchingPoint pointEq)

/-- Lookup equivalence is the representation-independent equality used by
persistent undo: rebalancing need not preserve a tree's constructor shape. -/
theorem tableLookupEquivalent_refl (table : UtxoTable) :
    TableLookupEquivalent table table := by
  intro key
  rfl

theorem tableLookupEquivalent_trans {first second third : UtxoTable} :
    TableLookupEquivalent first second → TableLookupEquivalent second third →
      TableLookupEquivalent first third := by
  intro firstSecond secondThird key
  exact (firstSecond key).trans (secondThird key)

/-- Reversing a real table update works from any tree with the same observable
rows, and recovers the prior table extensionally. -/
theorem applyJournalChange_inverse_of_equivalent
    {before middle current : UtxoTable} {change : Change}
    (forward : applyJournalChange before change = .ok middle)
    (equivalent : TableLookupEquivalent current middle) :
    ∃ restored, applyJournalChange current change.inverse = .ok restored ∧
      TableLookupEquivalent restored before := by
  rcases (applyJournalChange_ok_iff before middle change).mp forward with
    ⟨entry, lookup, pointEq, valueEq, middleEq⟩
  have entryEq : entry = { point := change.point, value := change.before } := by
    cases entry with
    | mk point value =>
        cases pointEq
        cases valueEq
        rfl
  have middleLookup :
      middle.get? change.point.key =
        some { point := change.point, value := change.after } := by
    rw [middleEq]
    simp [Std.TreeMap.get?_eq_getElem?]
  have currentLookup :
      current.get? change.point.key =
        some { point := change.point, value := change.after } :=
    (equivalent change.point.key).trans middleLookup
  refine ⟨current.insert change.point.key
      { point := change.point, value := change.before }, ?_, ?_⟩
  · unfold applyJournalChange Change.inverse
    rw [currentLookup]
    simp
  · intro key
    by_cases same : change.point.key = key
    · subst key
      simpa [entryEq] using lookup.symm
    · have different : compare change.point.key key ≠ .eq := by
        intro equal
        apply same
        exact Nat.compare_eq_eq.mp equal
      calc
        (current.insert change.point.key
            { point := change.point, value := change.before }).get? key =
            current.get? key := by
              simp [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, different]
        _ = middle.get? key := equivalent key
        _ = (before.insert change.point.key
            { point := change.point, value := change.after }).get? key := by
              rw [middleEq]
        _ = before.get? key := by
              simp [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, different]

private theorem applyJournalTable_nil (table : UtxoTable) :
    applyJournalTable table [] = .ok table := by
  rfl

private theorem applyJournalTable_cons (table : UtxoTable) (change : Change)
    (changes : List Change) :
    applyJournalTable table (change :: changes) =
      (do
        let next ← applyJournalChange table change
        applyJournalTable next changes) := by
  rfl

/-- Successful executable journal applications compose in execution order. -/
theorem applyJournalTable_success_append
    {start middle finish : UtxoTable} {first second : List Change} :
    applyJournalTable start first = .ok middle →
      applyJournalTable middle second = .ok finish →
        applyJournalTable start (first ++ second) = .ok finish := by
  intro appliedFirst appliedSecond
  induction first generalizing start middle with
  | nil =>
      rw [applyJournalTable_nil] at appliedFirst
      have same : middle = start := (Except.ok.inj appliedFirst).symm
      subst middle
      exact appliedSecond
  | cons change first inductionHypothesis =>
      change applyJournalTable start (change :: (first ++ second)) = .ok finish
      rw [applyJournalTable_cons] at appliedFirst ⊢
      cases stepped : applyJournalChange start change with
      | error error =>
          rw [stepped] at appliedFirst
          change (Except.error error : Except KernelError UtxoTable) = .ok middle at appliedFirst
          cases appliedFirst
      | ok next =>
          rw [stepped] at appliedFirst
          change applyJournalTable next first = .ok middle at appliedFirst
          have joined := inductionHypothesis appliedFirst appliedSecond
          change applyJournalTable next (first ++ second) = .ok finish
          exact joined

/-- Applying an actual journal and then its actual inverse recovers every
observable footprint row.  The final persistent tree may be rebalanced, hence
the deliberately extensional conclusion. -/
theorem applyJournalTable_reverse_restores
    {before after : UtxoTable} {changes : List Change}
    (forward : applyJournalTable before changes = .ok after) :
    ∃ restored, applyJournalTable after (reverseChanges changes) = .ok restored ∧
      TableLookupEquivalent restored before := by
  induction changes generalizing before after with
  | nil =>
      rw [applyJournalTable_nil] at forward
      have same : after = before := (Except.ok.inj forward).symm
      subst after
      exact ⟨before, applyJournalTable_nil before, tableLookupEquivalent_refl before⟩
  | cons change changes inductionHypothesis =>
      rw [applyJournalTable_cons] at forward
      cases stepped : applyJournalChange before change with
      | error error =>
          rw [stepped] at forward
          change (Except.error error : Except KernelError UtxoTable) = .ok after at forward
          cases forward
      | ok middle =>
          rw [stepped] at forward
          change applyJournalTable middle changes = .ok after at forward
          rcases inductionHypothesis forward with
            ⟨undoTail, undoneTail, tailEquivalent⟩
          rcases applyJournalChange_inverse_of_equivalent stepped tailEquivalent with
            ⟨restored, undoneHead, restoredEquivalent⟩
          refine ⟨restored, ?_, restoredEquivalent⟩
          have undoneHeadTable :
              applyJournalTable undoTail [change.inverse] = .ok restored := by
            rw [applyJournalTable_cons, undoneHead]
            change applyJournalTable restored [] = .ok restored
            exact applyJournalTable_nil restored
          have joined : applyJournalTable after
              (reverseChanges changes ++ [change.inverse]) = .ok restored :=
            applyJournalTable_success_append undoneTail undoneHeadTable
          simpa [reverseChanges, List.reverse_cons, List.map_append] using joined

/-- Successful ordered map application refines the independent persistent-table trace. -/
theorem applyJournalTable_success_refines (table after : UtxoTable) (changes : List Change) :
    applyJournalTable table changes = .ok after → TableJournalApplies table changes after := by
  induction changes generalizing table after with
  | nil =>
      intro accepted
      rw [applyJournalTable_nil] at accepted
      have same : after = table := (Except.ok.inj accepted).symm
      subst after
      exact TableJournalApplies.nil table
  | cons change changes inductionHypothesis =>
      intro accepted
      rw [applyJournalTable_cons] at accepted
      cases first : applyJournalChange table change with
      | error error =>
          rw [first] at accepted
          change (Except.error error : Except KernelError UtxoTable) = .ok after at accepted
          cases accepted
      | ok middle =>
          rw [first] at accepted
          change applyJournalTable middle changes = .ok after at accepted
          have firstStep : TableJournalStep table middle change :=
            (applyJournalChange_ok_iff table middle change).mp first
          exact TableJournalApplies.cons firstStep (inductionHypothesis middle after accepted)

/-- Every independently interpreted ordered journal has its explicit inverse. -/
theorem journalApplies_reverse {before after : List ReadEntry} {changes : List Change} :
    JournalApplies before changes after →
      JournalApplies after (reverseChanges changes) before := by
  intro applied
  induction applied with
  | nil => simpa [reverseChanges] using (JournalApplies.nil _)
  | cons step remaining inductionHypothesis =>
      have reversedRemaining := inductionHypothesis
      have reversedStep : JournalApplies _ [_] _ :=
        JournalApplies.cons (journalStep_reverse step) (JournalApplies.nil _)
      have joined := journalApplies_append reversedRemaining reversedStep
      simpa [reverseChanges, List.reverse_cons, List.map_append] using joined

/-- The state-returning journal operation preserves its persistent input map on rejection. -/
theorem attemptApplyJournal_rejection_nonmutation (table : UtxoTable) (changes : List Change)
    (error : KernelError) :
    (attemptApplyJournal table changes).2 = .error error →
      (attemptApplyJournal table changes).1 = table := by
  unfold attemptApplyJournal
  split <;> simp

/-- The executable nonnegative amount gate has the independent amount-range meaning. -/
theorem checkedNonnegative_ok_iff (value result : Int) :
    checkedNonnegative value = .ok result ↔
      Zcash.Accounting.ValidAmount false value ∧ result = value := by
  unfold checkedNonnegative
  by_cases valid : Zcash.Accounting.ValidAmount false value
  · constructor
    · intro accepted
      rw [if_pos valid] at accepted
      have same : value = result := Except.ok.inj accepted
      exact ⟨valid, same.symm⟩
    · rintro ⟨_, rfl⟩
      rw [if_pos valid]
  · constructor
    · intro accepted
      rw [if_neg valid] at accepted
      cases accepted
    · rintro ⟨hasValid, _⟩
      exact False.elim (valid hasValid)

/-- A successful empty prefix is exactly the independently specified initial total. -/
theorem checkedOutputPrefix_empty_iff (accumulator total : Int) :
    checkedOutputPrefix accumulator [] = .ok total ↔
      Zcash.Accounting.ValidAmount false accumulator ∧ total = accumulator := by
  constructor
  · intro accepted
    rw [checkedOutputPrefix] at accepted
    cases checked : checkedNonnegative accumulator with
    | error error =>
        rw [checked] at accepted
        change (Except.error error : Except KernelError Int) = .ok total at accepted
        cases accepted
    | ok result =>
        rw [checked] at accepted
        obtain ⟨valid, same⟩ :=
          (checkedNonnegative_ok_iff accumulator result).mp checked
        change (Except.ok result : Except KernelError Int) = .ok total at accepted
        have resultTotal : result = total := Except.ok.inj accepted
        exact ⟨valid, resultTotal.symm.trans same⟩
  · rintro ⟨valid, totalSame⟩
    subst total
    have checked : checkedNonnegative accumulator = .ok accumulator :=
      (checkedNonnegative_ok_iff accumulator accumulator).mpr ⟨valid, rfl⟩
    rw [checkedOutputPrefix, checked] <;> rfl

/-- Every successful executable output fold witnesses every independently stated
nonnegative prefix check, not merely its final sum. -/
theorem checkedOutputPrefix_sound (accumulator total : Int) (outputs : List Output)
    (accepted : checkedOutputPrefix accumulator outputs = .ok total) :
    OutputPrefixTotal accumulator outputs total := by
  induction outputs generalizing accumulator total with
  | nil =>
      exact (checkedOutputPrefix_empty_iff accumulator total).mp accepted
  | cons output remaining inductionHypothesis =>
      rw [checkedOutputPrefix] at accepted
      cases accumulatorResult : checkedNonnegative accumulator with
      | error error =>
          rw [accumulatorResult] at accepted
          change (Except.error error : Except KernelError Int) = .ok total at accepted
          cases accepted
      | ok checkedAccumulator =>
          rw [accumulatorResult] at accepted
          change
            (do
              let value ← checkedNonnegative output.value
              let next ← checkedNonnegative (checkedAccumulator + value)
              checkedOutputPrefix next remaining) = .ok total at accepted
          obtain ⟨accumulatorValid, accumulatorSame⟩ :=
            (checkedNonnegative_ok_iff accumulator checkedAccumulator).mp accumulatorResult
          cases outputResult : checkedNonnegative output.value with
          | error error =>
              rw [outputResult] at accepted
              change (Except.error error : Except KernelError Int) = .ok total at accepted
              cases accepted
          | ok checkedValue =>
              rw [outputResult] at accepted
              change
                (do
                  let next ← checkedNonnegative (checkedAccumulator + checkedValue)
                  checkedOutputPrefix next remaining) = .ok total at accepted
              obtain ⟨valueValid, valueSame⟩ :=
                (checkedNonnegative_ok_iff output.value checkedValue).mp outputResult
              cases sumResult : checkedNonnegative (checkedAccumulator + checkedValue) with
              | error error =>
                  rw [sumResult] at accepted
                  change (Except.error error : Except KernelError Int) = .ok total at accepted
                  cases accepted
              | ok next =>
                  rw [sumResult] at accepted
                  obtain ⟨nextValid, nextSame⟩ :=
                    (checkedNonnegative_ok_iff (checkedAccumulator + checkedValue) next).mp sumResult
                  change checkedOutputPrefix next remaining = .ok total at accepted
                  have laterStages : OutputPrefixTotal next remaining total :=
                    inductionHypothesis next total accepted
                  have sumValid : Zcash.Accounting.ValidAmount false (accumulator + output.value) := by
                    simpa [accumulatorSame, valueSame] using nextValid
                  have tailStages : OutputPrefixTotal (accumulator + output.value) remaining total := by
                    simpa [accumulatorSame, valueSame, nextSame] using laterStages
                  exact ⟨accumulatorValid, valueValid, sumValid, tailStages⟩

/-- The public total helper starts with the verified zero prefix. -/
theorem checkedOutputTotal_empty : checkedOutputTotal [] = .ok 0 := by
  unfold checkedOutputTotal
  exact (checkedOutputPrefix_empty_iff 0 0).mpr ⟨by decide, rfl⟩

/-- The public preparation boundary exposes the certificate produced by its
single kernel execution, without rerunning validation. -/
theorem prepareState_success_envelope (policy : MaturityPolicy) (input : PreparationInput)
    (prepared : StatePrepared) :
    prepareState policy input = .ok prepared → PreparationEnvelope policy input prepared :=
  prepareState_success_envelope_core policy input prepared

/-- Every actual accepted preparation carries a bounded nonnegative gross-fee value. -/
theorem prepareState_success_fee_range (policy : MaturityPolicy) (input : PreparationInput)
    (prepared : StatePrepared) (accepted : prepareState policy input = .ok prepared) :
    0 ≤ prepared.fees ∧ prepared.fees ≤ Zcash.Accounting.maxMoney := by
  have enveloped := prepareState_success_envelope policy input prepared accepted
  have consistent : StatePreparedConsistent input prepared :=
    enveloped.2.2.2.2
  exact ⟨consistent.2.2.2.1, consistent.2.2.2.2.2⟩

/-- Actual preparation fixes the candidate height and sourced subsidy from its parent. -/
theorem prepareState_success_context_consistency (policy : MaturityPolicy)
    (input : PreparationInput) (prepared : StatePrepared)
    (accepted : prepareState policy input = .ok prepared) :
    prepared.height.toNat = input.snapshot.identity.height.toNat + 1 ∧
      prepared.subsidy = RegtestSubsidy prepared.height := by
  have enveloped := prepareState_success_envelope policy input prepared accepted
  have consistent : StatePreparedConsistent input prepared :=
    enveloped.2.2.2.2
  exact ⟨consistent.1, consistent.2.2.1⟩

/-- Actual preparation produces one ordered context vector for every ordinary
transaction and every one of its transparent inputs. -/
theorem prepareState_success_contexts_complete (policy : MaturityPolicy)
    (input : PreparationInput) (prepared : StatePrepared)
    (accepted : prepareState policy input = .ok prepared) :
    PreparedContextsComplete input.block prepared.contexts := by
  exact (prepareState_success_envelope policy input prepared accepted).2.2.2.1

/-- Completeness records exactly one context vector for each ordinary
transaction, with no hidden omission or extra context. -/
theorem contextsCompleteFrom_length (start : Nat) (transactions : List Transaction)
    (contexts : List SpendContext) :
    ContextsCompleteFrom start transactions contexts →
      contexts.length = transactions.length := by
  intro complete
  induction transactions generalizing start contexts with
  | nil =>
      cases contexts <;> simp [ContextsCompleteFrom] at complete ⊢
  | cons transaction transactions inductionHypothesis =>
      cases contexts with
      | nil =>
          simp [ContextsCompleteFrom] at complete
      | cons context contexts =>
          simp only [ContextsCompleteFrom] at complete
          have remaining :=
            inductionHypothesis (start := start + 1) (contexts := contexts) complete.2.2.2
          simpa [remaining]

/-- Every ordinary input vector has its ordered `SpendContext`; its previous
output list has the same cardinality as the transaction's input list. -/
theorem contextsCompleteFrom_context_at
    {start : Nat} {transactions : List Transaction} {contexts : List SpendContext}
    (complete : ContextsCompleteFrom start transactions contexts)
    {offset : Nat} {transaction : Transaction}
    (located : transactions[offset]? = some transaction) :
    ∃ context, contexts[offset]? = some context ∧
      context.txIndex = UInt32.ofNat (start + offset) ∧
        context.previousOutputs.length = transaction.inputs.length := by
  induction transactions generalizing start contexts offset with
  | nil =>
      simp at located
  | cons head tail inductionHypothesis =>
      cases contexts with
      | nil =>
          simp [ContextsCompleteFrom] at complete
      | cons context contexts =>
          simp only [ContextsCompleteFrom] at complete
          cases offset with
          | zero =>
              have same : transaction = head := by
                simpa using located.symm
              subst transaction
              exact ⟨context, by simp, by simpa using complete.2.1,
                by simpa using complete.2.2.1⟩
          | succ offset =>
              have inTail : tail[offset]? = some transaction := by
                simpa using located
              rcases inductionHypothesis
                  (start := start + 1) (contexts := contexts) complete.2.2.2 inTail with
                ⟨laterContext, laterAt, laterIndex, laterArity⟩
              refine ⟨laterContext, by simpa using laterAt, ?_, laterArity⟩
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using laterIndex

/-- Project the actual preparation guarantee to any normal transaction position. -/
theorem prepareState_success_context_at (policy : MaturityPolicy)
    (input : PreparationInput) (prepared : StatePrepared)
    (accepted : prepareState policy input = .ok prepared)
    {coinbase : Transaction} {ordinary : List Transaction}
    (layout : input.block.transactions = coinbase :: ordinary)
    {offset : Nat} {transaction : Transaction}
    (located : ordinary[offset]? = some transaction) :
    ∃ context, prepared.contexts[offset]? = some context ∧
      context.txIndex = UInt32.ofNat (1 + offset) ∧
        context.previousOutputs.length = transaction.inputs.length := by
  have covered := prepareState_success_contexts_complete policy input prepared accepted
  have complete : ContextsCompleteFrom 1 ordinary prepared.contexts := by
    simpa [PreparedContextsComplete, layout] using covered
  exact contextsCompleteFrom_context_at complete located

/-- Hence every concrete ordinary input position has an actual previous output
in the corresponding prepared context. -/
theorem prepareState_success_previous_output_at (policy : MaturityPolicy)
    (input : PreparationInput) (prepared : StatePrepared)
    (accepted : prepareState policy input = .ok prepared)
    {coinbase : Transaction} {ordinary : List Transaction}
    (layout : input.block.transactions = coinbase :: ordinary)
    {transactionOffset inputOffset : Nat} {transaction : Transaction} {transactionInput : TxInput}
    (transactionAt : ordinary[transactionOffset]? = some transaction)
    (inputAt : transaction.inputs[inputOffset]? = some transactionInput) :
    ∃ context output, prepared.contexts[transactionOffset]? = some context ∧
      context.previousOutputs[inputOffset]? = some output := by
  rcases prepareState_success_context_at policy input prepared accepted layout transactionAt with
    ⟨context, contextAt, _, arity⟩
  obtain ⟨inputBound, _⟩ := List.getElem?_eq_some_iff.mp inputAt
  have outputBound : inputOffset < context.previousOutputs.length := by
    rw [arity]
    exact inputBound
  refine ⟨context, context.previousOutputs[inputOffset]'outputBound, contextAt, ?_⟩
  simp

/-- A mature Regtest coinbase spend remains valid with transparent outputs under
the supplied baseline maturity policy. -/
theorem baselinePolicy_allows_unshielded_mature_coinbase :
    checkCoinbaseSpend maturity100 2 100
      { output := { value := 0, script := ByteArray.empty }, height := 0, coinbase := true }
      true = .ok () := by
  rfl

/-- Public-network helpers retain Zebra's unshielded coinbase-spend rejection. -/
theorem public_network_rejects_unshielded_mature_coinbase :
    checkCoinbaseSpend maturity100 0 100
      { output := { value := 0, script := ByteArray.empty }, height := 0, coinbase := true }
      true = .error .unshieldedCoinbase := by
  rfl

/-- Near `Height::MAX`, source maturity addition is outside Zebra's helper
domain and is classified as unsupported rather than as an ordinary rejection. -/
theorem coinbase_spend_overflow_domain_control :
    checkCoinbaseSpend maturity100 2 100
      { output := { value := 0, script := ByteArray.empty },
        height := UInt32.ofNat maxHeight, coinbase := true }
      false = .error .unsupported := by
  rfl

end Zcash.Pools.Transparent
