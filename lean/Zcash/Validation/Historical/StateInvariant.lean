module

public import Zcash.Validation.Historical.StateInvariantSpec
public import Zcash.Validation.Historical.OrchardEffects
public import Zcash.Validation.Historical.Proofs
public import Zcash.Accounting.Historical.Proofs
public import Zcash.Header.Historical.Proofs

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Primitives.Historical
open Zcash.Header.Historical (historicalHeaderCapacity retainHeaders retainHeaders_size_eq)
attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError


private theorem outPoint_compare :
    (compare : OutPoint → OutPoint → Ordering) = compareLex
      (compareOn fun point : OutPoint => point.hash)
      (compareOn fun point : OutPoint => point.index) := rfl

private def AllUtxos (table : UtxoTable) (predicate : OutPoint → Utxo → Prop) : Prop :=
  ∀ key utxo, table[key]? = some utxo → predicate key utxo

private theorem allUtxos_empty (predicate : OutPoint → Utxo → Prop) :
    AllUtxos ∅ predicate := by
  intro key utxo found
  simp at found

private theorem allUtxos_insert {predicate : OutPoint → Utxo → Prop} {table : UtxoTable}
    {point : OutPoint} {entry : Utxo} (before : AllUtxos table predicate)
    (inserted : predicate point entry) : AllUtxos (table.insert point entry) predicate := by
  intro key utxo found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · rename_i equal
    obtain rfl := Std.LawfulEqCmp.eq_of_compare equal
    cases found
    exact inserted
  · exact before key utxo found

private theorem allUtxos_erase {predicate : OutPoint → Utxo → Prop} {table : UtxoTable}
    (point : OutPoint) (before : AllUtxos table predicate) : AllUtxos (table.erase point) predicate := by
  intro key utxo found
  rw [Std.TreeMap.getElem?_erase] at found
  split at found
  · contradiction
  · exact before key utxo found

theorem sourceUtxoIndex_empty : SourceUtxoIndex (∅ : UtxoTable) :=
  allUtxos_empty (fun key entry => entry.point = key)

theorem sourceUtxoIndex_insert (table : UtxoTable) (point : OutPoint) (entry : Utxo)
    (before : SourceUtxoIndex table) (same : entry.point = point) :
    SourceUtxoIndex (table.insert point entry) :=
  allUtxos_insert (predicate := fun key utxo => utxo.point = key) before same

theorem sourceUtxoIndex_erase (table : UtxoTable) (point : OutPoint)
    (before : SourceUtxoIndex table) : SourceUtxoIndex (table.erase point) :=
  allUtxos_erase (predicate := fun key entry => entry.point = key) point before

private theorem addOutputs_preserves_property (transaction : Transaction) (height : Nat) (coinbase : Bool)
    (predicate : OutPoint → Utxo → Prop) (outputs : List Output)
    (admissible : ∀ (index : UInt32) (output : Output), output ∈ outputs →
      predicate { hash := transaction.hash, index }
        { point := { hash := transaction.hash, index }, output, originHeight := height, coinbase,
          originVersion := transaction.version })
    (index : Nat) (table : UtxoTable) (amount : Int) (bound : index + outputs.length ≤ UInt32.size)
    (before : AllUtxos table predicate) :
    AllUtxos (addOutputs transaction height coinbase index table amount outputs bound).1 predicate := by
  induction outputs generalizing index table amount with
  | nil => exact before
  | cons output outputs tail =>
      simp only [addOutputs]
      apply tail
      · intro nextIndex nextOutput member
        exact admissible nextIndex nextOutput (List.mem_cons_of_mem _ member)
      · split
        · exact before
        · exact allUtxos_insert before (admissible (UInt32.ofNatLT index (by simp only [List.length_cons] at bound; omega)) output (by simp))

theorem addOutputs_preserves_sourceUtxoIndex (transaction : Transaction) (height : Nat) (coinbase : Bool)
    (index : Nat) (table : UtxoTable) (amount : Int) (outputs : List Output)
    (bound : index + outputs.length ≤ UInt32.size) (before : SourceUtxoIndex table) :
    SourceUtxoIndex (addOutputs transaction height coinbase index table amount outputs bound).1 :=
  addOutputs_preserves_property transaction height coinbase (fun key entry => entry.point = key)
    outputs (fun _ _ _ => rfl) index table amount bound before

theorem addOutputs_preserves_storedMoney (consensus : Consensus) (transaction : Transaction)
    (height : Nat) (coinbase : Bool) (index : Nat) (table : UtxoTable) (amount : Int)
    (outputs : List Output) (bound : index + outputs.length ≤ UInt32.size)
    (before : SourceStoredMoney consensus table)
    (admissible : ∀ output ∈ outputs, SourceMoney consensus output.value) :
    SourceStoredMoney consensus (addOutputs transaction height coinbase index table amount outputs bound).1 :=
  addOutputs_preserves_property transaction height coinbase (fun _ entry => SourceMoney consensus entry.output.value)
    outputs (fun _ output member => admissible output member) index table amount bound before


private theorem checkedAdd_matches_source (consensus : Consensus) (left right : Int) :
    checkedAdd consensus left right = sourceCheckedAdd consensus left right := by
  simp [sourceCheckedAdd, checkedAdd, moneyRange, Bool.and_assoc]

theorem spendInputs_success_resolved (consensus : Consensus) (height : Nat) (transaction : Transaction)
    (table after : UtxoTable) (inputs : List TxInput) (previous : List Output) (total : Int) (spentCoinbase : Bool)
    (before : SourceUtxoIndex table)
    (success : spendInputs consensus height transaction table inputs = .ok (after, previous, total, spentCoinbase)) :
    SourceResolvedInputs consensus height table inputs after previous total spentCoinbase := by
  induction inputs generalizing table after previous total spentCoinbase with
  | nil =>
      simp only [spendInputs, Except.ok.injEq, Prod.mk.injEq] at success
      rcases success with ⟨rfl, rfl, rfl, rfl⟩
      exact .empty table
  | cons input inputs tail =>
      let point : OutPoint := input.point
      cases found : table[input.point]? with
      | none => simp [spendInputs, found] at success
      | some utxo =>
          simp only [spendInputs, found, bind, Except.bind, pure, Except.pure] at success
          split at success
          · contradiction
          · rename_i mature
            cases rest : spendInputs consensus height transaction (table.erase point) inputs with
            | error reason => simp [point] at rest; simp [rest] at success
            | ok result =>
                rcases result with ⟨later, outputs, amount, flag⟩
                change spendInputs consensus height transaction
                  (table.erase input.point) inputs =
                    .ok (later, outputs, amount, flag) at rest
                cases sum : checkedAdd consensus utxo.output.value amount with
                | none => simp [rest, sum] at success
                | some checked =>
                    simp only [rest, sum, Except.ok.injEq, Prod.mk.injEq] at success
                    rcases success with ⟨rfl, rfl, rfl, rfl⟩
                    refine .spend ⟨found, before _ utxo found⟩ ?_
                      (tail _ _ _ _ _ (sourceUtxoIndex_erase table point before) rest) ?_
                    · cases status : utxo.coinbase with
                      | false => exact Or.inl status
                      | true => exact Or.inr (by simpa [status] using mature)
                    · simpa only [checkedAdd_matches_source] using sum

private theorem SourceResolvedInputs.preserves_property {consensus : Consensus} {height : Nat}
    {table after : UtxoTable} {inputs : List TxInput} {outputs : List Output} {total : Int} {coinbase : Bool}
    {predicate : OutPoint → Utxo → Prop}
    (resolved : SourceResolvedInputs consensus height table inputs after outputs total coinbase)
    (before : AllUtxos table predicate) : AllUtxos after predicate := by
  induction resolved with
  | empty => exact before
  | spend _ _ _ _ tail => exact tail (allUtxos_erase _ before)

theorem spendInputs_preserves_sourceUtxoIndex (consensus : Consensus) (height : Nat) (transaction : Transaction)
    (table after : UtxoTable) (inputs : List TxInput) (previous : List Output) (total : Int) (coinbase : Bool)
    (before : SourceUtxoIndex table)
    (success : spendInputs consensus height transaction table inputs = .ok (after, previous, total, coinbase)) :
    SourceUtxoIndex after :=
  (spendInputs_success_resolved consensus height transaction table after inputs previous total coinbase before success)
    |>.preserves_property (predicate := fun key entry => entry.point = key) before



private theorem spendable_iff (output : Output) :
    unspendableOutput output = false ↔ SourceSpendable output := by
  cases leading : output.scriptPubKey.data[0]? <;>
    simp [unspendableOutput, SourceSpendable, leading, Nat.not_lt]

theorem addOutputs_source_insertion (transaction : Transaction) (height : Nat) (coinbase : Bool)
    (index : Nat) (table : UtxoTable) (amount : Int) (outputs : List Output)
    (bound : index + outputs.length ≤ UInt32.size) :
    SourceOutputInsertion transaction height coinbase index table amount outputs
      (addOutputs transaction height coinbase index table amount outputs bound).1
      (addOutputs transaction height coinbase index table amount outputs bound).2 := by
  induction outputs generalizing index table amount with
  | nil => exact .empty index table amount
  | cons output outputs tail =>
      simp only [List.length_cons] at bound
      have indexBound : index < UInt32.size := by omega
      have tailBound : index + 1 + outputs.length ≤ UInt32.size := by omega
      cases check : unspendableOutput output with
      | false =>
          simpa only [addOutputs, check, Bool.false_eq_true, ite_false] using
            (SourceOutputInsertion.insert indexBound ((spendable_iff output).mp check)
              (tail (index + 1) _ (amount + output.value) tailBound))
      | true =>
          have omitted : ¬SourceSpendable output := by
            intro spendable
            have notCheck := (spendable_iff output).mpr spendable
            simp [check] at notCheck
          simpa only [addOutputs, check, ite_true] using
            SourceOutputInsertion.skip omitted (tail (index + 1) table (amount + output.value) tailBound)


private theorem freshNullifier_iff (table : HashSet) (key : Hash32) :
    freshNullifier table key = true ↔ table[key]? = none := by
  cases found : table[key]? <;> simp [freshNullifier, found]

theorem addSproutNullifiers_source (before after : HashSet) (splits : List Zcash.Pools.Sprout.JoinSplit)
    (success : addSproutNullifiers RejectReason.duplicateNullifier before splits = .ok after) :
    SourceFreshEntries before (splits.flatMap fun split => [split.nullifiers.1, split.nullifiers.2]) after := by
  induction splits generalizing before with
  | nil =>
      simp only [addSproutNullifiers, Except.ok.injEq] at success
      subst after
      exact .empty before
  | cons joinSplit splits tail =>
      cases first : freshNullifier before joinSplit.nullifiers.1 with
      | false => simp [addSproutNullifiers, first, bind, Except.bind] at success
      | true =>
          let middle := before.insert joinSplit.nullifiers.1 joinSplit.nullifiers.1
          cases second : freshNullifier middle joinSplit.nullifiers.2 with
          | false =>
              change freshNullifier (before.insert joinSplit.nullifiers.1 joinSplit.nullifiers.1)
                joinSplit.nullifiers.2 = false at second
              simp [addSproutNullifiers, first, second] at success
          | true =>
              have rest : addSproutNullifiers RejectReason.duplicateNullifier (middle.insert joinSplit.nullifiers.2 joinSplit.nullifiers.2)
                  splits = .ok after := by
                change freshNullifier (before.insert joinSplit.nullifiers.1 joinSplit.nullifiers.1)
                  joinSplit.nullifiers.2 = true at second
                simpa [addSproutNullifiers, first, second] using success
              exact .add ((freshNullifier_iff _ _).mp first)
                (.add ((freshNullifier_iff _ _).mp second) (tail _ rest))

theorem addSaplingNullifiers_source (before after : HashSet) (spends : List Zcash.Pools.Sapling.Spend)
    (success : addSaplingNullifiers RejectReason.duplicateNullifier before spends = .ok after) :
    SourceFreshEntries before (spends.map Zcash.Pools.Sapling.Spend.nullifier) after := by
  induction spends generalizing before with
  | nil =>
      simp only [addSaplingNullifiers, Except.ok.injEq] at success
      subst after
      exact .empty before
  | cons spend spends tail =>
      cases fresh : freshNullifier before spend.nullifier with
      | false => simp [addSaplingNullifiers, fresh, bind, Except.bind] at success
      | true =>
          have rest : addSaplingNullifiers RejectReason.duplicateNullifier (before.insert spend.nullifier spend.nullifier) spends = .ok after := by
            simpa [addSaplingNullifiers, fresh, bind, Except.bind] using success
          exact .add ((freshNullifier_iff _ _).mp fresh) (tail _ rest)

private theorem absent_of_contains_false (set : HashSet) (key : Hash32)
    (absent : set.contains key = false) : set[key]? = none := by
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at absent
  cases found : set[key]? with
  | none => rfl
  | some value => simp [found] at absent

private def addOrchardAction (set : HashSet) (action : Zcash.Pools.Orchard.Historical.Action) :
    Except RejectReason HashSet :=
  if set.contains action.nullifier then Except.error .duplicateNullifier
  else Except.ok (set.insert action.nullifier action.nullifier)

private theorem addOrchardActions_source (before after : HashSet)
    (actions : List Zcash.Pools.Orchard.Historical.Action)
    (success : actions.foldlM addOrchardAction before = Except.ok after) :
    SourceFreshEntries before
      (actions.map Zcash.Pools.Orchard.Historical.Action.nullifier) after := by
  induction actions generalizing before with
  | nil =>
      have same : before = after := by
        simpa [addOrchardAction] using success
      subst after
      exact .empty before
  | cons action actions tail =>
      cases fresh : before.contains action.nullifier with
      | true =>
          simp [List.foldlM, addOrchardAction, fresh] at success
      | false =>
          have rest : actions.foldlM addOrchardAction
              (before.insert action.nullifier action.nullifier) = Except.ok after := by
            simpa [List.foldlM, addOrchardAction, fresh, bind, Except.bind] using success
          exact .add (absent_of_contains_false _ _ fresh) (tail _ rest)

theorem addOrchardNullifiers_source (before after : HashSet)
    (bundle : Option Zcash.Pools.Orchard.Historical.Bundle)
    (success : addOrchardNullifiers before bundle = .ok after) :
    SourceFreshEntries before (SourceOrchardNullifiers bundle) after := by
  cases bundle with
  | none =>
      simp only [addOrchardNullifiers, Except.ok.injEq] at success
      subst after
      exact .empty before
  | some bundle =>
      simpa [SourceOrchardNullifiers, addOrchardNullifiers, addOrchardAction] using
        addOrchardActions_source before after bundle.actions success

private theorem except_bind_success {ε α β : Type} (action : Except ε α)
    (next : α → Except ε β) (result : β) :
    (action >>= next) = .ok result ↔ ∃ value, action = .ok value ∧ next value = .ok result := by
  cases action <;> simp [bind, Except.bind]

private theorem except_mapError_success {ε δ α : Type} (action : Except ε α)
    (translate : ε → δ) (result : α) :
    action.mapError translate = .ok result ↔ action = .ok result := by
  cases action <;> simp [Except.mapError]

private theorem except_pure_success {ε α : Type} (value result : α) :
    (pure value : Except ε α) = .ok result ↔ value = result := by simp

private theorem require_success {ε : Type} (condition : Bool) (reason : ε) :
    require condition reason = .ok () ↔ condition = true := by
  cases condition <;> simp [require]

private theorem require_bind_success {ε α : Type} (condition : Bool) (reason : ε)
    (next : Except ε α) (result : α) :
    (require condition reason >>= fun _ => next) = .ok result ↔ condition = true ∧ next = .ok result := by
  cases condition <;> simp [require, bind, Except.bind]

private theorem exists_unit (predicate : Unit → Prop) :
    (∃ value, predicate value) ↔ predicate () :=
  ⟨fun ⟨⟨⟩, proof⟩ => proof, fun proof => ⟨(), proof⟩⟩

private theorem moneyRange_iff (consensus : Consensus) (value : Int) :
    moneyRange consensus value = true ↔ SourceMoney consensus value := by
  simp [moneyRange, SourceMoney]

private theorem sumMoney_matches_source (consensus : Consensus) (values : List Int) :
    sumMoney consensus values = sourceSumMoney consensus values := by
  induction values with
  | nil => rfl
  | cons value values tail => simp [sumMoney, sourceSumMoney, tail, checkedAdd_matches_source]

private theorem valueOut_matches_source (consensus : Consensus) (transaction : Transaction) :
    transactionValueOut consensus transaction = sourceValueOut consensus transaction := by
  simp [transactionValueOut, outputValue, sourceValueOut, sumMoney_matches_source, checkedAdd_matches_source] <;> rfl

private theorem shieldedIn_matches_source (consensus : Consensus) (transaction : Transaction) :
    transactionShieldedIn consensus transaction = sourceShieldedIn consensus transaction := by
  simp [transactionShieldedIn, sourceShieldedIn, sumMoney_matches_source, checkedAdd_matches_source] <;> rfl

private theorem transactionChecks_output_money (consensus : Consensus) (era : Era) (height time : Nat)
    (transaction : Transaction) (checks : transactionChecks consensus (policy consensus height era) height time transaction = .ok ()) :
    ∀ output ∈ transaction.outputs, SourceMoney consensus output.value := by
  simp only [transactionChecks, orchardCrossAddressCheck, require_bind_success, require_success] at checks
  exact fun output member => (moneyRange_iff _ _).mp ((List.all_eq_true.mp checks.2.2.2.2.2.2.1) output member)


private theorem sproutDelta_matches_sum (splits : List Zcash.Pools.Sprout.JoinSplit) :
    sproutDelta splits = (splits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum - (splits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum := by
  have go (splits : List Zcash.Pools.Sprout.JoinSplit) (start : Int) :
      splits.foldl (fun total split => total + split.vpubOld - split.vpubNew) start =
        start + (splits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum - (splits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum := by
    induction splits generalizing start with
    | nil => simp
    | cons split splits tail =>
        simp only [List.foldl_cons, tail, List.map_cons, List.sum_cons]
        omega
  simpa [sproutDelta] using go splits 0

private theorem blockPoolPrefixInRange_source (profile : Profile) (height : Nat) (fold : Fold)
    (accepted : blockPoolPrefixInRange profile height fold.transparentValueDelta fold.sproutValueDelta
      fold.saplingValueDelta fold.orchardValueDelta fold.ironwoodValueDelta = true) :
    SourceBlockPoolPrefix profile height fold := by
  intro scope
  have enabled := (checkedChainPoolsAt_source profile height).mpr scope
  apply (sourceSignedPoolAmounts_neg_iff _ _ _ _ _ _).mpr
  apply (signedPoolAmounts_source _ _ _ _ _ _).mp
  simpa [blockPoolPrefixInRange, enabled] using accepted

theorem applyOrdinary_success_source_and_invariant (state : State) (era : Era) (height time : Nat)
    (before : Fold) (transaction : Transaction) (after : Fold)
    (invariant : FoldInvariant state.profile height before)
    (success : applyOrdinary state (policy state.profile.consensus height era) height time before transaction = .ok after) :
    SourceOrdinaryStep state height transaction before after ∧ FoldInvariant state.profile height after := by
  simp only [applyOrdinary, except_bind_success, exists_unit, Prod.exists] at success
  rcases success with ⟨checked, ordinary, anchors, orchardAnchors, ironwoodAnchors, spent, previous,
    transparentInputs, spentCoinbase, resolved, shielding, remaining⟩
  have outputMoney := transactionChecks_output_money _ _ _ _ _ checked
  have sources := spendInputs_success_resolved state.profile.consensus height transaction before.utxos
    spent transaction.inputs previous transparentInputs spentCoinbase invariant.indexed resolved
  cases shielded : transactionShieldedIn state.profile.consensus transaction with
  | none => simp [shielded] at remaining
  | some shieldedIn =>
      simp only [shielded, except_bind_success, Except.ok.injEq] at remaining
      rcases remaining with ⟨checkedIn, rfl, remaining⟩
      cases input : checkedAdd state.profile.consensus transparentInputs shieldedIn with
      | none => simp [input] at remaining
      | some valueIn =>
          simp only [input, except_bind_success, Except.ok.injEq] at remaining
          rcases remaining with ⟨checkedIn, rfl, remaining⟩
          cases output : transactionValueOut state.profile.consensus transaction with
          | none => simp [output] at remaining
          | some valueOut =>
              simp only [output, except_bind_success, Except.ok.injEq] at remaining
              rcases remaining with ⟨checkedOut, rfl, remaining⟩
              simp only [except_pure_success, require_success, exists_unit] at remaining
              rcases remaining with ⟨conservation, feeRange, sprout, sproutChecked, sapling,
                saplingChecked, orchard, orchardChecked, ironwood, ironwoodChecked, prefixRange, equal⟩
              have poolPrefix : SourceBlockPoolPrefix state.profile height after := by
                subst after
                exact blockPoolPrefixInRange_source _ _ _ prefixRange
              subst after
              have conserved : valueOut ≤ valueIn := by simpa using conservation
              have bounded := (moneyRange_iff _ _).mp feeRange
              have feeMoney : SourceMoney state.profile.consensus (valueIn - valueOut) := by
                have prior := invariant.feeMoney.1
                have limit := bounded.2
                constructor <;> omega
              have spentIndexed : SourceUtxoIndex spent :=
                sources.preserves_property (predicate := fun key entry => entry.point = key) invariant.indexed
              have spentMoney : SourceStoredMoney state.profile.consensus spent :=
                sources.preserves_property (predicate := fun _ entry => SourceMoney state.profile.consensus entry.output.value)
                  invariant.storedMoney
              have orchardKnown : SourceOrchardBundleAnchor state transaction.orchard := by
                cases orchardOption : transaction.orchard with
                | none => simp [SourceOrchardBundleAnchor]
                | some orchardBundle =>
                    have known : state.orchard.anchors.contains orchardBundle.anchor = true := by
                      simpa [orchardOption] using (require_success _ _).mp orchardAnchors
                    simpa only [SourceOrchardBundleAnchor, SourceKnownOrchardBundleAnchor] using known
              have ironwoodKnown : SourceIronwoodBundleAnchor state transaction.ironwood := by
                cases ironwoodOption : transaction.ironwood with
                | none => simp [SourceIronwoodBundleAnchor]
                | some ironwoodBundle =>
                    have known : state.ironwood.anchors.contains ironwoodBundle.anchor = true := by
                      simpa [ironwoodOption] using (require_success _ _).mp ironwoodAnchors
                    simpa only [SourceIronwoodBundleAnchor, SourceKnownIronwoodBundleAnchor] using known
              refine ⟨{
                ordinary := by simpa using (require_success _ _).mp ordinary
                knownSapling := by
                  simpa [knownSaplingAnchors, SourceKnownSaplingAnchor, List.all_eq_true] using
                    (require_success _ _).mp anchors
                knownOrchard := orchardKnown
                knownIronwood := ironwoodKnown
                sproutFresh := addSproutNullifiers_source _ _ _ sproutChecked
                saplingFresh := addSaplingNullifiers_source _ _ _ saplingChecked
                orchardFresh := addOrchardNullifiers_source _ _ _ orchardChecked
                ironwoodFresh := addOrchardNullifiers_source _ _ _ ironwoodChecked
                sproutDelta := by simp [sproutDelta_matches_sum]
                saplingDelta := rfl
                orchardDelta := rfl
                ironwoodDelta := rfl
                feeMoney := bounded
                poolPrefix
                spendAndReplace := ⟨spent, previous, transparentInputs, spentCoinbase, valueIn - valueOut,
                  _, sources, by
                    have policy := (require_success _ _).mp shielding
                    cases shield : state.profile.consensus.subsidy.coinbaseMustBeShielded <;>
                      cases flag : spentCoinbase <;> simp_all [SourceShieldedSpendPolicy],
                  ⟨shieldedIn, valueIn, valueOut,
                    by simpa only [shieldedIn_matches_source] using shielded,
                    by simpa only [checkedAdd_matches_source] using input,
                    by simpa only [valueOut_matches_source] using output,
                    conserved, rfl, feeMoney⟩,
                  addOutputs_source_insertion _ _ _ _ _ _ _ _, rfl, rfl, rfl⟩
                },
                ⟨addOutputs_preserves_sourceUtxoIndex _ _ _ _ _ _ _ _ spentIndexed,
                  addOutputs_preserves_storedMoney _ _ _ _ _ _ _ _ _ spentMoney outputMoney, bounded, poolPrefix⟩⟩

theorem applyOrdinary_preserves_foldInvariant (state : State) (era : Era) (height time : Nat)
    (before : Fold) (transaction : Transaction) (after : Fold)
    (invariant : FoldInvariant state.profile height before)
    (success : applyOrdinary state (policy state.profile.consensus height era) height time before transaction = .ok after) :
    FoldInvariant state.profile height after :=
  (applyOrdinary_success_source_and_invariant state era height time before transaction after invariant success).2


theorem applyOrdinaries_success_source_and_invariant (state : State) (era : Era) (height time : Nat)
    (before : Fold) (transactions : List Transaction) (after : Fold)
    (invariant : FoldInvariant state.profile height before)
    (success : applyOrdinaries state (policy state.profile.consensus height era) height time before transactions = .ok after) :
    SourceOrdinaries state height before transactions after ∧ FoldInvariant state.profile height after := by
  induction transactions generalizing before with
  | nil =>
      simp only [applyOrdinaries, Except.ok.injEq] at success
      subst after
      exact ⟨.empty before, invariant⟩
  | cons transaction transactions tail =>
      cases checked : applyOrdinary state (policy state.profile.consensus height era) height time before transaction with
      | error reason => simp [applyOrdinaries, checked, bind, Except.bind] at success
      | ok intermediate =>
          have step := applyOrdinary_success_source_and_invariant state era height time
            before transaction intermediate invariant checked
          have rest : applyOrdinaries state (policy state.profile.consensus height era) height time intermediate transactions = .ok after := by
            simpa [applyOrdinaries, checked, bind, Except.bind] using success
          have completed := tail intermediate step.2 rest
          exact ⟨.append step.1 completed.1, completed.2⟩

theorem applyOrdinaries_preserves_foldInvariant (state : State) (era : Era) (height time : Nat)
    (before : Fold) (transactions : List Transaction) (after : Fold)
    (invariant : FoldInvariant state.profile height before)
    (success : applyOrdinaries state (policy state.profile.consensus height era) height time before transactions = .ok after) :
    FoldInvariant state.profile height after :=
  (applyOrdinaries_success_source_and_invariant state era height time before transactions after invariant success).2

/-- Every split of the serialized ordinary sequence has an in-range middle
fold, starting with the checked coinbase prefix. No bound on the parent
chain's aggregate value is used. -/
theorem SourceOrdinaries.checkedPoolPrefix {state : State} {height : Nat} {before after : Fold}
    {first rest : List Transaction}
    (ordered : SourceOrdinaries state height before (first ++ rest) after)
    (start : SourceBlockPoolPrefix state.profile height before) :
    ∃ middle, SourceOrdinaries state height before first middle ∧
      SourceBlockPoolPrefix state.profile height middle ∧
      SourceOrdinaries state height middle rest after := by
  induction first generalizing before with
  | nil => exact ⟨before, .empty before, start, ordered⟩
  | cons transaction first ih =>
      cases ordered with
      | append step later =>
          obtain ⟨middle, earlier, bounded, remaining⟩ := ih later step.poolPrefix
          exact ⟨middle, .append step earlier, bounded, remaining⟩

/-- The ordered ordinary fold yields one conservation witness per transaction,
in the same order as input removal and output insertion. -/
theorem sourceOrdinaries_fee_cancellation {state : State} {height : Nat} {before after : Fold}
    {transactions : List Transaction} (steps : SourceOrdinaries state height before transactions after) :
    ∃ fees, SourceFeeCancellation state height before transactions fees after := by
  induction steps with
  | empty fold => exact ⟨[], .empty fold⟩
  | @append before middle after transaction transactions step rest tail =>
      obtain ⟨fees, trace⟩ := tail
      obtain ⟨spent, previous, transparentInputs, spentCoinbase, fee, added, resolved, shielding,
        conservation, insertion, contexts, feeUpdate, transparentDelta⟩ := step.spendAndReplace
      exact ⟨fee :: fees, .append step
        ⟨spent, previous, transparentInputs, spentCoinbase, added, resolved, conservation, insertion, feeUpdate⟩ trace⟩

/-- Fee accumulation is an ordered fold, not a post-hoc aggregate. -/
theorem SourceFeeCancellation.fees_total {state : State} {height : Nat} {before after : Fold}
    {transactions : List Transaction} {fees : List Int}
    (trace : SourceFeeCancellation state height before transactions fees after) :
    after.fees = before.fees + fees.sum := by
  induction trace with
  | empty => simp
  | @append before middle after transaction transactions fee fees step evidence tail ih =>
      obtain ⟨spent, previous, transparentInputs, spentCoinbase, added, resolved, conservation,
        insertion, feeUpdate⟩ := evidence
      simp only [List.sum_cons]
      omega

/-- Every per-transaction fee has the source money lower bound, so a successful
ordered fold cannot decrease its accumulated fee total. -/
theorem SourceFeeCancellation.fees_monotone {state : State} {height : Nat} {before after : Fold}
    {transactions : List Transaction} {fees : List Int}
    (trace : SourceFeeCancellation state height before transactions fees after) :
    before.fees ≤ after.fees := by
  induction trace with
  | empty => omega
  | @append before middle after transaction transactions fee fees step evidence tail ih =>
      obtain ⟨spent, previous, transparentInputs, spentCoinbase, added, resolved, conservation,
        insertion, feeUpdate⟩ := evidence
      obtain ⟨shieldedIn, valueIn, valueOut, shielded, checked, output, bounded, feeValue, feeMoney⟩ :=
        conservation
      omega

private theorem profile_maxMoney_nonnegative (profile : Profile) (valid : validDeployment profile = true) :
    0 ≤ profile.consensus.subsidy.maxMoney := by
  simp only [validDeployment, Bool.and_eq_true, decide_eq_true_eq] at valid
  omega

/-- Accepted installation retains the independently range-checked deferred
balance; this is separate from the Orchard balance check. -/
private theorem acceptPrepared_success_deferred (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    after.deferredValueBalance =
        prepared.before.deferredValueBalance + prepared.deferredNetChange ∧
      SourceMoney prepared.before.profile.consensus
        (prepared.before.deferredValueBalance + prepared.deferredNetChange) := by
  simp only [acceptPrepared, except_bind_success, except_pure_success, exists_unit,
    require_success] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, deferredFunds, _, _, built⟩
  subst after
  constructor
  · rfl
  · simpa [SourceMoney, moneyRange] using deferredFunds

theorem acceptPrepared_success_nsm (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    after.nsmValueBalance = prepared.nextNsmValueBalance ∧
      SourceMoney prepared.before.profile.consensus prepared.nextNsmValueBalance := by
  simp only [acceptPrepared, except_bind_success, except_pure_success, exists_unit,
    require_success] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nsm, _, built⟩
  subst after
  exact ⟨rfl, by simpa [SourceMoney, moneyRange] using nsm⟩

private theorem acceptPrepared_success_headersComplete (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after)
    (before : prepared.before.headers.size = min (prepared.before.height + 1) historicalHeaderCapacity) :
    after.headers.size = min (after.height + 1) historicalHeaderCapacity := by
  simp only [acceptPrepared, except_bind_success, except_pure_success, exists_unit] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, built⟩
  subst after
  exact retainHeaders_size_eq _ _ _ before



theorem allJoinSplits_matches_source (transactions : List Transaction) :
    allJoinSplits transactions = semanticAllJoinSplits transactions := by
  have splits (txIndex index : Nat) (entries : List Zcash.Pools.Sprout.JoinSplit) :
      allJoinSplits.forTransaction txIndex index entries = semanticAllJoinSplits.forTransaction txIndex index entries := by
    induction entries generalizing index with
    | nil => rfl
    | cons split entries tail => simp [allJoinSplits.forTransaction, semanticAllJoinSplits.forTransaction, tail]
  have go (index : Nat) (entries : List Transaction) :
      allJoinSplits.go index entries = semanticAllJoinSplits.go index entries := by
    induction entries generalizing index with
    | nil => rfl
    | cons tx entries tail => simp [allJoinSplits.go, semanticAllJoinSplits.go, splits, tail]
  exact go 0 transactions

private theorem saplingCommitments_sum (transactions : List Transaction) :
    transactions.foldl (fun total transaction => total + transaction.saplingCommitments.length) 0 =
      (transactions.map fun transaction => transaction.saplingCommitments.length).sum := by
  have go (transactions : List Transaction) (start : Nat) :
      transactions.foldl (fun total transaction => total + transaction.saplingCommitments.length) start =
        start + (transactions.map fun transaction => transaction.saplingCommitments.length).sum := by
    induction transactions generalizing start with
    | nil => simp
    | cons transaction transactions tail =>
        simp only [List.foldl_cons, tail, List.map_cons, List.sum_cons, Nat.add_assoc]
  simpa using go transactions 0

private theorem orchardCommitments_sum (transactions : List Transaction) :
    transactions.foldl (fun total transaction => total +
      Zcash.Pools.Orchard.Historical.actionCount transaction.orchard) 0 =
      (transactions.map fun transaction =>
        Zcash.Pools.Orchard.Historical.actionCount transaction.orchard).sum := by
  have go (transactions : List Transaction) (start : Nat) :
      transactions.foldl (fun total transaction => total +
        Zcash.Pools.Orchard.Historical.actionCount transaction.orchard) start =
        start + (transactions.map fun transaction =>
          Zcash.Pools.Orchard.Historical.actionCount transaction.orchard).sum := by
    induction transactions generalizing start with
    | nil => simp
    | cons transaction transactions tail =>
        simp only [List.foldl_cons, tail, List.map_cons, List.sum_cons, Nat.add_assoc]
  simpa using go transactions 0

private theorem ironwoodCommitments_sum (transactions : List Transaction) :
    transactions.foldl (fun total transaction => total +
      Zcash.Pools.Orchard.Historical.actionCount transaction.ironwood) 0 =
      (transactions.map fun transaction =>
        Zcash.Pools.Orchard.Historical.actionCount transaction.ironwood).sum := by
  have go (transactions : List Transaction) (start : Nat) :
      transactions.foldl (fun total transaction => total +
        Zcash.Pools.Orchard.Historical.actionCount transaction.ironwood) start =
        start + (transactions.map fun transaction =>
          Zcash.Pools.Orchard.Historical.actionCount transaction.ironwood).sum := by
    induction transactions generalizing start with
    | nil => simp
    | cons transaction transactions tail =>
        simp only [List.foldl_cons, tail, List.map_cons, List.sum_cons, Nat.add_assoc]
  simpa using go transactions 0

theorem prepareBlock_success_foldInvariant (state : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (invariant : StateInvariant state)
    (success : prepareBlock state block receivedAt = .ok prepared) :
    SourcePreparedFold state block prepared ∧ SourceUtxoIndex prepared.candidateUtxos ∧
      SourceStoredMoney state.profile.consensus prepared.candidateUtxos ∧ SourceMoney state.profile.consensus prepared.feeTotal := by
  cases activation : eraAt state.profile.consensus (state.height + 1) with
  | none => exact (prepareBlock_no_era success activation).elim
  | some era =>
    have supported : era ≠ .unsupportedNu7 := by
      intro unsupported
      subst era
      simp [prepareBlock, selectAt_next, activation] at success
    cases transactions : block.transactions with
    | nil => simp [prepareBlock, selectAt_next, activation, transactions, require, bind, Except.bind] at success
    | cons coinbase ordinary =>
      simp only [prepareBlock, selectAt_next, activation, transactions, except_bind_success, except_mapError_success,
        exists_unit] at success
      rcases success with ⟨shape, _, headers, bip30, checked, coinbaseShape, height, shielded, hasInputs,
        bundle, founders, coinbaseOrchardNullifiers, orchardChecked, orchardAnchors,
        coinbaseIronwoodNullifiers, ironwoodChecked, ironwoodAnchors, coinbasePoolCheck, folded,
        ordinaryChecked, remaining⟩
      cases output : coinbaseOutputValue state.profile.consensus coinbase with
      | none => simp [output] at remaining
      | some value =>
          simp only [output, except_bind_success, Except.ok.injEq] at remaining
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
                      ordinary.foldl (init := Zcash.Pools.Orchard.Historical.actionCount coinbase.orchard)
                        (fun count transaction =>
                          count + Zcash.Pools.Orchard.Historical.actionCount transaction.orchard) ≤ 2 ^ 32
                  · by_cases ironwoodCapacity : (policy state.profile.consensus (state.height + 1) era).ironwood = false ∨
                      state.ironwood.current.leafCount +
                        ordinary.foldl (init := Zcash.Pools.Orchard.Historical.actionCount coinbase.ironwood)
                          (fun count transaction =>
                            count + Zcash.Pools.Orchard.Historical.actionCount transaction.ironwood) ≤ 2 ^ 32
                    · simp [require, claim, orchardCapacity, ironwoodCapacity] at remaining
                      let inserted := addOutputs coinbase (state.height + 1) true 0 state.utxos 0 coinbase.outputs
                        (by simpa using coinbase.outputsBounded)
                      have initial : FoldInvariant state.profile (state.height + 1)
                          (sourceCoinbaseFold state coinbase inserted.1 inserted.2 coinbaseOrchardNullifiers
                            coinbaseIronwoodNullifiers) :=
                        ⟨addOutputs_preserves_sourceUtxoIndex _ _ _ _ _ _ _ _ invariant.indexed,
                          addOutputs_preserves_storedMoney _ _ _ _ _ _ _ _ _ invariant.storedMoney
                            (transactionChecks_output_money _ _ _ _ _ checked),
                          ⟨Int.le_refl 0, profile_maxMoney_nonnegative state.profile invariant.profile⟩,
                          blockPoolPrefixInRange_source _ _ _ ((require_success _ _).mp coinbasePoolCheck)⟩
                      obtain ⟨order, final⟩ := applyOrdinaries_success_source_and_invariant state era
                        (state.height + 1) block.time
                        (sourceCoinbaseFold state coinbase inserted.1 inserted.2 coinbaseOrchardNullifiers
                          coinbaseIronwoodNullifiers)
                        ordinary folded initial ordinaryChecked
                      have coinbaseKnown : SourceOrchardBundleAnchor state coinbase.orchard := by
                        cases orchardOption : coinbase.orchard with
                        | none => simp [SourceOrchardBundleAnchor]
                        | some orchardBundle =>
                            have known : state.orchard.anchors.contains orchardBundle.anchor = true := by
                              simpa [orchardOption] using (require_success _ _).mp orchardAnchors
                            simpa only [SourceOrchardBundleAnchor, SourceKnownOrchardBundleAnchor] using known
                      have coinbaseIronwoodKnown : SourceIronwoodBundleAnchor state coinbase.ironwood := by
                        cases ironwoodOption : coinbase.ironwood with
                        | none => simp [SourceIronwoodBundleAnchor]
                        | some ironwoodBundle =>
                            have known : state.ironwood.anchors.contains ironwoodBundle.anchor = true := by
                              simpa [ironwoodOption] using (require_success _ _).mp ironwoodAnchors
                            simpa only [SourceIronwoodBundleAnchor, SourceKnownIronwoodBundleAnchor] using known
                      subst prepared
                      refine ⟨⟨coinbase, ordinary, inserted.1, inserted.2, coinbaseOrchardNullifiers,
                        coinbaseIronwoodNullifiers, folded, transactions,
                        addOutputs_source_insertion _ _ _ _ _ _ _ _, coinbaseKnown,
                        addOrchardNullifiers_source _ _ _ orchardChecked, coinbaseIronwoodKnown,
                        addOrchardNullifiers_source _ _ _ ironwoodChecked, initial.poolPrefix, order,
                        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩,
                        final.indexed, final.storedMoney, final.feeMoney⟩
                      · simp only [← transactions, allJoinSplits_matches_source]
                      · simpa [transactions] using saplingCommitments_sum block.transactions
                      · simpa [transactions] using orchardCommitments_sum block.transactions
                      · simpa [transactions] using ironwoodCommitments_sum block.transactions
                    · simp [require, claim, orchardCapacity, ironwoodCapacity] at remaining
                  · simp [require, claim, orchardCapacity] at remaining

/-- Initialization constructs the empty Orchard state locally; it never obtains
an Orchard tree, anchor, nullifier set, or balance from a snapshot. -/
theorem initializeGenesis_orchard_empty (profile : Profile) (block : Block) (receipt : Receipt) (state : State)
    (success : initializeGenesis profile block receipt = .ok state) :
    state.orchard = emptyOrchardState := by
  simp only [initializeGenesis, require, bind, Except.bind, pure, Except.pure] at success
  repeat (any_goals (split at success <;> simp_all [genesisState]))
  all_goals subst_vars <;> simp_all

/-- Initialization independently creates Ironwood's empty tree and index. -/
theorem initializeGenesis_ironwood_empty (profile : Profile) (block : Block) (receipt : Receipt) (state : State)
    (success : initializeGenesis profile block receipt = .ok state) :
    state.ironwood = emptyOrchardState := by
  simp only [initializeGenesis, require, bind, Except.bind, pure, Except.pure] at success
  repeat (any_goals (split at success <;> simp_all [genesisState]))
  all_goals subst_vars <;> simp_all

theorem initializeGenesis_stateInvariant (profile : Profile) (block : Block) (receipt : Receipt) (state : State)
    (success : initializeGenesis profile block receipt = .ok state) : StateInvariant state := by
  have valid : validDeployment profile = true := by
    cases checked : validDeployment profile with
    | true => rfl
    | false => simp [initializeGenesis, require, checked, bind, Except.bind] at success
  obtain ⟨sameProfile, heightZero, _, _, _, _, _, sourceState⟩ :=
    initializeGenesis_success_origin profile block receipt state success
  obtain ⟨_, _, _, headers, empty, _, _, _, _, _, _, _, _, _, _, _, _, _, deferredZero, nsmZero, _⟩ := sourceState
  have orchardEmpty := initializeGenesis_orchard_empty profile block receipt state success
  have ironwoodEmpty := initializeGenesis_ironwood_empty profile block receipt state success
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [sameProfile] using valid
  · rw [empty]
    exact sourceUtxoIndex_empty
  · rw [empty]
    exact allUtxos_empty (fun _ entry => SourceMoney state.profile.consensus entry.output.value)
  · rw [orchardEmpty]
    constructor
    · simp [emptyOrchardState]
    · simpa [emptyOrchardState, sameProfile] using profile_maxMoney_nonnegative profile valid
  · rw [ironwoodEmpty]
    constructor
    · simp [emptyOrchardState]
    · simpa [emptyOrchardState, sameProfile] using profile_maxMoney_nonnegative profile valid
  · rw [deferredZero]
    constructor
    · omega
    · simpa [sameProfile] using profile_maxMoney_nonnegative profile valid
  · rw [nsmZero]
    exact ⟨Int.le_refl 0, by simpa [sameProfile] using profile_maxMoney_nonnegative profile valid⟩
  · rw [heightZero, headers]
    rfl
  · intro _
    exact orchardEmpty
  · intro _
    exact ironwoodEmpty

/-- Installation preserves the invariant only for a preparation actually
computed from the invariant parent. This also covers checked local completions
without identifying them with the unmodified native receipt fold. -/
theorem acceptPrepared_preserves_stateInvariant (state : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (completion : Completion) (after : State) (invariant : StateInvariant state)
    (preparation : prepareBlock state block receivedAt = .ok prepared)
    (accepted : acceptPrepared prepared completion = .ok after) : StateInvariant after := by
  have preparedParent := (prepareBlock_success_binding state block receivedAt prepared preparation).1
  obtain ⟨_, indexed, storedMoney, _⟩ := prepareBlock_success_foldInvariant state block receivedAt prepared invariant preparation
  obtain ⟨parent, effects⟩ := acceptPrepared_success_state_effects prepared completion after accepted
  have nextProfile : after.profile = state.profile := parent.1.trans (congrArg State.profile preparedParent)
  obtain ⟨orchardEffects, orchardMoney⟩ :=
    acceptPrepared_success_orchard prepared completion after accepted
  obtain ⟨ironwoodEffects, ironwoodMoney⟩ :=
    acceptPrepared_success_ironwood prepared completion after accepted
  obtain ⟨deferredEffect, deferredMoney⟩ :=
    acceptPrepared_success_deferred prepared completion after accepted
  obtain ⟨nsmInstalled, nsmMoney⟩ := acceptPrepared_success_nsm prepared completion after accepted
  refine ⟨by simpa [nextProfile] using invariant.profile, by simpa [effects.1] using indexed,
    by simpa [effects.1, nextProfile] using storedMoney, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases orchard : prepared.era.hasOrchard = true
    · have selectedEffects : after.orchard.active = true ∧
        after.orchard.current = completion.orchard ∧
          after.orchard.anchors = prepared.before.orchard.anchors.insert
            completion.orchard.root completion.orchard.root ∧
            after.orchard.nullifiers = prepared.candidateOrchardNullifiers ∧
              after.orchard.valueBalance =
                prepared.before.orchard.valueBalance + prepared.orchardDelta := by
          simpa [SourceOrchardEffects, orchard] using orchardEffects.2.2
      rw [selectedEffects.2.2.2.2, parent.1]
      exact orchardMoney
    · have unchanged : after.orchard = prepared.before.orchard := by
        simpa [SourceOrchardEffects, orchard] using orchardEffects.2.2
      rw [unchanged, preparedParent]
      simpa [nextProfile] using invariant.orchardMoney
  · by_cases ironwood : prepared.era.hasIronwood = true
    · have selectedEffects : after.ironwood.active = true ∧
        after.ironwood.current = completion.ironwood ∧
          after.ironwood.anchors = prepared.before.ironwood.anchors.insert
            completion.ironwood.root completion.ironwood.root ∧
            after.ironwood.nullifiers = prepared.candidateIronwoodNullifiers ∧
              after.ironwood.valueBalance =
                prepared.before.ironwood.valueBalance + prepared.ironwoodDelta := by
          simpa [SourceIronwoodEffects, ironwood] using ironwoodEffects.2.2
      rw [selectedEffects.2.2.2.2, parent.1]
      exact ironwoodMoney
    · have unchanged : after.ironwood = prepared.before.ironwood := by
        simpa [SourceIronwoodEffects, ironwood] using ironwoodEffects.2.2
      rw [unchanged, preparedParent]
      simpa [nextProfile] using invariant.ironwoodMoney
  · simpa [nextProfile, deferredEffect, preparedParent] using deferredMoney
  · simpa [nsmInstalled, parent.1] using nsmMoney
  · exact acceptPrepared_success_headersComplete prepared completion after accepted
      (by simpa only [preparedParent] using invariant.headersComplete)
  · intro inactive
    by_cases orchard : prepared.era.hasOrchard = true
    · have selectedEffects : after.orchard.active = true ∧
        after.orchard.current = completion.orchard ∧
          after.orchard.anchors = prepared.before.orchard.anchors.insert
            completion.orchard.root completion.orchard.root ∧
            after.orchard.nullifiers = prepared.candidateOrchardNullifiers ∧
              after.orchard.valueBalance =
                prepared.before.orchard.valueBalance + prepared.orchardDelta := by
          simpa [SourceOrchardEffects, orchard] using orchardEffects.2.2
      simp [selectedEffects.1] at inactive
    · have unchanged : after.orchard = prepared.before.orchard := by
        simpa [SourceOrchardEffects, orchard] using orchardEffects.2.2
      rw [unchanged, preparedParent]
      apply invariant.orchardInactive
      simpa [unchanged, preparedParent] using inactive
  · intro inactive
    by_cases ironwood : prepared.era.hasIronwood = true
    · have selectedEffects : after.ironwood.active = true ∧
        after.ironwood.current = completion.ironwood ∧
          after.ironwood.anchors = prepared.before.ironwood.anchors.insert
            completion.ironwood.root completion.ironwood.root ∧
            after.ironwood.nullifiers = prepared.candidateIronwoodNullifiers ∧
              after.ironwood.valueBalance =
                prepared.before.ironwood.valueBalance + prepared.ironwoodDelta := by
          simpa [SourceIronwoodEffects, ironwood] using ironwoodEffects.2.2
      simp [selectedEffects.1] at inactive
    · have unchanged : after.ironwood = prepared.before.ironwood := by
        simpa [SourceIronwoodEffects, ironwood] using ironwoodEffects.2.2
      rw [unchanged, preparedParent]
      apply invariant.ironwoodInactive
      simpa [unchanged, preparedParent] using inactive

/-- Ordinary receipt finalization is one way to reach invariant-preserving
installation. -/
theorem acceptedStep_preserves_stateInvariant (state : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (receipts : List Receipt) (after : State) (invariant : StateInvariant state)
    (preparation : prepareBlock state block receivedAt = .ok prepared)
    (finalization : finalizePrepared prepared receipts = .ok after) : StateInvariant after := by
  unfold finalizePrepared at finalization
  split at finalization
  · simp_all
  · cases result : completeReceipts prepared prepared.jobs receipts 0 with
    | error reason => simp [result] at finalization
    | ok completion =>
      exact acceptPrepared_preserves_stateInvariant state block receivedAt prepared completion after
        invariant preparation (by simpa [result] using finalization)

private theorem hash_eq_of_compare {left right : Hash32} (same : compare left right = .eq) : left = right := by
  exact Std.LawfulEqOrd.compare_eq_iff_eq.mp same

private theorem utxoEntryGE_find (table : UtxoTable) (key : OutPoint) :
    table.getEntryGE? key = table.toList.find? (fun entry => (compare entry.1 key).isGE) := by
  change Std.DTreeMap.Internal.Impl.Const.getEntryGE? key table.inner.inner =
    (Std.DTreeMap.Internal.Impl.Const.toList table.inner.inner).find? _
  rw [Std.DTreeMap.Internal.Impl.Const.getEntryGE?_eq_map,
    Std.DTreeMap.Internal.Impl.getEntryGE?_eq_find? table.inner.wf.ordered,
    Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map, List.find?_map]
  rfl

private theorem utxoToList_ordered (table : UtxoTable) :
    table.toList.Pairwise (fun left right => compare left.1 right.1 = .lt) := by
  change (Std.DTreeMap.Internal.Impl.Const.toList table.inner.inner).Pairwise _
  rw [Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map, List.pairwise_map]
  exact table.inner.wf.ordered

private theorem firstGE_le_of_mem (key : OutPoint) (entries : List (OutPoint × Utxo))
    (ordered : entries.Pairwise fun left right => compare left.1 right.1 = .lt)
    (result existing : OutPoint × Utxo)
    (found : entries.find? (fun entry => (compare entry.1 key).isGE) = some result)
    (member : existing ∈ entries) (eligible : (compare existing.1 key).isGE = true) :
    (compare result.1 existing.1).isLE = true := by
  induction entries with
  | nil => simp at member
  | cons first rest tail =>
      obtain ⟨beforeRest, restOrdered⟩ := List.pairwise_cons.mp ordered
      cases firstGE : (compare first.1 key).isGE with
      | false =>
          have existingRest : existing ∈ rest := by
            rcases List.mem_cons.mp member with rfl | inRest
            · simp [firstGE] at eligible
            · exact inRest
          exact tail restOrdered (by simpa [List.find?_cons, firstGE] using found) existingRest
      | true =>
          have same : first = result := by simpa [List.find?_cons, firstGE] using found
          subst result
          rcases List.mem_cons.mp member with rfl | inRest
          · simp [Std.ReflCmp.compare_self]
          · simp [beforeRest existing inRest]

private theorem output_ge_zero (hash : Hash32) (index : UInt32) :
    (compare ({ hash, index } : OutPoint) { hash, index := 0 }).isGE = true := by
  rw [outPoint_compare]
  simp only [compareLex, compareOn, Std.ReflCmp.compare_self, Ordering.eq_then]
  exact (Std.LawfulOrderOrd.isGE_compare _ _).mpr UInt32.zero_le

private theorem hash_between_indices {point : OutPoint} {hash : Hash32} {index : UInt32}
    (lower : (compare point ({ hash, index := 0 } : OutPoint)).isGE = true)
    (upper : (compare point ({ hash, index } : OutPoint)).isLE = true) :
    point.hash = hash := by
  rw [outPoint_compare] at lower upper
  simp only [compareLex, compareOn] at lower upper
  cases order : compare point.hash hash
  · simp [order] at lower
  · exact hash_eq_of_compare order
  · simp [order] at upper

theorem noBip30Overwrite_success_vacant (table : UtxoTable) (transactions : List Transaction)
    (checked : noBip30Overwrite table transactions = true) :
    SourceVacantTransactions table transactions := by
  intro transaction member index
  let low : OutPoint := { hash := transaction.hash, index := 0 }
  let key : OutPoint := { hash := transaction.hash, index }
  have selected := List.all_eq_true.mp checked transaction member
  change (match table.getEntryGE? low with
    | none => true | some (point, _) => point.hash != transaction.hash) = true at selected
  change table[key]? = none
  cases lookup : table[key]? with
  | none => rfl
  | some utxo =>
      have inList : (key, utxo) ∈ table.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr lookup
      have eligible : (compare key low).isGE = true := output_ge_zero transaction.hash index
      cases found : table.getEntryGE? low with
      | none =>
          rw [utxoEntryGE_find] at found
          exact False.elim (List.find?_eq_none.mp found (key, utxo) inList eligible)
      | some entry =>
          rw [utxoEntryGE_find] at found
          have lower := List.find?_some found
          have upper := firstGE_le_of_mem low table.toList (utxoToList_ordered table) entry (key, utxo)
            found inList eligible
          have same := hash_between_indices lower upper
          have lookupEntry := (utxoEntryGE_find table low).trans found
          rcases entry with ⟨point, value⟩
          change point.hash = transaction.hash at same
          simp [lookupEntry, same] at selected

theorem prepareBlock_success_vacant (state : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (success : prepareBlock state block receivedAt = .ok prepared) :
    SourceVacantTransactions state.utxos block.transactions := by
  cases activation : eraAt state.profile.consensus (state.height + 1) with
  | none => exact (prepareBlock_no_era success activation).elim
  | some era =>
      have supported : era ≠ .unsupportedNu7 := by
        intro unsupported
        subst era
        simp [prepareBlock, selectAt_next, activation] at success
      cases transactions : block.transactions with
      | nil => simp [prepareBlock, selectAt_next, activation, transactions, require] at success
      | cons coinbase ordinary =>
          simp only [prepareBlock, selectAt_next, activation, transactions, except_bind_success, except_mapError_success,
            exists_unit] at success
          rcases success with ⟨_, _, _, bip30, _⟩
          exact noBip30Overwrite_success_vacant _ _ ((require_success _ _).mp bip30)


private theorem SourceOutputInsertion.fresh {transaction : Transaction} {height index : Nat} {coinbase : Bool}
    {table after : UtxoTable} {amount total : Int} {outputs : List Output}
    (insertion : SourceOutputInsertion transaction height coinbase index table amount outputs after total)
    (vacant : ∀ (next : UInt32), index ≤ next.toNat →
      table[({ hash := transaction.hash, index := next } : OutPoint)]? = none) :
    SourceFreshOutputInsertion transaction height coinbase index table outputs after := by
  induction insertion with
  | empty index table => exact .empty index table
  | skip skip rest tail => exact .skip skip (tail fun next bound => vacant next (by omega))
  | @insert index table amount output outputs after total bounded spendable rest tail =>
      refine .insert bounded spendable (vacant _ (by simp)) (tail fun next bound => ?_)
      rw [Std.TreeMap.getElem?_insert]
      split
      · rename_i equal
        have point := congrArg (fun p : OutPoint => p.index.toNat) (Std.LawfulEqCmp.eq_of_compare equal)
        simp only [UInt32.toNat_ofNatLT] at point
        omega
      · exact vacant next (by omega)

private theorem SourceOutputInsertion.other_hash {transaction : Transaction} {height index : Nat} {coinbase : Bool}
    {table after : UtxoTable} {amount total : Int} {outputs : List Output}
    (insertion : SourceOutputInsertion transaction height coinbase index table amount outputs after total)
    (point : OutPoint) (different : transaction.hash ≠ point.hash) : after[point]? = table[point]? := by
  induction insertion with
  | empty => rfl
  | skip _ _ tail => exact tail
  | insert _ _ _ tail =>
      rw [tail, Std.TreeMap.getElem?_insert]
      split
      · rename_i equal
        exact False.elim (different (congrArg OutPoint.hash (Std.LawfulEqCmp.eq_of_compare equal)))
      · rfl

private theorem SourceResolvedInputs.absent {consensus : Consensus} {height : Nat}
    {table after : UtxoTable} {inputs : List TxInput} {outputs : List Output} {total : Int} {coinbase : Bool}
    (resolved : SourceResolvedInputs consensus height table inputs after outputs total coinbase)
    (point : OutPoint) (vacant : table[point]? = none) : after[point]? = none := by
  induction resolved with
  | empty => exact vacant
  | spend _ _ _ _ tail =>
      apply tail
      rw [Std.TreeMap.getElem?_erase]
      split <;> simp [vacant]


private theorem SourceOrdinaries.fresh {state : State} {height : Nat} {before after : Fold}
    {transactions : List Transaction} (steps : SourceOrdinaries state height before transactions after)
    (vacancy : SourceVacantTransactions before.utxos transactions)
    (unique : (transactions.map Transaction.hash).Nodup) :
    SourceOrdinaryInsertionsFresh (consensus := state.profile.consensus) height before.utxos transactions after.utxos := by
  induction steps with
  | empty => rfl
  | @append before middle after tx rest step next tail =>
      obtain ⟨spent, prior, total, flag, _, _, spend, _, _, outputs, _⟩ := step.spendAndReplace
      obtain ⟨notInRest, uniqueRest⟩ := List.nodup_cons.mp unique
      refine ⟨spent, middle.utxos, prior, total, flag, spend, outputs.fresh (fun index _ =>
        spend.absent _ (vacancy tx (by simp) index)), tail ?_ uniqueRest⟩
      intro transaction member index
      rw [outputs.other_hash _]
      · exact spend.absent _ (vacancy transaction (by simp [member]) index)
      · intro duplicate
        exact notInRest (List.mem_map.mpr ⟨transaction, member, duplicate.symm⟩)


theorem sourcePreparedFold_no_output_overwrite (state : State) (block : Block) (prepared : Prepared)
    (fold : SourcePreparedFold state block prepared)
    (vacancy : SourceVacantTransactions state.utxos block.transactions)
    (unique : (block.transactions.map Transaction.hash).Nodup) :
    SourceNoOutputOverwrite state block prepared := by
  obtain ⟨coinbase, ordinary, coinbaseTable, _, _, _, folded, transactions, insertion, _, _, _, _, _,
    ordinarySteps, candidate, _⟩ := fold
  rw [transactions] at vacancy unique
  obtain ⟨notInOrdinary, uniqueOrdinary⟩ := List.nodup_cons.mp unique
  refine ⟨coinbase, ordinary, coinbaseTable, transactions,
    insertion.fresh (fun index _ => vacancy coinbase (by simp) index), ?_⟩
  rw [candidate]
  apply ordinarySteps.fresh _ uniqueOrdinary
  intro transaction member index
  change coinbaseTable[({ hash := transaction.hash, index } : OutPoint)]? = none
  rw [insertion.other_hash _]
  · exact vacancy transaction (by simp [member]) index
  · intro duplicate
    exact notInOrdinary (List.mem_map.mpr ⟨transaction, member, duplicate.symm⟩)

end Zcash.Validation.Historical
