module

public import Zcash.Chain.Historical.SaplingHistorySpec
public import Zcash.Chain.Historical.ShieldedHistoryProofs

@[expose] public section

namespace Zcash.Chain.Historical.SaplingHistory

open Zcash.Types Zcash.Primitives.Historical Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open ShieldedInventory
open CheckedHistory (AcceptedOccurrence PoolRoots)

private theorem receipt_sapling_count (prepared : Prepared) (jobs : List Job)
    (receipts : List Receipt) (sigops : Nat) (completion : Completion)
    (source : SourceReceiptCompletion prepared jobs receipts sigops completion) :
    completion.sapling.leafCount = prepared.before.sapling.current.leafCount +
      (if jobs.any (fun job => decide (job.kind = .saplingAppend)) then prepared.saplingCommitments else 0) := by
  induction jobs generalizing receipts sigops completion with
  | nil =>
      cases receipts with
      | nil => simp [SourceReceiptCompletion] at source; subst completion; simp
      | cons r rs => simp [SourceReceiptCompletion] at source
  | cons job jobs ih =>
      cases receipts with
      | nil => simp [SourceReceiptCompletion] at source
      | cons receipt receipts =>
          simp only [SourceReceiptCompletion] at source
          obtain ⟨_, tail, tailSource, result⟩ := source
          have tailCount := ih receipts (sigops + receipt.sigops) tail tailSource
          cases kind : job.kind <;>
            simp_all [List.any_cons] <;> try grind

private theorem commitment_length (txs : List Transaction) :
    (txs.flatMap Transaction.saplingCommitments).length =
      (txs.map fun tx => tx.saplingCommitments.length).sum := by
  induction txs with
  | nil => rfl
  | cons tx rest ih => simp [ih]

private theorem step_count {before block receivedAt prepared receipts after}
    (step : SourcePreparedStep before block receivedAt prepared receipts after) :
    after.sapling.current.leafCount = before.sapling.current.leafCount +
      (block.transactions.flatMap Transaction.saplingCommitments).length := by
  obtain ⟨cb, ordinary, table, amount, orchard, ironwood, folded, txs, outputs, oa, ofresh,
    ia, ifresh, poolPrefix, ord, cu, cs, csa, co, ci, contexts, fees, sd, sad, od, id,
    td, sc, sac, oc, ic⟩ := step.transactionEffects
  obtain ⟨completion, receipt, rules⟩ := step.completion
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := rules
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, current, _⟩ := effects
  have count := receipt_sapling_count prepared prepared.jobs receipts 0 completion receipt
  have noCommitments (inactive : prepared.era = .sprout ∨ prepared.era = .overwinter) :
      prepared.saplingCommitments = 0 := by
    have each : ∀ tx ∈ block.transactions, tx.saplingCommitments = [] := by
      intro tx member
      have format := (step.transactions tx member).2.1
      rcases inactive with era | era <;> simp [era, SourceTransactionFormat] at format <;> grind
    have helper : ∀ xs : List Transaction, (∀ tx ∈ xs, tx.saplingCommitments = []) →
        xs.flatMap Transaction.saplingCommitments = [] := by
      intro xs h
      induction xs with
      | nil => rfl
      | cons tx rest ih =>
          simp only [List.flatMap_cons, List.append_eq_nil_iff]
          exact ⟨h tx (by simp), ih (fun t ht => h t (by simp [ht]))⟩
    have empty := helper block.transactions each
    rw [sac, ← commitment_length, empty]
    rfl
  have appendJob (active : prepared.era ≠ .sprout ∧ prepared.era ≠ .overwinter) :
      prepared.jobs.any (fun job => decide (job.kind = .saplingAppend)) = true := by
    rw [step.binding.2.2.2]
    simp [CanonicalNativePlan, active.1, active.2, semanticBaseJob]
  by_cases active : prepared.era ≠ .sprout ∧ prepared.era ≠ .overwinter
  · rw [appendJob active] at count
    simpa [current, step.binding.1, sac, commitment_length] using count
  · have inactive : prepared.era = .sprout ∨ prepared.era = .overwinter := by
      by_cases h : prepared.era = .sprout
      · exact Or.inl h
      · exact Or.inr (Classical.not_not.mp (fun h' => active ⟨h, h'⟩))
    have zero := noCommitments inactive
    simp [zero] at count
    simp [current, step.binding.1, ← sac, zero] at count ⊢
    exact count

private theorem ordinaries_fresh {state : State} {height : Nat} {before after : Fold}
    {transactions : List Transaction}
    (source : SourceOrdinaries state height before transactions after) :
    SourceFreshEntries before.saplingNullifiers
      (transactions.flatMap fun tx => tx.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier)
      after.saplingNullifiers := by
  induction source with
  | empty => exact .empty _
  | append step _ tail =>
      simpa using PoolStateEffects.SourceFreshEntries.append step.saplingFresh tail

private theorem ordinaries_anchors {state : State} {height : Nat} {before after : Fold}
    {transactions : List Transaction}
    (source : SourceOrdinaries state height before transactions after) :
    ∀ tx ∈ transactions, ∀ spend ∈ tx.saplingSpends, SourceKnownSaplingAnchor state spend.anchor := by
  induction source with
  | empty => simp
  | append step _ tail =>
      intro tx member spend atSpend
      rcases List.mem_cons.mp member with rfl | member
      · exact step.knownSapling spend atSpend
      · exact tail tx member spend atSpend

/-- The state and original transaction fold determine Sapling's nullifier
stream and parent anchors independently of the authorization mechanism. -/
theorem transitionEntries {before block receivedAt prepared completion after}
    (admission : SourceBlockAdmission before block receivedAt prepared.era prepared.feeTotal
      prepared.deferredNetChange prepared.totalSubsidy prepared.nextNsmValueBalance)
    (fold : SourcePreparedFold before block prepared)
    (rules : SourceCompletionRules prepared completion after) :
    SourceFreshEntries before.sapling.nullifiers
      (block.transactions.flatMap fun tx => tx.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier)
      after.sapling.nullifiers ∧
    (∀ tx ∈ block.transactions, ∀ spend ∈ tx.saplingSpends,
      SourceKnownSaplingAnchor before spend.anchor) := by
  obtain ⟨cb, ordinary, table, amount, orchard, ironwood, folded, txs, outputs, oa, ofresh,
    ia, ifresh, poolPrefix, ord, cu, cs, csa, co, ci, contexts, fees, sd, sad, od, id,
    td, sc, sac, oc, ic⟩ := fold
  obtain ⟨cb', ordinary', txs', shape, bip, bundles, rest⟩ := admission.coinbase
  have same : cb = cb' := by rw [txs] at txs'; exact List.cons.inj txs' |>.1
  subst cb'
  have empty : cb.saplingSpends = [] := bundles.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := rules
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, installed, _⟩ := effects
  constructor
  · rw [txs]
    simpa [empty, csa, installed, sourceCoinbaseFold] using ordinaries_fresh ord
  · intro tx member spend selected
    rw [txs] at member
    rcases List.mem_cons.mp member with rfl | member
    · simp [empty] at selected
    · exact ordinaries_anchors ord tx member spend selected

private theorem step_source {before block receivedAt prepared receipts after}
    (step : SourcePreparedStep before block receivedAt prepared receipts after) :
    SourceFreshEntries before.sapling.nullifiers
      (block.transactions.flatMap fun tx => tx.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier)
      after.sapling.nullifiers ∧
    (∀ tx ∈ block.transactions, ∀ spend ∈ tx.saplingSpends, SourceKnownSaplingAnchor before spend.anchor) :=
  transitionEntries step.admission step.transactionEffects step.completion.choose_spec.2

structure MapInventory (blocks : List AcceptedOccurrence) (state : State) : Prop where
  nullifiers : Exact state.sapling.nullifiers (SaplingHistory.nullifiers blocks)
  unique : (SaplingHistory.nullifiers blocks).Nodup
  anchors : Exact state.sapling.anchors (anchorValues state.profile blocks)

theorem MapInventory.genesis {profile block state} (source : GenesisOrigin profile block state) :
    MapInventory [] state := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, anchors, nullifiers, _⟩ := source.2.2.2.2.2.2.2
  refine ⟨?_, by simp [SaplingHistory.nullifiers, spends], ?_⟩
  · simpa [nullifiers, SaplingHistory.nullifiers, spends] using exact_empty
  · simpa [anchors, anchorValues, source.1] using exact_empty.insert profile.consensus.genesis.emptySaplingRoot

/-- Extend the branch-local map inventory using the same installed state.
The combined Sapling authorization job has no tree or map writer. -/
theorem MapInventory.extend {blocks before block time prepared completion after raw}
    (prior : MapInventory blocks before) (binding : PreparationBinding before block prepared)
    (admission : SourceBlockAdmission before block time prepared.era prepared.feeTotal
      prepared.deferredNetChange prepared.totalSubsidy prepared.nextNsmValueBalance)
    (fold : SourcePreparedFold before block prepared) (rules : SourceCompletionRules prepared completion after) :
    MapInventory (blocks ++ [⟨raw, block, before.height + 1, PoolRoots.ofState after⟩]) after := by
  have fresh := (transitionEntries admission fold rules).1
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := rules
  obtain ⟨profile, _, _, _, _, _, _, _, _, _, _, current, anchors, _, _⟩ := effects
  have result := fresh_exact_nodup fresh prior.nullifiers prior.unique
  refine ⟨?_, ?_, ?_⟩
  · simpa [SaplingHistory.nullifiers, spends, List.flatMap_append, List.map_append,
      List.map_flatMap] using result.1
  · simpa [SaplingHistory.nullifiers, spends, List.flatMap_append, List.map_append,
      List.map_flatMap] using result.2
  · intro key value
    have result := prior.anchors.insert completion.sapling.root
    simpa [anchors, current, anchorValues, profile, binding.1, PoolRoots.ofState,
      List.mem_append, or_assoc, or_left_comm, or_comm] using result key value

theorem map_inventory {sha hash blocks state}
    (history : ShieldedHistory.SourceHistory sha hash blocks state) : MapInventory blocks state := by
  induction history with
  | genesis source => exact MapInventory.genesis source
  | step _ _ transition ih =>
      obtain ⟨_, step⟩ := transition
      exact ih.extend step.binding step.admission step.transactionEffects step.completion.choose_spec.2

/-- The count follows the receipt fold and source plan, without a tree or
cryptographic interpretation hypothesis. -/
theorem leaf_count {sha hash blocks state}
    (history : ShieldedHistory.SourceHistory sha hash blocks state) :
    state.sapling.current.leafCount = (commitments blocks).length := by
  induction history with
  | @genesis profile block state source =>
      obtain ⟨work, _, _, _, _, _, _, _, _, _, current, _⟩ := source.2.2.2.2.2.2.2
      simp [current, commitments]
  | @step blocks before raw receivedAt after projection receipts _ _ transition ih =>
      obtain ⟨prepared, step⟩ := transition
      rw [step_count step, ih]
      simp [commitments, List.flatMap_append, List.length_append]

theorem inventory {sha hash blocks state}
    (history : ShieldedHistory.SourceHistory sha hash blocks state) : Inventory blocks state := by
  have maps := map_inventory history
  exact ⟨maps.nullifiers, maps.unique, leaf_count history, maps.anchors⟩

/-- Completion selects activity by era and preserves the exact count
recurrence independently of history-MMR reset policy. -/
theorem step_lifecycle {before block receivedAt prepared receipts after}
    (step : SourcePreparedStep before block receivedAt prepared receipts after) :
    after.sapling.active = !(prepared.era = .sprout || prepared.era = .overwinter) ∧
    after.sapling.current.leafCount = before.sapling.current.leafCount +
      (block.transactions.flatMap Transaction.saplingCommitments).length ∧
    after.sapling.anchors = before.sapling.anchors.insert
      after.sapling.current.root after.sapling.current.root := by
  obtain ⟨completion, receipt, rules⟩ := step.completion
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := rules
  obtain ⟨_, _, _, _, _, _, _, _, _, _, active, current, anchors, _⟩ := effects
  exact ⟨active, step_count step, by simpa [current, step.binding.1] using anchors⟩

/-- In a pre-Sapling source era every transaction has neither stream;
the installed count is unchanged and the selected activity flag is false. -/
theorem inactive_step {before block receivedAt prepared receipts after}
    (step : SourcePreparedStep before block receivedAt prepared receipts after)
    (inactive : prepared.era = .sprout ∨ prepared.era = .overwinter) :
    (∀ tx ∈ block.transactions, tx.saplingSpends = [] ∧ tx.saplingCommitments = []) ∧
    after.sapling.active = false ∧
    after.sapling.current.leafCount = before.sapling.current.leafCount := by
  have empty : ∀ tx ∈ block.transactions, tx.saplingSpends = [] ∧ tx.saplingCommitments = [] := by
    intro tx member
    have format := (step.transactions tx member).2.1
    rcases inactive with era | era <;> simp [era, SourceTransactionFormat] at format <;> grind
  have noOutputs : block.transactions.flatMap Transaction.saplingCommitments = [] := by
    have helper : ∀ xs : List Transaction, (∀ tx ∈ xs, tx.saplingCommitments = []) →
        xs.flatMap Transaction.saplingCommitments = [] := by
      intro xs h
      induction xs with
      | nil => rfl
      | cons tx rest ih =>
          simp only [List.flatMap_cons, List.append_eq_nil_iff]
          exact ⟨h tx (by simp), ih (fun t ht => h t (by simp [ht]))⟩
    exact helper block.transactions (fun tx member => (empty tx member).2)
  have life := step_lifecycle step
  refine ⟨empty, ?_, ?_⟩
  · rcases inactive with era | era <;> simpa [era] using life.1
  · simpa [noOutputs] using life.2.1

/-- A prefix whose recorded source eras are all pre-Sapling has no Spend or
Output occurrences, an empty nullifier inventory, and a zero leaf count. -/
theorem inactive_prefix {sha hash blocks state}
    (history : ShieldedHistory.SourceHistory sha hash blocks state)
    (inactive : ∀ b ∈ blocks,
      sourceEraAt state.profile.consensus b.height = some .sprout ∨
      sourceEraAt state.profile.consensus b.height = some .overwinter) :
    spends blocks = [] ∧ commitments blocks = [] ∧ state.sapling.active = false ∧
    state.sapling.current.leafCount = 0 ∧ Exact state.sapling.nullifiers [] := by
  induction history with
  | @genesis profile block state source =>
      obtain ⟨work, _, _, _, _, _, _, _, _, active, current, anchors, nullifiers, _⟩ :=
        source.2.2.2.2.2.2.2
      refine ⟨rfl, rfl, active, ?_, ?_⟩
      · simp [current]
      · simpa [nullifiers] using exact_empty
  | @step blocks before raw receivedAt after projection receipts _ _ transition ih =>
      obtain ⟨prepared, step⟩ := transition
      obtain ⟨completion, receipt, rules⟩ := step.completion
      obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := rules
      have profile : after.profile = before.profile := by simpa [step.binding.1] using effects.1
      have prior : ∀ b ∈ blocks,
          sourceEraAt before.profile.consensus b.height = some .sprout ∨
          sourceEraAt before.profile.consensus b.height = some .overwinter := by
        intro b member
        simpa [profile] using inactive b (List.mem_append_left _ member)
      have newest := inactive ⟨raw, projection.block, before.height + 1, PoolRoots.ofState after⟩
        (by simp)
      have selected := step.admission.eraSelected
      have era : prepared.era = .sprout ∨ prepared.era = .overwinter := by
        simp only [profile] at newest
        rcases newest with h | h
        · exact Or.inl (Option.some.inj (selected.symm.trans h))
        · exact Or.inr (Option.some.inj (selected.symm.trans h))
      obtain ⟨oldSpends, oldCommitments, oldActive, oldCount, oldNullifiers⟩ := ih prior
      obtain ⟨empty, active, count⟩ := inactive_step step era
      have streams : projection.block.transactions.flatMap Transaction.saplingSpends = [] ∧
          projection.block.transactions.flatMap Transaction.saplingCommitments = [] := by
        have helper : ∀ {α : Type} (f : Transaction → List α) (xs : List Transaction),
            (∀ tx ∈ xs, f tx = []) → xs.flatMap f = [] := by
          intro α f xs h
          induction xs with
          | nil => rfl
          | cons tx rest tail =>
              simp only [List.flatMap_cons, List.append_eq_nil_iff]
              exact ⟨h tx (by simp), tail (fun tx member => h tx (by simp [member]))⟩
        exact ⟨helper _ _ (fun tx member => (empty tx member).1),
          helper _ _ (fun tx member => (empty tx member).2)⟩
      have newSpends : spends (blocks ++ [⟨raw, projection.block, before.height + 1,
          PoolRoots.ofState after⟩]) = [] := by
        simp only [spends, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        change (spends blocks ++ projection.block.transactions.flatMap Transaction.saplingSpends) = []
        simp [oldSpends, streams.1]
      have newCommitments : commitments (blocks ++ [⟨raw, projection.block, before.height + 1,
          PoolRoots.ofState after⟩]) = [] := by
        simp only [commitments, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        change (commitments blocks ++ projection.block.transactions.flatMap Transaction.saplingCommitments) = []
        simp [oldCommitments, streams.2]
      refine ⟨newSpends, newCommitments, active, by simpa [oldCount] using count, ?_⟩
      have result := (map_inventory (ShieldedHistory.SourceHistory.step
            (by assumption) (by assumption) ⟨prepared, step⟩)).nullifiers
      simpa [SaplingHistory.nullifiers, newSpends] using result

/-- Each stored nullifier comes from exactly one selected spend occurrence.
Repeated equal commitments, in contrast, are not deduplicated. -/
theorem Inventory.nullifier_origin {blocks state} (inv : Inventory blocks state)
    {key value : Hash32} (found : state.sapling.nullifiers[key]? = some value) :
    value = key ∧ ∃ (index : Nat) (spend : Zcash.Pools.Sapling.Spend),
      (spends blocks)[index]? = some spend ∧ spend.nullifier = key ∧
      ∀ (other : Nat) (otherSpend : Zcash.Pools.Sapling.Spend),
        (spends blocks)[other]? = some otherSpend →
        otherSpend.nullifier = key → other = index := by
  obtain ⟨valueEq, inKeys⟩ := (inv.nullifiers key value).mp found
  obtain ⟨spend, member, fromSpend⟩ := List.mem_map.mp inKeys
  obtain ⟨index, atSpend⟩ := List.getElem?_of_mem member
  have atKey : (SaplingHistory.nullifiers blocks)[index]? = some key := by
    simp [SaplingHistory.nullifiers, List.getElem?_map, atSpend, fromSpend]
  refine ⟨valueEq, index, spend, atSpend, fromSpend, ?_⟩
  intro other otherSpend atOther same
  have atOtherKey : (SaplingHistory.nullifiers blocks)[other]? = some key := by
    simp [SaplingHistory.nullifiers, List.getElem?_map, atOther, same]
  exact (inv.unique.getElem?_inj (List.getElem?_eq_some_iff.mp atOtherKey).1).mp
    (atOtherKey.trans atKey.symm)

/-- Anchor origins are a disjunction, not unique: equal registrations at
different cuts remain distinct possible witnesses. -/
theorem Inventory.anchor_origin {blocks state} (inv : Inventory blocks state)
    {key value : Hash32} (found : state.sapling.anchors[key]? = some value) :
    value = key ∧ (key = state.profile.consensus.genesis.emptySaplingRoot ∨
      ∃ occurrence ∈ blocks, occurrence.roots.sapling = key) := by
  obtain ⟨same, member⟩ := (inv.anchors key value).1 found
  exact ⟨same, by simpa [anchorValues, List.mem_map, eq_comm] using member⟩

theorem unrelated_anchor {before block receivedAt prepared receipts after}
    (step : SourcePreparedStep before block receivedAt prepared receipts after)
    (key : Hash32) (different : key ≠ after.sapling.current.root) :
    after.sapling.anchors[key]? = before.sapling.anchors[key]? := by
  rw [(step_lifecycle step).2.2, Std.TreeMap.getElem?_insert]
  split
  · rename_i equal
    exact False.elim (different (Std.LawfulEqCmp.eq_of_compare equal).symm)
  · rfl

/-- Unchanged keys keep their exact previous lookup, including absence. -/
theorem unrelated_nullifier {sha hash blocks before block receivedAt prepared receipts after}
    (history : ShieldedHistory.SourceHistory sha hash blocks before)
    (step : SourcePreparedStep before block receivedAt prepared receipts after) (key : Hash32)
    (unrelated : key ∉ block.transactions.flatMap (fun tx =>
      tx.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier)) :
    after.sapling.nullifiers[key]? = before.sapling.nullifiers[key]? := by
  have inv := map_inventory history
  have result := (fresh_exact_nodup (step_source step).1 inv.nullifiers inv.unique).1
  cases old : before.sapling.nullifiers[key]? with
  | none =>
      have absent := (inv.nullifiers.absent_iff key).1 old
      exact (result.absent_iff key).2 (by simp [absent, unrelated])
  | some value =>
      have oldFact := (inv.nullifiers key value).1 old
      have newFact : after.sapling.nullifiers[key]? = some key :=
        (result.contains_iff key).2 (List.mem_append_left _ oldFact.2)
      simpa [oldFact.1] using newFact

theorem accepted_parent_anchor {sha hash blocks before block receivedAt prepared receipts after}
    (history : ShieldedHistory.SourceHistory sha hash blocks before)
    (step : SourcePreparedStep before block receivedAt prepared receipts after)
    {ordinal index : Nat} {tx : Transaction} {spend : Zcash.Pools.Sapling.Spend}
    (atTx : block.transactions[ordinal]? = some tx)
    (atSpend : tx.saplingSpends[index]? = some spend) :
    before.sapling.anchors[spend.anchor]? = some spend.anchor := by
  have known := (step_source step).2 tx (List.mem_of_getElem? atTx) spend (List.mem_of_getElem? atSpend)
  cases found : before.sapling.anchors[spend.anchor]? with
  | none => simp [SourceKnownSaplingAnchor, found] at known
  | some value =>
      have equal := ((map_inventory history).anchors spend.anchor value).mp found
      simp [equal.1]

theorem MapInventory.nullifierCut {blocks : List AcceptedOccurrence} {before after : State} {block : Block}
    (inv : MapInventory blocks before)
    (fresh : SourceFreshEntries before.sapling.nullifiers
      (block.transactions.flatMap fun tx => tx.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier)
      after.sapling.nullifiers)
    {ordinal index : Nat} {tx : Transaction} {spend : Zcash.Pools.Sapling.Spend}
    (atTx : block.transactions[ordinal]? = some tx)
    (atSpend : tx.saplingSpends[index]? = some spend) :
    ∃ cut : HashSet,
      Exact cut (SaplingHistory.nullifiers blocks ++
        ((block.transactions.take ordinal).flatMap fun tx =>
          tx.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier) ++
        (tx.saplingSpends.take index).map Zcash.Pools.Sapling.Spend.nullifier) ∧
      cut[spend.nullifier]? = none ∧ after.sapling.nullifiers[spend.nullifier]? = some spend.nullifier := by
  have installed := (fresh_exact_nodup fresh inv.nullifiers inv.unique).1
  obtain ⟨txBound, txEq⟩ := List.getElem?_eq_some_iff.mp atTx
  obtain ⟨spBound, spEq⟩ := List.getElem?_eq_some_iff.mp atSpend
  have txSplit : block.transactions.take ordinal ++ tx :: block.transactions.drop (ordinal + 1) =
      block.transactions := by
    rw [← txEq, ← List.drop_eq_getElem_cons txBound, List.take_append_drop]
  have spendSplit : tx.saplingSpends.take index ++ spend :: tx.saplingSpends.drop (index + 1) =
      tx.saplingSpends := by
    rw [← spEq, ← List.drop_eq_getElem_cons spBound, List.take_append_drop]
  rw [← txSplit, List.flatMap_append, List.flatMap_cons, ← spendSplit,
    List.map_append, List.map_cons, ← List.append_assoc] at fresh
  have splitFresh : SourceFreshEntries before.sapling.nullifiers
      (((block.transactions.take ordinal).flatMap fun t =>
          t.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier) ++
        (tx.saplingSpends.take index).map Zcash.Pools.Sapling.Spend.nullifier ++
        spend.nullifier :: ((tx.saplingSpends.drop (index + 1)).map Zcash.Pools.Sapling.Spend.nullifier ++
          (block.transactions.drop (ordinal + 1)).flatMap fun t =>
            t.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier)) after.sapling.nullifiers := by
    simpa [List.append_assoc] using fresh
  obtain ⟨cut, leading, absent, _⟩ := fresh_cut splitFresh
  have exactCut := (fresh_exact_nodup leading inv.nullifiers inv.unique).1
  refine ⟨cut, by simpa [List.append_assoc] using exactCut, absent, ?_⟩
  apply (installed.contains_iff spend.nullifier).2
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨tx, List.mem_of_getElem? atTx,
    List.mem_map_of_mem (List.mem_of_getElem? atSpend)⟩

theorem accepted_nullifier_cut {sha hash blocks before block receivedAt prepared receipts after}
    (history : ShieldedHistory.SourceHistory sha hash blocks before)
    (step : SourcePreparedStep before block receivedAt prepared receipts after)
    {ordinal index : Nat} {tx : Transaction} {spend : Zcash.Pools.Sapling.Spend}
    (atTx : block.transactions[ordinal]? = some tx)
    (atSpend : tx.saplingSpends[index]? = some spend) :
    ∃ cut : HashSet,
      Exact cut (SaplingHistory.nullifiers blocks ++
        ((block.transactions.take ordinal).flatMap fun tx =>
          tx.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier) ++
        (tx.saplingSpends.take index).map Zcash.Pools.Sapling.Spend.nullifier) ∧
      cut[spend.nullifier]? = none ∧ after.sapling.nullifiers[spend.nullifier]? = some spend.nullifier :=
  (map_inventory history).nullifierCut (step_source step).1 atTx atSpend

private theorem flatMap_at {α β : Type} (xs : List α) (f : α → List β)
    {i j : Nat} {x : α} {y : β} (atX : xs[i]? = some x) (atY : (f x)[j]? = some y) :
    (xs.flatMap f)[((xs.take i).flatMap f).length + j]? = some y := by
  induction xs generalizing i with
  | nil => simp at atX
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atX
      subst x
      simp only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add,
        List.flatMap_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.mp atY).1]
      exact atY
    | succ i =>
      simp only [List.getElem?_cons_succ] at atX
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
      rw [List.getElem?_append_right (by omega)]
      simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using ih atX

theorem commitment_at_next {blocks : List AcceptedOccurrence} {next : AcceptedOccurrence}
    {ordinal index : Nat} {tx : Transaction} {cmu : Hash32}
    (atTx : next.block.transactions[ordinal]? = some tx)
    (atOutput : tx.saplingCommitments[index]? = some cmu) :
    (commitments (blocks ++ [next]))[(commitments blocks).length +
      ((next.block.transactions.take ordinal).flatMap Transaction.saplingCommitments).length + index]? = some cmu := by
  have found := flatMap_at next.block.transactions Transaction.saplingCommitments atTx atOutput
  simp only [commitments, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.getElem?_append_right (by omega)]
  simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using found

end Zcash.Chain.Historical.SaplingHistory
