module

public import Zcash.Chain.Historical.SaplingFixedProofs
public import Zcash.Chain.Historical.SaplingReadbackProofs
public import Zcash.Chain.Historical.SaplingBalanceProofs

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open Zcash.Pools.Sapling.NoteTree (Pedersen Node)
open Zcash.Chain.Historical SaplingHistory PoolLedger
open Zcash.Accounting.PoolEffects
open CheckedHistory (AcceptedOccurrence)
open SaplingTreeValidation (TreeRepresents InitialRootAgreement)
open SaplingAuthorization
open ActionAuthorization (TxView)
open MixedBlockValidation (Accepted)

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {p : Pedersen}
  {blocks : List AcceptedOccurrence} {before : State} {raw : ByteArray} {time : Nat} {result : Accepted}
  {ordinal index : Nat} {tx : Transaction} {transaction : TxView} {spend : Zcash.Pools.Sapling.Spend} {cmu : Hash32}

/-- Independent of Spend count and of all modern-pool positions. -/
def saplingPosition (blocks : List AcceptedOccurrence) (block : Block) (ordinal index : Nat) : Nat :=
  (commitments blocks).length + ((block.transactions.take ordinal).flatMap Transaction.saplingCommitments).length + index

private theorem earlierField {α β} {xs : List α} {ys : α → List β} {i j localIndex : Nat}
    {x : α} (atX : xs[i]? = some x) (valid : localIndex < (ys x).length) (lt : i < j) :
    ((xs.take i).flatMap ys).length + localIndex < ((xs.take j).flatMap ys).length := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp atX
  have enough : ((xs.take (i + 1)).flatMap ys).length ≤ ((xs.take j).flatMap ys).length := by
    have split := List.take_append_drop (i + 1) (xs.take j)
    rw [List.take_take, Nat.min_eq_left lt] at split
    have lengths := congrArg (fun l => (l.flatMap ys).length) split
    simp only [List.flatMap_append, List.length_append] at lengths
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq lengths)
  rw [List.take_add_one, atX, List.flatMap_append, List.length_append] at enough
  simp only [Option.toList_some, List.flatMap_singleton] at enough
  omega

/-- Distinct original coordinates are strictly ordered even if their payloads
are identical. No injectivity of `cmu`, transaction ids or roots is needed. -/
theorem saplingPosition_lt {n m other j : Nat} {b c : AcceptedOccurrence}
    (atBlock : blocks[n]? = some b) (atTx : b.block.transactions[ordinal]? = some tx)
    (selected : tx.saplingCommitments[index]? = some cmu)
    (order : n < m ∨ (n = m ∧ b = c ∧ (ordinal < other ∨ (ordinal = other ∧ index < j)))) :
    saplingPosition (blocks.take n) b.block ordinal index < saplingPosition (blocks.take m) c.block other j := by
  unfold saplingPosition
  rcases order with earlier | ⟨rfl, rfl, next | ⟨rfl, later⟩⟩
  · have placed := commitment_at_next (blocks := []) (next := b) atTx selected
    have bound := (List.getElem?_eq_some_iff.mp placed).1
    simp only [commitments, List.nil_append, List.flatMap_nil, List.length_nil, Nat.zero_add,
      List.flatMap_singleton] at bound
    have strict := earlierField (ys := fun a => a.block.transactions.flatMap Transaction.saplingCommitments)
      atBlock bound earlier
    unfold commitments
    omega
  · have strict := earlierField (ys := Transaction.saplingCommitments) atTx
      (List.getElem?_eq_some_iff.mp selected).1 next
    omega
  · omega

/-- Resolve every selected leaf even after subsequent blocks, including when
an identical encoding appears elsewhere in the tree. -/
theorem FixedSaplingHistory.outputAt (history : FixedSaplingHistory sha hash p blocks before)
    (initial : InitialRootAgreement p before.profile) {n : Nat} {block : AcceptedOccurrence}
    (atBlock : blocks[n]? = some block) (atTx : block.block.transactions[ordinal]? = some tx)
    (selected : tx.saplingCommitments[index]? = some cmu) :
    block.height = n + 1 ∧
    (∃ projection, projection.block = block.block ∧
      MixedBlockProjection.Source sha hash ⟨block.raw, 0, block.raw.size⟩ projection ∧
      OutputSite block.raw projection.view ordinal index cmu) ∧
    ∃ leaves node, leaves.map encodeBase = commitments blocks ∧ TreeRepresents p leaves before.sapling.current ∧
      leaves[saplingPosition (blocks.take n) block.block ordinal index]? = some node ∧ decodeBase cmu = some node := by
  have src := history.mixed.sourceShieldedHistory
  refine ⟨src.chronological.2 n block atBlock, historicalOutputReadback src atBlock atTx selected, ?_⟩
  have placed := commitment_at_next (blocks := blocks.take n) (next := block) atTx selected
  have bound := (List.getElem?_eq_some_iff.mp placed).1
  have layout : blocks.take n ++ [block] ++ blocks.drop (n + 1) = blocks := by
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp atBlock
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons h, List.take_append_drop]
  let pos := saplingPosition (blocks.take n) block.block ordinal index
  have found : (commitments blocks)[pos]? = some cmu := by
    have split : commitments (blocks.take n ++ [block]) ++ commitments (blocks.drop (n+1)) = commitments blocks := by
      unfold commitments; rw [← List.flatMap_append, layout]
    have fits : pos < (commitments (blocks.take n ++ [block])).length := bound
    rw [← split, List.getElem?_append_left fits]
    exact placed
  obtain ⟨leaves, encoded, tree⟩ := history.tree initial
  rw [← encoded, List.getElem?_map] at found
  cases nodeAt : leaves[pos]? with
  | none => simp [nodeAt] at found
  | some node =>
    have value : encodeBase node = cmu := by simpa [nodeAt] using found
    exact ⟨leaves, node, encoded, tree, nodeAt, value ▸ decodeBase_encodeBase node⟩

/-- The selected anchor is resolved *only* against the accepted parent.
The insertion cut instead includes candidate transaction and Spend prefixes. -/
def SaplingSpendAt (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation) (p : Pedersen)
    (blocks : List AcceptedOccurrence) (before : State) (raw : ByteArray) (result : Accepted)
    (ordinal index : Nat) (tx : Transaction) (spend : Zcash.Pools.Sapling.Spend) : Prop :=
  SpendSite raw result.commitments.projection.view ordinal index spend ∧
  before.sapling.anchors[spend.anchor]? = some spend.anchor ∧
  (∃ n cut, (anchorValues before.profile blocks)[n]? = some spend.anchor ∧
    FixedSaplingHistory sha hash p (blocks.take n) cut ∧ cut.profile = before.profile ∧
    cut.height = n ∧ cut.sapling.current.root = spend.anchor ∧ SaplingHistory.Inventory (blocks.take n) cut ∧
    SaplingTreeAt p (blocks.take n) cut) ∧
  ∃ cut : HashSet, ShieldedInventory.Exact cut (nullifiers blocks ++
    ((result.commitments.projection.block.transactions.take ordinal).flatMap fun t =>
      t.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier) ++
    (tx.saplingSpends.take index).map Zcash.Pools.Sapling.Spend.nullifier) ∧
    cut[spend.nullifier]? = none ∧ result.after.sapling.nullifiers[spend.nullifier]? = some spend.nullifier

theorem FixedSaplingStep.spendAt (history : FixedSaplingHistory sha hash p blocks before)
    (observed : FixedSaplingStep sha hash p before raw time result) (initial : InitialRootAgreement p before.profile)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (selected : tx.saplingSpends[index]? = some spend) :
    SaplingSpendAt sha hash p blocks before raw result ordinal index tx spend := by
  have src := history.mixed.sourceShieldedHistory
  have step := (observed.observation.poolComposition history.mixed.poolHistory.1).1
  have lookup := accepted_parent_anchor src step.accepted atTx selected
  exact ⟨spendReadback step.original.1.commitments.projection atTx selected, lookup,
    (history.anchorTree initial lookup).2, accepted_nullifier_cut src step.accepted atTx selected⟩

/-- Public accounting, not an extraction or hidden-balance assertion. The
receipt is paired by the actual prepared job and its observed batch. -/
structure AccountedSaplingUse (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List AcceptedOccurrence) (before : State) (raw : ByteArray) (time : Nat) (result : Accepted)
    (ordinal : Nat) (tx : Transaction) (transaction : TxView) (source : Occurrence) (receipt : Receipt)
    (plan : Plan) : Prop where
  use : AcceptedUse hash result raw source receipt plan
  same : source.transaction = transaction
  owner : source.job.txIndex = ordinal
  balance : tx.saplingBalance = source.balance
  flow : (PoolEffects.sourceContributions tx source.job.previousOutputs).sapling.delta = -source.balance
  composition : SourceMixedPoolComposition sha hash before raw time result
  ledger : SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after
  installed : result.after.sapling.valueBalance = before.sapling.valueBalance + result.prepared.saplingDelta
  position : SaplingPosition sha hash blocks before raw result ordinal tx source source.balance

theorem FixedSaplingStep.accounted (history : FixedSaplingHistory sha hash p blocks before)
    (observed : FixedSaplingStep sha hash p before raw time result)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (present : semanticHasSaplingBundle tx = true) :
    ∃ source receipt plan, AccountedSaplingUse sha hash blocks before raw time result ordinal tx transaction source receipt plan := by
  obtain ⟨source, receipt, original, same, owner, serialized, paired, shape, composition, ledger, installed, position⟩ :=
    observed.observation.saplingAccounting history.mixed atTx indexed present
  obtain ⟨plan, use⟩ := observed.observation.saplingUse original paired shape
  refine ⟨source, receipt, plan, use, same, owner, serialized, ?_, composition, ledger, installed, ?_⟩
  · rw [PoolEffects.sourceContributions_sound.sapling, Flow.ofBalance_delta, serialized]
  · rcases position with ⟨zero, prefixProof⟩ | ⟨positive, derived, prior, next, after, start, flows, fee,
        coinbase, leading, trailing, lf, tf, lfees, tfees, _, _, _, _, layout, count, _, _, checked,
        first, selected, last, delta, flow, step⟩
    · have context := original.context
      rw [owner, zero, V5SignatureDigest.sourcePreparedFold_coinbase_context composition.accepted.transactionEffects] at context
      exact .inl ⟨zero, (Option.some.inj context).symm, prefixProof⟩
    · exact .inr ⟨positive, derived, prior, next, after, start, flows, fee, coinbase, leading, trailing,
        lf, tf, lfees, tfees, layout, count, checked, first, selected, last, delta, flow, step⟩

/-- Every selected V5/V6 Spend has a plan row. The nullifier, shared anchor,
proof and signature belong to this particular occurrence and actual batch. -/
theorem FixedSaplingStep.verifiedSpend (history : FixedSaplingHistory sha hash p blocks before)
    (observed : FixedSaplingStep sha hash p before raw time result) (initial : InitialRootAgreement p before.profile)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (selected : tx.saplingSpends[index]? = some spend) :
    SaplingSpendAt sha hash p blocks before raw result ordinal index tx spend ∧
    ∃ source receipt plan, ∃ (inputs : SpendInputs), ∃ proof signature,
      AccountedSaplingUse sha hash blocks before raw time result ordinal tx transaction source receipt plan ∧
      plan.spends[index]? = some inputs ∧ inputs.nullifier = spend.nullifier ∧ decodeBase spend.anchor = some inputs.anchor ∧
      source.component.spendProofs[index]? = some proof ∧ source.component.spendAuthSigs[index]? = some signature ∧
      (plan.batch source).anchor = some spend.anchor ∧
      (plan.batch source).spends[index]? = some (spendCall raw inputs (proof, signature)) := by
  refine ⟨observed.spendAt history initial atTx selected, ?_⟩
  have present : semanticHasSaplingBundle tx = true := by
    cases h : tx.saplingSpends with
    | nil => simp [h] at selected
    | cons => simp [semanticHasSaplingBundle, h]
  obtain ⟨source, receipt, plan, accounted⟩ := observed.accounted history atTx indexed present
  obtain ⟨row, span, rowAt, anchor, nullifier⟩ := modernSpendAt accounted.composition.original.1.commitments.projection atTx indexed selected
  rw [← accounted.same] at rowAt anchor
  have bound : index < plan.spends.length := by
    rw [← accounted.use.inputs.spends.lengths]; exact (List.getElem?_eq_some_iff.mp rowAt).1
  have placed := List.getElem?_eq_getElem bound
  obtain ⟨view, proof, sig, _, _, _, _, _, _, found, related, hp, hs, _, _, _, _, _, _, call, _, shared⟩ :=
    accounted.use.inputs.spendAt accounted.use.original placed
  have eq : view = row := Option.some.inj (found.symm.trans rowAt)
  subst view
  have extracted := related.shared
  change source.component.anchor = _ at anchor
  rw [anchor] at extracted shared
  exact ⟨source, receipt, plan, _, proof, sig, accounted, placed, related.nullifier.trans nullifier,
    extracted, hp, hs, shared, call⟩

/-- The field element supplied to the actual Output call is the element at
the global index in the installed, history-derived tree. -/
theorem FixedSaplingStep.verifiedOutput (history : FixedSaplingHistory sha hash p blocks before)
    (observed : FixedSaplingStep sha hash p before raw time result) (initial : InitialRootAgreement p before.profile)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (selected : tx.saplingCommitments[index]? = some cmu) :
    OutputSite raw result.commitments.projection.view ordinal index cmu ∧
    ∃ source receipt plan, ∃ (inputs : OutputInputs), ∃ proof, ∃ leaves : List Node,
      AccountedSaplingUse sha hash blocks before raw time result ordinal tx transaction source receipt plan ∧
      plan.outputs[index]? = some inputs ∧ decodeBase cmu = some inputs.cmu ∧
      source.component.outputProofs[index]? = some proof ∧
      (plan.batch source).outputs[index]? = some (outputCall raw inputs proof) ∧
      leaves.map encodeBase = commitments (blocks ++ [saplingRecord before raw result]) ∧
      TreeRepresents p leaves result.after.sapling.current ∧
      leaves[saplingPosition blocks result.commitments.projection.block ordinal index]? = some inputs.cmu := by
  have present : semanticHasSaplingBundle tx = true := by
    cases h : tx.saplingCommitments with
    | nil => simp [h] at selected
    | cons => simp [semanticHasSaplingBundle, h]
  obtain ⟨source, receipt, plan, accounted⟩ := observed.accounted history atTx indexed present
  have src := accounted.composition.original.1.commitments.projection
  obtain ⟨row, rowAt, value⟩ := modernOutputAt src atTx indexed selected
  rw [← accounted.same] at rowAt
  have bound : index < plan.outputs.length := by
    rw [← accounted.use.inputs.outputs.lengths]; exact (List.getElem?_eq_some_iff.mp rowAt).1
  have placed := List.getElem?_eq_getElem bound
  obtain ⟨view, proof, _, _, _, _, found, related, hp, _, _, _, _, call, _⟩ :=
    accounted.use.inputs.outputAt accounted.use.original placed
  have eq : view = row := Option.some.inj (found.symm.trans rowAt)
  subst view
  have decoded := related.cmu
  rw [value] at decoded
  let block := saplingRecord before raw result
  have last : (blocks ++ [block])[blocks.length]? = some block := by simp
  obtain ⟨_, _, leaves, node, encoded, represented, installed, canonical⟩ :=
    (history.step observed).outputAt (by rw [observed.frame.1]; exact initial) last atTx selected
  rw [List.take_left, Option.some.inj (canonical.symm.trans decoded)] at installed
  exact ⟨outputReadback src atTx selected, source, receipt, plan, _, proof, leaves, accounted, placed,
    decoded, hp, call, encoded, represented, installed⟩

end Zcash.Validation.Historical.UtxoProvenance
