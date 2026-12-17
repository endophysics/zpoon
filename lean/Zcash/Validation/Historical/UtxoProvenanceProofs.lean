module

public import Zcash.Validation.Historical.UtxoProvenanceSpec
public import Zcash.Validation.Historical.UtxoOperationsProofs
public import Zcash.Validation.Historical.AdmissionSpec

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Network.Historical (Consensus)
open Zcash.Primitives.Historical (Block)

/-- The two source witnesses describe one transition: freshness is not
inferred from the value-installation relation alone. -/
theorem ordinary_provenance {state : State} {height : Nat} {before after : Fold}
    {transactions : List Transaction} {events : Trace}
    (steps : SourceOrdinaries state height before transactions after)
    (fresh : SourceOrdinaryInsertionsFresh state.profile.consensus height before.utxos transactions after.utxos)
    (initial : Inventory events before.utxos) (ordinal : Nat) :
    ∃ final contexts, OrdinaryTrace state.profile.consensus height ordinal events transactions final contexts ∧
      Inventory final after.utxos ∧
      after.contextsRev = (contexts.map (List.map fun coin => coin.coin.output)).reverse ++ before.contextsRev := by
  induction steps generalizing events ordinal with
  | empty => exact ⟨events, [], .empty, initial, by simp⟩
  | @append first middle last tx rest step following ih =>
    obtain ⟨spent, previous, total, spentCoinbase, _, _, resolved, _, _, outputs, context, _⟩ :=
      step.spendAndReplace
    obtain ⟨otherSpent, otherMiddle, _, _, _, otherResolved, freshOutputs, freshTail⟩ := fresh
    have sameSpent := (resolved_deterministic resolved otherResolved).1
    subst otherSpent
    have sameMiddle := insertion_deterministic outputs freshOutputs
    subst otherMiddle
    obtain ⟨consumed, prior, resolvedTrace, spentInventory, projected⟩ :=
      resolved_provenance resolved initial ordinal 0
    obtain ⟨inserted, installedTrace, nextInventory⟩ := insertion_provenance freshOutputs spentInventory ordinal
    obtain ⟨final, contexts, tailTrace, finalInventory, tailContexts⟩ := ih freshTail nextInventory (ordinal + 1)
    refine ⟨final, prior :: contexts, .cons resolvedTrace installedTrace tailTrace, finalInventory, ?_⟩
    simp [tailContexts, context, ← projected, List.append_assoc]

/-- Source preparation constructs the exact candidate inventory and every
context. No lookup is performed against the finished candidate table. -/
theorem prepared_provenance {state : State} {block : Block} {prepared : Prepared} {events : Trace}
    (fold : SourcePreparedFold state block prepared) (fresh : SourceNoOutputOverwrite state block prepared)
    (initial : Inventory events state.utxos) : PreparedTrace events state block prepared := by
  obtain ⟨coinbase, ordinary, table, _, _, _, folded, transactions, output, _, _, _, _, _, steps,
    candidate, _, _, _, _, contexts, _⟩ := fold
  obtain ⟨sameCoinbase, sameOrdinary, otherTable, otherTransactions, freshOutput, freshSteps⟩ := fresh
  obtain ⟨rfl, rfl⟩ := List.cons.inj (transactions.symm.trans otherTransactions)
  have sameTable := insertion_deterministic output freshOutput
  subst otherTable
  obtain ⟨inserted, coinbaseTrace, coinbaseInventory⟩ := insertion_provenance freshOutput initial 0
  rw [candidate] at freshSteps
  obtain ⟨final, prior, ordinaryTrace, inventory, reverseContexts⟩ :=
    ordinary_provenance steps freshSteps coinbaseInventory 1
  refine ⟨final, [] :: prior, ?_, candidate ▸ inventory, ?_⟩
  · rw [transactions]
    exact .block coinbaseTrace ordinaryTrace
  · rw [contexts, reverseContexts, List.reverse_append, List.reverse_reverse]
    rfl

private theorem SourceOrdinaries.ordinaryAt {state : State} {height : Nat} {before after : Fold}
    {transactions : List Transaction} (folded : SourceOrdinaries state height before transactions after)
    {ordinal : Nat} {tx : Transaction} (found : transactions[ordinal]? = some tx) :
    isCoinbase tx = false := by
  induction folded generalizing ordinal with
  | empty => simp at found
  | append step _ ih =>
    cases ordinal with
    | zero =>
      simp at found
      subst tx
      exact step.ordinary
    | succ ordinal => exact ih (by simpa using found)

/-- Coinbase recognition comes from successful source admission, not merely
from observing that a coin was installed with the positional coinbase flag. -/
theorem prepared_creator_layout {state : State} {block : Block} {prepared : Prepared} {receivedAt : Nat}
    (admission : SourceBlockAdmission state block receivedAt prepared.era prepared.feeTotal
      prepared.deferredNetChange prepared.totalSubsidy prepared.nextNsmValueBalance)
    (folded : SourcePreparedFold state block prepared) : CreatorLayout block.transactions := by
  obtain ⟨headerCoinbase, _, blockEq, ⟨input, single, hash, index, _, _⟩, _⟩ := admission.coinbase
  obtain ⟨coinbase, ordinary, _, _, _, _, _, transactions, _, _, _, _, _, _, steps, _⟩ := folded
  obtain ⟨rfl, _⟩ := List.cons.inj (blockEq.symm.trans transactions)
  rw [transactions]
  intro ordinal tx found
  cases ordinal with
  | zero =>
    simp at found
    subst tx
    simp [isCoinbase, single, Zcash.Types.OutPoint.isNull, Zcash.Types.Hash32.zero, hash, index]
  | succ ordinal =>
    simpa using SourceOrdinaries.ordinaryAt steps (ordinal := ordinal) (tx := tx) (by simpa using found)

theorem CreatedBy.location_eq {height ordinal : Nat} {coinbase : Bool} {tx : Transaction} {origin : Creation}
    (created : CreatedBy height ordinal coinbase tx origin) :
    origin.location.height = height ∧ origin.location.transaction = ordinal := by
  obtain ⟨_, _, _, _, _, rfl⟩ := created
  exact ⟨rfl, rfl⟩

/-- Every field of the retained coin comes from this exact output occurrence. -/
theorem CreatedBy.fields {height ordinal : Nat} {coinbase : Bool} {tx : Transaction} {origin : Creation}
    (created : CreatedBy height ordinal coinbase tx origin) :
    tx.outputs[origin.location.index]? = some origin.coin.output ∧ SourceSpendable origin.coin.output ∧
      origin.coin.point.hash = tx.hash ∧ origin.coin.point.index.toNat = origin.location.index ∧
      origin.coin.originHeight = height ∧ origin.coin.coinbase = coinbase ∧ origin.coin.originVersion = tx.version := by
  obtain ⟨index, output, bounded, found, keep, rfl⟩ := created
  exact ⟨found, keep, rfl, creation_index bounded, rfl, rfl, rfl⟩

private theorem Insert.retained_or_created {tx : Transaction} {height ordinal : Nat} {coinbase : Bool}
    {before after : Trace} {origin : Creation}
    (installed : Insert tx height ordinal coinbase 0 before tx.outputs after) (live : Live after origin) :
    Live before origin ∨ CreatedBy height ordinal coinbase tx origin := by
  obtain prior | ⟨index, output, bounded, found, eligible, made⟩ := installed.live_origin live
  · exact .inl prior
  · exact .inr ⟨index, output, by simpa using bounded, found, eligible, by simpa using made⟩

/-- Every surviving new ordinary output has its precise source ordinal,
including after an arbitrary prefix and irrespective of equal payloads. -/
theorem OrdinaryTrace.live_origin {consensus : Consensus} {height ordinal : Nat}
    {before after : Trace} {transactions : List Transaction} {contexts : List (List Creation)} {origin : Creation}
    (trace : OrdinaryTrace consensus height ordinal before transactions after contexts) (live : Live after origin) :
    Live before origin ∨ ∃ offset tx, transactions[offset]? = some tx ∧
      CreatedBy height (ordinal + offset) false tx origin := by
  induction trace with
  | empty => exact .inl live
  | @cons ordinal events consumed previous tx inserted txs final prior resolved outputs rest ih =>
    obtain retained | ⟨offset, source, found, created⟩ := ih live
    · obtain still | made := outputs.retained_or_created retained
      · exact .inl (resolved.live_before still)
      · exact .inr ⟨0, tx, rfl, by simpa using made⟩
    · exact .inr ⟨offset + 1, source, by simpa using found,
        by simpa only [Nat.add_assoc, Nat.add_comm 1 offset] using created⟩

/-- The accepted cut contains no record from a future or unrelated block. -/
theorem BlockTrace.live_origin {consensus : Consensus} {height : Nat} {before after : Trace}
    {transactions : List Transaction} {contexts : List (List Creation)} {origin : Creation}
    (trace : BlockTrace consensus height before transactions after contexts) (live : Live after origin) :
    Live before origin ∨ CreatedIn height transactions origin := by
  cases trace with
  | @block coinbase initial inserted ordinary final prior added next =>
    obtain retained | ⟨offset, tx, found, made⟩ := next.live_origin live
    · obtain still | made := added.retained_or_created retained
      · exact .inl still
      · exact .inr ⟨0, coinbase, rfl, made⟩
    · exact .inr ⟨offset + 1, tx, by simpa using found,
        by simpa [Nat.add_comm 1 offset] using made⟩

private theorem OrdinaryTrace.at_context {consensus : Consensus} {height ordinal : Nat}
    {before after : Trace} {transactions : List Transaction} {contexts : List (List Creation)}
    (trace : OrdinaryTrace consensus height ordinal before transactions after contexts) {offset : Nat}
    {previous : List Creation} (found : contexts[offset]? = some previous) :
    ∃ tx atCut spent prior, transactions[offset]? = some tx ∧
      OrdinaryTrace consensus height ordinal before (transactions.take offset) atCut prior ∧
      Resolve consensus height (ordinal + offset) 0 atCut tx.inputs spent previous := by
  induction trace generalizing offset with
  | empty => simp at found
  | @cons ordinal initial spent head tx inserted txs final sets resolved outputs rest ih =>
    cases offset with
    | zero =>
      have eq : head = previous := Option.some.inj (by simpa using found)
      subst previous
      exact ⟨tx, initial, spent, [], rfl, .empty, by simpa using resolved⟩
    | succ index =>
      obtain ⟨selected, atCut, consumed, prior, source, earlierSteps, selectedInputs⟩ := ih (by simpa using found)
      refine ⟨selected, atCut, consumed, head :: prior, ?_, ?_, ?_⟩
      · simpa using source
      · simpa using (OrdinaryTrace.cons resolved outputs earlierSteps)
      · simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 index] using selectedInputs

theorem BlockTrace.at_context {consensus : Consensus} {height : Nat} {initial final : Trace}
    {transactions : List Transaction} {contexts : List (List Creation)}
    (trace : BlockTrace consensus height initial transactions final contexts) {ordinal : Nat}
    {previous : List Creation} (found : contexts[ordinal]? = some previous) :
    ∃ tx, transactions[ordinal]? = some tx ∧ BlockContext consensus height initial transactions ordinal tx previous := by
  cases trace with
  | @block coinbase initial inserted ordinary final prior added steps =>
    cases ordinal with
    | zero =>
      have eq : ([] : List Creation) = previous := Option.some.inj (by simpa using found)
      exact ⟨coinbase, rfl, .inl ⟨rfl, rfl, eq.symm⟩⟩
    | succ offset =>
      obtain ⟨tx, atCut, spent, earlier, source, earlierSteps, resolved⟩ := steps.at_context (by simpa using found)
      refine ⟨tx, by simpa using source, .inr ⟨coinbase, ordinary, offset, inserted, atCut,
        spent, earlier, rfl, rfl, source, added, earlierSteps, ?_⟩⟩
      simpa only [Nat.succ_eq_add_one, Nat.add_comm 1 offset] using resolved

theorem PreparedTrace.contextAt {state : State} {block : Block} {prepared : Prepared} {initial : Trace}
    (trace : PreparedTrace initial state block prepared) {ordinal : Nat} {previous : List Output}
    (selected : prepared.scriptContexts[ordinal]? = some previous) :
    ∃ tx origins, block.transactions[ordinal]? = some tx ∧
      BlockContext state.profile.consensus (state.height + 1) initial block.transactions ordinal tx origins ∧
      previous = origins.map (fun origin => origin.coin.output) := by
  obtain ⟨final, contexts, traced, _, outputs⟩ := trace
  rw [outputs, List.getElem?_map] at selected
  cases found : contexts[ordinal]? with
  | none => simp [found] at selected
  | some origins =>
    obtain ⟨tx, source, context⟩ := traced.at_context found
    exact ⟨tx, origins, source, context, (Option.some.inj (by simpa [found] using selected)).symm⟩

/-- An actual selected context can only consume a live parent occurrence or
an earlier creation in the same candidate, never the selected or a later
transaction's own future output. -/
theorem BlockContext.live_origin {consensus : Consensus} {height ordinal : Nat}
    {initial : Trace} {transactions : List Transaction} {tx : Transaction} {previous : List Creation}
    (context : BlockContext consensus height initial transactions ordinal tx previous)
    {origin : Creation} (member : origin ∈ previous) :
    Live initial origin ∨ ∃ earlier < ordinal, ∃ source,
      transactions[earlier]? = some source ∧ CreatedBy height earlier (earlier == 0) source origin := by
  obtain ⟨_, _, rfl⟩ | ⟨coinbase, ordinary, offset, inserted, beforeInput, _, _, rfl, rfl, _, added, earlierSteps, resolved⟩ := context
  · simp at member
  obtain prior | ⟨index, source, found, made⟩ := earlierSteps.live_origin (resolved.member_live_before member)
  · obtain parent | made := added.retained_or_created prior
    · exact .inl parent
    · exact .inr ⟨0, Nat.zero_lt_succ _, coinbase, rfl, made⟩
  · have bounded : index < offset := by
      have b := (List.getElem?_eq_some_iff.mp found).1
      simp only [List.length_take] at b
      omega
    have atSource : ordinary[index]? = some source := by
      simpa [List.getElem?_take, bounded] using found
    exact .inr ⟨index + 1, Nat.add_lt_add_right bounded 1, source, by simpa using atSource,
      by simpa [Nat.add_comm 1 index] using made⟩

end Zcash.Validation.Historical.UtxoProvenance
