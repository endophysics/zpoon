module

public import Zcash.Chain.Historical.ShieldedMixedProofs
public import Zcash.Chain.Historical.NoteTreeActionProofs

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Orchard.NoteTree
open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful)
open Zcash.Commitments.History (HashCall)
open CheckedHistory (AcceptedOccurrence PoolRoots)

/-- The actual mixed route with one Sinsemilla interpretation fixed for all
steps. The staged constructor retains the same resource and truth domains as
`MixedStepObservation`. -/
inductive FixedNoteStep (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (sinsemilla : Sinsemilla) (before : State) (raw : ByteArray) (receivedAt : Nat)
    (result : MixedBlockValidation.Accepted) : Prop where
  | pure {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen} {scope : MixedBlockValidation.Prepared} {receipts : List Receipt} :
      MixedBlockValidation.prepare sha hash before ⟨raw, 0, raw.size⟩ receivedAt = .ok scope →
      MixedBlockValidation.finish hash sinsemilla pedersen scope receipts = .ok result →
      FixedNoteStep sha hash sinsemilla before raw receivedAt result
  | staged {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen} {scope : MixedBlockValidation.Prepared} {receipts : List Receipt}
      {plan : MixedBlockProjection.Plan}
      (shaExchange : List Sha256.Batch.Request → List Sha256.Batch.Reply)
      (blakeExchange : List Request → List Reply)
      (shaTruth : ∀ requests, Sha256.Batch.Truthful sha requests (shaExchange requests))
      (blakeTruth : ∀ requests, Truthful hash requests (blakeExchange requests))
      (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
      (historyTruth : ∀ call request replies, historyExchange call request = .ok replies →
        Truthful hash [request] replies)
      (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
      (noteTruth : NoteTreeStaged.Truthful sinsemilla noteExchange)
      (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
      (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange) (job noteJob : Nat) :
      MixedBlockProjection.planExact ⟨raw, 0, raw.size⟩ = .ok plan →
      MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () →
      MixedBlockCommitments.Staged.ResourceBound plan →
      MixedBlockValidation.prepareExactM (m := Id) shaExchange blakeExchange job before
        ⟨raw, 0, raw.size⟩ receivedAt = .ok scope →
      MixedBlockValidation.finishM (m := Id) blakeExchange historyExchange noteExchange saplingExchange job noteJob
        scope receipts = .ok result →
      FixedNoteStep sha hash sinsemilla before raw receivedAt result

theorem FixedNoteStep.observation {sha hash sinsemilla before raw receivedAt result}
    (step : FixedNoteStep sha hash sinsemilla before raw receivedAt result) :
    MixedStepObservation sha hash before raw receivedAt result := by
  cases step with
  | pure prepared finished => exact .pure prepared finished
  | staged se be st bt he ht ne nt pe pt job nj planned count bound prepared finished =>
      exact .staged se be st bt he ht ne nt pe pt job nj planned count bound prepared finished

theorem FixedNoteStep.completion {sha hash sinsemilla before raw receivedAt result}
    (step : FixedNoteStep sha hash sinsemilla before raw receivedAt result) :
    ∃ (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt),
      MixedBlockValidation.PreparedSource sha hash before ⟨raw, 0, raw.size⟩ receivedAt scope ∧
      MixedBlockValidation.finish hash sinsemilla pedersen scope receipts = .ok result := by
  obtain ⟨pedersen, scope, receipts, finished⟩ : ∃ (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt),
      MixedBlockValidation.finish hash sinsemilla pedersen scope receipts = .ok result := by
    cases step with
    | pure _ finished => exact ⟨_, _, _, finished⟩
    | staged _ be _ bt he ht ne nt pe pt job nj _ _ _ _ finished =>
        exact ⟨_, _, _, MixedBlockValidation.finishM_success_truthful hash be bt he ht ne nt pe pt job nj _ _ result finished⟩
  have binding := (MixedBlockValidation.finish_success_steps hash scope receipts result finished).2.1
  exact ⟨pedersen, scope, receipts, by simpa only [binding] using step.observation.source.1.1, finished⟩

/-- The block list and state are exactly those of the ordinary mixed history. -/
inductive FixedNoteHistory (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (sinsemilla : Sinsemilla) : List AcceptedOccurrence → State → Prop where
  | genesis : initializeGenesis profile block receipt = .ok state → FixedNoteHistory sha hash sinsemilla [] state
  | step : FixedNoteHistory sha hash sinsemilla blocks before →
      FixedNoteStep sha hash sinsemilla before raw receivedAt result →
      FixedNoteHistory sha hash sinsemilla (blocks ++ [⟨raw, result.commitments.projection.block,
        before.height + 1, PoolRoots.ofState result.after⟩]) result.after

theorem FixedNoteHistory.mixed {sha hash sinsemilla blocks state}
    (history : FixedNoteHistory sha hash sinsemilla blocks state) : MixedExecutionHistory sha hash blocks state := by
  induction history with
  | genesis initialized => exact .genesis initialized
  | step _ observed ih => exact .step ih observed.observation

open Zcash.Chain.Historical.ShieldedHistory
open ShieldedEvents
open ActionAuthorization (Pool)
open Zcash.Pools.Orchard.Statement (encodeBase)
open NoteTreeValidation (TreeRepresents InitialRootAgreement)

/-- Every encoded leaf is the commitment of the corresponding original
Action, in order and with multiplicity. -/
def CheckedTree (sinsemilla : Sinsemilla) (pool : Pool)
    (blocks : List AcceptedOccurrence) (state : State) : Prop :=
  ∃ leaves, leaves.map encodeBase = commitments pool blocks ∧
    TreeRepresents sinsemilla leaves (poolState pool state).current

private theorem original_commitments {sha hash cursor projection}
    (source : MixedBlockProjection.Source sha hash cursor projection)
    (pool : Pool) (height count : Nat) :
    (NoteTreeOccurrences.fromOriginal pool.notePool count projection).map NoteTreeOccurrences.Occurrence.value =
      (blockEvents pool height projection.block).map (fun event => event.action.commitment) := by
  rw [NoteTreeOccurrences.fromOriginal_commitments _ _ source, blockEvents, map_blockEventsFrom]
  congr 1
  funext tx
  cases pool with
  | orchard =>
      change (match tx.orchard with | none => [] | some b => b.actions.map (·.commitment)) =
        (tx.orchard.elim [] fun b => b.actions.map (·.commitment))
      cases tx.orchard <;> rfl
  | ironwood =>
      change (match tx.ironwood with | none => [] | some b => b.actions.map (·.commitment)) =
        (tx.ironwood.elim [] fun b => b.actions.map (·.commitment))
      cases tx.ironwood <;> rfl

/-- The genesis-derived checked tree uses one primitive interpretation and
the exact complete Action stream, not a supplied parent frontier. -/
theorem FixedNoteHistory.checkedTrees {sha hash sinsemilla blocks state}
    (history : FixedNoteHistory sha hash sinsemilla blocks state)
    (initial : InitialRootAgreement sinsemilla) :
    ∀ pool, CheckedTree sinsemilla pool blocks state := by
  induction history with
  | @genesis profile block receipt state initialized =>
      intro pool
      have origin := initializeGenesis_success_origin profile block receipt state initialized
      have prescribed := origin.2.2.2.2.2.2.2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, orchard, ironwood, _⟩ := prescribed
      have base : poolState pool state = emptyOrchardState := by cases pool <;> assumption
      exact ⟨[], by simp [commitments, events], by
        simpa [base] using NoteTreeValidation.initialTree sinsemilla initial⟩
  | @step blocks before raw receivedAt result history observed ih =>
      intro pool
      obtain ⟨leaves, encoded, parent⟩ := ih pool
      obtain ⟨_, scope, receipts, source, finished⟩ := observed.completion
      have scopeEq := (MixedBlockValidation.finish_success_steps hash scope receipts result finished).2.1
      have parentEq : scope.prepared.before = before := source.binding.1
      have projectionEq : scope.commitments.projection = result.commitments.projection := by
        simp only [MixedBlockValidation.Accepted.commitments, scopeEq]
      have preparedEq : scope.prepared = result.prepared := by
        simp only [MixedBlockValidation.Accepted.prepared, scopeEq]
      have composed := (observed.observation.poolComposition history.mixed.poolHistory.1).1
      have lifecycle := pool_lifecycle composed.accepted pool
      cases active : NoteTreeValidation.Pool.active pool.notePool scope.prepared with
      | true =>
          have represented : TreeRepresents sinsemilla leaves
              (NoteTreeValidation.Pool.parent pool.notePool scope.prepared.before).current := by
            cases pool <;> simpa [NoteTreeValidation.Pool.parent, ActionAuthorization.Pool.notePool,
              poolState, parentEq] using parent
          have ext := MixedBlockValidation.finish_preserves_noteTree pool.notePool finished active represented
          obtain ⟨appended, appendedEq, tree, _⟩ := ext
          rw [← NoteTreeOccurrences.fromOriginal_ordered] at appendedEq
          rw [original_commitments source.commitments.projection] at appendedEq
          refine ⟨leaves ++ appended, ?_, ?_⟩
          · simp only [List.map_append, encoded, appendedEq, commitments, events, List.flatMap_append,
              List.flatMap_singleton]
            rw [projectionEq]
          · cases pool <;> simpa [NoteTreeValidation.Pool.parent, ActionAuthorization.Pool.notePool,
              poolState] using tree
      | false =>
          have inactive : supported pool result.prepared.era = false := by
            cases pool <;> simpa [NoteTreeValidation.Pool.active, ActionAuthorization.Pool.notePool,
              supported, preparedEq] using active
          have frame : poolState pool result.after = poolState pool before := by
            simpa [inactive] using lifecycle
          have oldCount := (history.mixed.shieldedInventories pool).leafCount
          have newCount := ((MixedExecutionHistory.step history.mixed observed.observation).shieldedInventories pool).leafCount
          have noEvents : blockEvents pool (before.height + 1) result.commitments.projection.block = [] := by
            cases h : blockEvents pool (before.height + 1) result.commitments.projection.block with
            | nil => rfl
            | cons first rest =>
                simp only [commitments, events, List.flatMap_append, List.flatMap_singleton, List.map_append,
                  List.length_append, List.length_map, frame, oldCount, h, List.length_cons] at newCount
                omega
          refine ⟨leaves, ?_, by simpa [frame] using parent⟩
          simpa [commitments, events, List.flatMap_append, noEvents] using encoded

/-- Each recorded installed root is interpreted at its own exact prefix.
Repeated root values retain all of their possible occurrence witnesses. -/
theorem FixedNoteHistory.recordedTree {sha hash sinsemilla blocks state}
    (history : FixedNoteHistory sha hash sinsemilla blocks state)
    (initial : InitialRootAgreement sinsemilla) (pool : Pool)
    {occurrence : AcceptedOccurrence} (member : occurrence ∈ blocks) :
    ∃ pre suffix cut, blocks = pre ++ [occurrence] ++ suffix ∧
      FixedNoteHistory sha hash sinsemilla (pre ++ [occurrence]) cut ∧
      CheckedTree sinsemilla pool (pre ++ [occurrence]) cut ∧
      poolRoot pool occurrence.roots = (poolState pool cut).current.root := by
  induction history with
  | genesis _ => simp at member
  | @step blocks before raw receivedAt result history observed ih =>
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with prior | latest
      · obtain ⟨pre, suffix, cut, split, trace, tree, root⟩ := ih prior
        exact ⟨pre, suffix ++ [⟨raw, result.commitments.projection.block,
          before.height + 1, PoolRoots.ofState result.after⟩], cut,
          by simp [split, List.append_assoc], trace, tree, root⟩
      · subst occurrence
        refine ⟨blocks, [], result.after, by simp, .step history observed, ?_, ?_⟩
        · exact (FixedNoteHistory.step history observed).checkedTrees initial pool
        · cases pool <;> rfl

/-- An exact owning-pool anchor lookup yields either the prescribed genesis
root or a supported recorded cut with its derived checked tree. -/
theorem FixedNoteHistory.anchorTree {sha hash sinsemilla blocks state}
    (history : FixedNoteHistory sha hash sinsemilla blocks state)
    (initial : InitialRootAgreement sinsemilla) (pool : Pool) {key value}
    (lookup : (poolState pool state).anchors[key]? = some value) :
    value = key ∧ (key = emptyOrchardState.current.root ∨
      ∃ occurrence ∈ blocks, registration pool state.profile.consensus occurrence = some key ∧
        ∃ pre suffix cut, blocks = pre ++ [occurrence] ++ suffix ∧
          FixedNoteHistory sha hash sinsemilla (pre ++ [occurrence]) cut ∧
          CheckedTree sinsemilla pool (pre ++ [occurrence]) cut ∧
          key = (poolState pool cut).current.root) := by
  obtain ⟨same, origin⟩ := ((history.mixed.shieldedInventories pool).anchors key value).mp lookup
  simp only [anchorValues, List.mem_cons, List.mem_filterMap] at origin
  refine ⟨same, ?_⟩
  rcases origin with initialRoot | ⟨occurrence, member, registered⟩
  · exact Or.inl initialRoot
  · obtain ⟨pre, suffix, cut, split, trace, tree, root⟩ :=
      history.recordedTree initial pool member
    refine Or.inr ⟨occurrence, member, registered, pre, suffix, cut, split, trace, tree, ?_⟩
    unfold registration at registered
    split at registered <;> simp_all

/-- The accepted cut simultaneously retains the existing mixed-history
consumers and both exact shielded inventories and checked trees. -/
theorem FixedNoteHistory.acceptedCut {sha hash sinsemilla blocks state}
    (history : FixedNoteHistory sha hash sinsemilla blocks state)
    (initial : InitialRootAgreement sinsemilla) :
    MixedExecutionHistory sha hash blocks state ∧
      (∀ pool, Zcash.Chain.Historical.ShieldedHistory.Inventory pool blocks state ∧
        CheckedTree sinsemilla pool blocks state) :=
  ⟨history.mixed, fun pool => ⟨history.mixed.shieldedInventories pool, history.checkedTrees initial pool⟩⟩

/-- The selected original Action and its parent anchor belong to the same
fixed-interpretation history. The anchor can be initial or a prior
eligible checked cut; it is not justified by a candidate-side append. -/
theorem FixedNoteStep.shieldedActionAt {sha hash sinsemilla blocks before raw receivedAt result}
    (history : FixedNoteHistory sha hash sinsemilla blocks before)
    (observed : FixedNoteStep sha hash sinsemilla before raw receivedAt result)
    (initial : InitialRootAgreement sinsemilla) (pool : Pool)
    {transactionIndex index : Nat} {tx : Transaction}
    {bundle : Zcash.Pools.Orchard.Historical.Bundle} {action : Zcash.Pools.Orchard.Historical.Action}
    (atTx : result.commitments.projection.block.transactions[transactionIndex]? = some tx)
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[index]? = some action) :
    ActionHistoryAt sha hash blocks before raw result pool transactionIndex index tx bundle action ∧
      (bundle.anchor = emptyOrchardState.current.root ∨
        ∃ occurrence ∈ blocks, registration pool before.profile.consensus occurrence = some bundle.anchor ∧
          ∃ pre suffix cut, blocks = pre ++ [occurrence] ++ suffix ∧
            FixedNoteHistory sha hash sinsemilla (pre ++ [occurrence]) cut ∧
            CheckedTree sinsemilla pool (pre ++ [occurrence]) cut ∧
            bundle.anchor = (poolState pool cut).current.root) := by
  have action := observed.observation.shieldedActionAt history.mixed pool atTx selected atAction
  refine ⟨action, ?_⟩
  have anchor := action.2.2.2
  rcases anchor with initialRoot | ⟨occurrence, member, registered⟩
  · exact Or.inl initialRoot
  · obtain ⟨pre, suffix, cut, split, trace, tree, root⟩ :=
      history.recordedTree initial pool member
    refine Or.inr ⟨occurrence, member, registered, pre, suffix, cut, split, trace, tree, ?_⟩
    unfold registration at registered
    split at registered <;> simp_all

/-- The selected Action occupies its exact global position in the installed
checked tree, including when another Action has the same commitment bytes. -/
theorem FixedNoteStep.checkedActionPosition {sha hash sinsemilla blocks before raw receivedAt result}
    (history : FixedNoteHistory sha hash sinsemilla blocks before)
    (observed : FixedNoteStep sha hash sinsemilla before raw receivedAt result)
    (initial : InitialRootAgreement sinsemilla) (pool : Pool)
    {transactionIndex index : Nat} {tx : Transaction}
    {bundle : Zcash.Pools.Orchard.Historical.Bundle} {action : Zcash.Pools.Orchard.Historical.Action}
    (atTx : result.commitments.projection.block.transactions[transactionIndex]? = some tx)
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[index]? = some action) :
    ∃ leaves node,
      TreeRepresents sinsemilla leaves (poolState pool result.after).current ∧
      leaves.map encodeBase = commitments pool (blocks ++ [⟨raw, result.commitments.projection.block,
        before.height + 1, PoolRoots.ofState result.after⟩]) ∧
      leaves[(events pool blocks).length +
        ((blockEventsFrom pool (before.height + 1) 0
          (result.commitments.projection.block.transactions.take transactionIndex)).length + index)]? = some node ∧
      Zcash.Pools.Orchard.Statement.decodeBase action.commitment = some node := by
  have position := commitment_at_next
    (blocks := blocks) (next := ⟨raw, result.commitments.projection.block, before.height + 1,
      PoolRoots.ofState result.after⟩) pool atTx selected atAction
  obtain ⟨leaves, encoded, tree⟩ := (FixedNoteHistory.step history observed).checkedTrees initial pool
  rw [← encoded, List.getElem?_map] at position
  cases found : leaves[(events pool blocks).length +
      ((blockEventsFrom pool (before.height + 1) 0
        (result.commitments.projection.block.transactions.take transactionIndex)).length + index)]? with
  | none => simp [found] at position
  | some node =>
      have same : encodeBase node = action.commitment := by simpa [found] using position
      refine ⟨leaves, node, tree, encoded, found, ?_⟩
      rw [← same, Zcash.Pools.Orchard.Statement.decodeBase_encodeBase]

/-- Origin of an anchor in the owning parent history, with the exact checked
cut witnessing each non-genesis registration. -/
def CheckedAnchorOrigin (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (sinsemilla : Sinsemilla) (pool : Pool) (blocks : List AcceptedOccurrence)
    (before : State) (anchor : Zcash.Types.Hash32) : Prop :=
  anchor = emptyOrchardState.current.root ∨
    ∃ occurrence ∈ blocks, registration pool before.profile.consensus occurrence = some anchor ∧
      ∃ pre suffix cut, blocks = pre ++ [occurrence] ++ suffix ∧
        FixedNoteHistory sha hash sinsemilla (pre ++ [occurrence]) cut ∧
        CheckedTree sinsemilla pool (pre ++ [occurrence]) cut ∧
        anchor = (poolState pool cut).current.root

/-- The verifier input and the checked installed leaf are the very same
decoded commitment at the original Action's global position. -/
theorem FixedNoteStep.verifiedCheckedActionAt {group decoder algorithms primitives
    sha hash sinsemilla blocks before raw receivedAt result}
    (history : FixedNoteHistory sha hash sinsemilla blocks before)
    (observed : FixedNoteStep sha hash sinsemilla before raw receivedAt result)
    (initial : InitialRootAgreement sinsemilla) (pool : Pool)
    {transactionIndex index : Nat} {tx : Transaction}
    {bundle : Zcash.Pools.Orchard.Historical.Bundle} {action : Zcash.Pools.Orchard.Historical.Action}
    (atTx : result.commitments.projection.block.transactions[transactionIndex]? = some tx)
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[index]? = some action)
    (meaning : SelectedVerifierMeaning primitives before raw result pool transactionIndex)
    (adapter : ActionAuthorization.AdapterMeaning group decoder hash algorithms primitives before raw result.prepared
      result.commitments.projection) :
    ActionHistoryAt sha hash blocks before raw result pool transactionIndex index tx bundle action ∧
    CheckedAnchorOrigin sha hash sinsemilla pool blocks before bundle.anchor ∧
    ∃ (source : ActionAuthorization.Occurrence) (plan : ActionAuthorization.Plan)
      (use : ActionAuthorization.ActionUse) (leaves : List Node),
      source.pool = pool ∧ source.job.txIndex = transactionIndex ∧
      ActionAuthorization.AcceptedUse group decoder hash algorithms source result.prepared
        result.commitments.projection raw result.receipts plan ∧ plan.actions[index]? = some use ∧
      Zcash.Pools.Orchard.Statement.decodeBase action.nullifier = some use.inputs.nullifier ∧
      Zcash.Pools.Orchard.Statement.decodeBase bundle.anchor = some use.inputs.anchor ∧
      TreeRepresents sinsemilla leaves (poolState pool result.after).current ∧
      leaves.map encodeBase = commitments pool (blocks ++ [⟨raw, result.commitments.projection.block,
        before.height + 1, PoolRoots.ofState result.after⟩]) ∧
      leaves[(events pool blocks).length +
        ((blockEventsFrom pool (before.height + 1) 0
          (result.commitments.projection.block.transactions.take transactionIndex)).length + index)]? =
            some use.inputs.cmx := by
  obtain ⟨provenance, source, plan, use, owner, ordinal, _, accepted, atUse, nf, cmx, anchor⟩ :=
    observed.observation.verifiedShieldedActionAt history.mixed pool atTx selected atAction meaning adapter
  obtain ⟨leaves, node, tree, encoded, position, decoded⟩ :=
    observed.checkedActionPosition history initial pool atTx selected atAction
  have same := Option.some.inj (decoded.symm.trans cmx)
  subst node
  exact ⟨provenance, (observed.shieldedActionAt history initial pool atTx selected atAction).2,
    source, plan, use, leaves, owner, ordinal, accepted, atUse, nf, anchor, tree, encoded, position⟩

/-- Add the conditional contribution and installed balance to the same original
verified Action, owning parent anchor and installed leaf. The extracted path
is not asserted to be ordinary membership in the historical sequence. -/
theorem FixedNoteStep.checkedActionContribution {Transcript : Type} {group decoder algorithms native primitives
    sha hash sinsemilla blocks before raw receivedAt result}
    (history : FixedNoteHistory sha hash sinsemilla blocks before)
    (observed : FixedNoteStep sha hash sinsemilla before raw receivedAt result)
    (initial : InitialRootAgreement sinsemilla) (pool : Pool)
    {transactionIndex index : Nat} {tx : Transaction}
    {bundle : Zcash.Pools.Orchard.Historical.Bundle} {action : Zcash.Pools.Orchard.Historical.Action}
    (atTx : result.commitments.projection.block.transactions[transactionIndex]? = some tx)
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[index]? = some action)
    (meaning : SelectedVerifierMeaning native before raw result pool transactionIndex)
    (adapter : ActionAuthorization.AdapterMeaning group decoder hash algorithms native before raw result.prepared
      result.commitments.projection) (laws : Zcash.Pools.Orchard.Statement.GroupLaws group)
    (security : ∀ (source : ActionAuthorization.Occurrence) (plan : ActionAuthorization.Plan),
      source.pool = pool → source.job.txIndex = transactionIndex →
      ActionAuthorization.AcceptedUse group decoder hash algorithms source result.prepared
        result.commitments.projection raw result.receipts plan →
      ∃ (transcript : Transcript),
        Nonempty (ActionAuthorization.FiniteExtraction group primitives algorithms source plan transcript)) :
    ActionHistoryAt sha hash blocks before raw result pool transactionIndex index tx bundle action ∧
    CheckedAnchorOrigin sha hash sinsemilla pool blocks before bundle.anchor ∧
    Zcash.Chain.Historical.PoolLedger.SourceInstalledBalances before result.prepared result.after ∧
    ∃ (source : ActionAuthorization.Occurrence) (plan : ActionAuthorization.Plan)
      (use : ActionAuthorization.ActionUse) (witness : Zcash.Pools.Orchard.Statement.AuxiliaryInputs)
      (witnesses : List Zcash.Pools.Orchard.Statement.AuxiliaryInputs) (leaves : List Node),
      source.pool = pool ∧ source.job.txIndex = transactionIndex ∧
      ActionAuthorization.AcceptedUse group decoder hash algorithms source result.prepared
        result.commitments.projection raw result.receipts plan ∧ plan.actions[index]? = some use ∧
      witnesses[index]? = some witness ∧
      Zcash.Pools.Orchard.Statement.decodeBase action.nullifier = some use.inputs.nullifier ∧
      Zcash.Pools.Orchard.Statement.decodeBase bundle.anchor = some use.inputs.anchor ∧
      TreeRepresents sinsemilla leaves (poolState pool result.after).current ∧
      leaves.map encodeBase = commitments pool (blocks ++ [⟨raw, result.commitments.projection.block,
        before.height + 1, PoolRoots.ofState result.after⟩]) ∧
      leaves[(events pool blocks).length +
        ((blockEventsFrom pool (before.height + 1) 0
          (result.commitments.projection.block.transactions.take transactionIndex)).length + index)]? =
            some use.inputs.cmx ∧
      Zcash.Pools.Orchard.Statement.ActionRelation group primitives source.revision use.inputs witness ∧
      (pool.flow (PoolEffects.sourceContributions tx source.job.previousOutputs)).delta =
        -Zcash.Pools.Orchard.Statement.totalNet witnesses := by
  obtain ⟨provenance, installed, source, plan, use, witness, witnesses, owner, ordinal, accepted, atUse,
    atWitness, nf, cmx, anchor, relation, delta⟩ :=
    observed.observation.shieldedActionContribution history.mixed pool atTx selected atAction meaning adapter laws security
  obtain ⟨leaves, node, tree, encoded, position, decoded⟩ :=
    observed.checkedActionPosition history initial pool atTx selected atAction
  have same := Option.some.inj (decoded.symm.trans cmx)
  subst node
  exact ⟨provenance, (observed.shieldedActionAt history initial pool atTx selected atAction).2,
    installed, source, plan, use, witness, witnesses, leaves, owner, ordinal, accepted, atUse, atWitness,
    nf, anchor, tree, encoded, position, relation, delta⟩

/-- The MMR candidate, when present, commits the roots installed by this
same checked step, under the existing format-specific activation conditions. -/
theorem FixedNoteStep.installedLeaf {sha hash sinsemilla before raw receivedAt result}
    (observed : FixedNoteStep sha hash sinsemilla before raw receivedAt result) :
    ∃ selection candidate,
      CheckedHistory.selectWindows result.prepared = .ok selection ∧
      CheckedHistory.candidateLeaf result.prepared result.completion selection.next = .ok candidate ∧
      ∀ window leaf, selection.next = some window → candidate = some (window, leaf) →
        (window.epoch.format ≠ .v1 → result.prepared.era.hasOrchard = true) →
        (window.epoch.format = .v3 → result.prepared.era.hasIronwood = true) →
        Zcash.Commitments.History.SourceLeaf window.epoch.format
          (CheckedHistory.sourceLeafFields window.epoch.format (result.prepared.before.height + 1)
            result.prepared.block (PoolRoots.ofState result.after)) leaf := by
  obtain ⟨_, scope, receipts, _, finished⟩ := observed.completion
  have scopeEq := (MixedBlockValidation.finish_success_steps hash scope receipts result finished).2.1
  have preparedEq : scope.prepared = result.prepared := by
    simp only [MixedBlockValidation.Accepted.prepared, scopeEq]
  simpa only [preparedEq] using MixedBlockValidation.finish_leaf_matches_installed finished

end Zcash.Validation.Historical.UtxoProvenance
