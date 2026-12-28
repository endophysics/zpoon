module

public import Zcash.Chain.Historical.SaplingLifecycle.Consumption
public import Zcash.Chain.Historical.SaplingLifecycle.V4Balance

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open Zcash.Pools.Sapling (Spend)
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Chain.Historical Zcash.Chain.Historical.SaplingHistory Zcash.Chain.Historical.PoolLedger
open Zcash.Accounting.PoolEffects
open CheckedHistory (AcceptedOccurrence)
open MixedBlockValidation (Accepted)
open SaplingTreeValidation (InitialRootAgreement)
open SaplingAuthorization (Algorithms Plan Witnesses Rows spendKey)

structure V4SaplingSpendCall where
  transcript : SaplingV4.Transcript
  row : Zcash.Pools.Sapling.WireV4.Spend.View
  inputs : SpendInputs

/-- The selected original Spend carries its own anchor and the opening chosen
from the same extraction return that supplies the transaction's hidden net. -/
structure AcceptedV4SaplingLifecycle (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List AcceptedOccurrence) (before : State) (raw : ByteArray) (time : Nat) (result : Accepted)
    (ordinal index : Nat) (tx : Transaction) (view : Zcash.Transaction.V4.View) (spend : Spend)
    (call : V4SaplingSpendCall) (model : SaplingV4.BalanceModel) (alg : Algorithms) (red : RedJubjubPrimitives)
    (assignment : Witnesses) (w : SpendWitness) : Prop where
  history : FixedSaplingHistory sha hash tree blocks before
  observed : FixedSaplingStep sha hash tree before raw time result
  atRow : tx.saplingSpends[index]? = some spend
  state : SaplingSpendAt sha hash tree blocks before raw result ordinal index tx spend
  use : AcceptedV4SaplingUse sha hash before raw time result ordinal tx view call.transcript.source
    call.transcript.receipt call.transcript.plan
  physical : call.transcript.source.transaction.spends[index]? = some call.row
  serial : spend = ⟨call.row.anchor, call.row.nullifier⟩
  indexed : call.transcript.plan.spends[index]? = some call.inputs
  related : SaplingV4.SpendSource Coordinates.group call.row call.inputs
  nativeRow : call.transcript.batch.spends[index]? = some (SaplingV4.spendCall raw call.inputs call.row)
  hidden : SaplingV4.HiddenBalance model alg red call.transcript assignment
  atWitness : assignment.spends[index]? = some w
  meaning : SpendMeaning Coordinates.group Concrete.primitives call.inputs w
  verifiedProof : alg.spendProof spendKey call.inputs.instanceValues (call.row.proofSpan.extract raw)
  signatureValid : SaplingV4.SpendValid call.transcript.source.policy Coordinates.group red call.inputs.rk
    call.transcript.plan.message (call.row.spendAuthSigSpan.extract raw)

def SaplingV4EventsAt (model : SaplingV4.BalanceModel) (alg : Algorithms) (red : RedJubjubPrimitives)
    (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation) (before : State) (raw : ByteArray)
    (time : Nat) (result : Accepted) (ordinal : Nat) (tx : Transaction) (view : Zcash.Transaction.V4.View) : Prop :=
  ∀ t : SaplingV4.Transcript, AcceptedV4SaplingUse sha hash before raw time result ordinal tx view
    t.source t.receipt t.plan → SaplingV4.BalanceEvents model alg red t

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {blocks : List AcceptedOccurrence}
  {before : State} {raw : ByteArray} {time : Nat} {result : Accepted} {ordinal index : Nat} {tx : Transaction}
  {view : Zcash.Transaction.V4.View} {spend : Spend} {call : V4SaplingSpendCall} {model : SaplingV4.BalanceModel}
  {alg : Algorithms} {red : RedJubjubPrimitives} {assignment : Witnesses} {w : SpendWitness}

/-- Select the original V4 Spend in either fixed route. In particular two
rows in the same V4 transaction may yield different anchor registrations. -/
theorem FixedSaplingStep.lifecycleV4 (history : FixedSaplingHistory sha hash tree blocks before)
    (observed : FixedSaplingStep sha hash tree before raw time result)
    (initial : InitialRootAgreement tree before.profile)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some (.v4 view))
    (atRow : tx.saplingSpends[index]? = some spend)
    (events : SaplingV4EventsAt model alg red sha hash before raw time result ordinal tx view) :
    ∃ call assignment w, AcceptedV4SaplingLifecycle sha hash blocks before raw time result ordinal index tx view spend
      call model alg red assignment w := by
  have present : semanticHasSaplingBundle tx = true := by
    cases h : tx.saplingSpends with
    | nil => simp [h] at atRow
    | cons => simp [semanticHasSaplingBundle, h]
  obtain ⟨source, receipt, plan, use⟩ := observed.observation.saplingV4Use history.mixed.poolHistory.1 atTx indexed present
  have state := observed.spendAt history initial atTx atRow
  have streams := (SaplingHistory.transactionReadback use.composition.original.1.commitments.projection atTx indexed).1
  have found : (source.transaction.spends.map fun row => (⟨row.anchor, row.nullifier⟩ : Spend))[index]? = some spend := by
    simpa [use.transaction, streams, SaplingHistory.sourceSpends] using atRow
  rw [List.getElem?_map] at found
  cases physical : source.transaction.spends[index]? with
  | none => simp [physical] at found
  | some row =>
    have wire : spend = ⟨row.anchor, row.nullifier⟩ := by simpa [physical, eq_comm] using found
    obtain ⟨inputs, atInputs, related⟩ := use.inputs.spends.atLeft physical
    obtain ⟨other, atOther, _, batch⟩ := use.inputs.spendAt atInputs
    have same := Option.some.inj (atOther.symm.trans physical)
    subst other
    have rawBatch := batch
    rw [use.original.bytes] at rawBatch
    obtain ⟨ws, hidden⟩ := use.hiddenBalance (events ⟨source, receipt, plan⟩ use)
    obtain ⟨w, chosen, meaning⟩ := hidden.ordered.spends.atLeft atInputs
    obtain ⟨proofCall, atCall, _, proof⟩ := hidden.verified.spend index inputs atInputs
    have callEq := Option.some.inj (atCall.symm.trans rawBatch)
    subst proofCall
    obtain ⟨signedRow, signedAt, _, _, _, signature⟩ := hidden.statements.spend index inputs atInputs
    have signedEq := Option.some.inj (signedAt.symm.trans physical)
    subst signedRow
    rw [use.original.bytes] at signature
    exact ⟨⟨⟨source, receipt, plan⟩, row, inputs⟩, ws, w, history, observed, atRow, state, use, physical,
      wire, atInputs, related, rawBatch, hidden, chosen, meaning, proof, signature⟩

namespace AcceptedV4SaplingLifecycle

variable (accepted : AcceptedV4SaplingLifecycle sha hash blocks before raw time result ordinal index tx view spend
  call model alg red assignment w)
include accepted

theorem equations : Concrete.SpendEquations call.inputs w := Concrete.spendEquations accepted.meaning

theorem nullifier : spend.nullifier = (Concrete.derive w).nullifier := by
  rw [accepted.serial, ← accepted.related.nullifier]
  exact accepted.equations.nullifier

/-- Freshness is checked at the insertion cut, never at the older anchor cut. -/
theorem freshParent : before.sapling.nullifiers[spend.nullifier]? = none := by
  have inventory := SaplingHistory.inventory accepted.history.mixed.sourceShieldedHistory
  apply (inventory.nullifiers.absent_iff _).mpr
  obtain ⟨prior, exactCut, fresh, _⟩ := accepted.state.2.2.2
  intro member
  have inCut := (exactCut.contains_iff spend.nullifier).mpr (by simp [member])
  rw [fresh] at inCut
  contradiction

theorem someAnchor : ∃ n cut, RetainedSaplingAnchor sha hash blocks before spend.anchor call.inputs.anchor n cut := by
  obtain ⟨n, cut, registered, h, profile, height, root, inv, rep⟩ := accepted.state.2.2.1
  have anchor : decodeBase spend.anchor = some call.inputs.anchor := accepted.serial ▸ accepted.related.anchor
  exact ⟨n, cut, registered, h, profile, height, root, inv, rep, root.symm ▸ anchor⟩

theorem anchorChoice (initial : InitialRootAgreement tree before.profile) {n : Nat}
    (registered : (anchorValues before.profile blocks)[n]? = some spend.anchor) :
    ∃ cut, RetainedSaplingAnchor sha hash blocks before spend.anchor call.inputs.anchor n cut := by
  obtain ⟨cut, h, profile, height, root, inv, rep⟩ := accepted.history.recordedTree initial registered
  have anchor : decodeBase spend.anchor = some call.inputs.anchor := accepted.serial ▸ accepted.related.anchor
  exact ⟨cut, registered, h, profile, height, root, inv, rep, root.symm ▸ anchor⟩

theorem originOrCollision {n cut}
    (atCut : RetainedSaplingAnchor sha hash blocks before spend.anchor call.inputs.anchor n cut)
    (positive : w.value ≠ 0) :
    SaplingByteOrigin sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u ∨
      SaplingPathCollision (blocks.take n) w :=
  atCut.originOrCollision accepted.meaning positive

/-- Zero-value witnesses still authorize the actual Spend and insert its
nullifier. There is deliberately no assertion of an allocated creator. -/
theorem zeroValue (zero : w.value = 0) :
    w.value = 0 ∧ SaplingV4.SpendValid call.transcript.source.policy Coordinates.group red call.inputs.rk
      call.transcript.plan.message (call.row.spendAuthSigSpan.extract raw) ∧
      result.after.sapling.nullifiers[(Concrete.derive w).nullifier]? = some (Concrete.derive w).nullifier := by
  obtain ⟨_, _, _, inserted⟩ := accepted.state.2.2.2
  rw [accepted.nullifier] at inserted
  exact ⟨zero, accepted.signatureValid, inserted⟩

/-- The Sapling flow is independent of the transparent context. That context
stays in the original prepared ledger; it is not passed to V4 ZIP 243. -/
theorem transactionAccounting :
    tx.saplingBalance = assignment.net ∧
      ∀ previous, (PoolEffects.sourceContributions tx previous).sapling.delta = -assignment.net := by
  have net := accepted.use.balance.trans accepted.hidden.balance
  exact ⟨net, fun previous => by rw [PoolEffects.sourceContributions_sound.sapling, Flow.ofBalance_delta, net]⟩

/-- The selected Spend cannot be in the coinbase, where Sapling only permits
Outputs. This follows from the actual admitted transaction, not its index tag. -/
theorem ordinaryOrdinal : 0 < ordinal := by
  by_contra! zero
  have eq : ordinal = 0 := by omega
  obtain ⟨coinbase, _, layout, _, _, bundles, _⟩ := accepted.use.composition.accepted.admission.coinbase
  have sameTx : coinbase = tx := by simpa [eq, layout] using accepted.use.atTx
  have empty : tx.saplingSpends = [] := sameTx ▸ bundles.2.1
  have found := accepted.atRow
  simp [empty] at found

/-- At the corresponding checked ordinary accounting step, the witness net
replaces only the Sapling coordinate. The real resolved context and all other
flows stay in that step, even though V4 authorization did not consume it. -/
theorem ordinaryAccounting :
    ∃ (previous : List Output) (prior next : Fold) (flows : Contributions) (fee : Int),
      result.prepared.scriptContexts[ordinal]? = some previous ∧
        PoolEffects.SourceOrdinaryEffect before (before.height + 1) prior tx previous flows fee next ∧
        flows.sapling = Flow.ofBalance assignment.net ∧ next.saplingValueDelta = prior.saplingValueDelta - assignment.net := by
  obtain ⟨previous, prior, next, _, _, flows, fee, _, _, _, _, _, _, _, context, _, _, _, effect, _⟩ :=
    accepted.use.composition.composition.ordered.ordinaryAt accepted.ordinaryOrdinal accepted.use.atTx
  have net := accepted.transactionAccounting.1
  refine ⟨previous, prior, next, flows, fee, context, effect, ?_, ?_⟩
  cases effect with
  | make step _ _ _ _ _ _ readback =>
    exact readback.sapling.trans (congrArg Flow.ofBalance net)
  cases effect with
  | make step _ _ _ _ _ _ _ =>
    rw [← net]
    exact step.saplingDelta

theorem installedBalance :
    let txs := result.commitments.projection.block.transactions
    result.after.sapling.valueBalance = before.sapling.valueBalance -
      ((txs.take ordinal).map Transaction.saplingBalance).sum - assignment.net -
      ((txs.drop (ordinal + 1)).map Transaction.saplingBalance).sum := by
  let txs := result.commitments.projection.block.transactions
  have split : txs.take ordinal ++ (tx :: txs.drop (ordinal + 1)) = txs := by
    obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp accepted.use.atTx
    rw [← eq, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  change result.after.sapling.valueBalance = _
  rw [accepted.use.composition.composition.installed.sapling,
    prepared_sapling_delta accepted.use.composition.composition.ordered.source]
  have sum := congrArg (fun ys : List Transaction => (ys.map Transaction.saplingBalance).sum) split
  simp only [txs, List.map_append, List.map_cons, List.sum_append, List.sum_cons, accepted.transactionAccounting.1] at sum
  omega

/-- Read the creator from the chosen past cut, not from a corresponding leaf
in the current or another branch. Nonzero origin follows from path comparison. -/
theorem matchCreator {n cut} {creatorModel : SaplingCreatorModel}
    (atCut : RetainedSaplingAnchor sha hash blocks before spend.anchor call.inputs.anchor n cut)
    (initial : InitialRootAgreement tree before.profile) (positive : w.value ≠ 0)
    (noCollision : ¬ SaplingPathCollision (blocks.take n) w)
    (events : ∀ site creator, SaplingOutputAt sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u site →
      SelectedSaplingCreator sha hash (blocks.take n) site creator → SaplingCreatorEvents creatorModel creator) :
    ∃ site creator ws opening,
      VerifiedSaplingCreator sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u site creator
        creatorModel ws opening ∧
      (SaplingOpening.Agrees opening w ∨ SaplingOpening.ExtractionAmbiguity opening w ∨ SaplingOpening.BindingFailure opening w) := by
  obtain ⟨site, origin⟩ := (accepted.originOrCollision atCut positive).resolve_right noCollision
  obtain ⟨creator, selected⟩ := origin.selectCreator atCut.history (atCut.profile ▸ initial)
  obtain ⟨ws, opening, verified⟩ := origin.verifyCreator selected (events site creator origin selected)
  have leaf : decodeBase site.cmu = some creator.inputs.cmu := by rw [origin.encoded, decodeBase_encodeBase, verified.commitment]
  exact ⟨site, creator, ws, opening, verified,
    SaplingOpening.openingOrFailure verified.meaning accepted.meaning leaf origin.encoded⟩

end AcceptedV4SaplingLifecycle
end Zcash.Validation.Historical.UtxoProvenance
