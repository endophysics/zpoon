module

public import Zcash.Chain.Historical.SaplingLifecycle.Origin
public import Zcash.Chain.Historical.SaplingLifecycle.Creator

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open Zcash.Encoding.Fields (Span)
open Zcash.Chain.Historical SaplingHistory
open Zcash.Primitives.Pedersen.Protocol (tree)
open CheckedHistory (AcceptedOccurrence)
open SaplingTreeValidation (InitialRootAgreement)
open SaplingAuthorization
open ActionAuthorization (TxView)
open MixedBlockValidation (Accepted)

/-- The selected verification occurrence and the concrete public inputs and
spans of one Spend, not another call with the same digest or amount. -/
structure SaplingSpendCall where
  source : Occurrence
  receipt : Receipt
  plan : Plan
  inputs : SpendInputs
  proof : Span
  signature : Span

/-- The accepted insertion, exact signature and hidden transaction balance
use one extracted assignment for the actual verification transcript. The
history and insertion remain the spender's current history, not the anchor cut. -/
structure AcceptedSaplingLifecycle (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List AcceptedOccurrence) (before : State) (raw : ByteArray) (time : Nat) (result : Accepted)
    (ordinal index : Nat) (tx : Transaction) (transaction : TxView) (spend : Zcash.Pools.Sapling.Spend)
    (call : SaplingSpendCall) (model : BalanceModel) (assignment : Witnesses) (w : SpendWitness) : Prop where
  history : FixedSaplingHistory sha hash tree blocks before
  observed : FixedSaplingStep sha hash tree before raw time result
  atTx : result.commitments.projection.block.transactions[ordinal]? = some tx
  atRow : tx.saplingSpends[index]? = some spend
  selected : ConcreteSpendAt sha hash blocks before raw time result ordinal index tx transaction spend
    call.source call.receipt call.plan call.inputs call.proof call.signature
  hidden : HiddenBalance model raw call.source call.receipt call.plan assignment
  extracted : model.extraction.proofs (transcript call.source call.receipt call.plan) = some assignment
  atWitness : assignment.spends[index]? = some w
  meaning : SpendMeaning Coordinates.group Concrete.primitives call.inputs w
  admitted : call.inputs.Admitted Coordinates.group
  verifiedProof : model.algorithms.spendProof spendKey call.inputs.instanceValues (call.proof.extract raw)
  signatureValid : RedJubjub.SpendValid Coordinates.group model.red call.inputs.rk call.plan.message
    (call.signature.extract raw)
  equations : Concrete.SpendEquations call.inputs w
  nullifier : spend.nullifier = (Concrete.derive w).nullifier

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
  {blocks : List AcceptedOccurrence} {before : State} {raw : ByteArray} {time : Nat} {result : Accepted}
  {ordinal index : Nat} {tx : Transaction} {transaction : TxView} {spend : Zcash.Pools.Sapling.Spend}
  {call : SaplingSpendCall} {model : BalanceModel} {assignment : Witnesses} {w : SpendWitness}

/-- Use the extractor of the exact accepted batch once. In particular the
witness selected for the path is the very witness counted in `hidden`. -/
theorem ConcreteSpendAt.lifecycle
    (selected : ConcreteSpendAt sha hash blocks before raw time result ordinal index tx transaction spend
      call.source call.receipt call.plan call.inputs call.proof call.signature)
    (history : FixedSaplingHistory sha hash tree blocks before)
    (observed : FixedSaplingStep sha hash tree before raw time result)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (atRow : tx.saplingSpends[index]? = some spend)
    (concrete : model.primitives = Concrete.primitives) (protocol : model.Protocol Coordinates.group)
    (events : model.Events Coordinates.group (transcript call.source call.receipt call.plan)) :
    ∃ assignment w,
      AcceptedSaplingLifecycle sha hash blocks before raw time result ordinal index tx transaction spend call model assignment w := by
  obtain ⟨inventory, hidden⟩ := selected.accounting.use.hiddenBalance protocol events
  obtain ⟨_, returned, _⟩ := hidden.extracted
  obtain ⟨ran, sig, witness, found, relation, equations, nf⟩ := selected.orderedWitness events.adapter events.sound
    (concrete ▸ protocol.verifier) (concrete ▸ hidden.ordered)
  obtain ⟨row, actual, _, valid⟩ := hidden.verified.spend index call.inputs selected.indexed
  have same := Option.some.inj (actual.symm.trans selected.nativeRow)
  subst row
  exact ⟨inventory, witness, history, observed, atTx, atRow, selected, hidden, returned.proofs, found, relation,
    ran, valid, sig, equations, nf⟩

/-- Main accepted entry point, for either concrete fixed execution route and
both V5/V6 source formats. The caller does not provide a selected plan or a
list of openings in place of the real returns. -/
theorem FixedSaplingStep.lifecycle (history : FixedSaplingHistory sha hash tree blocks before)
    (observed : FixedSaplingStep sha hash tree before raw time result)
    (initial : InitialRootAgreement tree before.profile)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (atRow : tx.saplingSpends[index]? = some spend)
    (concrete : model.primitives = Concrete.primitives) (protocol : model.Protocol Coordinates.group)
    (events : SaplingEventsAt model hash result raw ordinal) :
    ∃ call assignment w,
      AcceptedSaplingLifecycle sha hash blocks before raw time result ordinal index tx transaction spend call model assignment w := by
  obtain ⟨source, receipt, plan, inputs, proof, sig, selected⟩ := observed.concreteSpend history initial atTx indexed atRow
  let call : SaplingSpendCall := ⟨source, receipt, plan, inputs, proof, sig⟩
  exact ⟨call, ConcreteSpendAt.lifecycle (call := call) selected history observed atTx atRow concrete protocol
    (events _ _ _ selected.accounting.owner selected.accounting.use)⟩

namespace AcceptedSaplingLifecycle

variable (accepted : AcceptedSaplingLifecycle sha hash blocks before raw time result ordinal index tx transaction
  spend call model assignment w)
include accepted

/-- The circuit's waiver does not waive signature verification or current
nullifier insertion. No leaf, path, or creator claim is made here. -/
theorem zeroValue (zero : w.value = 0) :
    w.value = 0 ∧ SaplingSpendAt sha hash tree blocks before raw result ordinal index tx spend ∧
      RedJubjub.SpendValid Coordinates.group model.red call.inputs.rk call.plan.message (call.signature.extract raw) ∧
      spend.nullifier = (Concrete.derive w).nullifier ∧
      AccountedSaplingUse sha hash blocks before raw time result ordinal tx transaction call.source call.receipt call.plan :=
  ⟨zero, accepted.selected.state, accepted.signatureValid, accepted.nullifier, accepted.selected.accounting⟩

/-- The already spent keys before this block are checked independently of
which eligible anchor was selected. The finer insertion cut, including
same-block predecessors, is available in `selected.state`. -/
theorem freshParent : before.sapling.nullifiers[spend.nullifier]? = none := by
  have inventory := SaplingHistory.inventory accepted.history.mixed.sourceShieldedHistory
  apply (inventory.nullifiers.absent_iff _).mpr
  obtain ⟨prior, exactCut, fresh, _⟩ := accepted.selected.state.2.2.2
  intro member
  have inCut := (exactCut.contains_iff spend.nullifier).mpr (by simp [member])
  rw [fresh] at inCut
  contradiction

theorem anchorChoice (initial : InitialRootAgreement tree before.profile) {n : Nat}
    (registered : (anchorValues before.profile blocks)[n]? = some spend.anchor) :
    ∃ cut, RetainedSaplingAnchor sha hash blocks before spend.anchor call.inputs.anchor n cut :=
  accepted.selected.anchorChoice accepted.history initial registered

theorem originOrCollision {n cut}
    (atCut : RetainedSaplingAnchor sha hash blocks before spend.anchor call.inputs.anchor n cut)
    (positive : w.value ≠ 0) :
    SaplingByteOrigin sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u ∨
      SaplingPathCollision (blocks.take n) w :=
  atCut.originOrCollision accepted.meaning positive

/-- The selected hidden net has precisely the signed source contribution
and intermediate accounting position of this transaction. -/
theorem transactionAccounting :
    tx.saplingBalance = assignment.net ∧
      (PoolEffects.sourceContributions tx call.source.job.previousOutputs).sapling.delta = -assignment.net ∧
      SaplingPosition sha hash blocks before raw result ordinal tx call.source assignment.net := by
  have account := accepted.selected.accounting
  refine ⟨account.balance.trans accepted.hidden.balance, ?_, ?_⟩
  · rw [← accepted.hidden.balance]; exact account.flow
  · rw [← accepted.hidden.balance]; exact account.position

/-- The selected assignment contributes its own net to the *actual* installed
block delta. Unselected rows can keep their public balances. -/
theorem installedBalance :
    let txs := result.commitments.projection.block.transactions
    result.after.sapling.valueBalance = before.sapling.valueBalance -
      ((txs.take ordinal).map Transaction.saplingBalance).sum - assignment.net -
      ((txs.drop (ordinal + 1)).map Transaction.saplingBalance).sum := by
  let txs := result.commitments.projection.block.transactions
  have split : txs.take ordinal ++ (tx :: txs.drop (ordinal + 1)) = txs := by
    obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp accepted.atTx
    rw [← eq, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  change result.after.sapling.valueBalance = _
  rw [accepted.selected.accounting.installed,
    prepared_sapling_delta accepted.selected.accounting.composition.composition.ordered.source]
  have sum := congrArg (fun ys : List Transaction => (ys.map Transaction.saplingBalance).sum) split
  simp only [txs, List.map_append, List.map_cons, List.sum_append, List.sum_cons, accepted.transactionAccounting.1] at sum
  omega

end AcceptedSaplingLifecycle
end Zcash.Validation.Historical.UtxoProvenance
