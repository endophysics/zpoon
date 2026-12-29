module

public import Zcash.Chain.Historical.SaplingCircuitBalance
public import Zcash.Chain.Historical.SaplingLifecycle.V4Accepted

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Circuit
open Zcash.Chain.Historical
open Zcash.Primitives.Pedersen.Protocol (tree)
open SaplingAuthorization SaplingCircuit
open ActionAuthorization (TxView)
open CheckedHistory (AcceptedOccurrence)
open MixedBlockValidation (Accepted)
open SaplingTreeValidation (InitialRootAgreement)

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
  {blocks : List AcceptedOccurrence} {before : State} {raw : ByteArray} {time : Nat} {result : Accepted}
  {ordinal index : Nat} {tx : Transaction} {transaction : TxView} {spend : Zcash.Pools.Sapling.Spend}
  {system : ProofSystem} {s : Selection system}

/-- The selected original Spend's assignment supplies both the nullifier and
path witness and the ordered inventory used for hidden/installed balance. -/
theorem ConcreteSpendAt.circuitLifecycle {call : SaplingSpendCall}
    (selected : ConcreteSpendAt sha hash blocks before raw time result ordinal index tx transaction spend
      call.source call.receipt call.plan call.inputs call.proof call.signature)
    (history : FixedSaplingHistory sha hash tree blocks before)
    (observed : FixedSaplingStep sha hash tree before raw time result)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (atRow : tx.saplingSpends[index]? = some spend)
    (c : Correspondence s.artifact) (setup : s.Setup) {r native alg red} (findGroupHash : String → String → Point)
    (events : CircuitBalanceEvents s c r native alg red (transcript call.source call.receipt call.plan))
    (checked : CheckedRows s call.plan call.source.circuitProofBytes) :
    ∃ a x, r.assignments (transcript call.source call.receipt call.plan) = some a ∧
      SatisfiedRows s.artifact call.plan a ∧ a.spends[index]? = some x ∧ SatisfiesInput (s.artifact .spend) call.inputs x ∧
      s.Checked .spend call.inputs (call.proof.extract raw) ∧
      AcceptedSaplingLifecycle sha hash blocks before raw time result ordinal index tx transaction spend call
        (BalanceModel.ofCircuit c r native alg red findGroupHash) (c.project a) (c.spendWitness x.get) := by
  let use := selected.accounting.use
  obtain ⟨a, rawReturn, satisfied, hidden⟩ := use.circuitHiddenBalance c setup findGroupHash events checked
  obtain ⟨_, proof, _, x, _, _, atProof, _, _, checkedProof, atX, sx, _, atWitness, relation⟩ :=
    use.inputs.circuitSpendAt use.original c checked satisfied selected.indexed
  have sameProof := Option.some.inj (atProof.symm.trans selected.proofAt)
  obtain ⟨_, signed, _, atSig, admitted, _, signatureValid⟩ := hidden.statements.spend index call.inputs selected.indexed
  have sameSignature := Option.some.inj (atSig.symm.trans selected.signatureAt)
  obtain ⟨nativeCall, actual, _, valid⟩ := hidden.verified.spend index call.inputs selected.indexed
  cases Option.some.inj (actual.symm.trans selected.nativeRow)
  have equations := Concrete.spendEquations relation
  exact ⟨a, x, rawReturn, satisfied, atX, sx, sameProof ▸ checkedProof,
    ⟨history, observed, atTx, atRow, selected, hidden, BalanceReturns.projected rawReturn, atWitness, relation,
      admitted, valid, sameSignature ▸ signatureValid, equations, selected.nullifier.symm.trans equations.nullifier⟩⟩

/-- Select the actual V5/V6 result and Spend before asking for the finite
circuit resources. Proof checks are separate from signature and batch meaning. -/
theorem FixedSaplingStep.circuitLifecycle
    (history : FixedSaplingHistory sha hash tree blocks before)
    (observed : FixedSaplingStep sha hash tree before raw time result)
    (initial : InitialRootAgreement tree before.profile)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (atRow : tx.saplingSpends[index]? = some spend)
    (c : Correspondence s.artifact) (setup : s.Setup) {r native alg red} (findGroupHash : String → String → Point)
    (events : ∀ source receipt plan, source.job.txIndex = ordinal → AcceptedUse hash result raw source receipt plan →
      CircuitBalanceEvents s c r native alg red (transcript source receipt plan) ∧
        CheckedRows s plan source.circuitProofBytes) :
    ∃ call a x, r.assignments (transcript call.source call.receipt call.plan) = some a ∧
      SatisfiedRows s.artifact call.plan a ∧ a.spends[index]? = some x ∧ SatisfiesInput (s.artifact .spend) call.inputs x ∧
      s.Checked .spend call.inputs (call.proof.extract raw) ∧
      AcceptedSaplingLifecycle sha hash blocks before raw time result ordinal index tx transaction spend call
        (BalanceModel.ofCircuit c r native alg red findGroupHash) (c.project a) (c.spendWitness x.get) := by
  obtain ⟨source, receipt, plan, inputs, proof, sig, selected⟩ := observed.concreteSpend history initial atTx indexed atRow
  let call : SaplingSpendCall := ⟨source, receipt, plan, inputs, proof, sig⟩
  obtain ⟨event, checked⟩ := events _ _ _ selected.accounting.owner selected.accounting.use
  exact ⟨call, ConcreteSpendAt.circuitLifecycle (call := call) selected history observed atTx atRow c setup findGroupHash
    event checked⟩

/-- The V4 consumer performs the physical per-Spend anchor selection and
uses the existing policy-specific lifecycle. Extracted wires and semantic
witnesses are counted in the same assignment used to derive the net. -/
theorem FixedSaplingStep.circuitLifecycleV4 {view : Zcash.Transaction.V4.View}
    (history : FixedSaplingHistory sha hash tree blocks before)
    (observed : FixedSaplingStep sha hash tree before raw time result)
    (initial : InitialRootAgreement tree before.profile)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some (.v4 view))
    (atRow : tx.saplingSpends[index]? = some spend)
    (c : Correspondence s.artifact) (setup : s.Setup) {r native alg red}
    (events : ∀ t : SaplingV4.Transcript,
      AcceptedV4SaplingUse sha hash before raw time result ordinal tx view t.source t.receipt t.plan →
      SaplingV4.CircuitBalanceEvents s c r native alg red t ∧ CheckedRows s t.plan t.source.circuitProofBytes) :
    ∃ call a x, r.assignments call.transcript = some a ∧ SatisfiedRows s.artifact call.transcript.plan a ∧
      a.spends[index]? = some x ∧ SatisfiesInput (s.artifact .spend) call.inputs x ∧
      s.Checked .spend call.inputs (call.row.proofSpan.extract raw) ∧
      AcceptedV4SaplingLifecycle sha hash blocks before raw time result ordinal index tx view spend call
        (SaplingV4.BalanceModel.ofCircuit c r native) alg red (c.project a) (c.spendWitness x.get) := by
  have present : semanticHasSaplingBundle tx = true := by
    cases h : tx.saplingSpends with
    | nil => simp [h] at atRow
    | cons => simp [semanticHasSaplingBundle, h]
  obtain ⟨source, receipt, plan, use⟩ := observed.observation.saplingV4Use history.mixed.poolHistory.1 atTx indexed present
  have state := observed.spendAt history initial atTx atRow
  have streams := (SaplingHistory.transactionReadback use.composition.original.1.commitments.projection atTx indexed).1
  have found : (source.transaction.spends.map fun row => (⟨row.anchor, row.nullifier⟩ : Zcash.Pools.Sapling.Spend))[index]? = some spend := by
    simpa [use.transaction, streams, SaplingHistory.sourceSpends] using atRow
  rw [List.getElem?_map] at found
  cases physical : source.transaction.spends[index]? with
  | none => simp [physical] at found
  | some row =>
    have wire : spend = ⟨row.anchor, row.nullifier⟩ := by simpa [physical, eq_comm] using found
    obtain ⟨inputs, atInputs, _⟩ := use.inputs.spends.atLeft physical
    obtain ⟨event, checked⟩ := events ⟨source, receipt, plan⟩ use
    obtain ⟨a, rawReturn, satisfied, hidden⟩ := use.circuitHiddenBalance c setup event checked
    obtain ⟨selected, x, atSelected, related, consumed, checkedProof, atX, sx, _, atWitness, meaning⟩ :=
      use.circuitSpendAt c checked satisfied atInputs
    cases Option.some.inj (atSelected.symm.trans physical)
    obtain ⟨proofCall, atCall, _, proof⟩ := hidden.verified.spend index inputs atInputs
    cases Option.some.inj (atCall.symm.trans consumed)
    obtain ⟨signedRow, signedAt, _, _, _, signature⟩ := hidden.statements.spend index inputs atInputs
    cases Option.some.inj (signedAt.symm.trans physical)
    rw [use.original.bytes] at signature
    exact ⟨⟨⟨source, receipt, plan⟩, row, inputs⟩, a, x, rawReturn, satisfied, atX, sx, checkedProof,
      ⟨history, observed, atRow, state, use, physical, wire, atInputs, related, consumed, hidden, atWitness,
        meaning, proof, signature⟩⟩

end Zcash.Validation.Historical.UtxoProvenance
