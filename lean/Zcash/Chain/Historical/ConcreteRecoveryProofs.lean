module

public import Zcash.Chain.Historical.SaplingRecoveryProofs
public import Zcash.Validation.Historical.ConcreteRecoveryProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingRecovery

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open UtxoProvenance (MixedExecutionHistory MixedStepObservation)
open MixedBlockValidation (Accepted SaplingConcreteRows finishConcreteRecovery)
open ActionAuthorization (TxView)
open SaplingAuthorization (componentOf)

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError

/-- Ordered concrete recoveries whose projections are exactly the outputs
accepted by the existing SDK comparison. -/
inductive ConcreteAcceptedRows (p : Recovery.Primitives) (v : TxView) :
    Nat → List WireV5.Output.View → List Recovery.Trace → List RecoveredOutput → Prop
  | nil (i) : ConcreteAcceptedRows p v i [] [] []
  | cons (i a as t ts o os n)
      (related : Recovery.Related (Recovery.concretePrimitives p) (a.materialize v.bytes) n)
      (sdk : t.sdkPlaintext = n.plaintext) (projected : o = n.project i)
      (tail : ConcreteAcceptedRows p v (i + 1) as ts os) :
      ConcreteAcceptedRows p v i (a :: as) (t :: ts) (o :: os)

private theorem concreteRows_accepted {p v digest i as ts os}
    (rows : SaplingConcreteRows p v as ts)
    (ok : checkRows v digest i as ts os = .ok ()) : ConcreteAcceptedRows p v i as ts os := by
  induction rows generalizing i os with
  | nil =>
    cases os with
    | nil => exact .nil i
    | cons o os => simp [checkRows] at ok
  | cons a as t ts n replay related tail ih =>
    cases os with
    | nil => simp [checkRows] at ok
    | cons o os =>
      rw [checkRows] at ok
      cases one : checkRow v digest i a t o with
      | error e => simp [one] at ok
      | ok u =>
        cases u
        have rest : checkRows v digest (i + 1) as ts os = .ok () := by simpa [one] using ok
        have native := Recovery.checkConcrete_replay replay
        unfold checkRow at one
        split at one
        · rw [native] at one
          simp only at one
          split at one
          · next sdk =>
            split at one
            · next summary =>
              exact .cons i a as t ts o os n related sdk summary (ih rest)
            · cases one
          · cases one
        · cases one

/-- On the same installed result, the source-bound historical funding
consequence and every selected Sapling output's concrete recovery relation
hold together. Hash-provider truth is not a premise. The historical source
composition and non-hash primitive meanings remain explicit. -/
theorem concrete_funding {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : Accepted}
    {scope : MixedBlockValidation.Prepared} {receipts : List Receipt} {v : TxView} {r : Receipt}
    {p : Recovery.Primitives} {sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla}
    {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (history : MixedExecutionHistory sha hash blocks before)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (finished : finishConcreteRecovery hash sinsemilla pedersen scope receipts = .ok result)
    (selected : selected scope.commitments.projection = some v)
    (response : responses receipts = [r])
    (nonempty : (componentOf v).outputs ≠ [])
    (truth : ∀ t ∈ r.saplingRecovery, Recovery.NonHashTruthful p t.calls) :
    ConcreteAcceptedRows p v 0 (componentOf v).outputs r.saplingRecovery result.completion.recovered ∧
      r.recoveredOutputs = result.completion.recovered ∧
      ∃ tx, result.prepared.block.transactions.head? = some tx ∧
        SourceFundingSatisfied result.prepared.before.profile.consensus
          (result.prepared.before.height + 1) result.prepared.totalSubsidy tx result.completion.recovered := by
  have rows := MixedBlockValidation.finishConcreteRecovery_sapling finished selected response truth
  have pureFinish := (MixedBlockValidation.finishConcreteRecovery_checked finished).2
  obtain ⟨_, _, _, _, same, returned, _⟩ :=
    MixedBlockValidation.finish_success_plans hash scope receipts result pureFinish
  have selected' : SaplingRecovery.selected result.commitments.projection = some v := by
    simpa only [MixedBlockValidation.Accepted.commitments, same] using selected
  have response' : responses result.receipts = [r] := by simpa only [returned] using response
  have gate := MixedBlockValidation.finish_sapling_recovery pureFinish
  have summaryAndRows : r.recoveredOutputs = result.completion.recovered ∧
      checkRows v result.prepared.block.rawSha256 0 (componentOf v).outputs
        r.saplingRecovery result.completion.recovered = .ok () := by
    simp only [SaplingRecovery.check, selected', ite_eq_right nonempty] at gate
    split at gate
    · contradiction
    · rw [response'] at gate
      simp only at gate
      split at gate
      · next bound => exact ⟨bound.2.2.2.2.2.2, gate⟩
      · contradiction
  obtain ⟨composition, _⟩ := observed.poolComposition history.poolHistory.1
  obtain ⟨_, _, _, _, _, _, _, ⟨cb, cbHead, funding⟩, _⟩ := composition.original.2.2.2.2
  exact ⟨concreteRows_accepted rows summaryAndRows.2, summaryAndRows.1, cb, cbHead, funding⟩

end Zcash.Validation.Historical.SaplingRecovery

namespace Zcash.Validation.Historical.IronwoodRecovery

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Orchard
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open UtxoProvenance (MixedExecutionHistory MixedStepObservation)
open MixedBlockValidation (Accepted IronwoodConcreteRows finishConcreteRecovery)

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError

/-- Exact action order and the actual installed recovered-output projections. -/
inductive ConcreteAcceptedRows (p : Recovery.Primitives) (raw : ByteArray) :
    Nat → List WireV5.Action.View → List Recovery.Trace → List RecoveredOutput → Prop
  | nil (i) : ConcreteAcceptedRows p raw i [] [] []
  | cons (i a as t ts o os n)
      (related : Recovery.Related (Recovery.concretePrimitives p) (a.materialize raw) n)
      (sdk : t.sdkPlaintext = n.plaintext) (projected : o = n.project i)
      (tail : ConcreteAcceptedRows p raw (i + 1) as ts os) :
      ConcreteAcceptedRows p raw i (a :: as) (t :: ts) (o :: os)

private theorem concreteRows_accepted {p raw digest branch i as ts os}
    (rows : IronwoodConcreteRows p raw as ts)
    (ok : checkRows raw digest branch i as ts os = .ok ()) :
    ConcreteAcceptedRows p raw i as ts os := by
  induction rows generalizing i os with
  | nil =>
    cases os with
    | nil => exact .nil i
    | cons o os => simp [checkRows] at ok
  | cons a as t ts n replay related tail ih =>
    cases os with
    | nil => simp [checkRows] at ok
    | cons o os =>
      rw [checkRows] at ok
      split at ok
      · have native := Recovery.checkConcrete_replay replay
        rw [native] at ok
        simp only at ok
        split at ok
        · contradiction
        · next sdk =>
          split at ok
          · contradiction
          · next summary =>
            exact .cons i a as t ts o os n related (Decidable.not_not.mp sdk)
              (Decidable.not_not.mp summary) (ih ok)
      · contradiction

/-- The selected Ironwood outputs are the projections of locally
hash-checked notes in the installed completion. Funding is the existing
historical Sapling/transparent obligation on that same completion; this does
not reinterpret Ironwood outputs as funding-eligible. -/
theorem concrete_funding {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : Accepted}
    {scope : MixedBlockValidation.Prepared} {receipts : List Receipt}
    {v : Zcash.Transaction.V6.View} {r : Receipt}
    {p : Recovery.Primitives} {sinsemilla : NoteTree.Sinsemilla}
    {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (history : MixedExecutionHistory sha hash blocks before)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (finished : finishConcreteRecovery hash sinsemilla pedersen scope receipts = .ok result)
    (selected : selected scope.commitments.projection = some v)
    (response : responses receipts = [r])
    (truth : ∀ t ∈ r.ironwoodRecovery, Recovery.NonHashTruthful p t.calls) :
    ConcreteAcceptedRows p v.bytes 0 v.ironwood.actions r.ironwoodRecovery result.completion.ironwoodRecovered ∧
      r.recoveredOutputs = result.completion.ironwoodRecovered ∧
      ∃ tx, result.prepared.block.transactions.head? = some tx ∧
        SourceFundingSatisfied result.prepared.before.profile.consensus
          (result.prepared.before.height + 1) result.prepared.totalSubsidy tx result.completion.recovered := by
  have rows := MixedBlockValidation.finishConcreteRecovery_ironwood finished selected response truth
  have pureFinish := (MixedBlockValidation.finishConcreteRecovery_checked finished).2
  obtain ⟨_, _, _, _, same, returned, _⟩ :=
    MixedBlockValidation.finish_success_plans hash scope receipts result pureFinish
  have selected' : IronwoodRecovery.selected result.commitments.projection = some v := by
    simpa only [MixedBlockValidation.Accepted.commitments, same] using selected
  have response' : responses result.receipts = [r] := by simpa only [returned] using response
  have gate := MixedBlockValidation.finish_recovery pureFinish
  have summaryAndRows : r.recoveredOutputs = result.completion.ironwoodRecovered ∧
      checkRows v.bytes result.prepared.block.rawSha256 v.branchId.toNat 0 v.ironwood.actions
        r.ironwoodRecovery result.completion.ironwoodRecovered = .ok () := by
    simp only [IronwoodRecovery.check, selected'] at gate
    split at gate
    · contradiction
    · rw [response'] at gate
      simp only at gate
      split at gate
      · next bound => exact ⟨bound.2.2.2.2.2, gate⟩
      · contradiction
  obtain ⟨composition, _⟩ := observed.poolComposition history.poolHistory.1
  obtain ⟨_, _, _, _, _, _, _, ⟨cb, cbHead, funding⟩, _⟩ := composition.original.2.2.2.2
  exact ⟨concreteRows_accepted rows summaryAndRows.2, summaryAndRows.1, cb, cbHead, funding⟩

end Zcash.Validation.Historical.IronwoodRecovery
