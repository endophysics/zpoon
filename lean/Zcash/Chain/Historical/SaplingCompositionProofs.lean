module

public import Zcash.Validation.Historical.SaplingOwnership
public import Zcash.Validation.Historical.SaplingAuthorizationExec

@[expose] public section

namespace Zcash.Validation.Historical.SaplingAuthorization

open Zcash.Encoding.Fields Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Historical Zcash.Primitives.Blake2b256

/-- Ordered rows preserve multiplicity in both directions. -/
theorem Rows.lengths {R : α → β → Prop} {xs : List α} {ys : List β} (rows : Rows R xs ys) :
    xs.length = ys.length := by
  induction rows with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- An output row recovers the original item at precisely the same index. -/
theorem Rows.atIndex {R : α → β → Prop} {xs : List α} {ys : List β} (rows : Rows R xs ys)
    {index : Nat} {y : β} (atY : ys[index]? = some y) :
    ∃ x, xs[index]? = some x ∧ R x y := by
  induction rows generalizing index with
  | nil => simp at atY
  | @cons x y' xs ys head tail ih =>
      cases index with
      | zero =>
          have same : y' = y := by simpa using atY
          subst y'
          exact ⟨x, rfl, head⟩
      | succ index =>
          obtain ⟨x, found, related⟩ := ih (by simpa using atY)
          exact ⟨x, by simpa using found, related⟩

private theorem zipAt {xs : List α} {ys : List β} {index : Nat} {x : α} {y : β}
    (hx : xs[index]? = some x) (hy : ys[index]? = some y) :
    (xs.zip ys)[index]? = some (x, y) := by
  induction xs generalizing ys index with
  | nil => simp at hx
  | cons a xs ih =>
      cases ys with
      | nil => simp at hy
      | cons b ys =>
          cases index with
          | zero =>
              have ax : a = x := by simpa using hx
              have by' : b = y := by simpa using hy
              simp [ax, by']
          | succ index => exact ih (by simpa using hx) (by simpa using hy)

private theorem zipWithAt (f : α → β → γ) {xs : List α} {ys : List β} {index : Nat} {x : α} {y : β}
    (hx : xs[index]? = some x) (hy : ys[index]? = some y) :
    (xs.zipWith f ys)[index]? = some (f x y) := by
  induction xs generalizing ys index with
  | nil => simp at hx
  | cons a xs ih =>
      cases ys with
      | nil => simp at hy
      | cons b ys =>
          cases index with
          | zero =>
              have ax : a = x := by simpa using hx
              have by' : b = y := by simpa using hy
              simp [ax, by']
          | succ index => exact ih (by simpa using hx) (by simpa using hy)

/-- The selected plan row is paired with its own original Spend effect,
proof and authorization signature, retaining the shared anchor and exact
explicit (without the implicit Groth16 coefficient) instance vector. -/
theorem SourcePlan.spendAt {g : GroupOps} {hash : Interpretation} {source : Occurrence} {plan : Plan}
    {prepared : Prepared} {projection : MixedBlockProjection.Projection} {raw : ByteArray}
    (planned : SourcePlan g hash source plan) (original : source.Original prepared projection raw)
    {index : Nat} {inputs : SpendInputs} (atInputs : plan.spends[index]? = some inputs) :
    ∃ (view : WireV5.Spend.View) (proof signature : Span)
      (spendStart spendNext proofStart proofNext signatureStart signatureNext : Cursor),
      source.component.spends[index]? = some view ∧
      SpendSource g (source.component.anchor.map Prod.fst) view inputs ∧
      source.component.spendProofs[index]? = some proof ∧
      source.component.spendAuthSigs[index]? = some signature ∧
      WireV5.Spend.ViewWireSpec spendStart view spendNext ∧
      BytesSpec WireV5.proofBytes proofStart proof proofNext ∧
      BytesSpec WireV5.spendAuthSigBytes signatureStart signature signatureNext ∧
      spendStart.bytes = raw ∧ proofStart.bytes = raw ∧ signatureStart.bytes = raw ∧
      (plan.batch source).spends[index]? = some (spendCall raw inputs (proof, signature)) ∧
      (spendCall raw inputs (proof, signature)).inputs = inputs.instanceValues.map Fin.val ∧
      (plan.batch source).anchor = source.component.anchor.map Prod.fst := by
  obtain ⟨view, atView, related⟩ := planned.spends.atIndex atInputs
  obtain ⟨proof, signature, a, b, c, d, e, f, hp, hs, hw, hproof, hsig, ab, cb, eb⟩ :=
    Occurrence.spend_at original atView
  have pair := zipAt hp hs
  have call := zipWithAt (spendCall raw) atInputs pair
  have batchAt : (plan.batch source).spends[index]? = some (spendCall raw inputs (proof, signature)) := by
    simpa [Plan.batch, original.bytes] using call
  exact ⟨view, proof, signature, a, b, c, d, e, f, atView, related, hp, hs, hw, hproof, hsig,
    ab, cb, eb, batchAt, rfl, rfl⟩

/-- The Output proof and public row have the same source ordinal. -/
theorem SourcePlan.outputAt {g : GroupOps} {hash : Interpretation} {source : Occurrence} {plan : Plan}
    {prepared : Prepared} {projection : MixedBlockProjection.Projection} {raw : ByteArray}
    (planned : SourcePlan g hash source plan) (original : source.Original prepared projection raw)
    {index : Nat} {inputs : OutputInputs} (atInputs : plan.outputs[index]? = some inputs) :
    ∃ (view : WireV5.Output.View) (proof : Span) (outputStart outputNext proofStart proofNext : Cursor),
      source.component.outputs[index]? = some view ∧ OutputSource g view inputs ∧
      source.component.outputProofs[index]? = some proof ∧
      WireV5.Output.ViewWireSpec outputStart view outputNext ∧
      BytesSpec WireV5.proofBytes proofStart proof proofNext ∧
      outputStart.bytes = raw ∧ proofStart.bytes = raw ∧
      (plan.batch source).outputs[index]? = some (outputCall raw inputs proof) ∧
      (outputCall raw inputs proof).inputs = inputs.instanceValues.map Fin.val := by
  obtain ⟨view, atView, related⟩ := planned.outputs.atIndex atInputs
  obtain ⟨proof, a, b, c, d, hp, hw, hproof, ab, cb⟩ := Occurrence.output_at original atView
  have call := zipWithAt (outputCall raw) atInputs hp
  have batchAt : (plan.batch source).outputs[index]? = some (outputCall raw inputs proof) := by
    simpa [Plan.batch, original.bytes] using call
  exact ⟨view, proof, a, b, c, d, atView, related, hp, hw, hproof, ab, cb, batchAt, rfl⟩

/-- Both source arrays and native-call arrays are complete, and the binding
signature remains present and associated even for a zero signed balance. -/
theorem SourcePlan.inventory {g : GroupOps} {hash : Interpretation} {source : Occurrence} {plan : Plan}
    {prepared : Prepared} {projection : MixedBlockProjection.Projection} {raw : ByteArray}
    (planned : SourcePlan g hash source plan) (original : source.Original prepared projection raw) :
    (plan.batch source).spends.length = source.component.spends.length ∧
    (plan.batch source).outputs.length = source.component.outputs.length ∧
    (plan.batch source).balance = source.balance ∧
    (plan.batch source).bindingKey = (g.bindingKey (plan.spends.map (·.cv))
      (plan.outputs.map (·.cv)) source.balance).representation ∧
    (plan.batch source).bindingSignature = source.bindingSig.extract raw ∧
    (plan.batch source).bindingSignature.size = WireV5.bindingSigBytes ∧
    source.transaction.CommonMessage hash source.job.previousOutputs plan.message := by
  obtain ⟨proofs, signatures, outputs, binding, _, _, _⟩ := Occurrence.inventory original
  have ss := planned.spends.lengths
  have os := planned.outputs.lengths
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, planned.message⟩
  · simp [Plan.batch, List.length_zipWith, List.length_zip, ss, proofs, signatures]
  · simp [Plan.batch, List.length_zipWith, os, outputs]
  · exact congrArg Point.representation planned.binding
  · simp [Plan.batch, Occurrence.bindingSignature, original.bytes]
  · simpa [Plan.batch, Occurrence.bindingSignature, original.bytes] using binding

/-- Conversely, every actual batch Spend call selects an original effect,
the same-index proof and signature, and exactly the corresponding plan row. -/
theorem SourcePlan.spendCallAt {g : GroupOps} {hash : Interpretation} {source : Occurrence} {plan : Plan}
    {prepared : Prepared} {projection : MixedBlockProjection.Projection} {raw : ByteArray}
    (planned : SourcePlan g hash source plan) (original : source.Original prepared projection raw)
    {index : Nat} {call : SaplingSpendCall} (atCall : (plan.batch source).spends[index]? = some call) :
    ∃ (inputs : SpendInputs) (view : WireV5.Spend.View) (proof signature : Span)
      (spendStart spendNext proofStart proofNext signatureStart signatureNext : Cursor),
      plan.spends[index]? = some inputs ∧ source.component.spends[index]? = some view ∧
      SpendSource g (source.component.anchor.map Prod.fst) view inputs ∧
      source.component.spendProofs[index]? = some proof ∧
      source.component.spendAuthSigs[index]? = some signature ∧
      WireV5.Spend.ViewWireSpec spendStart view spendNext ∧
      BytesSpec WireV5.proofBytes proofStart proof proofNext ∧
      BytesSpec WireV5.spendAuthSigBytes signatureStart signature signatureNext ∧
      spendStart.bytes = raw ∧ proofStart.bytes = raw ∧ signatureStart.bytes = raw ∧
      call = spendCall raw inputs (proof, signature) := by
  have size := (SourcePlan.inventory planned original).1
  have bound : index < plan.spends.length := by
    rw [← planned.spends.lengths, ← size]
    exact (List.getElem?_eq_some_iff.mp atCall).1
  let inputs := plan.spends[index]
  have atInputs : plan.spends[index]? = some inputs := List.getElem?_eq_getElem bound
  obtain ⟨view, proof, signature, a, b, c, d, e, f, hv, related, hp, hs, hw, hproof, hsig,
    ab, cb, eb, atBatch, _, _⟩ := planned.spendAt original atInputs
  exact ⟨inputs, view, proof, signature, a, b, c, d, e, f, atInputs, hv, related, hp, hs, hw,
    hproof, hsig, ab, cb, eb, Option.some.inj (atCall.symm.trans atBatch)⟩

/-- Every actual batch Output call likewise selects exactly one source row. -/
theorem SourcePlan.outputCallAt {g : GroupOps} {hash : Interpretation} {source : Occurrence} {plan : Plan}
    {prepared : Prepared} {projection : MixedBlockProjection.Projection} {raw : ByteArray}
    (planned : SourcePlan g hash source plan) (original : source.Original prepared projection raw)
    {index : Nat} {call : SaplingOutputCall} (atCall : (plan.batch source).outputs[index]? = some call) :
    ∃ (inputs : OutputInputs) (view : WireV5.Output.View) (proof : Span)
      (outputStart outputNext proofStart proofNext : Cursor),
      plan.outputs[index]? = some inputs ∧ source.component.outputs[index]? = some view ∧
      OutputSource g view inputs ∧ source.component.outputProofs[index]? = some proof ∧
      WireV5.Output.ViewWireSpec outputStart view outputNext ∧
      BytesSpec WireV5.proofBytes proofStart proof proofNext ∧
      outputStart.bytes = raw ∧ proofStart.bytes = raw ∧ call = outputCall raw inputs proof := by
  have size := (SourcePlan.inventory planned original).2.1
  have bound : index < plan.outputs.length := by
    rw [← planned.outputs.lengths, ← size]
    exact (List.getElem?_eq_some_iff.mp atCall).1
  let inputs := plan.outputs[index]
  have atInputs : plan.outputs[index]? = some inputs := List.getElem?_eq_getElem bound
  obtain ⟨view, proof, a, b, c, d, hv, related, hp, hw, hproof, ab, cb, atBatch, _⟩ :=
    planned.outputAt original atInputs
  exact ⟨inputs, view, proof, a, b, c, d, atInputs, hv, related, hp, hw, hproof, ab, cb,
    Option.some.inj (atCall.symm.trans atBatch)⟩

end Zcash.Validation.Historical.SaplingAuthorization

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Accounting.PoolEffects
open SaplingAuthorization
open ActionAuthorization (TxView)

/-- The owning receipt, prepared context and public Sapling accounting all
come from the same accepted occurrence. The zero-index prefix and ordinary
fold are kept distinct; no hidden-value or native-verifier meaning is used. -/
theorem MixedStepObservation.saplingAccounting {sha : Sha256.Interpretation}
    {hash : Blake2b256.Interpretation} {blocks : List CheckedHistory.AcceptedOccurrence}
    {before : State} {raw : ByteArray} {receivedAt ordinal : Nat}
    {result : MixedBlockValidation.Accepted} {tx : Transaction} {transaction : TxView}
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (history : MixedExecutionHistory sha hash blocks before)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (source : Occurrence) (receipt : Receipt),
      source.Original result.prepared result.commitments.projection raw ∧
      source.transaction = transaction ∧ source.job.txIndex = ordinal ∧
      tx.saplingBalance = source.balance ∧
      (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts ∧
      SourceReceiptShape result.prepared source.job receipt ∧
      SourceMixedPoolComposition sha hash before raw receivedAt result ∧
      SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
      result.after.sapling.valueBalance = before.sapling.valueBalance + result.prepared.saplingDelta ∧
      ((ordinal = 0 ∧
          ∃ (ordinary : List Transaction) (table : UtxoTable) (amount : Int)
            (orchard ironwood : HashSet) (start folded : Fold)
            (contributions : List Contributions) (fees : List Int),
            result.commitments.projection.block.transactions = tx :: ordinary ∧
            SourceOutputInsertion tx (before.height + 1) true 0 before.utxos 0 tx.outputs table amount ∧
            start = sourceCoinbaseFold before tx table amount orchard ironwood ∧
            SourceBlockPoolPrefix before.profile (before.height + 1) start ∧
            PoolEffects.SourceOrdinaryEffects before (before.height + 1) start ordinary contributions fees folded ∧
            result.prepared.saplingDelta = folded.saplingValueDelta ∧
            start.saplingValueDelta = -source.balance) ∨
        (0 < ordinal ∧
          HistoryDerivedContext sha hash (blocks.map recordedBlock) before raw
            result.commitments.projection.block result.commitments.projection.view ordinal tx
            source.job.previousOutputs ∧
          ∃ (prior next after start : Fold) (flows : Contributions) (fee : Int)
            (coinbase : Transaction) (leading trailing : List Transaction)
            (leadingFlows trailingFlows : List Contributions) (leadingFees trailingFees : List Int)
            (table : UtxoTable) (amount : Int) (orchard ironwood : HashSet),
            result.commitments.projection.block.transactions = coinbase :: (leading ++ tx :: trailing) ∧
            leading.length + 1 = ordinal ∧
            SourceOutputInsertion coinbase (before.height + 1) true 0 before.utxos 0 coinbase.outputs table amount ∧
            start = sourceCoinbaseFold before coinbase table amount orchard ironwood ∧
            SourceBlockPoolPrefix before.profile (before.height + 1) start ∧
            PoolEffects.SourceOrdinaryEffects before (before.height + 1) start leading leadingFlows leadingFees prior ∧
            PoolEffects.SourceOrdinaryEffect before (before.height + 1) prior tx
              source.job.previousOutputs flows fee next ∧
            PoolEffects.SourceOrdinaryEffects before (before.height + 1) next trailing trailingFlows trailingFees after ∧
            result.prepared.saplingDelta = after.saplingValueDelta ∧
            flows.sapling = Flow.ofBalance source.balance ∧
            next.saplingValueDelta = prior.saplingValueDelta - source.balance)) := by
  have parent := history.poolHistory.1
  obtain ⟨source, receipt, original, same, ordinalEq, balance, _, paired, shape⟩ :=
    observed.saplingAuthorizationOwner parent atTx indexed present
  obtain ⟨composition, ledger⟩ := observed.poolComposition parent
  refine ⟨source, receipt, original, same, ordinalEq, balance, paired, shape, composition,
    ledger, composition.composition.installed.sapling, ?_⟩
  cases ordinal with
  | zero =>
      left
      refine ⟨rfl, ?_⟩
      obtain ⟨coinbase, ordinary, table, amount, orchard, ironwood, start, folded,
        contributions, fees, layout, insertion, startEq, prefixProof, effects, _, _, _, _, _,
        _, _, _, saplingDelta, _⟩ := composition.composition.ordered.ordered
      have sameTx : coinbase = tx := by simpa [layout] using atTx
      subst coinbase
      refine ⟨ordinary, table, amount, orchard, ironwood, start, folded, contributions, fees,
        layout, insertion, startEq, prefixProof, effects, saplingDelta, ?_⟩
      rw [startEq]
      simp [sourceCoinbaseFold, balance]
  | succ index =>
      right
      have positive : 0 < index + 1 := Nat.succ_pos index
      have context : result.prepared.scriptContexts[index + 1]? = some source.job.previousOutputs := by
        simpa [ordinalEq] using original.context
      obtain ⟨_, derived, _, _, _, _, _, _, _⟩ :=
        observed.poolContext history positive atTx context
      obtain ⟨coinbase, ordinary, table, amount, orchard, ironwood, start, folded,
        contributions, fees, layout, insertion, startEq, prefixProof, effects, _, _, _, _, _,
        contexts, _, _, saplingDelta, _⟩ := composition.composition.ordered.ordered
      have selected : ordinary[index]? = some tx := by simpa [layout] using atTx
      obtain ⟨leading, trailing, prior, next, after, leadingFlows, trailingFlows, leadingFees, trailingFees,
        previous, flows, fee, split, leadingLength, leadingEffects, effect, trailingEffects, afterFold⟩ :=
          effects.occurrence selected
      obtain ⟨leadingContexts, leadingExtension, leadingContextLength⟩ := leadingEffects.context_extension
      obtain ⟨trailingContexts, trailingExtension, _⟩ := trailingEffects.context_extension
      have startContexts : start.contextsRev.reverse = [[]] := by rw [startEq]; rfl
      have foldedContexts : folded.contextsRev.reverse =
          ([] :: leadingContexts) ++ previous :: trailingContexts := by
        rw [← afterFold, trailingExtension, effect.context, List.reverse_cons, leadingExtension, startContexts]
        simp [List.append_assoc]
      have prefixLength : ([] :: leadingContexts).length = index + 1 := by
        simp [leadingContextLength, leadingLength]
      have selectedContext : result.prepared.scriptContexts[index + 1]? = some previous := by
        rw [contexts, foldedContexts, List.getElem?_append_right (Nat.le_of_eq prefixLength)]
        simp [prefixLength]
      have samePrevious : previous = source.job.previousOutputs :=
        Option.some.inj (selectedContext.symm.trans context)
      subst previous
      have selectedLayout : result.commitments.projection.block.transactions =
          coinbase :: (leading ++ tx :: trailing) := layout.trans (congrArg (coinbase :: ·) split)
      have selectedLength : leading.length + 1 = index + 1 := congrArg (· + 1) leadingLength
      have finalDelta : result.prepared.saplingDelta = after.saplingValueDelta := by
        simpa [afterFold] using saplingDelta
      have flow : flows.sapling = Flow.ofBalance source.balance := by
        obtain ⟨_, _, _, _, _, readback, _⟩ := effect.evidence
        simpa [balance] using readback.sapling
      have delta : next.saplingValueDelta = prior.saplingValueDelta - source.balance := by
        cases effect with
        | make step _ _ _ _ _ _ _ => simpa [balance] using step.saplingDelta
      exact ⟨positive, derived, prior, next, after, start, flows, fee, coinbase, leading, trailing,
        leadingFlows, trailingFlows, leadingFees, trailingFees, table, amount, orchard, ironwood,
        selectedLayout, selectedLength, insertion, startEq, prefixProof, leadingEffects, effect,
        trailingEffects, finalDelta, flow, delta⟩

end Zcash.Validation.Historical.UtxoProvenance
