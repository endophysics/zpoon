module

import Zcash.Validation.Historical.SaplingGroth16.Retained

open Zcash.Encoding.Fields (Span)
open Zcash.Pools.Sapling.Statement
open Zcash.Primitives Zcash.Primitives.Groth16 Zcash.Primitives.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.SaplingAuthorization (Occurrence)
open Zcash.Validation.Historical.SaplingGroth16

-- Use only the exported exact-byte and accepted-proof theorems.
example (keys : Keys) (inputs : SpendInputs) (proof : ByteArray)
    (ok : checkSaplingProof keys.spend inputs proof = .ok ()) : SaplingProofEquation keys.spend inputs proof :=
  checkSaplingProof_iff.mp ok

example (keys : Keys) {hash sinsemilla pedersen scope receipts result raw receipt} {source : Occurrence}
    (ok : finish keys hash sinsemilla pedersen scope receipts = .ok result)
    (original : source.Original result.prepared result.commitments.projection raw)
    (paired : (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts)
    (shape : SourceReceiptShape result.prepared source.job receipt) :
    ∃ checked : Checked keys source,
      (∀ (j : Nat) inputs, checked.signatures.plan.spends[j]? = some inputs →
        ∃ (span : Span), source.component.spendProofs[j]? = some span ∧
          SaplingProofEquation keys.spend inputs (span.extract raw)) ∧
      (∀ (j : Nat) inputs, checked.signatures.plan.outputs[j]? = some inputs →
        ∃ (span : Span), source.component.outputProofs[j]? = some span ∧
          SaplingProofEquation keys.output inputs (span.extract raw)) := by
  obtain ⟨checked, use⟩ := (finish_sound ok).1.useAt original paired shape
  exact ⟨checked, fun _ _ h => use.spendProof h, fun _ _ h => use.outputProof h⟩

open Zcash.Chain.Historical
open Zcash.Validation.Historical.ActionAuthorization (TxView)

example {keys sha hash sinsemilla pedersen path ordinal tx} {index : Nat} {edge : Branch.Edge} {transaction : TxView}
    (history : Retained keys sha hash sinsemilla pedersen path)
    (owned : path.records.reverse[index]? = some edge)
    (atTx : edge.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (viewAt : edge.result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (present : semanticHasSaplingBundle tx = true) :
    ∃ source : Occurrence, source.transaction = transaction ∧ source.job.txIndex = ordinal ∧
      ∃ (receipt : Receipt) (checked : Checked keys source), Use edge.result edge.source.raw source receipt checked := by
  obtain ⟨source, receipt, checked, use, same, index, _⟩ := history.saplingUse owned atTx viewAt present
  exact ⟨source, same, index, receipt, checked, use⟩

#print axioms Zcash.Primitives.Groth16.checkSaplingProof_iff
#print axioms Zcash.Validation.Historical.SaplingGroth16.Finished.useAt
#print axioms Zcash.Validation.Historical.SaplingGroth16.Use.originalSpend
#print axioms Zcash.Validation.Historical.SaplingGroth16.Use.originalOutput
#print axioms Zcash.Validation.Historical.SaplingGroth16.Retained.saplingUse
