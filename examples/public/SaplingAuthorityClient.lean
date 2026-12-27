module

import Zcash.Chain.Historical.SaplingAuthorityProofs

open Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Validation.Historical Zcash.Validation.Historical.SaplingAuthorization
open Zcash.Validation.Historical.UtxoProvenance

/-- The selected original row and installed public effects exist before any
compatibility or extraction premise. Only the witness conclusion is conditional. -/
example {sha hash blocks before raw time result ordinal index tx transaction spend native alg red}
    (parent : FixedSaplingHistory sha hash tree blocks before)
    (accepted : FixedSaplingStep sha hash tree before raw time result)
    (initial : SaplingTreeValidation.InitialRootAgreement tree before.profile)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (selected : tx.saplingSpends[index]? = some spend) :
    ∃ source receipt plan inputs proof signature,
      ConcreteSpendAt sha hash blocks before raw time result ordinal index tx transaction spend
        source receipt plan inputs proof signature ∧
      (AdapterMeaning native receipt → BatchSound native alg source.job (plan.batch source) →
        VerifierMeaning Coordinates.group alg Concrete.primitives red →
        ∃ w, SpendMeaning Coordinates.group Concrete.primitives inputs w ∧
          Concrete.SpendEquations inputs w ∧ spend.nullifier = (Concrete.derive w).nullifier) := by
  obtain ⟨source, receipt, plan, inputs, proof, signature, original⟩ :=
    accepted.concreteSpend parent initial atTx indexed selected
  exact ⟨source, receipt, plan, inputs, proof, signature, original,
    fun adapter sound meaning => (original.witness adapter sound meaning).2.2⟩

public def main : IO Unit := IO.println "ok: original indexed Spend selection and conditional witness compose"
