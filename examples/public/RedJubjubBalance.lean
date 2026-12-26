module

public import Zcash.Validation.Historical.RedJubjub.Balance
meta import Zcash.Validation.Historical.RedJubjub.Route
meta import Zcash.Primitives.RedJubjub
meta import Zcash.Pools.Sapling.Statement.Coordinates

open Zcash.Types Zcash.Pools.Sapling.Statement Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.UtxoProvenance
open Zcash.Validation.Historical.SaplingAuthorization Zcash.Validation.Historical.RedJubjub
open Zcash.Validation.Historical.ActionAuthorization (TxView)

namespace RedJubjubBalance

/-- The selected accepted occurrence, binding signature and installed value
are obtained together. This does not assume native signature soundness,
extraction or a nonempty Spend list. -/
public theorem pureBinding {sha before raw time scope receipts result s p blocks} {ordinal : Nat}
    {tx : Transaction} {transaction : TxView}
    (history : FixedSaplingHistory sha Blake2b256.hash p blocks before)
    (prepared : MixedBlockValidation.prepare sha Blake2b256.hash before ⟨raw, 0, raw.size⟩ time = .ok scope)
    (finished : Zcash.Validation.Historical.RedJubjub.finish Blake2b256.hash s p scope receipts = .ok result)
    (selected : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (view : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (source : Occurrence) (receipt : Receipt) (checked : Checked source),
      Use result raw source receipt checked ∧ source.job.txIndex = ordinal ∧ tx.saplingBalance = source.balance ∧
      Zcash.Primitives.RedJubjub.verify .binding checked.plan.bindingKey.representation.toWireBytes
        checked.plan.message.val (source.bindingSig.extract raw) = true ∧
      result.after.sapling.valueBalance = before.sapling.valueBalance + result.prepared.saplingDelta := by
  have run := Scope.pure prepared finished
  obtain ⟨source, receipt, checked, use, _, owner, balance, _, _, installed⟩ :=
    run.fixed.observation.localSapling run.gate history.mixed.poolHistory.1 selected view present
  exact ⟨source, receipt, checked, use, owner, balance, use.originalBinding.2, installed⟩

/-- Both `Scope.pure` and `Scope.staged` feed this result. A residual event
is required only for a locally accepted use, in its own transcript. -/
public theorem installed {sha p before raw time result blocks} {m : Zcash.Validation.Historical.RedJubjub.Model}
    (step : Scope sha p before raw time result)
    (history : FixedSaplingHistory sha Blake2b256.hash p blocks before) (covered : ModernSapling result)
    (events : ∀ index, ResidualAt m result raw index) :
    ∃ ws, Rows (SaplingEntry m.balance Blake2b256.hash result raw)
        result.commitments.projection.block.transactions.zipIdx ws ∧
      result.after.sapling.valueBalance = before.sapling.valueBalance - (ws.map saplingNet).sum :=
  (step.installed history covered events).2.2

end RedJubjubBalance

-- Component cases only, not shielded transactions. The identity binding
-- key is permitted here; the same bytes must fail Sapling rk/cv admission.
public def main : IO Unit := do
  let g := Coordinates.group
  let .ok p := Zcash.Validation.Historical.RedJubjub.point g.spendBase.representation
    | throw (IO.userError "non-small spending base refused")
  let key := g.bindingKey [p.val, p.val] [p.val, p.val] 0
  unless decide (key = g.identity) do throw (IO.userError "equal ordered commitments did not cancel")
  let .error .smallOrder := Zcash.Validation.Historical.RedJubjub.point key.representation
    | throw (IO.userError "identity admitted as a Sapling input")
  let sig := g.identity.representation.toWireBytes ++ (0 : Hash32).toWireBytes
  unless Zcash.Primitives.RedJubjub.verify .binding key.representation.toWireBytes ByteArray.empty sig do
    throw (IO.userError "identity binding case failed")
  IO.println "ok: Sapling input admission, cancellation and raw identity binding"
