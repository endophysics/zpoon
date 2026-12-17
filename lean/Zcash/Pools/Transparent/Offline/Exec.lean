module

public import Zcash.Pools.Transparent.Offline.Spec
public import Zcash.Pools.Transparent.Exec

@[expose] public section

namespace Zcash.Pools.Transparent.Offline

open Zcash.Pools.Transparent (UtxoTable)
open Zcash.Types

/-- Operational absence of context is distinct from a completed rule rejection. -/
inductive Error where
  | invalidSnapshot
  | missingContext
  | missingUtxo
  | invalidInput
  | duplicateSpend
  | invalidOrigin
  | earlySpend
  | sourceDomain
  | amountRange
  | outputIndex
  | negativeFee
  deriving DecidableEq, BEq

/-- Load only the explicit footprint, never treating an omitted row as absence. -/
def loadRows (parentHeight : Nat) (table : UtxoTable) :
    List Zcash.Pools.Transparent.ReadEntry → Except Error UtxoTable
  | [] => .ok table
  | entry :: entries => do
      if ¬ EntryValid parentHeight entry then .error .invalidSnapshot
      if table.get? entry.point.key ≠ none then .error .invalidSnapshot
      loadRows parentHeight (table.insert entry.point.key entry) entries

/-- Resolve and consume one input without copying the UTXO footprint. -/
def spendOne (policy : Policy) (state : State) (input : Zcash.Pools.Transparent.TxInput) :
    Except Error (State × Zcash.Pools.Transparent.Output) := do
  if input.point.isNull ≠ false ∨ input.coinbaseHeight ≠ none then .error .invalidInput
  if ¬ CreationPrecedesSpend policy input.point then .error .earlySpend
  if state.spent.get? input.point.key ≠ none then .error .duplicateSpend
  let entry ← match state.rows.get? input.point.key with
    | none => .error .missingContext
    | some entry => pure entry
  if entry.point ≠ input.point then .error .invalidSnapshot
  let utxo ← match entry.value with
    | none => .error .missingUtxo
    | some utxo => pure utxo
  if ¬ SourceSpendDomain policy utxo then .error .sourceDomain
  if ¬ Spendable policy utxo then .error .invalidOrigin
  pure ({
    rows := state.rows.insert input.point.key { point := input.point, value := none }
    spent := state.spent.insert input.point.key ()
    journalRev := { point := input.point, before := some utxo, after := none } :: state.journalRev
  }, utxo.output)

/-- Preserve input order in the exact script/fee context. -/
def spendInputs (policy : Policy) (state : State) :
    List Zcash.Pools.Transparent.TxInput → Except Error Resolved
  | [] => .ok { state, previousOutputs := [] }
  | input :: inputs => do
      let (middle, previous) ← spendOne policy state input
      let later ← spendInputs policy middle inputs
      pure { state := later.state, previousOutputs := previous :: later.previousOutputs }

/-- Materialize one output and preserve its authenticated, exact before-image. -/
def createOne (height : UInt32) (coinbase : Bool) (transactionId : Zcash.Types.Hash32)
    (index : Nat) (state : State) (output : Zcash.Pools.Transparent.Output) : Except Error State := do
  if ¬ index ≤ 4294967295 then .error .outputIndex
  let point := OutputPoint transactionId index
  let entry ← match state.rows.get? point.key with
    | none => .error .missingContext
    | some entry => pure entry
  if entry.point ≠ point then .error .invalidSnapshot
  let utxo : Zcash.Pools.Transparent.Utxo := { output, height, coinbase }
  pure {
    rows := state.rows.insert point.key { point, value := some utxo }
    spent := state.spent
    journalRev := { point, before := entry.value, after := some utxo } :: state.journalRev
  }

/-- Tail-recursive output creation with a constant-time reverse journal. -/
def createOutputs (height : UInt32) (coinbase : Bool) (transactionId : Zcash.Types.Hash32)
    (index : Nat) (state : State) : List Zcash.Pools.Transparent.Output → Except Error State
  | [] => .ok state
  | output :: outputs => do
      let middle ← createOne height coinbase transactionId index state output
      createOutputs height coinbase transactionId (index + 1) middle outputs

/-- The already-frozen checked prefix accumulator is shared, not reimplemented. -/
def outputTotal (outputs : List Zcash.Pools.Transparent.Output) : Except Error Int :=
  (Zcash.Pools.Transparent.checkedOutputPrefix 0 outputs).mapError (fun _ => .amountRange)

/-- Arithmetic follows the source operation order rather than unchecked cancellation. -/
def feeFromTotals (inputTotal outputTotal : Int) (flow : ShieldedFlow) : Except Error Int := do
  if ¬ Zcash.Accounting.ValidAmount true flow.sapling then .error .amountRange
  if ¬ Zcash.Accounting.ValidAmount true flow.orchard then .error .amountRange
  if ¬ Zcash.Accounting.ValidAmount true flow.ironwood then .error .amountRange
  let transparent := inputTotal - outputTotal
  if ¬ Zcash.Accounting.ValidAmount true transparent then .error .amountRange
  let withSapling := transparent + flow.sapling
  if ¬ Zcash.Accounting.ValidAmount true withSapling then .error .amountRange
  let withOrchard := withSapling + flow.orchard
  if ¬ Zcash.Accounting.ValidAmount true withOrchard then .error .amountRange
  let fee := withOrchard + flow.ironwood
  if ¬ Zcash.Accounting.ValidAmount false fee then .error .negativeFee
  pure fee

structure PreparedTransaction where
  state : State
  previousOutputs : List Zcash.Pools.Transparent.Output
  fee : Int
  inputTotal : Int
  outputTotal : Int

/-- Ordinary transaction UTXO execution, including shielded-only transactions. -/
def prepareTransaction (policy : Policy) (transactionId : Zcash.Types.Hash32)
    (inputs : List Zcash.Pools.Transparent.TxInput) (outputs : List Zcash.Pools.Transparent.Output) (flow : ShieldedFlow)
    (before : State) : Except Error PreparedTransaction := do
  let resolved ← spendInputs policy before inputs
  let inputTotal ← outputTotal resolved.previousOutputs
  let createdTotal ← outputTotal outputs
  let fee ← feeFromTotals inputTotal createdTotal flow
  let after ← createOutputs (UInt32.ofNat policy.height) false transactionId 0 resolved.state outputs
  pure {
    state := after
    previousOutputs := resolved.previousOutputs
    fee
    inputTotal
    outputTotal := createdTotal
  }

end Zcash.Pools.Transparent.Offline
