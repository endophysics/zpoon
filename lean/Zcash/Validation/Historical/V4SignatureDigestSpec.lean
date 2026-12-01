import Zcash.Transaction.SignatureDigest.V4.Context
import Zcash.Validation.Historical.Spec
import Zcash.Validation.Historical.SupportedBlockProjectionSpec
import Zcash.Validation.Historical.V3SignatureDigestExec

namespace Zcash.Validation.Historical.V4SignatureDigest

open Zcash.Encoding.Fields
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical.SupportedBlockProjection

/-- The historical adapter distinguishes context/authorization failures from
ZIP 243's source and context failures. -/
inductive Error where
  | digest (error : Zcash.Transaction.SignatureDigest.V4.Error)
  | era
  | inputIndex
  | spend (error : RejectReason)
  | missingAuthorization
  deriving DecidableEq

/-- Script-code fidelity is external to ZIP 243: a redeem script may differ
from the selected previous output's locking script. -/
abbrev ScriptContextFidelity := Zcash.Validation.Historical.V3SignatureDigest.ScriptContextFidelity

/-- The ordered source-UTXO lookup relation is shared with the V3 adapter. -/
abbrev SourceSpentInputAt := Zcash.Validation.Historical.V3SignatureDigest.SourceSpentInputAt

/-- The pre-selected-transaction fold is shared with the V3 adapter. -/
abbrev OrdinaryPrefix := Zcash.Validation.Historical.V3SignatureDigest.OrdinaryPrefix

/-- A V4 JoinSplit authorization is present exactly with its nonempty
JoinSplit vector. -/
def RealJoinSplitAuthorization (view : Zcash.Transaction.V4.View) : Prop :=
  ∃ head tail authorization,
    view.joinSplits = head :: tail ∧ view.authorization = some authorization

/-- A V4 Spend authorization is associated with one existing Spend ordinal.
The ordinal is a use-site fact, not a field in the transaction-wide digest
context. -/
def RealSpendAuthorization (view : Zcash.Transaction.V4.View) (index : Nat) : Prop :=
  ∃ spend, view.spends[index]? = some spend

/-- A binding authorization requires the V4 binding signature and at least one
Sapling action. In particular, an output-only bundle is eligible. -/
def RealBindingAuthorization (view : Zcash.Transaction.V4.View) : Prop :=
  (view.spends ≠ [] ∨ view.saplingOutputs ≠ []) ∧ view.bindingSig.isSome

/-- Ask the selected historical policy whether it admits the V4 envelope. This
uses the existing policy format selector; it is not a branch-ID table. -/
def V4EraAllowed (prepared : Prepared) : Prop :=
  prepared.effective.format.acceptsVersion 4 true Zcash.Transaction.V4.saplingV4GroupId.toNat 0 = true

/-- The preparation is tied to the existing era registry, with V4 admission
obtained from the selected format rather than a duplicated era list. -/
def V4Preparation (state : State) (block : Zcash.Primitives.Historical.Block)
    (prepared : Prepared) : Prop :=
  PreparationBinding state block prepared ∧ V4EraAllowed prepared

/-- Exact source/projection information for one tagged V4 transaction in a
complete original block. The tagged association prevents reinterpreting a V3
or modern transaction as ZIP 243 input. -/
structure V4BlockOccurrence (digests : Digests) (raw : ByteArray)
    (block : Zcash.Primitives.Historical.Block) (blockView : Zcash.Block.Supported.View)
    (transactionIndex : Nat) (view : Zcash.Transaction.V4.View)
    (transaction : Transaction) : Prop where
  source : SourceSupportedBlockFields digests ⟨raw, 0, raw.size⟩ block blockView
  indexed : blockView.transactions[transactionIndex]? = some (.v4 view)
  projected : block.transactions[transactionIndex]? = some transaction
  field : TransactionField digests (.v4 view) transaction

/-- The V4 wire input and the projected transaction input at one ordinal carry
one outpoint, sequence, and source scriptSig. -/
def ProjectedV4InputAt (view : Zcash.Transaction.V4.View) (transaction : Transaction)
    (index : Nat) (wireInput : Zcash.Transaction.Transparent.Wire.InputView)
    (dtoInput : TxInput) : Prop :=
  view.inputs[index]? = some wireInput ∧
  transaction.inputs[index]? = some dtoInput ∧
    dtoInput.point = wireInput.previousOutput ∧
      dtoInput.sequence = wireInput.sequence.toNat ∧
        dtoInput.scriptSig = wireInput.scriptSig.extract view.cursor.bytes

end Zcash.Validation.Historical.V4SignatureDigest
