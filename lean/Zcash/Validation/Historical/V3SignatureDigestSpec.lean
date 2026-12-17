module

public import Zcash.Transaction.SignatureDigest.V3.Context
public import Zcash.Validation.Historical.Spec
public import Zcash.Validation.Historical.SupportedBlockProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.V3SignatureDigest

open Zcash.Encoding.Fields
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical.SupportedBlockProjection


/-- The wrapper has a distinct failure for a request outside the Overwinter
adapter. Core digest failures remain unchanged under `digest`. -/
inductive Error where
  | digest (error : Zcash.Transaction.SignatureDigest.V3.Error)
  | era
  | inputIndex
  | spend (error : RejectReason)
  | missingAuthorization
  deriving DecidableEq

/-- An externally supplied script-execution relation. It deliberately says
nothing about `scriptPubKey`: in particular, a redeem script may be the exact
script code while differing from the spent output's locking script. -/
abbrev ScriptContextFidelity := Transaction → Nat → ByteArray → Prop

/-- The JoinSplit authorization tail is present only for a nonempty JoinSplit
vector. Exact wire validity is supplied separately by the V3 view relation. -/
def RealJoinSplitAuthorization (view : Zcash.Transaction.V3.View) : Prop :=
  ∃ head tail authorization,
    view.joinSplits = head :: tail ∧ view.authorization = some authorization


/-- Lookup at an input ordinal, after deleting the preceding input points in
exact spend order. -/
def InputLookupAt : UtxoTable → List TxInput → Nat → TxInput → Utxo → Prop
  | table, input :: _, 0, selected, utxo =>
      selected = input ∧ SourceInputOrigin table input utxo
  | table, input :: inputs, index + 1, selected, utxo =>
      InputLookupAt (table.erase input.point) inputs index selected utxo
  | _, _, _, _, _ => False

/-- The source spent-input relation plus the concrete selected ordered lookup
and its retained resolved output. -/
def SourceSpentInputAt (consensus : Zcash.Network.Historical.Consensus) (height : Nat) (table : UtxoTable)
    (inputs : List TxInput) (after : UtxoTable) (previous : List Output) (total : Int) (index : Nat)
    (input : TxInput) (output : Output) : Prop :=
  SourceSpentInputs consensus height table inputs after previous total ∧
    inputs[index]? = some input ∧ previous[index]? = some output ∧
      ∃ utxo, InputLookupAt table inputs index input utxo ∧ output = utxo.output

/-- Exact correspondence for one projected historical input and the V3 source
input at the same ordinal. The scriptSig is retained here only as DTO/source
fidelity; it is not used as script code by ZIP 143. -/
def ProjectedV3InputAt (view : Zcash.Transaction.V3.View) (transaction : Transaction)
    (index : Nat) (wireInput : Zcash.Transaction.Transparent.Wire.InputView)
    (dtoInput : TxInput) : Prop :=
  view.inputs[index]? = some wireInput ∧
    transaction.inputs[index]? = some dtoInput ∧
      dtoInput.point = wireInput.previousOutput ∧
        dtoInput.sequence = wireInput.sequence.toNat ∧
          dtoInput.scriptSig = wireInput.scriptSig.extract view.cursor.bytes

/-- The selected preparation is specifically Overwinter. `PreparationBinding`
fixes the era from the existing upgrade selection; no second branch table is
introduced here. -/
def OverwinterPreparation (state : State) (block : Zcash.Primitives.Historical.Block)
    (prepared : Prepared) : Prop :=
  PreparationBinding state block prepared ∧ prepared.era = .overwinter

/-- Exact source/projection information for the selected V3 transaction in a
complete block payload. The `field` preserves the projected DTO alongside the
block decoder's occurrence proof. -/
structure V3BlockOccurrence (digests : Digests) (raw : ByteArray)
    (block : Zcash.Primitives.Historical.Block) (blockView : Zcash.Block.Supported.View)
    (transactionIndex : Nat) (view : Zcash.Transaction.V3.View)
    (transaction : Transaction) : Prop where
  source : SourceSupportedBlockFields digests ⟨raw, 0, raw.size⟩ block blockView
  indexed : blockView.transactions[transactionIndex]? = some (.v3 view)
  projected : block.transactions[transactionIndex]? = some transaction
  field : TransactionField digests (.v3 view) transaction


end Zcash.Validation.Historical.V3SignatureDigest
