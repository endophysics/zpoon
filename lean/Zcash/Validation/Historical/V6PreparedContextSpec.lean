module

public import Zcash.Transaction.SignatureDigest.V6.Spec
public import Zcash.Validation.Historical.V6PrefixSpec

@[expose] public section

namespace Zcash.Validation.Historical.V6SignatureDigest

open Zcash.Encoding.Fields
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical

/-- The selected historical policy, not the transaction's encoded branch,
admits the V6 envelope used by this prepared adapter. -/
def V6EraAllowed (prepared : Prepared) : Prop :=
  prepared.effective.format.acceptsVersion 6 true Zcash.Transaction.V6.nu6GroupId.toNat 0 = true

/-- Preparation chooses the candidate height and policy from the supplied
parent before V6 format admission is checked. -/
def V6Preparation (state : State) (block : Zcash.Primitives.Historical.Block)
    (prepared : Prepared) : Prop :=
  PreparationBinding state block prepared ∧ V6EraAllowed prepared

/-- The source branch is compared against the already-selected effective era;
it never selects that policy itself. -/
def V6BranchAgreement (view : Zcash.Transaction.V6.View) (prepared : Prepared) : Prop :=
  view.branchId.toNat = branchId prepared.era

/-- One actual V6 occurrence in an exact supported block source.  `original`
is the enclosing block occurrence, while `view` is its source-preserving
restricted interval used by both computed digest roles. -/
structure V6BlockOccurrence (hash : V6Hash) (raw : ByteArray)
    (block : Zcash.Primitives.Historical.Block) (blockView : Zcash.Block.Supported.View)
    (transactionIndex : Nat) (original view : Zcash.Transaction.V6.View)
    (transaction : Transaction) : Prop where
  source : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ blockView
    { bytes := raw, position := raw.size, limit := raw.size }
  indexed : blockView.transactions[transactionIndex]? = some (.v6 original)
  projected : block.transactions[transactionIndex]? = some transaction
  computed : V6ComputedProjection.BlockComputed hash raw blockView transactionIndex original view transaction

/-- Exact same-ordinal correspondence retains the original outpoint, sequence,
and `scriptSig`, although V6 signing consumes the resolved outer scriptPubKey. -/
def ProjectedV6InputAt (view : Zcash.Transaction.V6.View) (transaction : Transaction)
    (index : Nat) (wireInput : Zcash.Transaction.Transparent.Wire.InputView)
    (dtoInput : TxInput) : Prop :=
  view.inputs[index]? = some wireInput ∧
    transaction.inputs[index]? = some dtoInput ∧
      dtoInput.point = wireInput.previousOutput ∧
        dtoInput.sequence = wireInput.sequence.toNat ∧
          dtoInput.scriptSig = wireInput.scriptSig.extract view.bytes

/-- V6 uses the common ZIP 244 previous-output representation but derives it
from its V6 occurrence and one actual resolution vector. -/
def spentOutput (output : Output) : Zcash.Transaction.SignatureDigest.V6.SpentOutput :=
  { value := output.value, scriptPubKey := output.scriptPubKey }

def spentOutputs (outputs : List Output) : List Zcash.Transaction.SignatureDigest.V6.SpentOutput :=
  outputs.map spentOutput

/-- Build every prepared V6 signing context from the one ordered resolution
vector, rather than a separate selected amount or script. -/
def signingContext (target : Zcash.Transaction.SignatureDigest.V6.Target)
    (resolved : List Output) : Zcash.Transaction.SignatureDigest.V6.Context :=
  { target, previousOutputs := spentOutputs resolved }

/-- All source inputs and all resolved outputs share one ordered resolution.
The parent table remains an explicit external historical-fidelity boundary. -/
structure WholeResolvedInputs (view : Zcash.Transaction.V6.View) (transaction : Transaction)
    (consensus : Zcash.Network.Historical.Consensus) (height : Nat) (table after : UtxoTable)
    (resolved : List Output) (total : Int) (spentCoinbase : Bool) : Prop where
  resolution : SourceResolvedInputs consensus height table transaction.inputs after resolved total spentCoinbase
  inputMap : ∀ (index : Nat) (wireInput : Zcash.Transaction.Transparent.Wire.InputView)
      (dtoInput : TxInput),
    view.inputs[index]? = some wireInput → transaction.inputs[index]? = some dtoInput →
      dtoInput.point = wireInput.previousOutput ∧ dtoInput.sequence = wireInput.sequence.toNat ∧
        dtoInput.scriptSig = wireInput.scriptSig.extract view.bytes

/-- A selected signing input/output is taken at one common ordinal of the
actual complete vector; it cannot substitute a separate amount or script. -/
def ResolvedInputAt (whole : WholeResolvedInputs view transaction consensus height table after
    resolved total spentCoinbase) (index : Nat)
    (wireInput : Zcash.Transaction.Transparent.Wire.InputView) (input : TxInput) (output : Output) : Prop :=
  ∃ inputAt : transaction.inputs[index]? = some input,
    ∃ wireAt : view.inputs[index]? = some wireInput,
      ∃ _outputAt : resolved[index]? = some output,
        ∃ mapped : input.point = wireInput.previousOutput ∧ input.sequence = wireInput.sequence.toNat ∧
          input.scriptSig = wireInput.scriptSig.extract view.bytes,
          mapped = whole.inputMap index wireInput input wireAt inputAt

/-- The fold context is version-neutral; exposing it here keeps the prepared
V6 contract discoverable without changing the existing preparation relation. -/
abbrev PreparedContextAt := V5SignatureDigest.PreparedContextAt

/-- The prepared V6 signing context derives source occurrence, checked V1-V6
prefix, selected policy/branch, coinbase placeholder, and the one ordered
previous-output vector from the actual preparation fold. -/
def PreparedOriginalContext (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray)
    (state : State) (block : Zcash.Primitives.Historical.Block) (index : Nat)
    (view : Zcash.Transaction.V6.View) (prepared : Prepared) (previous : List Output) : Prop :=
  ∃ blockView transaction original,
    V6BlockOccurrence hash raw block blockView index original view transaction ∧
      OriginalPrefix sha hash raw blockView block index ∧ V6Preparation state block prepared ∧
        V6BranchAgreement view prepared ∧ (index = 0 → previous = []) ∧
          (0 < index → ∃ before after spent total spentCoinbase,
            PreparedContextAt state block prepared index transaction before after previous ∧
            WholeResolvedInputs view transaction state.profile.consensus (state.height + 1)
              before.utxos spent previous total spentCoinbase ∧
            OrderedOriginalOutputs sha hash raw blockView state block index transaction.inputs previous)

/-- Construct the selected relation only through the input map stored in the
complete vector. -/
theorem resolvedInputAt_of_whole (whole : WholeResolvedInputs view transaction consensus height table after
    resolved total spentCoinbase) (inputAt : transaction.inputs[index]? = some input)
    (wireAt : view.inputs[index]? = some wireInput) (outputAt : resolved[index]? = some output) :
    ResolvedInputAt whole index wireInput input output :=
  ⟨inputAt, wireAt, outputAt, whole.inputMap index wireInput input wireAt inputAt, rfl⟩

end Zcash.Validation.Historical.V6SignatureDigest
