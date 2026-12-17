module

public import Zcash.Transaction.SignatureDigest.V5.Spec
public import Zcash.Validation.Historical.StateInvariantSpec
public import Zcash.Validation.Historical.V5ComputedProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.V5SignatureDigest

open Zcash.Encoding.Fields
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.V5ComputedProjection
open Zcash.Validation.Historical.V5Projection

/-- The selected historical policy, not the transaction's embedded branch,
admits the V5 envelope used by this adapter. -/
def V5EraAllowed (prepared : Prepared) : Prop :=
  prepared.effective.format.acceptsVersion 5 true Zcash.Transaction.V5.nu5GroupId.toNat 0 = true

/-- The effective upgrade is selected by normal preparation before V5 format
admission is checked.  The encoded branch never selects its own policy. -/
def V5Preparation (state : State) (block : Zcash.Primitives.Historical.Block)
    (prepared : Prepared) : Prop :=
  PreparationBinding state block prepared ∧ V5EraAllowed prepared

/-- Contextual V5 use checks the encoded source branch against the independently
selected effective era.  It does not use the encoded word to choose that era. -/
def V5BranchAgreement (view : Zcash.Transaction.V5.View) (prepared : Prepared) : Prop :=
  view.branchId.toNat = branchId prepared.era

/-- One actual V5 occurrence in an exact supported-block source, with the
historical DTO computed from that same V5 view. -/
structure V5BlockOccurrence (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (raw : ByteArray) (block : Zcash.Primitives.Historical.Block)
    (blockView : Zcash.Block.Supported.View) (transactionIndex : Nat)
    (view : Zcash.Transaction.V5.View) (transaction : Transaction) : Prop where
  source : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ blockView
    { bytes := raw, position := raw.size, limit := raw.size }
  indexed : blockView.transactions[transactionIndex]? = some (.v5 view)
  projected : block.transactions[transactionIndex]? = some transaction
  computed : BlockComputed hash raw blockView transactionIndex view transaction

/-- Exact same-ordinal correspondence of a wire V5 transparent input and its
computed DTO input.  This retains source `scriptSig` even though ZIP 244
signature messages use the previous output's `scriptPubKey`. -/
def ProjectedV5InputAt (view : Zcash.Transaction.V5.View) (transaction : Transaction)
    (index : Nat) (wireInput : Zcash.Transaction.Transparent.Wire.InputView)
    (dtoInput : TxInput) : Prop :=
  view.inputs[index]? = some wireInput ∧
    transaction.inputs[index]? = some dtoInput ∧
      dtoInput.point = wireInput.previousOutput ∧
        dtoInput.sequence = wireInput.sequence.toNat ∧
          dtoInput.scriptSig = wireInput.scriptSig.extract view.bytes

/-- Convert one actual resolved historical output into ZIP 244's spent-output
record.  The selected entry and every aggregate entry therefore have the same
value and outer `scriptPubKey`. -/
def spentOutput (output : Output) : Zcash.Transaction.SignatureDigest.V5.SpentOutput :=
  { value := output.value, scriptPubKey := output.scriptPubKey }

def spentOutputs (outputs : List Output) : List Zcash.Transaction.SignatureDigest.V5.SpentOutput :=
  outputs.map spentOutput

/-- The common V5 context always derives its ordered previous-output vector
from one resolution result, never from an independent selected amount/script. -/
def signingContext (target : Zcash.Transaction.SignatureDigest.V5.Target)
    (resolved : List Output) : Zcash.Transaction.SignatureDigest.V5.Context :=
  { target, previousOutputs := spentOutputs resolved }

/-- A narrow opaque Script-execution boundary.  It names the exact input
ordinal, signature bytes, and full signature-with-hash-type suffix selected by
execution; it intentionally does not infer a hash type from the final byte of
`scriptSig`. -/
abbrev TransparentScriptCheck :=
  Zcash.Transaction.V5.View → Nat → ByteArray → ByteArray → Prop

structure TransparentRequest where
  inputIndex : Nat
  signature : ByteArray
  /-- The untruncated ZIP 244 tag supplied to the digest target. -/
  hashType : Int
  /-- Its exact one-byte serialization suffix supplied by Script execution. -/
  hashTypeByte : UInt8
  signatureWithHashType : ByteArray

/-- Faithfulness only constrains the actual external request supplied by Script
execution.  It leaves Script validity external and has no `scriptSig`-last-byte
shortcut. -/
def FaithfulTransparentRequest (check : TransparentScriptCheck)
    (view : Zcash.Transaction.V5.View) (request : TransparentRequest) : Prop :=
  request.hashType = Int.ofNat request.hashTypeByte.toNat ∧
    request.signatureWithHashType = request.signature.push request.hashTypeByte ∧
      check view request.inputIndex request.signature request.signatureWithHashType

/-- The one transparent context is built from the exact Script request suffix
and the same complete resolved vector used for all ZIP 244 aggregates. -/
def transparentContext (request : TransparentRequest) (resolved : List Output) :
    Zcash.Transaction.SignatureDigest.V5.Context :=
  signingContext (.transparent request.inputIndex request.hashType) resolved

/-- Shielded authorization uses the fixed shielded signing target while keeping
all resolved transparent outputs for the aggregate commitments. -/
def shieldedContext (resolved : List Output) : Zcash.Transaction.SignatureDigest.V5.Context :=
  signingContext .shielded resolved

/-- Source representation of a real shielded authorization use.  The selected
index is solely a use-site locator and never enters the common shielded digest
context.  Sapling binding explicitly includes output-only bundles. -/
inductive ShieldedUse where
  | saplingSpend (index : Nat)
  | saplingBinding
  | orchardAction (index : Nat)
  | orchardBinding
  deriving DecidableEq

def RealShieldedUse (view : Zcash.Transaction.V5.View) : ShieldedUse → Prop
  | .saplingSpend index =>
      ∃ spend signature, view.sapling.spends[index]? = some spend ∧
        view.sapling.spendAuthSigs[index]? = some signature
  | .saplingBinding =>
      (view.sapling.spends ≠ [] ∨ view.sapling.outputs ≠ []) ∧ view.sapling.bindingSig.isSome
  | .orchardAction index =>
      ∃ action tail signature, view.orchard.actions[index]? = some action ∧
        view.orchard.tail = some tail ∧ tail.actionSigs[index]? = some signature
  | .orchardBinding =>
      ∃ tail, view.orchard.tail = some tail

/-- The exact original span selected for one shielded authorization use.
Spend and action forms retain their requested ordinal; bindings require their
respective nonempty/present bundle. This is a locator relation only. -/
def ShieldedAuthorizationAt (view : Zcash.Transaction.V5.View) (use : ShieldedUse)
    (span : Span) : Prop :=
  match use with
  | .saplingSpend index =>
      ∃ spend, view.sapling.spends[index]? = some spend ∧
        view.sapling.spendAuthSigs[index]? = some span
  | .saplingBinding =>
      (view.sapling.spends ≠ [] ∨ view.sapling.outputs ≠ []) ∧
        view.sapling.bindingSig = some span
  | .orchardAction index =>
      ∃ action tail, view.orchard.actions[index]? = some action ∧
        view.orchard.tail = some tail ∧ tail.actionSigs[index]? = some span
  | .orchardBinding =>
      ∃ tail, view.orchard.tail = some tail ∧ tail.bindingSig = span

/-- The whole ordered source result ties every DTO input to its same wire input
and carries one resolved-output list in input order.  Parent UTXO fidelity is a
separate visible premise: `SourceUtxoIndex` establishes lookup-key consistency,
not historical-byte authentication. -/
structure WholeResolvedInputs (view : Zcash.Transaction.V5.View) (transaction : Transaction)
    (consensus : Zcash.Network.Historical.Consensus) (height : Nat) (table after : UtxoTable)
    (resolved : List Output) (total : Int) (spentCoinbase : Bool) : Prop where
  resolution : SourceResolvedInputs consensus height table transaction.inputs after resolved total spentCoinbase
  inputMap : ∀ (index : Nat) (wireInput : Zcash.Transaction.Transparent.Wire.InputView)
      (dtoInput : TxInput),
    view.inputs[index]? = some wireInput → transaction.inputs[index]? = some dtoInput →
      dtoInput.point = wireInput.previousOutput ∧ dtoInput.sequence = wireInput.sequence.toNat ∧
        dtoInput.scriptSig = wireInput.scriptSig.extract view.bytes

/-- A selected input/output pair belongs to the exact common source vector and
uses `WholeResolvedInputs.inputMap` at that same ordinal. -/
def ResolvedInputAt (whole : WholeResolvedInputs view transaction consensus height table after
    resolved total spentCoinbase) (index : Nat)
    (wireInput : Zcash.Transaction.Transparent.Wire.InputView) (input : TxInput) (output : Output) : Prop :=
  ∃ inputAt : transaction.inputs[index]? = some input,
    ∃ wireAt : view.inputs[index]? = some wireInput,
      ∃ _outputAt : resolved[index]? = some output,
        ∃ mapped : input.point = wireInput.previousOutput ∧ input.sequence = wireInput.sequence.toNat ∧
          input.scriptSig = wireInput.scriptSig.extract view.bytes,
          mapped = whole.inputMap index wireInput input wireAt inputAt

/-- Construct the selected relation only through the input map stored in the
complete resolved vector. -/
theorem resolvedInputAt_of_whole (whole : WholeResolvedInputs view transaction consensus height table after
    resolved total spentCoinbase) (inputAt : transaction.inputs[index]? = some input)
    (wireAt : view.inputs[index]? = some wireInput) (outputAt : resolved[index]? = some output) :
    ResolvedInputAt whole index wireInput input output :=
  ⟨inputAt, wireAt, outputAt, whole.inputMap index wireInput input wireAt inputAt, rfl⟩

/-- Complete source derivation for the selected prepared Script context.  The
coinbase placeholder is retained as `contextsRev = [[]]`, and the final list
uses its required reversal.  Preceding insertions are represented by the
actual `SourceOrdinaries` prefix rather than an unrelated parent lookup. -/
def PreparedContextAt (state : State) (block : Zcash.Primitives.Historical.Block)
    (prepared : Prepared) (transactionIndex : Nat) (transaction : Transaction)
    (before after : Fold) (resolved : List Output) : Prop :=
  ∃ coinbase ordinary suffix coinbaseTable coinbaseAmount orchardNullifiers ironwoodNullifiers folded,
    block.transactions = coinbase :: ordinary ++ transaction :: suffix ∧
      transactionIndex = ordinary.length + 1 ∧
        SourceOutputInsertion coinbase (state.height + 1) true 0 state.utxos 0 coinbase.outputs
          coinbaseTable coinbaseAmount ∧
        SourceOrdinaries state (state.height + 1)
          (sourceCoinbaseFold state coinbase coinbaseTable coinbaseAmount orchardNullifiers ironwoodNullifiers)
          ordinary before ∧
        SourceOrdinaryStep state (state.height + 1) transaction before after ∧
        SourceOrdinaries state (state.height + 1) after suffix folded ∧
        prepared.scriptContexts = folded.contextsRev.reverse ∧
        prepared.scriptContexts[transactionIndex]? = some resolved

end Zcash.Validation.Historical.V5SignatureDigest
