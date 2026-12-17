module

public import Zcash.Validation.Historical.MixedBlockProjectionSpec
public import Zcash.Validation.Historical.V6ComputedProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Transaction

/-- The selected legacy grammar, not the numerical version alone, decides
whether an occurrence uses SHA256d or the modern transaction identity. -/
def OriginalIdentity (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (raw : ByteArray)
    (view : Supported.View) (tx : Transaction) : Prop :=
  match view with
  | .legacy _ | .v3 _ | .v4 _ =>
      Identity.PreV5.Identity sha (view.span.extract raw) tx.hash
  | .v5 body => ∃ id, Identity.V5.DigestSpec blake body id ∧
      tx.hash = V5ComputedProjection.digestHash32 id.raw
  | .v6 body => ∃ id,
      Identity.V6.DigestSpec blake (V6Projection.restrictOccurrence body) id ∧
        tx.hash = V6ComputedProjection.hash32 id.raw

/-- Interpret the transparent records at the original payload spans, without
re-encoding them or using parsed DTO payloads as input. -/
def originalInput (raw : ByteArray) (input : Transparent.Wire.InputView) : TxInput :=
  ⟨input.previousOutput, input.sequence.toNat, input.scriptSig.extract raw⟩

def originalOutput (raw : ByteArray) (output : Transparent.Wire.OutputView) : Output :=
  ⟨output.value, output.scriptPubKey.extract raw⟩

def originalCoinbase (view : Supported.View) : Bool :=
  match view.inputs with
  | [input] => input.previousOutput.isNull
  | _ => false

/-- A scoped original occurrence and its actual historical transaction record.
The full ordered input and output equalities account for multiplicity, not
just membership. Retained version is the raw lower version, not its effective
legacy format. -/
structure OriginalTransaction (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (raw : ByteArray)
    (blockView : Zcash.Block.Supported.View) (ordinal : Nat)
    (view : Supported.View) (tx : Transaction) : Prop where
  indexed : blockView.transactions[ordinal]? = some view
  exact : Supported.ViewWireSpec view.cursor view view.next
  bytes : view.cursor.bytes = raw
  limit : view.cursor.limit = raw.size
  within : view.span.Within blockView.span
  identity : OriginalIdentity sha blake raw view tx
  version : tx.version = Int.ofNat view.version.raw
  inputs : tx.inputs = view.inputs.map (originalInput raw)
  outputs : tx.outputs = view.outputs.map (originalOutput raw)
  coinbase : isCoinbase tx = originalCoinbase view

/-- One complete concrete grammar frame for the recorded raw bytes, with
its header and fingerprint roles and all original occurrences bound to the
same block DTO. This is not a block acceptance or commitment certificate. -/
def OriginalBlock (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (raw : ByteArray)
    (block : Zcash.Primitives.Historical.Block) : Prop :=
  ∃ view : Zcash.Block.Supported.View,
    Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ view ⟨raw, raw.size, raw.size⟩ ∧
      block = BlockProjection.fields
        { rawSha256 := fun _ => MixedBlockProjection.fingerprintValue (sha raw)
          headerId := MixedBlockProjection.headerIdentity sha
          transactionId := fun _ => Zcash.Types.Hash32.zero }
        view block.transactions ∧
      view.transactions.length = block.transactions.length ∧
      ∀ ordinal tx, block.transactions[ordinal]? = some tx →
        ∃ original, OriginalTransaction sha blake raw view ordinal original tx

end Zcash.Validation.Historical.UtxoProvenance
