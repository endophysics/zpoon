module

public import Zcash.Pools.Transparent.Script.VM.Spec
public import Zcash.Pools.Transparent.Script.VM.Meaning
public import Zcash.Validation.Historical.ScriptDigestSpec
public import Zcash.Validation.Historical.MixedBlockProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.ScriptExecution

open Zcash.Pools.Transparent.Script Zcash.Primitives.Historical
open Zcash.Transaction.Transparent.Wire (InputView)
open ScriptDigest (TxView)

/-- This tag names the layout, not the raw version word signed by Sprout. -/
def version : TxView → Nat
  | .sprout (.v1 _) => 1
  | .sprout (.effectiveV2 _) => 2
  | .zip (.v3 _) _ => 3
  | .zip (.v4 _) _ => 4
  | .v5 _ => 5
  | .v6 _ => 6

def context (tx : TxView) (i : Nat) (wire : InputView) : VM.Context :=
  { inputIndex := i, outputCount := tx.supported.outputs.length,
    lockTime := tx.supported.lockTime.toNat, sequence := wire.sequence.toNat, policy := tx.policy }

/-- Only per-hash and per-ECDSA meanings; no native success, digest, count,
transport or Script predicate. Association and exhaustion are proved separately. -/
def Truthful (p : VM.Primitives) (receipts : List Receipt) : Prop :=
  ∀ r ∈ receipts, ∀ transcript, r.scriptExecution = some transcript →
    ∀ row ∈ transcript.inputs, (∀ event ∈ row.events, VM.Meaning p event) ∧
      (∀ event ∈ row.signing, VM.Meaning p event)

/-- Both scripts and the exact message association are indexed into one
original occurrence and one resolution. A false ECDSA result is permitted. -/
structure InputSource (hash : Zcash.Primitives.Blake2b256.Interpretation) (p : VM.Primitives)
    (tx : TxView) (previous : List Output) (i : Nat) (wire : InputView) (coin : Output)
    (events : List VM.Event) : Prop where
  selected : tx.supported.inputs[i]? = some wire
  spent : previous[i]? = some coin
  evaluated : VM.Evaluation (context tx i wire) (wire.scriptSig.extract tx.bytes)
    coin.scriptPubKey events (.ok ())
  primitive : ∀ event ∈ events, VM.Meaning p event
  message : ∀ trial digest result, VM.Event.verify trial digest result ∈ events →
    ScriptDigest.DigestSpec hash p tx previous i trial digest

/-- Source-bound failure of one reached input. Primitive meanings do not
require a verification result to be true. -/
structure FailedInputSource (hash : Zcash.Primitives.Blake2b256.Interpretation) (p : VM.Primitives)
    (tx : TxView) (previous : List Output) (i : Nat) (wire : InputView) (coin : Output)
    (events : List VM.Event) (cause : VM.Failure) : Prop where
  selected : tx.supported.inputs[i]? = some wire
  spent : previous[i]? = some coin
  evaluated : VM.Evaluation (context tx i wire) (wire.scriptSig.extract tx.bytes)
    coin.scriptPubKey events (.error cause)
  primitive : ∀ event ∈ events, VM.Meaning p event
  message : ∀ trial digest result, VM.Event.verify trial digest result ∈ events →
    ScriptDigest.DigestSpec hash p tx previous i trial digest

end Zcash.Validation.Historical.ScriptExecution
