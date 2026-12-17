module

public import Zcash.Validation.Historical.ActionAuthorizationSpec
public import Zcash.Pools.Transparent.Script.VM.Types

@[expose] public section

namespace Zcash.Validation.Historical.ScriptDigest

open Zcash.Primitives.Historical Zcash.Primitives.Blake2b256
open Zcash.Pools.Transparent.Script

/-- The selected tag and operand are those of this exact reached trial. -/
def context (previous : List Output) (input : Nat) (trial : VM.Trial) :
    Zcash.Transaction.SignatureDigest.V5.Context :=
  V5SignatureDigest.signingContext (.transparent input (Int.ofNat trial.tag.toNat)) previous

def DigestSpec (hash : Interpretation) (tx : ActionAuthorization.TxView)
    (previous : List Output) (input : Nat) (trial : VM.Trial) (digest : ByteArray) : Prop :=
  trial.candidate.operand = trial.der.push trial.tag ∧
  ∃ d : Digest, d.val = digest ∧
    match tx with
    | .v5 view => Zcash.Transaction.SignatureDigest.V5.DigestSpec hash view (context previous input trial) ⟨d⟩
    | .v6 view => Zcash.Transaction.SignatureDigest.V6.DigestSpec hash view (context previous input trial) ⟨d⟩

/-- The predicate is generated from this exact trace and indexed occurrence,
not supplied as an independent Script premise. -/
def v5Occurrence (events : List VM.Event) (ordinal : Nat) (view : Zcash.Transaction.V5.View)
    (input : Nat) : V5SignatureDigest.TransparentScriptCheck :=
  fun view' input' der operand => view' = view ∧ input' = input ∧
    ∃ trial digest result, events[ordinal]? = some (.verify trial digest result) ∧
      trial.der = der ∧ trial.candidate.operand = operand

def v6Occurrence (events : List VM.Event) (ordinal : Nat) (raw : ByteArray)
    (txIndex input : Nat) : V6SignatureDigest.TransparentScriptCheck :=
  fun raw' txIndex' requestId input' der operand => raw' = raw ∧ txIndex' = txIndex ∧
    requestId = ordinal ∧ input' = input ∧
    ∃ trial digest result, events[ordinal]? = some (.verify trial digest result) ∧
      trial.der = der ∧ trial.candidate.operand = operand

def v5Request (input : Nat) (trial : VM.Trial) : V5SignatureDigest.TransparentRequest :=
  ⟨input, trial.der, Int.ofNat trial.tag.toNat, trial.tag, trial.candidate.operand⟩

def v6Request (input ordinal : Nat) (trial : VM.Trial) : V6SignatureDigest.TransparentRequest :=
  ⟨ordinal, input, trial.der, Int.ofNat trial.tag.toNat, trial.tag, trial.candidate.operand⟩

end Zcash.Validation.Historical.ScriptDigest
