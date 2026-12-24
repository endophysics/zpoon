module

public import Zcash.Primitives.Sha256.Exec
public import Zcash.Validation.Historical.ScriptExecutionSpec

@[expose] public section

namespace Zcash.Validation.Historical.ScriptSha

open Zcash.Pools.Transparent.Script Zcash.Primitives.Historical

/-- The only primitive interpretations not supplied by the local SHA route. -/
structure Residual where
  ripemd160 : ByteArray → { bytes : ByteArray // bytes.size = 20 }
  sha1 : ByteArray → { bytes : ByteArray // bytes.size = 20 }
  verify : ByteArray → ByteArray → ByteArray → Bool

def primitives (p : Residual) : VM.Primitives where
  hash := fun algorithm input => match algorithm with
    | .ripemd160 => p.ripemd160 input
    | .sha1 => p.sha1 input
    | .sha256 => Zcash.Primitives.Sha256.hash input
    | .hash160 => p.ripemd160 (Zcash.Primitives.Sha256.hash input).val
    | .hash256 => Zcash.Primitives.Sha256.double input
  verify := p.verify

/-- Plan before calling the provider. HASH160's provider receives precisely the
raw locally computed SHA bytes at the original site. -/
def providerRequest : VM.Event → Option VM.Event
  | .hash site .hash160 input _ =>
    some (.hash site .ripemd160 (Zcash.Primitives.Sha256.hash input).val .empty)
  | .hash _ .sha256 _ _ | .hash _ .hash256 _ _ => none
  | event => some event

/-- Associate the reply with the original operation, retaining the actual
provider output. The provider itself checks the transformed request echo. -/
def associate (original reply : VM.Event) : VM.Event :=
  match original, reply with
  | .hash site .hash160 input _, .hash _ _ _ output => .hash site .hash160 input output
  | _, _ => reply

def localAnswer : VM.Event → Option VM.Event
  | .hash site .sha256 input _ => some (.hash site .sha256 input (Zcash.Primitives.Sha256.hash input).val)
  | .hash site .hash256 input _ => some (.hash site .hash256 input (Zcash.Primitives.Sha256.double input).val)
  | _ => none

/-- Recompute every retained local digest, including signing hashes. Residual
operations are checked against their interpretations in `Truthful`. -/
def eventCheck : VM.Event → Bool
  | .hash _ .sha256 input output => output == (Zcash.Primitives.Sha256.hash input).val
  | .hash _ .hash256 input output => output == (Zcash.Primitives.Sha256.double input).val
  | _ => true

def check (receipts : List Receipt) : Bool :=
  receipts.all fun r => match r.scriptExecution with
    | none => true
    | some t => t.inputs.all fun row => row.events.all eventCheck && row.signing.all eventCheck

/-- Only truths about calls still made to the residual provider. HASH160 is
bound to RIPEMD160 of the local SHA bytes, not of its original input. -/
def residualMeaning (p : Residual) : VM.Event → Prop
  | .hash _ .ripemd160 input output => output = (p.ripemd160 input).val
  | .hash _ .sha1 input output => output = (p.sha1 input).val
  | .hash _ .hash160 input output => output = (p.ripemd160 (Zcash.Primitives.Sha256.hash input).val).val
  | .verify trial digest result => result = p.verify trial.candidate.key trial.der digest
  | _ => True

def Truthful (p : Residual) (receipts : List Receipt) : Prop :=
  ∀ r ∈ receipts, ∀ transcript, r.scriptExecution = some transcript →
    ∀ row ∈ transcript.inputs, (∀ event ∈ row.events, residualMeaning p event) ∧
      (∀ event ∈ row.signing, residualMeaning p event)

end Zcash.Validation.Historical.ScriptSha
