module

public import Zcash.Validation.Historical.ScriptShaExec

@[expose] public section

namespace Zcash.Validation.Historical.ScriptLocal

open Zcash.Pools.Transparent.Script Zcash.Primitives.Historical

abbrev Hash := (a : VM.Algorithm) → ByteArray → { bytes : ByteArray // bytes.size = a.width }
abbrev Verify := ByteArray → ByteArray → ByteArray → Bool

/-- The two additional owners of the SHA-aware route. An empty selection
leaves the caller's existing native or concrete SHA policy unchanged. -/
structure Profile where
  hash : Option Hash := none
  verify : Option Verify := none

def Profile.enabled (s : Profile) : Bool := s.hash.isSome || s.verify.isSome

def Profile.name (s : Profile) : String :=
  match s.hash, s.verify with
  | some _, some _ => "combined"
  | some _, none => "hashes"
  | none, some _ => "ecdsa"
  | none, none => "native"

/-- Local ownership is about an operation, not about whether its result
is positive. Pending verification requests already have a source digest. -/
def Profile.answer (s : Profile) : VM.Event → Option VM.Event
  | .attempt _ => none
  | .hash site a input _ => s.hash.map fun hash => .hash site a input (hash a input).val
  | .verify trial digest _ => s.verify.map fun verify =>
      .verify trial digest (verify trial.candidate.key trial.der digest)

/-- The verifier-only extension still owns the original two SHA opcodes
and the signing SHA256d. The RIPEMD step of HASH160 remains residual. -/
def Profile.eventCheck (s : Profile) (event : VM.Event) : Bool :=
  match event with
  | .attempt _ => true
  | .hash _ a input output =>
    match s.hash with
    | none => ScriptSha.eventCheck event
    | some hash => output == (hash a input).val
  | .verify trial digest result =>
    match s.verify with
    | none => true
    | some verify => digest.size == 32 && result == verify trial.candidate.key trial.der digest

/-- Recompute reached operations on the exact vector passed to the
finisher. VM replay and signing-demand replay still own position and shape. -/
def Profile.check (s : Profile) (receipts : List Receipt) : Bool :=
  !s.enabled || receipts.all fun r => match r.scriptExecution with
    | none => true
    | some t => t.inputs.all fun row => row.events.all s.eventCheck && row.signing.all s.eventCheck

end Zcash.Validation.Historical.ScriptLocal
