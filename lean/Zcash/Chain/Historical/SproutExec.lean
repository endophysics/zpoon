module

public import Zcash.Chain.Historical.ScriptLocalExec
import all Zcash.Chain.Historical.BranchExec

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical

/-- The selected checker derives the local result from the actual retained
parent, then runs the existing receipt and Script checks. -/
@[no_expose]
def validateSprout (p : Interpreters) (script : ScriptLocal.Profile := {}) : Checker Id := fun c input =>
  (do
    let source := input.source
    let scope ← (MixedBlockValidation.prepare p.sha p.blake c.active.state
      ⟨source.raw, 0, source.raw.size⟩ source.receivedAt).mapError Failure.prepare
    let ready ← (MixedBlockValidation.prepareSprout scope).mapError Failure.finish
    unless script.check input.receipts do throw scriptAssociation
    let result ← (MixedBlockValidation.finishSprout p.blake p.sinsemilla p.pedersen scope ready input.receipts).mapError
      Failure.finish
    pure (Checked.mk result none none) : Except Failure (Checked c input))

/-- Derive the construction before executing Script or requesting staged
primitives. Exactly one authorized receipt vector then feeds the finisher. -/
@[no_expose]
def validateSproutM [Monad m] (backend : Backend m) (script : ScriptLocal.Profile := {}) : Checker m := fun c input => do
  match ← prepareM backend c input.source with
  | .error e => return .error (.prepare e)
  | .ok scope =>
    match MixedBlockValidation.prepareSprout scope with
    | .error e => return .error (.finish e)
    | .ok ready =>
      let x ← backend.authorize scope input.receipts
      unless script.check x.receipts do return .error scriptAssociation
      let result ← MixedBlockValidation.finishSproutM x.blake x.history x.note x.sapling
        backend.job x.noteJob scope ready x.receipts
      x.inspect result
      return (result.map fun accepted => Checked.mk accepted none none).mapError .finish

def switchSprout (p : Interpreters) (script : ScriptLocal.Profile) (c : Controller)
    (keys : List Handle) (blocks : List Candidate) : Outcome :=
  switchM (m := Id) (validateSprout p script) c keys blocks

end Zcash.Chain.Historical.Branch
