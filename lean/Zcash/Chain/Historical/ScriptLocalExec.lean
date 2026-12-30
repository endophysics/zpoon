module

public import Zcash.Chain.Historical.BranchExec
public import Zcash.Validation.Historical.ScriptLocalExec
import all Zcash.Chain.Historical.BranchExec

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical

def scriptAssociation : Failure := .finish (.scriptExecution .association)

/-- The selected preflight runs after original-byte preparation, not at
candidate submission. It cannot issue a checked value on its own. -/
@[no_expose]
def validateScripts (p : Interpreters) (profile : ScriptLocal.Profile) : Checker Id := fun c x =>
  match MixedBlockValidation.prepare p.sha p.blake c.active.state
      ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt with
  | .error e => .error (.prepare e)
  | .ok scope =>
    if !profile.check x.receipts then .error scriptAssociation else
    match MixedBlockValidation.finish p.blake p.sinsemilla p.pedersen scope x.receipts with
    | .error e => .error (.finish e)
    | .ok accepted => .ok (Checked.mk accepted none none)

/-- The staged owner is the actual enriched vector, never a second call to
`authorize` or the untrusted candidate's input vector. -/
@[no_expose]
def validateScriptsM [Monad m] (backend : Backend m) (profile : ScriptLocal.Profile) : Checker m := fun c x => do
  match ← prepareM backend c x.source with
  | .error e => return .error (.prepare e)
  | .ok scope =>
    let calls ← backend.authorize scope x.receipts
    unless profile.check calls.receipts do return .error scriptAssociation
    let result ← MixedBlockValidation.finishM calls.blake calls.history calls.note calls.sapling
      backend.job calls.noteJob scope calls.receipts
    calls.inspect result
    match result with
    | .error e => return .error (.finish e)
    | .ok accepted => return .ok (Checked.mk accepted none none)

end Zcash.Chain.Historical.Branch
