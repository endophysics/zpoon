module

public import Zcash.Validation.Historical.MixedBlockValidationSpec

@[expose] public section

namespace Zcash.Validation.Historical.Ironwood

/-- Comparison retains the native inventory. Proof-only mode replaces the
covered proof role; full-local mode replaces both proof and signatures. -/
inductive ProofMode where
  | native | localOnly | compare | fullLocal
  deriving DecidableEq, BEq

def ProofMode.isFlag (flag : String) : Bool :=
  flag == "--local-ironwood" || flag == "--compare-ironwood" || flag == "--local-action-authorization"

def ProofMode.select : List String → Option ProofMode
  | [] => some .native
  | ["--local-ironwood"] => some .localOnly
  | ["--compare-ironwood"] => some .compare
  | ["--local-action-authorization"] => some .fullLocal
  | _ => none

def ProofMode.name : ProofMode → String
  | .native => "native"
  | .localOnly => "local-ironwood"
  | .compare => "compare-ironwood"
  | .fullLocal => "local-action-authorization"

def ProofMode.receiptMode (mode : ProofMode) (localSapling : Bool) : MixedBlockValidation.ReceiptMode :=
  match mode with
  | .localOnly => .actionLocal localSapling
  | .fullLocal => .actionFull localSapling
  | _ => if localSapling then .localOnly else .native

end Zcash.Validation.Historical.Ironwood
