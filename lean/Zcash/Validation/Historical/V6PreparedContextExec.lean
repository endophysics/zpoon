module

public import Zcash.Block.Supported.Exec
public import Zcash.Validation.Historical.Exec
public import Zcash.Validation.Historical.V6ComputedProjectionExec
public import Zcash.Validation.Historical.V6PrefixExec
public import Zcash.Validation.Historical.V6PreparedContextSpec

@[expose] public section

namespace Zcash.Validation.Historical.V6SignatureDigest

open Zcash.Upgrades.Historical

inductive PreparedError where
  | block (error : Zcash.Block.Supported.Error)
  | projection (error : V6ComputedProjection.Error)
  | predecessor (error : PrefixError)
  | preparation (error : RuleError)
  | era
  | branch
  | missingTransaction
  | missingContext
  | notV6
  | projectionMismatch
  deriving DecidableEq

/-- The selected policy decides V6 format admission independently of the
transaction's embedded branch word. -/
def v6EraAllowed (prepared : Prepared) : Bool :=
  prepared.effective.format.acceptsVersion 6 true Zcash.Transaction.V6.nu6GroupId.toNat 0

def requireV6Era (prepared : Prepared) : Except PreparedError Unit :=
  if v6EraAllowed prepared then pure () else throw .era

/-- Compare the original source branch against the branch of the policy already
selected by preparation. -/
def v6BranchAgrees (view : Zcash.Transaction.V6.View) (prepared : Prepared) : Bool :=
  view.branchId.toNat == branchId prepared.era

def requireV6Branch (view : Zcash.Transaction.V6.View) (prepared : Prepared) :
    Except PreparedError Unit :=
  if v6BranchAgrees view prepared then pure () else throw .branch

/-- Decode the exact original block, bind the selected V6 DTO and every earlier
V1-V6 DTO before preparation, then read only the matching prepared vector.
The header DTO, unselected suffix, and supplied-parent historical fidelity are
intentional external premises of consumers of the resulting proof. -/
def preparedContextAtRaw (sha : LegacyHash) (hash : V6Hash)
    (raw : ByteArray) (state : State) (block : Zcash.Primitives.Historical.Block)
    (receivedAt transactionIndex : Nat) :
    Except PreparedError (Zcash.Transaction.V6.View × Prepared × List Output) := do
  let blockView ← Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ |>.mapError .block
  let _ ← match blockView.transactions[transactionIndex]? with
    | some (.v6 _) => pure ()
    | some _ => throw .notV6
    | none => throw .missingTransaction
  let (projected, selected) ← V6ComputedProjection.computedAt hash blockView transactionIndex
    |>.mapError .projection
  let transaction ← match block.transactions[transactionIndex]? with
    | some transaction => pure transaction
    | none => throw .missingTransaction
  if projected ≠ transaction then throw .projectionMismatch
  checkPredecessors sha hash 0 transactionIndex blockView.transactions block.transactions
    |>.mapError .predecessor
  let prepared ← prepareBlock state block receivedAt |>.mapError .preparation
  requireV6Era prepared
  requireV6Branch selected prepared
  let resolved ← match prepared.scriptContexts[transactionIndex]? with
    | some outputs => pure outputs
    | none => throw .missingContext
  pure (selected, prepared, resolved)

end Zcash.Validation.Historical.V6SignatureDigest
