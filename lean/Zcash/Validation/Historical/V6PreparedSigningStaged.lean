module

public import Zcash.Transaction.Digest.V6.Staged
public import Zcash.Validation.Historical.V6SignatureDigestExec

@[expose] public section

namespace Zcash.Validation.Historical.V6SignatureDigest.Staged

open Zcash.Encoding.Fields (Span)
open Zcash.Primitives.Blake2b256.Batch (Reply Request)
open Zcash.Transaction

inductive Use where
  | transparent (request : TransparentRequest)
  | shielded (use : ShieldedUse)

/-- The selected ordinal is association metadata, not a shielded message field.
The six shielded roles occupy separate residues at each ordinal. -/
def shieldedCoordinate : ShieldedUse → Nat × Nat
  | .saplingSpend index => (index, 0)
  | .saplingBinding => (0, 1)
  | .orchardAction index => (index, 2)
  | .orchardBinding => (0, 3)
  | .ironwoodAction index => (index, 4)
  | .ironwoodBinding => (0, 5)

/-- Distinguish even Script-request IDs from odd shielded use-site IDs. Both
are scoped to the job and actual block ordinal; an input is not a request ID. -/
def requestScope (job occurrence : Nat) (use : Use) : Digest.V5.Staged.Scope :=
  match use with
  | .transparent request =>
      Digest.V6.Staged.scope job occurrence request.inputIndex (some (2 * request.requestId))
  | .shielded use =>
      let (index, role) := shieldedCoordinate use
      Digest.V6.Staged.scope job occurrence index (some (2 * (6 * index + role) + 1))

structure Plan where
  scope : Digest.V5.Staged.Scope
  tree : Digest.V5.Node
  authorization : Option Span

inductive StagedError where
  | context (reason : Error)
  | schedule (reason : Digest.V5.Staged.Error)
  deriving DecidableEq

/-- Complete source and prior-output preparation before planning the dependent
signing schedule. The interpretations may already have hashed selected and
predecessor DTOs even if preparation or a later use guard refuses. -/
def planAtRaw (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray) (state : State)
    (block : Zcash.Primitives.Historical.Block) (receivedAt job occurrence : Nat)
    (use : Use) : Except Error Plan := do
  let (view, prepared, previous) ←
    preparedContextAtRaw sha hash raw state block receivedAt occurrence |>.mapError .prepared
  let (context, authorization) ← match use with
    | .transparent request => do
        requireTransparentRequest request
        pure (transparentContext request previous, none)
    | .shielded use => do
        let span ← shieldedUseAuthorization view use
        requireShieldedUseAllowed view prepared use
        pure (shieldedContext previous, some span)
  let tree ← (SignatureDigest.V6.tree view context).mapError .digest
  pure { scope := requestScope job occurrence use, tree, authorization }

/-- Each layer checks association and width before any dependent request. -/
def runPlanM [Monad m] (exchange : List Request → m (List Reply)) (plan : Plan) (limit : Nat) :
    m (Except StagedError (SignatureDigest.V6.Signature × Option Span)) := do
  match ← Digest.V5.Staged.runM exchange plan.scope plan.tree limit with
  | .error reason => pure (.error (.schedule reason))
  | .ok digest => pure (.ok (⟨digest⟩, plan.authorization))

def preparedAtRawM [Monad m] (exchange : List Request → m (List Reply)) (limit : Nat)
    (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray) (state : State)
    (block : Zcash.Primitives.Historical.Block) (receivedAt job occurrence : Nat)
    (use : Use) : m (Except StagedError (SignatureDigest.V6.Signature × Option Span)) :=
  match planAtRaw sha hash raw state block receivedAt job occurrence use with
  | .error reason => pure (.error (.context reason))
  | .ok plan => runPlanM exchange plan limit

end Zcash.Validation.Historical.V6SignatureDigest.Staged
