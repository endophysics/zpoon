module

public import Zcash.Block.Supported.Exec
public import Zcash.Transaction.SignatureDigest.V5.Exec
public import Zcash.Validation.Historical.V5ComputedProjectionExec
public import Zcash.Validation.Historical.Exec
public import Zcash.Validation.Historical.V5PrefixExec
public import Zcash.Validation.Historical.V5SignatureDigestSpec

@[expose] public section

namespace Zcash.Validation.Historical.V5SignatureDigest

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Upgrades.Historical

inductive Error where
  | digest (error : Zcash.Transaction.SignatureDigest.V5.Error)
  | block (error : Zcash.Block.Supported.Error)
  | projection (error : Zcash.Validation.Historical.V5ComputedProjection.Error)
  | predecessor (error : PrefixError)
  | preparation (error : RuleError)
  | era
  | branch
  | spend (error : RejectReason)
  | missingTransaction
  | missingContext
  | notV5
  | projectionMismatch
  | missingAuthorization
  deriving DecidableEq

/-- The existing selected policy decides V5 envelope admission. -/
def v5EraAllowed (prepared : Prepared) : Bool :=
  prepared.effective.format.acceptsVersion 5 true Zcash.Transaction.V5.nu5GroupId.toNat 0

/-- Reject contextual use unless the preparation-selected policy admits the V5
format.  This guard does not inspect or select the transaction's branch ID. -/
def requireV5Era (prepared : Prepared) : Except Error Unit :=
  if v5EraAllowed prepared then pure () else throw .era

/-- Compare the source's encoded branch against the branch of the already
selected effective era. -/
def v5BranchAgrees (view : Zcash.Transaction.V5.View) (prepared : Prepared) : Bool :=
  view.branchId.toNat == branchId prepared.era

def requireV5Branch (view : Zcash.Transaction.V5.View) (prepared : Prepared) : Except Error Unit :=
  if v5BranchAgrees view prepared then pure () else throw .branch

/-- Run the core ZIP 244 construction with a context that has already been
made explicit.  This helper makes no historical provenance claim. -/
def rawDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V5.View) (prepared : Prepared)
    (context : Zcash.Transaction.SignatureDigest.V5.Context) :
    Except Error Zcash.Transaction.SignatureDigest.V5.Signature := do
  requireV5Era prepared
  requireV5Branch view prepared
  (Zcash.Transaction.SignatureDigest.V5.digest hash view context).mapError .digest

/-- Build a transparent signature digest from an exact external Script request
and one complete resolved-output vector.  The core validates the tag, index,
SINGLE association, and output representations. -/
def transparentDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V5.View) (prepared : Prepared) (request : TransparentRequest)
    (resolved : List Output) : Except Error Zcash.Transaction.SignatureDigest.V5.Signature :=
  rawDigest hash view prepared (transparentContext request resolved)

/-- The shielded common digest retains the complete resolved vector for an
ordinary transaction.  For the serialized coinbase dummy input, no lookup is
attempted and its vector remains empty. -/
def shieldedDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V5.View) (prepared : Prepared) (resolved : List Output) :
    Except Error Zcash.Transaction.SignatureDigest.V5.Signature :=
  rawDigest hash view prepared (shieldedContext resolved)

/-- Decode an exact original V5 interval and run the context-explicit V5
signature construction after policy admission. -/
def exactDigest (hash : Zcash.Primitives.Blake2b256.Interpretation) (cursor : Cursor)
    (prepared : Prepared) (context : Zcash.Transaction.SignatureDigest.V5.Context) :
    Except Error (Zcash.Transaction.SignatureDigest.V5.Signature × Zcash.Transaction.V5.View) := do
  requireV5Era prepared
  let view ← Zcash.Transaction.V5.decodeExact cursor |>.mapError (fun error => .digest (.wire error))
  requireV5Branch view prepared
  let signature ← Zcash.Transaction.SignatureDigest.V5.digest hash view context |>.mapError .digest
  pure (signature, view)

/-- Resolve in actual spend order from the UTXO table immediately before the
selected ordinary transaction, then construct one transparent context from the
returned vector. -/
def transparentDigestAtOrdinary (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V5.View) (prepared : Prepared) (request : TransparentRequest)
    (state : State) (before : Fold) (transaction : Transaction) :
    Except Error Zcash.Transaction.SignatureDigest.V5.Signature := do
  let (_, resolved, _, _) ←
    (spendInputs state.profile.consensus (state.height + 1) transaction before.utxos transaction.inputs)
      |>.mapError .spend
  transparentDigest hash view prepared request resolved

/-- Ordinary shielded uses resolve every transparent input in source order,
even though their selected-input component is empty.  A wire coinbase is the
specified no-prevout exception. -/
def shieldedDigestAtTransaction (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V5.View) (prepared : Prepared) (state : State)
    (before : Fold) (transaction : Transaction) :
    Except Error Zcash.Transaction.SignatureDigest.V5.Signature := do
  if Zcash.Transaction.SignatureDigest.V5.isCoinbase view then
    shieldedDigest hash view prepared []
  else
    let (_, resolved, _, _) ←
      (spendInputs state.profile.consensus (state.height + 1) transaction before.utxos transaction.inputs)
        |>.mapError .spend
    shieldedDigest hash view prepared resolved

/-- Locate the exact original authorization occurrence for a public shielded
use. The span is a source-use witness only; it is not an input to the common
ZIP 244 shielded digest. -/
def shieldedUseAuthorization (view : Zcash.Transaction.V5.View) (use : ShieldedUse) :
    Except Error Span :=
  match use with
  | .saplingSpend index =>
      match view.sapling.spends[index]?, view.sapling.spendAuthSigs[index]? with
      | some _, some signature => pure signature
      | _, _ => .error .missingAuthorization
  | .saplingBinding =>
      match view.sapling.spends, view.sapling.outputs, view.sapling.bindingSig with
      | [], [], _ => .error .missingAuthorization
      | _, _, none => .error .missingAuthorization
      | _, _, some signature => pure signature
  | .orchardAction index =>
      match view.orchard.actions[index]?, view.orchard.tail with
      | some _, some tail =>
          match tail.actionSigs[index]? with
          | some signature => pure signature
          | none => .error .missingAuthorization
      | _, _ => .error .missingAuthorization
  | .orchardBinding =>
      match view.orchard.tail with
      | some tail => pure tail.bindingSig
      | none => .error .missingAuthorization

/-- Restrict shielded digest production to an actual indexed source
authorization occurrence.  The use-site index is not inserted into the ZIP
244 context. -/
def shieldedUseDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V5.View) (prepared : Prepared) (use : ShieldedUse)
    (resolved : List Output) : Except Error Zcash.Transaction.SignatureDigest.V5.Signature := do
  let _ ← shieldedUseAuthorization view use
  shieldedDigest hash view prepared resolved

/-- Bind the selected DTO and every earlier occurrence before preparation.
Header and later DTO fidelity, parent-state authenticity and Script execution
remain external. Neither a preceding output's script nor its identity is
trusted merely because it was installed by the fold. -/
def preparedContextAtRaw (sha : LegacyHash) (hash : V5Hash)
    (raw : ByteArray) (state : State) (block : Zcash.Primitives.Historical.Block)
    (receivedAt transactionIndex : Nat) :
    Except Error (Zcash.Transaction.V5.View × Prepared × List Output) := do
  let blockView ← Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ |>.mapError .block
  let selected ← match blockView.transactions[transactionIndex]? with
    | some (.v5 view) => pure view
    | some _ => throw .notV5
    | none => throw .missingTransaction
  let transaction ← match block.transactions[transactionIndex]? with
    | some transaction => pure transaction
    | none => throw .missingTransaction
  let projected ← Zcash.Validation.Historical.V5ComputedProjection.fromView hash transactionIndex selected
    |>.mapError .projection
  if projected ≠ transaction then throw .projectionMismatch
  checkPredecessors sha hash 0 transactionIndex blockView.transactions block.transactions
    |>.mapError .predecessor
  let prepared ← prepareBlock state block receivedAt |>.mapError .preparation
  let resolved ← match prepared.scriptContexts[transactionIndex]? with
    | some outputs => pure outputs
    | none => throw .missingContext
  pure (selected, prepared, resolved)

/-- Return the exact original authorization span from the same source-bound
prepared occurrence used by the public shielded digest endpoint. -/
def preparedShieldedAuthorizationAtRaw (sha : LegacyHash) (hash : V5Hash)
    (raw : ByteArray) (state : State) (block : Zcash.Primitives.Historical.Block)
    (receivedAt transactionIndex : Nat) (use : ShieldedUse) : Except Error Span := do
  let (selected, _, _) ← preparedContextAtRaw sha hash raw state block receivedAt transactionIndex
  shieldedUseAuthorization selected use

/-- Take previous outputs only from `prepareBlock` at the matching raw ordinal. -/
def preparedTransparentAtRaw (sha : LegacyHash) (hash : V5Hash)
    (raw : ByteArray) (state : State) (block : Zcash.Primitives.Historical.Block)
    (receivedAt transactionIndex : Nat) (request : TransparentRequest) :
    Except Error Zcash.Transaction.SignatureDigest.V5.Signature := do
  let (selected, prepared, resolved) ← preparedContextAtRaw sha hash raw state block receivedAt transactionIndex
  transparentDigest hash selected prepared request resolved

/-- The shielded companion uses the same actual selected prepared context, so
ordinary and coinbase uses cannot silently substitute a caller vector. -/
def preparedShieldedUseAtRaw (sha : LegacyHash) (hash : V5Hash)
    (raw : ByteArray) (state : State) (block : Zcash.Primitives.Historical.Block)
    (receivedAt transactionIndex : Nat) (use : ShieldedUse) :
    Except Error Zcash.Transaction.SignatureDigest.V5.Signature := do
  let (selected, prepared, resolved) ← preparedContextAtRaw sha hash raw state block receivedAt transactionIndex
  shieldedUseDigest hash selected prepared use resolved

end Zcash.Validation.Historical.V5SignatureDigest
