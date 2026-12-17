module

public import Zcash.Transaction.SignatureDigest.V6.Exec
public import Zcash.Validation.Historical.V6PreparedContextExec
public import Zcash.Validation.Historical.V6SignatureDigestSpec

@[expose] public section

namespace Zcash.Validation.Historical.V6SignatureDigest

open Zcash.Encoding.Fields (Span)
open Zcash.Upgrades.Historical

inductive Error where
  | digest (error : Zcash.Transaction.SignatureDigest.V6.Error)
  | prepared (error : PreparedError)
  | era
  | branch
  | requestTag
  | requestSuffix
  | missingAuthorization
  | disallowedCoinbaseUse
  deriving DecidableEq


/-- Context-explicit V6 signing, with historical policy guards but without a
claim about Script or parent-output provenance. -/
def rawDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V6.View) (prepared : Prepared)
    (context : Zcash.Transaction.SignatureDigest.V6.Context) :
    Except Error Zcash.Transaction.SignatureDigest.V6.Signature := do
  if v6EraAllowed prepared then pure () else throw .era
  if v6BranchAgrees view prepared then pure () else throw .branch
  (Zcash.Transaction.SignatureDigest.V6.digest hash view context).mapError .digest

/-- Check the exact Script-supplied payload framing before entering the V6
signing core. This validates no Script semantics and never reads a tag from an
unrelated final script byte. -/
def requireTransparentRequest (request : TransparentRequest) : Except Error Unit := do
  if request.hashType = Int.ofNat request.hashTypeByte.toNat then pure () else throw .requestTag
  if request.signatureWithHashType = request.signature.push request.hashTypeByte then pure ()
  else throw .requestSuffix

/-- The transparent endpoint receives the exact request suffix first, then lets
the core reject any non-ZIP-244 tag, bad ordinal, SINGLE association, or bad
resolved-output representation. -/
def transparentDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V6.View) (prepared : Prepared) (request : TransparentRequest)
    (resolved : List Output) : Except Error Zcash.Transaction.SignatureDigest.V6.Signature := do
  requireTransparentRequest request
  rawDigest hash view prepared (transparentContext request resolved)

/-- Fixed-target common digest for a source-selected shielded use. -/
def shieldedDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V6.View) (prepared : Prepared) (resolved : List Output) :
    Except Error Zcash.Transaction.SignatureDigest.V6.Signature :=
  rawDigest hash view prepared (shieldedContext resolved)

/-- Locate one exact original authorization field. The returned span is a
source-use witness, not a component of the common shielded digest. -/
def shieldedUseAuthorization (view : Zcash.Transaction.V6.View) (use : ShieldedUse) :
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
  | .ironwoodAction index =>
      match view.ironwood.actions[index]?, view.ironwood.tail with
      | some _, some tail =>
          match tail.actionSigs[index]? with
          | some signature => pure signature
          | none => .error .missingAuthorization
      | _, _ => .error .missingAuthorization
  | .ironwoodBinding =>
      match view.ironwood.tail with
      | some tail => pure tail.bindingSig
      | none => .error .missingAuthorization

/-- Policy-selected coinbase eligibility is checked independently of source
span lookup. In particular V6 Ironwood policy cannot route an Orchard coinbase
binding through this endpoint. -/
def requireShieldedUseAllowed (view : Zcash.Transaction.V6.View) (prepared : Prepared)
    (use : ShieldedUse) : Except Error Unit :=
  if Zcash.Transaction.SignatureDigest.V6.isCoinbase view then
    if CoinbaseShieldedUseAllowed prepared use then pure () else throw .disallowedCoinbaseUse
  else pure ()

/-- A common shielded digest is released only after the exact source role exists
and the selected-policy coinbase restriction has been checked. -/
def shieldedUseDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V6.View) (prepared : Prepared) (use : ShieldedUse)
    (resolved : List Output) : Except Error Zcash.Transaction.SignatureDigest.V6.Signature := do
  let _ ← shieldedUseAuthorization view use
  requireShieldedUseAllowed view prepared use
  shieldedDigest hash view prepared resolved

/-- Read the original block, bind the selected and prefix DTOs through the
shared prepared-context construction, then consume only that actual resolved
vector. -/
def preparedTransparentAtRaw (sha : LegacyHash) (hash : V6Hash)
    (raw : ByteArray) (state : State) (block : Zcash.Primitives.Historical.Block)
    (receivedAt transactionIndex : Nat) (request : TransparentRequest) :
    Except Error Zcash.Transaction.SignatureDigest.V6.Signature := do
  let (selected, prepared, resolved) ←
    preparedContextAtRaw sha hash raw state block receivedAt transactionIndex |>.mapError .prepared
  transparentDigest hash selected prepared request resolved

/-- Return the exact authorization span from the same original prepared V6
occurrence used by the digest endpoint. -/
def preparedShieldedAuthorizationAtRaw (sha : LegacyHash) (hash : V6Hash)
    (raw : ByteArray) (state : State) (block : Zcash.Primitives.Historical.Block)
    (receivedAt transactionIndex : Nat) (use : ShieldedUse) : Except Error Span := do
  let (selected, _, _) ←
    preparedContextAtRaw sha hash raw state block receivedAt transactionIndex |>.mapError .prepared
  shieldedUseAuthorization selected use

/-- Shielded use endpoint with no caller-supplied view or previous-output
vector. The common V6 context comes only from actual preparation. -/
def preparedShieldedUseAtRaw (sha : LegacyHash) (hash : V6Hash)
    (raw : ByteArray) (state : State) (block : Zcash.Primitives.Historical.Block)
    (receivedAt transactionIndex : Nat) (use : ShieldedUse) :
    Except Error Zcash.Transaction.SignatureDigest.V6.Signature := do
  let (selected, prepared, resolved) ←
    preparedContextAtRaw sha hash raw state block receivedAt transactionIndex |>.mapError .prepared
  shieldedUseDigest hash selected prepared use resolved

end Zcash.Validation.Historical.V6SignatureDigest
