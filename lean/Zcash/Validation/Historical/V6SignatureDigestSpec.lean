module

public import Zcash.Transaction.SignatureDigest.V6.Spec
public import Zcash.Validation.Historical.V6PreparedContextSpec

@[expose] public section

namespace Zcash.Validation.Historical.V6SignatureDigest

open Zcash.Encoding.Fields
open Zcash.Primitives.Blake2b256
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.V6ComputedProjection
open Zcash.Validation.Historical.V6Projection


/-- External Script execution identifies a request, rather than guessing a tag
from the last byte of a whole script. The relation is intentionally opaque: it
associates the source occurrence and exact payload but does not assert Script
correctness. -/
abbrev TransparentScriptCheck :=
  ByteArray → Nat → Nat → Nat → ByteArray → ByteArray → Prop

structure TransparentRequest where
  /-- Distinguishes multiple signature checks at one transparent input. -/
  requestId : Nat
  inputIndex : Nat
  /-- Signature bytes before the exact one-byte ZIP 244 suffix. -/
  signature : ByteArray
  /-- Kept wide until checked by the core. -/
  hashType : Int
  hashTypeByte : UInt8
  signatureWithHashType : ByteArray

/-- The externally selected request is attached to one original occurrence and
one input ordinal. It preserves the exact supplied signature payload and its
suffix, without claiming that Script accepted the request. The public endpoint
later binds `raw` and `transactionIndex` to a computed prepared occurrence. -/
def FaithfulTransparentRequest
    (check : TransparentScriptCheck) (raw : ByteArray) (transactionIndex : Nat)
    (request : TransparentRequest) : Prop :=
  request.hashType = Int.ofNat request.hashTypeByte.toNat ∧
    request.signatureWithHashType = request.signature.push request.hashTypeByte ∧
      check raw transactionIndex request.requestId request.inputIndex request.signature
        request.signatureWithHashType

/-- The one transparent signing target is constructed only from the Script
request's explicit ordinal and untruncated tag. -/
def transparentContext (request : TransparentRequest) (resolved : List Output) :
    Zcash.Transaction.SignatureDigest.V6.Context :=
  signingContext (.transparent request.inputIndex request.hashType) resolved

/-- Shielded authorization uses remain distinct source roles even though a
common shielded digest is used by all eligible roles. -/
inductive ShieldedUse where
  | saplingSpend (index : Nat)
  | saplingBinding
  | orchardAction (index : Nat)
  | orchardBinding
  | ironwoodAction (index : Nat)
  | ironwoodBinding
  deriving DecidableEq

/-- A real use has its actual source signature field. Binding uses require a
present component; Sapling binding additionally permits output-only bundles. -/
def RealShieldedUse (view : Zcash.Transaction.V6.View) : ShieldedUse → Prop
  | .saplingSpend index =>
      ∃ spend signature, view.sapling.spends[index]? = some spend ∧
        view.sapling.spendAuthSigs[index]? = some signature
  | .saplingBinding =>
      (view.sapling.spends ≠ [] ∨ view.sapling.outputs ≠ []) ∧ view.sapling.bindingSig.isSome
  | .orchardAction index =>
      ∃ action tail signature, view.orchard.actions[index]? = some action ∧
        view.orchard.tail = some tail ∧ tail.actionSigs[index]? = some signature
  | .orchardBinding => ∃ tail, view.orchard.tail = some tail
  | .ironwoodAction index =>
      ∃ action tail signature, view.ironwood.actions[index]? = some action ∧
        view.ironwood.tail = some tail ∧ tail.actionSigs[index]? = some signature
  | .ironwoodBinding => ∃ tail, view.ironwood.tail = some tail

/-- The selected policy controls which binding family a coinbase can use. V6
with Ironwood never manufactures an Orchard coinbase authorization; action
uses are not coinbase binding uses. -/
def CoinbaseShieldedUseAllowed (prepared : Prepared) : ShieldedUse → Bool
  | .saplingBinding => true
  | .orchardBinding => !prepared.effective.ironwood
  | .ironwoodBinding => prepared.effective.ironwood
  | _ => false

def ShieldedUseAllowed (view : Zcash.Transaction.V6.View) (prepared : Prepared)
    (use : ShieldedUse) : Prop :=
  RealShieldedUse view use ∧
    (Zcash.Transaction.SignatureDigest.V6.isCoinbase view = false ∨
      CoinbaseShieldedUseAllowed prepared use = true)

/-- Exact source span for one shielded role. An ordinal locates an existing
signature only; it is never incorporated as a digest-message field. -/
def ShieldedAuthorizationAt (view : Zcash.Transaction.V6.View) (use : ShieldedUse)
    (span : Span) : Prop :=
  match use with
  | .saplingSpend index =>
      ∃ spend, view.sapling.spends[index]? = some spend ∧
        view.sapling.spendAuthSigs[index]? = some span
  | .saplingBinding =>
      (view.sapling.spends ≠ [] ∨ view.sapling.outputs ≠ []) ∧
        view.sapling.bindingSig = some span
  | .orchardAction index =>
      ∃ action tail, view.orchard.actions[index]? = some action ∧
        view.orchard.tail = some tail ∧ tail.actionSigs[index]? = some span
  | .orchardBinding => ∃ tail, view.orchard.tail = some tail ∧ tail.bindingSig = span
  | .ironwoodAction index =>
      ∃ action tail, view.ironwood.actions[index]? = some action ∧
        view.ironwood.tail = some tail ∧ tail.actionSigs[index]? = some span
  | .ironwoodBinding => ∃ tail, view.ironwood.tail = some tail ∧ tail.bindingSig = span

/-- Shielded uses always select the fixed common target while preserving the
complete actual resolved vector for ordinary transactions. -/
def shieldedContext (resolved : List Output) : Zcash.Transaction.SignatureDigest.V6.Context :=
  signingContext .shielded resolved

end Zcash.Validation.Historical.V6SignatureDigest
