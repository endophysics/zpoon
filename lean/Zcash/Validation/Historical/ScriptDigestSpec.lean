module

public import Zcash.Validation.Historical.ActionAuthorizationSpec
public import Zcash.Pools.Transparent.Script.VM.Meaning
public import Zcash.Transaction.SignatureDigest.Sprout.Spec
public import Zcash.Transaction.SignatureDigest.ScriptZipSpec

@[expose] public section

namespace Zcash.Validation.Historical.ScriptDigest

open Zcash.Primitives.Historical Zcash.Primitives.Blake2b256
open Zcash.Pools.Transparent.Script
open Zcash.Transaction.SignatureDigest
open Zcash.Upgrades.Historical

/-- Legacy and ZIP 143/243 transactions have no serialized branch ID.
Only the prepared deployment supplies the latter's personalization. -/
inductive TxView where
  | sprout (view : Zcash.Transaction.Legacy.View)
  | zip (view : ScriptZip.View) (branch : Nat)
  | v5 (view : Zcash.Transaction.V5.View)
  | v6 (view : Zcash.Transaction.V6.View)

namespace TxView

def ofView (era : Era) : Zcash.Transaction.Supported.View → TxView
  | .legacy v => .sprout v
  | .v3 v => .zip (.v3 v) (branchId era)
  | .v4 v => .zip (.v4 v) (branchId era)
  | .v5 v => .v5 v
  | .v6 v => .v6 v

def supported : TxView → Zcash.Transaction.Supported.View
  | .sprout v => .legacy v
  | .zip (.v3 v) _ => .v3 v
  | .zip (.v4 v) _ => .v4 v
  | .v5 v => .v5 v
  | .v6 v => .v6 v

@[simp] theorem supported_ofView (era : Era) (view) : (ofView era view).supported = view := by
  cases view <;> rfl

def bytes (tx : TxView) := tx.supported.cursor.bytes

def branch : TxView → Nat
  | .sprout _ => branchId .sprout
  | .zip _ b => b
  | .v5 v => v.branchId.toNat
  | .v6 v => v.branchId.toNat

def policy : TxView → VM.Policy
  | .sprout _ => .sprout
  | .zip .. => .zip
  | .v5 _ | .v6 _ => .modern

def Wire (tx : TxView) : Prop :=
  Zcash.Transaction.Supported.ViewWireSpec tx.supported.cursor tx.supported tx.supported.next

end TxView

/-- The selected operand supplies one unsigned byte. The separately exposed
raw digest API takes a full UInt32 and does not infer a byte from a script. -/
def target (branch input : Nat) (trial : VM.Trial) (coin : Output) : Context :=
  ⟨UInt32.ofNat branch, UInt32.ofNat trial.tag.toNat,
    .transparent input trial.candidate.site.program coin.value⟩

/-- The selected tag and operand are those of this exact reached trial. -/
def context (previous : List Output) (input : Nat) (trial : VM.Trial) :
    Zcash.Transaction.SignatureDigest.V5.Context :=
  V5SignatureDigest.signingContext (.transparent input (Int.ofNat trial.tag.toNat)) previous

def DigestSpec (hash : Interpretation) (p : VM.Primitives) (tx : TxView)
    (previous : List Output) (input : Nat) (trial : VM.Trial) (digest : ByteArray) : Prop :=
  trial.candidate.operand = trial.der.push trial.tag ∧
  match tx with
  | .sprout view => ∃ coin bytes, previous[input]? = some coin ∧
      trial.candidate.site.program.size ≤ 10000 ∧
      Sprout.Preimage view ⟨0, UInt32.ofNat trial.tag.toNat,
        .transparent input trial.candidate.site.program coin.value⟩ bytes ∧
      digest = (p.hash .hash256 bytes).val
  | .zip view branch => ∃ (coin : Output) (d : Digest), previous[input]? = some coin ∧ d.val = digest ∧
      ScriptZip.DigestSpec hash view ⟨UInt32.ofNat branch, UInt32.ofNat trial.tag.toNat,
        .transparent input trial.candidate.site.program coin.value⟩ d
  | .v5 view => ∃ d : Digest, d.val = digest ∧
      Zcash.Transaction.SignatureDigest.V5.DigestSpec hash view (context previous input trial) ⟨d⟩
  | .v6 view => ∃ d : Digest, d.val = digest ∧
      Zcash.Transaction.SignatureDigest.V6.DigestSpec hash view (context previous input trial) ⟨d⟩

/-- The predicate is generated from this exact trace and indexed occurrence,
not supplied as an independent Script premise. -/
def v5Occurrence (events : List VM.Event) (ordinal : Nat) (view : Zcash.Transaction.V5.View)
    (input : Nat) : V5SignatureDigest.TransparentScriptCheck :=
  fun view' input' der operand => view' = view ∧ input' = input ∧
    ∃ trial digest result, events[ordinal]? = some (.verify trial digest result) ∧
      trial.der = der ∧ trial.candidate.operand = operand

def v6Occurrence (events : List VM.Event) (ordinal : Nat) (raw : ByteArray)
    (txIndex input : Nat) : V6SignatureDigest.TransparentScriptCheck :=
  fun raw' txIndex' requestId input' der operand => raw' = raw ∧ txIndex' = txIndex ∧
    requestId = ordinal ∧ input' = input ∧
    ∃ trial digest result, events[ordinal]? = some (.verify trial digest result) ∧
      trial.der = der ∧ trial.candidate.operand = operand

def v5Request (input : Nat) (trial : VM.Trial) : V5SignatureDigest.TransparentRequest :=
  ⟨input, trial.der, Int.ofNat trial.tag.toNat, trial.tag, trial.candidate.operand⟩

def v6Request (input ordinal : Nat) (trial : VM.Trial) : V6SignatureDigest.TransparentRequest :=
  ⟨ordinal, input, trial.der, Int.ofNat trial.tag.toNat, trial.tag, trial.candidate.operand⟩

end Zcash.Validation.Historical.ScriptDigest
