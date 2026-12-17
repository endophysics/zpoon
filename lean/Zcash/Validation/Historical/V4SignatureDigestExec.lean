module

public import Zcash.Transaction.SignatureDigest.V4.Exec
public import Zcash.Validation.Historical.Exec
public import Zcash.Validation.Historical.V4SignatureDigestSpec

@[expose] public section

namespace Zcash.Validation.Historical.V4SignatureDigest

open Zcash.Upgrades.Historical

/-- The selected historical format, rather than a local era table, decides
whether a V4 envelope is admissible for this prepared candidate. -/
def v4EraAllowed (prepared : Prepared) : Bool :=
  prepared.effective.format.acceptsVersion 4 true Zcash.Transaction.V4.saplingV4GroupId.toNat 0

/-- Reject a context adapter call when the prepared candidate's selected
policy does not admit the V4 envelope. -/
def requireV4Era (prepared : Prepared) : Except Error Unit :=
  if v4EraAllowed prepared then pure () else throw .era

/-- The transparent wrapper preserves the exact signature suffix byte by
zero-extending it into the raw ZIP 243 hash-type word. -/
def transparentContext (prepared : Prepared) (rawHashType : UInt8) (inputIndex : Nat)
    (scriptCode : ByteArray) (resolved : Output) : Zcash.Transaction.SignatureDigest.Context :=
  { branchId := UInt32.ofNat (branchId prepared.era)
    rawHashType := UInt32.ofNat rawHashType.toNat
    target := .transparent inputIndex scriptCode resolved.value }

/-- The transaction-wide ZIP 243 authorization context has no transparent
input, but may be used for a transaction that does have transparent inputs. -/
def authorizationContext (prepared : Prepared) : Zcash.Transaction.SignatureDigest.Context :=
  { branchId := UInt32.ofNat (branchId prepared.era)
    rawHashType := UInt32.ofNat 1
    target := .noTransparentInput }

/-- Run ZIP 243 with an explicit raw context after policy-selected V4
admission. This helper has no authorization-use claim. -/
def rawDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V4.View) (prepared : Prepared)
    (context : Zcash.Transaction.SignatureDigest.Context) :
    Except Error Zcash.Primitives.Blake2b256.Digest := do
  requireV4Era prepared
  (Zcash.Transaction.SignatureDigest.V4.digest hash view context).mapError .digest

/-- The exact-byte endpoint remains distinct from `rawDigest`: it obtains the
V4 view only from the supplied bounded original source interval. -/
def exactDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (cursor : Zcash.Encoding.Fields.Cursor) (prepared : Prepared)
    (context : Zcash.Transaction.SignatureDigest.Context) :
    Except Error (Zcash.Primitives.Blake2b256.Digest × Zcash.Transaction.V4.View) := do
  requireV4Era prepared
  (Zcash.Transaction.SignatureDigest.V4.decodeExact hash cursor context).mapError .digest

/-- Execute a transparent digest from a caller-supplied resolved-output list,
selecting its entry at the requested input ordinal. This standalone function
does not establish historical provenance: a caller can supply an unrelated
list, while the historical theorems require a resolution premise. -/
def transparentDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V4.View) (prepared : Prepared) (rawHashType : UInt8)
    (inputIndex : Nat) (scriptCode : ByteArray) (resolved : List Output) :
    Except Error Zcash.Primitives.Blake2b256.Digest := do
  requireV4Era prepared
  let output ← match resolved[inputIndex]? with
    | none => throw .inputIndex
    | some output => pure output
  (Zcash.Transaction.SignatureDigest.V4.digest hash view
    (transparentContext prepared rawHashType inputIndex scriptCode output)).mapError .digest

/-- Resolve source UTXOs in actual spend order before constructing the
transparent signing context. -/
def transparentDigestAtSpend (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V4.View) (prepared : Prepared) (rawHashType : UInt8)
    (inputIndex : Nat) (scriptCode : ByteArray) (consensus : Zcash.Network.Historical.Consensus)
    (height : Nat) (transaction : Transaction) (table : UtxoTable) :
    Except Error Zcash.Primitives.Blake2b256.Digest := do
  let (_, resolved, _, _) ←
    (spendInputs consensus height transaction table transaction.inputs).mapError .spend
  transparentDigest hash view prepared rawHashType inputIndex scriptCode resolved

/-- Resolve source UTXOs from a caller-supplied fold immediately before an
ordinary transaction. The fold's provenance as the actual block prefix is
established by the premises of the corresponding historical theorem. -/
def transparentDigestAtOrdinary (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V4.View) (prepared : Prepared) (rawHashType : UInt8)
    (inputIndex : Nat) (scriptCode : ByteArray) (state : State) (before : Fold)
    (transaction : Transaction) : Except Error Zcash.Primitives.Blake2b256.Digest :=
  transparentDigestAtSpend hash view prepared rawHashType inputIndex scriptCode
    state.profile.consensus (state.height + 1) transaction before.utxos

/-- The shared no-input SIGHASH_ALL calculation. It is deliberately agnostic
about which authorization use established the obligation. -/
def authorizationDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V4.View) (prepared : Prepared) :
    Except Error Zcash.Primitives.Blake2b256.Digest :=
  rawDigest hash view prepared (authorizationContext prepared)

/-- Use the transaction-wide digest for a real V4 JoinSplit authorization. -/
def joinSplitDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V4.View) (prepared : Prepared) :
    Except Error Zcash.Primitives.Blake2b256.Digest := do
  requireV4Era prepared
  match view.joinSplits, view.authorization with
  | _ :: _, some _ => authorizationDigest hash view prepared
  | _, _ => throw .missingAuthorization

/-- Use the transaction-wide digest for one indexed Sapling Spend. The index
selects the signature obligation only; it never enters the ZIP 243 context. -/
def spendAuthDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V4.View) (prepared : Prepared) (spendIndex : Nat) :
    Except Error Zcash.Primitives.Blake2b256.Digest := do
  requireV4Era prepared
  match view.spends[spendIndex]? with
  | none => throw .missingAuthorization
  | some _ => authorizationDigest hash view prepared

/-- Use the transaction-wide digest for the Sapling binding signature. A
Sapling-output-only V4 transaction is intentionally accepted here. -/
def bindingDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V4.View) (prepared : Prepared) :
    Except Error Zcash.Primitives.Blake2b256.Digest := do
  requireV4Era prepared
  match view.spends, view.saplingOutputs, view.bindingSig with
  | [], [], _ => throw .missingAuthorization
  | _, _, none => throw .missingAuthorization
  | _, _, some _ => authorizationDigest hash view prepared

end Zcash.Validation.Historical.V4SignatureDigest
