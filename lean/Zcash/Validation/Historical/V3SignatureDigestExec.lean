import Zcash.Transaction.SignatureDigest.V3.Exec
import Zcash.Validation.Historical.Exec
import Zcash.Validation.Historical.V3SignatureDigestSpec

namespace Zcash.Validation.Historical.V3SignatureDigest


/-- The complete fold with which `prepareBlock` starts ordinary transactions
after a candidate coinbase. This is intentionally local to the digest adapter:
it records no admission result or global aggregate claim. -/
def initialOrdinaryFold (state : State) (coinbase : Transaction) : Except RejectReason Fold := do
  let orchardNullifiers ← addOrchardNullifiers state.orchard.nullifiers coinbase.orchard
  let ironwoodNullifiers ← addOrchardNullifiers state.ironwood.nullifiers coinbase.ironwood
  let (utxos, added) := addOutputs coinbase (state.height + 1) true 0 state.utxos 0 coinbase.outputs
    (by simpa using coinbase.outputsBounded)
  pure {
    utxos
    sproutNullifiers := state.sprout.nullifiers
    saplingNullifiers := state.sapling.nullifiers
    contextsRev := [[]]
    fees := 0
    sproutValueDelta := 0
    saplingValueDelta := -coinbase.saplingBalance
    transparentValueDelta := added
    orchardNullifiers
    orchardValueDelta := -Zcash.Pools.Orchard.Historical.balance coinbase.orchard
    ironwoodNullifiers
    ironwoodValueDelta := -Zcash.Pools.Orchard.Historical.balance coinbase.ironwood
  }

/-- A successful fold of exactly the ordinary transactions before the selected
transaction from the same complete initialized fold used after the candidate
coinbase. The selected transaction's input table is `before.utxos`, never
assumed equal to the parent state table. -/
def OrdinaryPrefix (state : State) (block : Zcash.Primitives.Historical.Block) (prepared : Prepared)
    (transactionIndex : Nat) (before : Fold) : Prop :=
  ∃ coinbase transactions transaction suffix start,
    block.transactions = coinbase :: transactions ++ transaction :: suffix ∧
      block.transactions[transactionIndex]? = some transaction ∧
        transactionIndex = transactions.length + 1 ∧
          initialOrdinaryFold state coinbase = .ok start ∧
            applyOrdinaries state (Zcash.Upgrades.Historical.policy
              state.profile.consensus (state.height + 1) prepared.era)
              (state.height + 1) block.time start transactions = .ok before


/-- Restrict a V3 view to its grammar-derived transaction interval before
asking a source-sensitive digest relation to bind original bytes. -/
def restrictedV3View (view : Zcash.Transaction.V3.View) : Zcash.Transaction.V3.View :=
  view.replaceSource { view.cursor with limit := view.span.stop }
/-- Build a transparent ZIP 143 context only from a resolved output. The
signature byte is widened through `UInt32.ofNat`; it is never normalized to a
smaller hash-type domain. -/
def transparentContext (prepared : Prepared) (rawHashType : UInt8) (inputIndex : Nat)
    (scriptCode : ByteArray) (resolved : Output) : Zcash.Transaction.SignatureDigest.V3.Context :=
  { branchId := UInt32.ofNat (Zcash.Upgrades.Historical.branchId prepared.era)
    rawHashType := UInt32.ofNat rawHashType.toNat
    target := .transparent inputIndex scriptCode resolved.value }

/-- Execute a transparent authorization digest after resolving the selected
input in spend order. The caller cannot supply an independent amount. -/
def transparentDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V3.View) (prepared : Prepared) (rawHashType : UInt8)
    (inputIndex : Nat) (scriptCode : ByteArray) (resolved : List Output) :
    Except Error Zcash.Primitives.Blake2b256.Digest := do
  if prepared.era != .overwinter then
    throw .era
  let output ← match resolved[inputIndex]? with
    | none => throw .inputIndex
    | some output => pure output
  (Zcash.Transaction.SignatureDigest.V3.digest hash view
    (transparentContext prepared rawHashType inputIndex scriptCode output)).mapError .digest

/-- Run the real ordered UTXO lookup before constructing the transparent
context. This is the authorization-facing entry point; `transparentDigest`
only exposes the already-resolved internal boundary. -/
def transparentDigestAtSpend (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V3.View) (prepared : Prepared) (rawHashType : UInt8)
    (inputIndex : Nat) (scriptCode : ByteArray) (consensus : Zcash.Network.Historical.Consensus)
    (height : Nat)
    (transaction : Transaction) (table : UtxoTable) :
    Except Error Zcash.Primitives.Blake2b256.Digest := do
  let (_, resolved, _, _) ←
    (spendInputs consensus height transaction table transaction.inputs).mapError .spend
  transparentDigest hash view prepared rawHashType inputIndex scriptCode resolved

/-- The ordinary-transaction specialization consumes the fold table immediately
before this transaction. It deliberately does not read `Prepared.scriptContexts`. -/
def transparentDigestAtOrdinary (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V3.View) (prepared : Prepared) (rawHashType : UInt8)
    (inputIndex : Nat) (scriptCode : ByteArray) (state : State) (before : Fold)
    (transaction : Transaction) : Except Error Zcash.Primitives.Blake2b256.Digest :=
  transparentDigestAtSpend hash view prepared rawHashType inputIndex scriptCode
    state.profile.consensus (state.height + 1) transaction before.utxos

/-- Execute the JoinSplit authorization digest only when the V3 source view has
its required nonempty JoinSplit vector and authorization tail. It always fixes
raw `SIGHASH_ALL = 1` and the no-transparent-input target. -/
def joinSplitDigest (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V3.View) (prepared : Prepared) :
    Except Error Zcash.Primitives.Blake2b256.Digest := do
  if prepared.era != .overwinter then
    throw .era
  match view.joinSplits, view.authorization with
  | _ :: _, some _ =>
      (Zcash.Transaction.SignatureDigest.V3.digest hash view {
        branchId := UInt32.ofNat (Zcash.Upgrades.Historical.branchId prepared.era)
        rawHashType := UInt32.ofNat 1
        target := .noTransparentInput }).mapError .digest
  | _, _ => throw .missingAuthorization

end Zcash.Validation.Historical.V3SignatureDigest
