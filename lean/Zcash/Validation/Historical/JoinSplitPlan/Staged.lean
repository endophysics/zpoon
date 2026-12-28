module

public import Zcash.Validation.Historical.JoinSplitPlan.Exec
public import Zcash.Primitives.Sha256.Exec
public import Zcash.Primitives.Blake2b256.Exec

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Primitives.Historical (Receipt)
open Zcash.Transaction.SignatureDigest

abbrev ShaExchange (m : Type → Type u) :=
  List Zcash.Primitives.Sha256.Batch.Request → m (List Zcash.Primitives.Sha256.Batch.Reply)

abbrev BlakeExchange (m : Type → Type u) :=
  List Zcash.Primitives.Blake2b256.Batch.Request → m (List Zcash.Primitives.Blake2b256.Batch.Reply)

def signingShaM [Monad m] (exchange : ShaExchange m) (job txIndex : Nat) (bytes : ByteArray) :
    m (Except Error ByteArray) := do
  match ← Zcash.Primitives.Sha256.Batch.runSingleDigestM exchange job .primitive (2 * txIndex) bytes with
  | .error e => return .error (.shaBatch e)
  | .ok first =>
    let answer ← Zcash.Primitives.Sha256.Batch.runSingleDigestM exchange job .primitive (2 * txIndex + 1) first.val
    return (answer.map Subtype.val).mapError .shaBatch

def signingMessageM [Monad m] (shaExchange : ShaExchange m) (blakeExchange : BlakeExchange m)
    (job : Nat) (era : Zcash.Upgrades.Historical.Era) (target : Target) : m (Except Error ByteArray) := do
  match signingSchedule era target with
  | .error e => return .error e
  | .ok (.sha256d bytes) => signingShaM shaExchange job target.txIndex bytes
  | .ok (.personalized schedule) =>
    match ← Staged.runPlanM (contextError := Unit) blakeExchange job target.txIndex (signingContext era) schedule with
    | .error (.batch e) => return .error (.hashBatch e)
    | .error _ => return .error (.signatureDigest target.txIndex)
    | .ok digest => return .ok digest.val

def hSigRequest (job txIndex jsIndex : Nat) (message : ByteArray) : Zcash.Primitives.Blake2b256.Batch.Request :=
  Zcash.Primitives.Blake2b256.Batch.request job txIndex jsIndex .primitive hSigPersonalization message

def hSigM [Monad m] (exchange : BlakeExchange m) (job txIndex jsIndex : Nat) (message : ByteArray) :
    m (Except Error HDigest) := do
  let request := hSigRequest job txIndex jsIndex message
  match Zcash.Primitives.Blake2b256.Batch.planWithin [request] with
  | .error e => return .error (.hashBatch e)
  | .ok requests =>
    match Zcash.Primitives.Blake2b256.Batch.check requests (← exchange requests) with
    | .ok [digest] => return .ok digest
    | .ok _ => return .error (.hashBatch .wrongCardinality)
    | .error e => return .error (.hashBatch e)

def planM [Monad m] (shaExchange : ShaExchange m) (blakeExchange : BlakeExchange m)
    (job : Nat) (prepared : Prepared) (projection : MixedBlockProjection.Projection) :
    m (Except Error Inventory) :=
  buildM prepared projection (signingMessageM shaExchange blakeExchange job prepared.era) (hSigM blakeExchange job)

def checkM [Monad m] (shaExchange : ShaExchange m) (blakeExchange : BlakeExchange m)
    (job : Nat) (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (receipts : List Receipt) : m (Except Error Inventory) := do
  let result ← planM shaExchange blakeExchange job prepared projection
  return result.bind (compare · receipts)

/-- The non-staged local checker uses concrete SHA-256 and BLAKE2b-256; it
checks observations, not the proof system or Ed25519 equation. -/
def checkLocal := check Zcash.Primitives.Sha256.hash Zcash.Primitives.Blake2b256.hash

end Zcash.Validation.Historical.JoinSplitPlan
