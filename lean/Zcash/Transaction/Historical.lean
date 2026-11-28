import Zcash.Types
import Zcash.Pools.Sprout
import Zcash.Pools.Sapling

import Zcash.Pools.Orchard.Historical
namespace Zcash.Transaction.Historical

/-- The projected signed version and group-ID policy, independent of the
network upgrade that selects it. -/
inductive Format where
  | legacyV1V2
  | overwinteredV3
  | overwinteredV4
  | nu5
  | nu6_3
  /-- NU7 retires V4 while retaining the existing V5 and V6 encodings. -/
  | nu7
  deriving DecidableEq, BEq

def Format.acceptsVersion (format : Format) (version : Int) (overwintered : Bool)
    (group expiry : Nat) : Bool :=
  match format with
  | .legacyV1V2 => !overwintered && (version = 1 || version = 2) && group = 0 && expiry = 0
  | .overwinteredV3 => overwintered && version = 3 && group = 0x03c48270
  | .overwinteredV4 => overwintered && version = 4 && group = 0x892f2085
  | .nu5 => overwintered && ((version = 4 && group = 0x892f2085) ||
      (version = 5 && group = 0x26a7270a))
  | .nu6_3 => overwintered && ((version = 4 && group = 0x892f2085) ||
      (version = 5 && group = 0x26a7270a) || (version = 6 && group = 0xd884b698))
  | .nu7 => overwintered && ((version = 5 && group = 0x26a7270a) ||
      (version = 6 && group = 0xd884b698))

def Format.maxBytes : Format → Nat
  | .legacyV1V2 | .overwinteredV3 => Zcash.Types.maxTransactionBytes
  | .overwinteredV4 | .nu5 | .nu6_3 | .nu7 => Zcash.Types.maxBlockBytes

def Format.enforcesExpiry : Format → Bool
  | .legacyV1V2 => false
  | _ => true

def expiryHeightInRange (overwintered : Bool) (height : Nat) : Bool :=
  !overwintered || height < 500_000_000

def expired (height expiry : Nat) : Bool := expiry != 0 && height > expiry

end Zcash.Transaction.Historical

namespace Zcash.Validation.Historical

open Zcash.Types

structure Output where
  value : Int
  scriptPubKey : ByteArray
  deriving DecidableEq, BEq

/-- The raw `uint32_t` outpoint index is checked before constructing its canonical key. -/
structure TxInput where
  point : OutPoint
  sequence : Nat
  scriptSig : ByteArray
  deriving DecidableEq, BEq

/-- Projected transaction fields are exactly the contextual fields retained by
this model. Authentication material remains in the raw block and is bound to
per-job native receipts. -/
structure Transaction where
  hash : Hash32
  version : Int
  overwintered : Bool
  versionGroupId : Nat
  expiryHeight : Nat
  rawSize : Nat
  lockTime : Nat
  inputs : List TxInput
  outputs : List Output
  outputsBounded : outputs.length ≤ UInt32.size
  joinSplits : List Zcash.Pools.Sprout.JoinSplit
  saplingBalance : Int
  saplingSpends : List Zcash.Pools.Sapling.Spend
  saplingCommitments : List Hash32
  consensusBranchId : Option Nat := none
  authDigest : Option Hash32 := none
  orchard : Option Zcash.Pools.Orchard.Historical.Bundle := none
  ironwood : Option Zcash.Pools.Orchard.Historical.Bundle := none
  deriving DecidableEq

instance : BEq Transaction where
  beq left right := decide (left = right)

def noDuplicates [BEq α] : List α → Bool
  | [] => true
  | value :: values => !values.contains value && noDuplicates values

def isCoinbase (transaction : Transaction) : Bool :=
  match transaction.inputs with
  | [input] => input.point.isNull
  | _ => false

def unspendableOutput (output : Output) : Bool :=
  output.scriptPubKey.size > Zcash.Types.maxScriptBytes ||
    match output.scriptPubKey.data[0]? with
    | some byte => byte = UInt8.ofNat 0x6a
    | none => false


def transactionShape (transaction : Transaction) : Bool :=
  transaction.rawSize ≤ Zcash.Types.maxBlockBytes

def shieldedInputs (transaction : Transaction) : Bool :=
  !transaction.joinSplits.isEmpty || !transaction.saplingSpends.isEmpty ||
    Zcash.Pools.Orchard.Historical.hasInputs transaction.orchard ||
    Zcash.Pools.Orchard.Historical.hasInputs transaction.ironwood

def shieldedOutputs (transaction : Transaction) : Bool :=
  !transaction.joinSplits.isEmpty || !transaction.saplingCommitments.isEmpty ||
    Zcash.Pools.Orchard.Historical.hasOutputs transaction.orchard ||
    Zcash.Pools.Orchard.Historical.hasOutputs transaction.ironwood

def validBranch (branch : Nat) (transaction : Transaction) : Bool :=
  (transaction.version = 6 || transaction.ironwood.isNone) &&
    if transaction.version = 5 ∨ transaction.version = 6 then
      transaction.consensusBranchId = some branch &&
        transaction.authDigest.isSome && transaction.joinSplits.isEmpty
    else transaction.consensusBranchId.isNone && transaction.authDigest.isNone && transaction.orchard.isNone

/-- Transaction-local nullifier namespaces remain disjoint. Each present
Action bundle contributes all its serialized nullifiers. -/
def uniqueNullifiers (orchardApplicable : Bool) (transaction : Transaction) : Bool :=
  noDuplicates (transaction.joinSplits.flatMap (fun js => [js.nullifiers.1, js.nullifiers.2])) &&
    noDuplicates (transaction.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier) &&
      (!orchardApplicable ||
        transaction.orchard.all (fun b =>
          noDuplicates (b.actions.map Zcash.Pools.Orchard.Historical.Action.nullifier))) &&
      transaction.ironwood.all (fun b =>
        noDuplicates (b.actions.map Zcash.Pools.Orchard.Historical.Action.nullifier))

private def finalSequence : Nat := 0xffffffff
private def lockTimeThreshold : Nat := 500_000_000

def validTransactionFormat (format : Zcash.Transaction.Historical.Format) (sapling : Bool)
    (transaction : Transaction) : Bool :=
  format.acceptsVersion transaction.version transaction.overwintered transaction.versionGroupId transaction.expiryHeight &&
    (sapling || (transaction.saplingBalance = 0 && transaction.saplingSpends.isEmpty && transaction.saplingCommitments.isEmpty))

def lockTimeFinal (height time : Nat) (transaction : Transaction) : Bool :=
  transaction.lockTime = 0 || transaction.inputs.all (fun input => input.sequence = finalSequence) ||
    if transaction.lockTime < lockTimeThreshold then transaction.lockTime < height
    else transaction.lockTime < time

private def natLeBytesAux : Nat → Nat → List UInt8
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, value => UInt8.ofNat (value % 256) :: natLeBytesAux fuel (value / 256)

private def natLeBytes (value : Nat) : List UInt8 := natLeBytesAux 8 value

private def scriptNumber (height : Nat) : List UInt8 :=
  let bytes := natLeBytes height
  match bytes.reverse with
  | [] => [0]
  | high :: _ => if high.toNat ≥ 0x80 then bytes ++ [0] else bytes

def bip34Prefix (height : Nat) : ByteArray :=
  if height ≤ 16 then ByteArray.empty.push (UInt8.ofNat (0x50 + height))
  else
    let bytes := scriptNumber height
    bytes.foldl (fun encoded byte => encoded.push byte) (ByteArray.empty.push (UInt8.ofNat bytes.length))

def hasPrefix (whole beginning : ByteArray) : Bool :=
  beginning.size ≤ whole.size && whole.extract 0 beginning.size = beginning

def coinbaseShape (transaction : Transaction) : Bool :=
  isCoinbase transaction &&
    match transaction.inputs with
    | [input] => 2 ≤ input.scriptSig.size && input.scriptSig.size ≤ 100
    | _ => false

def bip34 (height : Nat) (transaction : Transaction) : Bool :=
  match transaction.inputs with
  | [input] => hasPrefix input.scriptSig (bip34Prefix height)
  | _ => false

end Zcash.Validation.Historical
