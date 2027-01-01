module

public import Std
public import Zcash.Types
public import Zcash.Network.Historical
public import Zcash.Upgrades.Historical
public import Zcash.Commitments.Historical
public import Zcash.Transaction.Historical
public import Zcash.Pools.Orchard.Recovery.Types
public import Zcash.Pools.Sapling.Recovery.Types
public import Zcash.Pools.Transparent.Script.VM.Types

@[expose] public section

namespace Zcash.Primitives.Historical

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Commitments.Historical

/-- Projected candidate data shared by historical preparation and native
primitive contexts. It carries no prepared state or acceptance result. -/
structure Block where
  rawSha256 : Hash32
  hash : Hash32
  parentHash : Hash32
  version : Int
  time : Nat
  nBits : Nat
  merkleRoot : Hash32
  commitment : Hash32
  rawSize : Nat
  transactions : List Zcash.Validation.Historical.Transaction
  deriving DecidableEq, BEq

inductive JobKind where
  | header
  | scripts
  | joinSplitSignature
  | phgr
  | sproutAppend
  | sproutGroth16
  | sapling
  | saplingAppend
  | sproutAnchorTrace
  | historyAppend
  | coinbaseRecovery
  | orchardVerify
  | orchardAppend
  | historyAuthCommitment
  | orchardCoinbaseRecovery
  | ironwoodVerify
  | ironwoodAppend
  | ironwoodCoinbaseRecovery
  | orchardSignatures
  | ironwoodSignatures
  deriving DecidableEq, BEq

structure SproutAnchorTree where
  root : Hash32
  frontier : ByteArray
  deriving DecidableEq, BEq

/-- One original-input-bound primitive request. Aggregate scheduling constructs
these values; primitive definitions consume their exact coordinates. -/
structure Job where
  kind : JobKind
  height : Nat
  parentHash : Hash32
  blockHash : Hash32
  rawSha256 : Hash32
  profileSha256 : String
  txIndex : Nat
  joinSplitIndex : Nat
  previousOutputs : List Zcash.Validation.Historical.Output
  sproutFrontier : ByteArray
  saplingFrontier : ByteArray
  sproutAnchorTrees : List SproutAnchorTree
  history : Option History
  orchardFrontier : ByteArray := ByteArray.empty
  ironwoodFrontier : ByteArray := ByteArray.empty
  deriving DecidableEq, BEq

structure AnchorTrace where
  txIndex : Nat
  joinSplitIndex : Nat
  inputRoot : Hash32
  inputFrontier : ByteArray
  outputRoot : Hash32
  outputFrontier : ByteArray
  deriving DecidableEq, BEq

inductive NativeCode where
  | ok
  | equihash
  | proofOfWork
  | merkle
  | mutated
  | script
  | joinSplitSignature
  | phgr
  | sproutGroth16
  | sapling
  | coinbaseRecovery
  | sproutAnchor
  | historyRoot
  | orchard
  | orchardProofLength
  | ironwood
  | ironwoodProofLength
  deriving DecidableEq, BEq

/-- Public inputs as seen at the SDK boundary, before comparison with the
original transaction. Field words remain *unreduced* until admission. -/
structure SaplingSpendCall where
  cv : Hash32
  rk : Hash32
  nullifier : Hash32
  proof : ByteArray
  signature : ByteArray
  inputs : List Nat
  deriving DecidableEq, BEq

structure SaplingOutputCall where
  cv : Hash32
  cmu : Hash32
  ephemeralKey : Hash32
  proof : ByteArray
  inputs : List Nat
  deriving DecidableEq, BEq

structure SaplingBatch where
  format : Nat
  balance : Int
  anchor : Option Hash32
  sighash : ByteArray
  bindingKey : Hash32
  bindingSignature : ByteArray
  spends : List SaplingSpendCall
  outputs : List SaplingOutputCall
  spendKeySha256 : String
  outputKeySha256 : String
  queued : Bool
  validated : Bool
  deriving DecidableEq, BEq

/-- The anchor is an input of this original V4 Spend, not of its bundle. -/
structure SaplingV4SpendCall where
  cv : Hash32
  rk : Hash32
  nullifier : Hash32
  anchor : Hash32
  proof : ByteArray
  signature : ByteArray
  inputs : List Nat
  deriving DecidableEq, BEq

structure SaplingV4Batch where
  format : Nat
  branchId : Nat
  balance : Int
  sighash : ByteArray
  bindingKey : Hash32
  bindingSignature : ByteArray
  spends : List SaplingV4SpendCall
  outputs : List SaplingOutputCall
  spendKeySha256 : String
  outputKeySha256 : String
  queued : Bool
  validated : Bool
  deriving DecidableEq, BEq

/-- Raw observation of a proof call. Field words remain unreduced, and the
packed inputs are kept separately from the bytes that entered packing. -/
structure SproutProofCall where
  format : Nat
  branchId : Nat
  revision : String
  keySha256 : String
  proof : ByteArray
  hSig : ByteArray
  hSigPersonalization : ByteArray
  hSigMessage : ByteArray
  publicBytes : ByteArray
  inputs : List Nat
  deriving DecidableEq, BEq

/-- One observed authorization call for a nonempty JoinSplit transaction. -/
structure SproutSignatureCall where
  format : Nat
  branchId : Nat
  revision : String
  publicKey : ByteArray
  signature : ByteArray
  sighash : ByteArray
  deriving DecidableEq, BEq

/-- Script hash opcodes belong to `events`; pre-Overwinter signing hashes
are demanded by verification events and consumed in that exact order. -/
structure ScriptInput where
  index : Nat
  events : List Zcash.Pools.Transparent.Script.VM.Event
  signing : List Zcash.Pools.Transparent.Script.VM.Event
  deriving DecidableEq, BEq

/-- Produced by the interactive Script worker, not by the whole-transaction
native verdict. The job includes the entire ordered resolution and raw source
identity; each inner transcript has its own input ordinal. -/
structure ScriptTranscript where
  job : Job
  version : Nat
  branch : Nat
  inputs : List ScriptInput
  deriving DecidableEq, BEq

/-- Per-operation native response data. It is intentionally separate from
aggregate completion and worker state. -/
structure Receipt where
  job : Job
  ok : Bool
  code : NativeCode
  sigops : Nat
  merkleRoot : Option Hash32
  mutated : Bool
  sproutRoot : Option Hash32
  sproutFrontier : Option ByteArray
  saplingRoot : Option Hash32
  saplingFrontier : Option ByteArray
  anchorTrace : List AnchorTrace
  history : Option History
  recoveredOutputs : List Zcash.Validation.Historical.RecoveredOutput
  proofs : Nat
  spendSignatures : Nat
  bindingSignatures : Nat
  orchardRoot : Option Hash32 := none
  orchardFrontier : Option ByteArray := none
  blockCommitment : Option Hash32 := none
  ironwoodRoot : Option Hash32 := none
  ironwoodFrontier : Option ByteArray := none
  saplingAuthorization : Option SaplingBatch := none
  ironwoodRecovery : List Zcash.Pools.Orchard.Recovery.Trace := []
  saplingRecovery : List Zcash.Pools.Sapling.Recovery.Trace := []
  scriptExecution : Option ScriptTranscript := none
  saplingV4Authorization : Option SaplingV4Batch := none
  sproutProof : Option SproutProofCall := none
  sproutSignature : Option SproutSignatureCall := none
  /-- Local Orchard V2 only, in Action order. Never accepted by the wire decoder. -/
  orchardPlaintexts : List ByteArray := []
  deriving DecidableEq, BEq

end Zcash.Primitives.Historical
