module

public import Zcash.Header.Compact
public import Zcash.Primitives.Historical.Types

@[expose] public section

namespace Zcash.Primitives.Historical

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical

/-- A native operation sees original candidate bytes and the exact parent-bound
context. It contains no aggregate preparation or acceptance claim. -/
structure NativeBlockContext where
  raw : ByteArray
  block : Block
  profile : Profile
  era : Era
  height : Nat
  parent : Hash32

structure HistoricalPrimitives where
  parseBlock : ByteArray → Option Block
  sha256 : ByteArray → Hash32
  headerHash : ByteArray → Hash32
  equihash : NativeBlockContext → Prop
  merkle : ByteArray → Hash32 × Bool
  legacySigops : ByteArray → Nat
  scripts : NativeBlockContext → Nat → List Output → Option Nat
  /-- Meanings of the exact consumed calls, not aggregate transaction
  authorization or intended-statement extraction. The original-byte mixed
  guard independently checks these observations against the source plan. -/
  joinSplitAuthorization : SproutSignatureCall → Prop
  phgrProof : SproutProofCall → Prop
  groth16Proof : SproutProofCall → Prop
  saplingProofsAndAuthorization : NativeBlockContext → Nat → List Output → Prop
  sproutAnchorTrace : NativeBlockContext → ByteArray → List SproutAnchorTree → Option (List AnchorTrace)
  sproutAppend : NativeBlockContext → ByteArray → Option (Hash32 × ByteArray)
  saplingAppend : NativeBlockContext → ByteArray → Option (Hash32 × ByteArray)
  historyAppend : NativeBlockContext → ByteArray → ByteArray → ByteArray →
    Option Zcash.Commitments.Historical.History → Option Zcash.Commitments.Historical.History
  coinbaseRecovery : NativeBlockContext → Nat → Option (List RecoveredOutput)
  /-- Primary cross-address input is absent before NU6.3; otherwise its value,
  projected bundle (including the actual anchor), and preceding outputs are
  bound to the same raw transaction. -/
  orchardProofAndAuthorization : Zcash.Pools.Orchard.Historical.CircuitRevision → Option Bool →
    NativeBlockContext → Nat → Zcash.Pools.Orchard.Historical.Bundle → List Output → Prop
  orchardAppend : NativeBlockContext → ByteArray → Option (Hash32 × ByteArray)
  historyAuthCommitment : NativeBlockContext → Hash32 → Option Hash32
  orchardCoinbaseRecovery : NativeBlockContext → Nat → Option (List RecoveredOutput)
  ironwoodProofAndAuthorization : Zcash.Pools.Orchard.Historical.CircuitRevision → Bool →
    NativeBlockContext → Nat → Zcash.Pools.Orchard.Historical.Bundle → List Output → Prop
  ironwoodAppend : NativeBlockContext → ByteArray → Option (Hash32 × ByteArray)
  ironwoodCoinbaseRecovery : NativeBlockContext → Nat → Option (List RecoveredOutput)
  /-- All Action SpendAuth signatures and the bundle binding signature, under
  the post-NU6.3 rules. No aggregate proof verdict is in this contract. -/
  orchardSignatures : Bool → NativeBlockContext → Nat →
    Zcash.Pools.Orchard.Historical.Bundle → List Output → Prop
  ironwoodSignatures : Bool → NativeBlockContext → Nat →
    Zcash.Pools.Orchard.Historical.Bundle → List Output → Prop

def FaithfulBlockProjection (primitives : HistoricalPrimitives) (raw : ByteArray) (block : Block) : Prop :=
  primitives.parseBlock raw = some block ∧ raw.size = block.rawSize ∧
    primitives.sha256 raw = block.rawSha256 ∧ primitives.headerHash raw = block.hash

def SourceHeaderPrimitive (primitives : HistoricalPrimitives) (context : NativeBlockContext)
    (receipt : Receipt) : Prop :=
  primitives.equihash context ∧
    (∃ target, Zcash.Header.Compact.decodeCompact context.block.nBits = some target ∧ 0 < target ∧
      target ≤ context.profile.consensus.pow.powLimit ∧ context.block.hash.value ≤ target) ∧
    primitives.merkle context.raw = (context.block.merkleRoot, false) ∧
    receipt.merkleRoot = some context.block.merkleRoot ∧ receipt.mutated = false ∧
    receipt.sigops = primitives.legacySigops context.raw

/-- Every primitive request is tied to the context reconstructed from the
accepted parent and original candidate projection. `raw` itself is bound by
`FaithfulBlockProjection`; the job retains its authoritative digest. -/
def SourceNativeJobBinding (context : NativeBlockContext) (job : Job) : Prop :=
  context.height = job.height ∧ context.parent = job.parentHash ∧
    context.block.hash = job.blockHash ∧ context.block.rawSha256 = job.rawSha256 ∧
      context.profile.profileSha256 = job.profileSha256

/-- Orchard verification is selected solely from the parent-bound era in the
native context. It never trusts an unbound job selector or transaction claim. -/
def SourceOrchardVerification (primitives : HistoricalPrimitives) (context : NativeBlockContext)
    (job : Job) (receipt : Receipt) : Prop :=
  receipt.sigops = 0 ∧ ∃ bundle revision,
    context.block.transactions[job.txIndex]?.bind Transaction.orchard = some bundle ∧
    context.era.orchardCircuit = some revision ∧
    let disableCrossAddress := if revision = .postNu63 then some (!bundle.enableCrossAddress) else none
    primitives.orchardProofAndAuthorization revision disableCrossAddress context job.txIndex
      bundle job.previousOutputs

def SourceIronwoodVerification (primitives : HistoricalPrimitives) (context : NativeBlockContext)
    (job : Job) (receipt : Receipt) : Prop :=
  receipt.sigops = 0 ∧ context.era.hasIronwood = true ∧ ∃ bundle,
    context.block.transactions[job.txIndex]?.bind Transaction.ironwood = some bundle ∧
    primitives.ironwoodProofAndAuthorization .postNu63 (!bundle.enableCrossAddress) context
      job.txIndex bundle job.previousOutputs

def SourceOrchardSignatures (primitives : HistoricalPrimitives) (context : NativeBlockContext)
    (job : Job) (receipt : Receipt) : Prop :=
  receipt.sigops = 0 ∧ context.era.orchardCircuit = some .postNu63 ∧ ∃ bundle,
    context.block.transactions[job.txIndex]?.bind Transaction.orchard = some bundle ∧
    primitives.orchardSignatures (!bundle.enableCrossAddress) context
      job.txIndex bundle job.previousOutputs

def SourceIronwoodSignatures (primitives : HistoricalPrimitives) (context : NativeBlockContext)
    (job : Job) (receipt : Receipt) : Prop :=
  receipt.sigops = 0 ∧ context.era.hasIronwood = true ∧ ∃ bundle,
    context.block.transactions[job.txIndex]?.bind Transaction.ironwood = some bundle ∧
    primitives.ironwoodSignatures (!bundle.enableCrossAddress) context
      job.txIndex bundle job.previousOutputs

def SourceNativeJob (primitives : HistoricalPrimitives) (context : NativeBlockContext)
    (job : Job) (receipt : Receipt) : Prop :=
  SourceNativeJobBinding context job ∧
    match job.kind with
    | .header => SourceHeaderPrimitive primitives context receipt
    | .scripts => primitives.scripts context job.txIndex job.previousOutputs = some receipt.sigops
    | .joinSplitSignature => receipt.sigops = 0 ∧ ∃ call,
        receipt.sproutSignature = some call ∧ primitives.joinSplitAuthorization call
    | .phgr => receipt.sigops = 0 ∧ ∃ call,
        receipt.sproutProof = some call ∧ primitives.phgrProof call
    | .sproutGroth16 => receipt.sigops = 0 ∧ ∃ call,
        receipt.sproutProof = some call ∧ primitives.groth16Proof call
    | .sapling => receipt.sigops = 0 ∧ primitives.saplingProofsAndAuthorization context job.txIndex job.previousOutputs
    | .sproutAnchorTrace => receipt.sigops = 0 ∧
        primitives.sproutAnchorTrace context job.sproutFrontier job.sproutAnchorTrees = some receipt.anchorTrace
    | .sproutAppend => receipt.sigops = 0 ∧ ∃ root frontier,
        primitives.sproutAppend context job.sproutFrontier = some (root, frontier) ∧
          receipt.sproutRoot = some root ∧ receipt.sproutFrontier = some frontier
    | .saplingAppend => receipt.sigops = 0 ∧ ∃ root frontier,
        primitives.saplingAppend context job.saplingFrontier = some (root, frontier) ∧
          receipt.saplingRoot = some root ∧ receipt.saplingFrontier = some frontier
    | .historyAppend => receipt.sigops = 0 ∧ ∃ result,
        primitives.historyAppend context job.saplingFrontier job.orchardFrontier job.ironwoodFrontier
          job.history = some result ∧
          receipt.history = some result
    | .coinbaseRecovery => receipt.sigops = 0 ∧ primitives.coinbaseRecovery context job.txIndex = some receipt.recoveredOutputs
    | .orchardVerify => SourceOrchardVerification primitives context job receipt
    | .orchardAppend => receipt.sigops = 0 ∧ ∃ root frontier,
        primitives.orchardAppend context job.orchardFrontier = some (root, frontier) ∧
          receipt.orchardRoot = some root ∧ receipt.orchardFrontier = some frontier
    | .historyAuthCommitment => receipt.sigops = 0 ∧ ∃ parent result,
        job.history = some parent ∧ primitives.historyAuthCommitment context parent.root = some result ∧
          receipt.blockCommitment = some result
    | .orchardCoinbaseRecovery => receipt.sigops = 0 ∧
        primitives.orchardCoinbaseRecovery context job.txIndex = some receipt.recoveredOutputs
    | .ironwoodVerify => SourceIronwoodVerification primitives context job receipt
    | .ironwoodAppend => receipt.sigops = 0 ∧ ∃ root frontier,
        primitives.ironwoodAppend context job.ironwoodFrontier = some (root, frontier) ∧
          receipt.ironwoodRoot = some root ∧ receipt.ironwoodFrontier = some frontier
    | .ironwoodCoinbaseRecovery => receipt.sigops = 0 ∧
        primitives.ironwoodCoinbaseRecovery context job.txIndex = some receipt.recoveredOutputs
    | .orchardSignatures => SourceOrchardSignatures primitives context job receipt
    | .ironwoodSignatures => SourceIronwoodSignatures primitives context job receipt

end Zcash.Primitives.Historical
