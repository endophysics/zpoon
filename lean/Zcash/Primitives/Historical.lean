import Zcash.Header.Compact
import Zcash.Primitives.Historical.Types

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
  joinSplitAuthorization : NativeBlockContext → Nat → Prop
  phgrProof : NativeBlockContext → Nat → Nat → Prop
  groth16Proof : NativeBlockContext → Nat → Nat → Prop
  saplingProofsAndAuthorization : NativeBlockContext → Nat → List Output → Prop
  sproutAnchorTrace : NativeBlockContext → ByteArray → List SproutAnchorTree → Option (List AnchorTrace)
  sproutAppend : NativeBlockContext → ByteArray → Option (Hash32 × ByteArray)
  saplingAppend : NativeBlockContext → ByteArray → Option (Hash32 × ByteArray)
  historyAppend : NativeBlockContext → ByteArray → ByteArray → Option History → Option History
  coinbaseRecovery : NativeBlockContext → Nat → Option (List RecoveredOutput)
  orchardProofAndAuthorization : Zcash.Pools.Orchard.Historical.CircuitRevision →
    NativeBlockContext → Nat → List Output → Prop
  orchardAppend : NativeBlockContext → ByteArray → Option (Hash32 × ByteArray)
  historyAuthCommitment : NativeBlockContext → Hash32 → Option Hash32
  orchardCoinbaseRecovery : NativeBlockContext → Nat → Option (List RecoveredOutput)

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
  receipt.sigops = 0 ∧ ∃ revision,
    context.era.orchardCircuit = some revision ∧
      primitives.orchardProofAndAuthorization revision context job.txIndex job.previousOutputs

def SourceNativeJob (primitives : HistoricalPrimitives) (context : NativeBlockContext)
    (job : Job) (receipt : Receipt) : Prop :=
  SourceNativeJobBinding context job ∧
    match job.kind with
    | .header => SourceHeaderPrimitive primitives context receipt
    | .scripts => primitives.scripts context job.txIndex job.previousOutputs = some receipt.sigops
    | .joinSplitSignature => receipt.sigops = 0 ∧ primitives.joinSplitAuthorization context job.txIndex
    | .phgr => receipt.sigops = 0 ∧ primitives.phgrProof context job.txIndex job.joinSplitIndex
    | .sproutGroth16 => receipt.sigops = 0 ∧ primitives.groth16Proof context job.txIndex job.joinSplitIndex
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
        primitives.historyAppend context job.saplingFrontier job.orchardFrontier job.history = some result ∧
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

end Zcash.Primitives.Historical
