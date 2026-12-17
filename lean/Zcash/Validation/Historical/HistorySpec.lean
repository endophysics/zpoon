module

public import Zcash.Block.Supported.Spec
public import Zcash.Commitments.History.NodeSpec
public import Zcash.Validation.Historical.BlockProjectionSpec
public import Zcash.Validation.Historical.Integration
public import Zcash.Validation.Historical.Spec

@[expose] public section

namespace Zcash.Validation.Historical.CheckedHistory

open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Primitives.Historical Zcash.Commitments.History

structure Activity where
  sapling : Bool
  orchard : Bool
  ironwood : Bool
  deriving DecidableEq

/-- A projected occurrence contributes at most one to each pool, even when
its spend and output sides are both nonempty. Flags and transaction IDs do not
participate. -/
def projectedActivity (tx : Transaction) : Activity :=
  ⟨!tx.saplingSpends.isEmpty || !tx.saplingCommitments.isEmpty,
    tx.orchard.any (fun bundle => !bundle.actions.isEmpty),
    tx.ironwood.any (fun bundle => !bundle.actions.isEmpty)⟩

/-- The actual ordered material lists in the landed raw grammars. This uses
neither a transaction digest nor a computed V6 historical projection. -/
def wireActivity : Zcash.Transaction.Supported.View → Activity
  | .legacy _ | .v3 _ => ⟨false, false, false⟩
  | .v4 tx => ⟨!tx.spends.isEmpty || !tx.saplingOutputs.isEmpty, false, false⟩
  | .v5 tx => ⟨!tx.sapling.spends.isEmpty || !tx.sapling.outputs.isEmpty,
      !tx.orchard.actions.isEmpty, false⟩
  | .v6 tx => ⟨!tx.sapling.spends.isEmpty || !tx.sapling.outputs.isEmpty,
      !tx.orchard.actions.isEmpty, !tx.ironwood.actions.isEmpty⟩

structure Counts where
  sapling : Nat
  orchard : Nat
  ironwood : Nat
  deriving DecidableEq

/-- Count source occurrences, not distinct transactions or individual actions. -/
def sourceCounts {α : Type} (activity : α → Activity) (transactions : List α) : Counts :=
  ⟨transactions.countP (fun tx => (activity tx).sapling),
    transactions.countP (fun tx => (activity tx).orchard),
    transactions.countP (fun tx => (activity tx).ironwood)⟩

structure PoolRoots where
  sapling : Hash32
  orchard : Hash32
  ironwood : Hash32
  deriving DecidableEq

def PoolRoots.ofCompletion (completed : Completion) : PoolRoots :=
  ⟨completed.sapling.root, completed.orchard.root, completed.ironwood.root⟩

def PoolRoots.ofState (state : State) : PoolRoots :=
  ⟨state.sapling.current.root, state.orchard.current.root, state.ironwood.current.root⟩

/-- Roots are interpreted in their named pool roles. An inactive pool is
absent from protocol bytes, not substituted with a zero root. -/
def leafFields (format : Format) (height : Nat) (block : Block) (counts : Counts)
    (roots : PoolRoots) : LeafInput :=
  { blockHash := block.hash, time := block.time, bits := block.nBits, height
    sapling := ⟨roots.sapling, counts.sapling⟩
    orchard := if format = .v1 then none else some ⟨roots.orchard, counts.orchard⟩
    ironwood := if format = .v3 then some ⟨roots.ironwood, counts.ironwood⟩ else none }

def sourceLeafFields (format : Format) (height : Nat) (block : Block) (roots : PoolRoots) : LeafInput :=
  leafFields format height block (sourceCounts projectedActivity block.transactions) roots

/-- A selected storage epoch has its own branch/format and inclusive start
height. Its start is not the height of the candidate that commits to it. -/
structure Window where
  epoch : Epoch
  start : Nat
  deriving DecidableEq

def historyFormat : Era → Option Format
  | .heartwood | .canopy => some .v1
  | .nu5 | .nu6 | .nu6_1 | .nu6_2 => some .v2
  | .nu6_3 | .nu7 => some .v3
  | _ => none

def historyActivation (a : Activations) : Era → Option Nat
  | .heartwood => a.heartwood
  | .canopy => a.canopy
  | .nu5 => a.nu5
  | .nu6 => a.nu6
  | .nu6_1 => a.nu6_1
  | .nu6_2 => a.nu6_2
  | .nu6_3 => a.nu6_3
  | .nu7 => a.nu7
  | _ => none

/-- Supply a window only for an active positive-height era selected by the
existing deployment rules. An unsupported NU7 is not a V3 epoch. -/
def window (a : Activations) (height : Nat) (era : Era) : Option Window := do
  let format ← historyFormat era
  let start ← historyActivation a era
  if 0 < start ∧ start ≤ height then
    some ⟨⟨format, UInt32.ofNat (branchId era)⟩, start⟩
  else none

def sourceWindowAt (consensus : Consensus) (height : Nat) : Option Window :=
  (sourceEraAt consensus height).bind (window consensus.activations height)

/-- This association checks only the header and the activity of *each*
ordered original occurrence. Header hashing and whole-block fingerprinting
remain separate interpreted roles; other projected fields are not claimed. -/
def RawHeaderMatches (headerId fingerprint : ByteArray → Hash32) (raw : ByteArray)
    (header : Zcash.Header.Wire.View) (block : Block) : Prop :=
  block.hash = headerId (BlockProjection.originalHeaderBytes header) ∧
  block.rawSha256 = fingerprint raw ∧ block.rawSize = raw.size ∧
  block.parentHash = header.parentHash ∧ block.merkleRoot = header.merkleRoot ∧
  block.commitment = header.commitment ∧
  block.version = Zcash.Header.Wire.signedVersion header.rawVersion ∧
  block.time = header.time.toNat ∧ block.nBits = header.nBits.toNat

instance (headerId fingerprint : ByteArray → Hash32) (raw : ByteArray)
    (header : Zcash.Header.Wire.View) (block : Block) :
    Decidable (RawHeaderMatches headerId fingerprint raw header block) := by
  unfold RawHeaderMatches
  infer_instance

def SourceRawFields (headerId fingerprint : ByteArray → Hash32) (raw : ByteArray)
    (block : Block) : Prop :=
  ∃ view : Zcash.Block.Supported.View,
    Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ view ⟨raw, raw.size, raw.size⟩ ∧
    RawHeaderMatches headerId fingerprint raw view.header block ∧
    view.transactions.map wireActivity = block.transactions.map projectedActivity

/-- Exact non-history native meanings remain explicit (including header,
post-block pools, and combined commitment). The legacy MMR receipt carries
no algorithmic premise: its value is checked against the Lean construction. -/
def RemainingNativeContract (primitives : HistoricalPrimitives) (raw : ByteArray)
    (prepared : Prepared) (receipts : List Receipt) : Prop :=
  ∀ job receipt, job ∈ prepared.jobs → receipt ∈ receipts →
    SuccessfulNativeReceipt job receipt → job.kind ≠ .historyAppend →
    SourceNativeJob primitives (nextNativeContext raw prepared.before prepared.block prepared.era) job receipt

end Zcash.Validation.Historical.CheckedHistory
