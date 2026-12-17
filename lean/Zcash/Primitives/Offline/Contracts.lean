module

public import Zcash.Primitives.Offline.Types

@[expose] public section

namespace Zcash.Primitives.Offline

open Zcash.Types (Hash32)

structure NoteReceipt where
  format : String
  frontier : ByteArray
  leafCount : Nat
  root : Hash32
  appended : Nat
  deriving DecidableEq, BEq

structure HistoryReceipt where
  format : String
  cache : ByteArray
  size : Nat
  height : UInt32
  root : Hash32
  deriving DecidableEq, BEq

inductive PrimitiveOutput where
  | headerHash (hash : Hash32)
  | equihash (solutionBytes : Nat)
  | transactionDigests (id : Hash32) (auth : Option Hash32)
  | transactionMerkleRoot (root : Hash32)
  | transparent (legacySigops p2shSigops : Nat)
  | shielded (pool : Pool) (proofs spendSignatures bindingSignatures : Nat)
  | coinbase (inputs : Nat) (height : Option UInt32) (script : Option ByteArray)
  | note (pool : Pool) (receipt : NoteReceipt)
  | history (receipt : HistoryReceipt)
  | authData (root : Hash32)
  | blockCommitment (root : Hash32)
  deriving DecidableEq, BEq

/-- Stages use the fixed codec mapping, not Rust enum discriminants. -/
structure Receipt where
  job : Job
  binding : Binding
  stages : List Nat
  required : Nat
  completed : Nat
  pool : Option Pool
  transactionIndex : Option UInt32
  inputIndices : List UInt32
  output : PrimitiveOutput
  deriving DecidableEq, BEq

def ReceiptBase (context : PrimitiveContext) (job : Job) (receipt : Receipt) (stages : List Nat)
    (count : Nat) (pool : Option Pool) (indices : List UInt32) : Prop :=
  receipt.binding = jobBinding context job ∧ receipt.stages = stages ∧
    receipt.required = count ∧ receipt.completed = count ∧ receipt.pool = pool ∧
      receipt.transactionIndex = job.transactionIndex ∧ receipt.inputIndices = indices

instance (context : PrimitiveContext) (job : Job) (receipt : Receipt) (stages : List Nat)
    (count : Nat) (pool : Option Pool) (indices : List UInt32) :
    Decidable (ReceiptBase context job receipt stages count pool indices) := by
  unfold ReceiptBase
  infer_instance

def noteFormat : String := "zebra-7.1.0-note-tree-bincode-v1"
def historyFormat : String := "zebra-7.1.0-history-cache-bincode-v1"

def NoteReceiptFor (seed : NoteSeed) (appended : Nat) (receipt : NoteReceipt) : Prop :=
  receipt.format = noteFormat ∧ receipt.frontier.isEmpty = false ∧
    receipt.appended = appended ∧ receipt.leafCount = seed.leafCount + appended ∧
      receipt.leafCount ≤ 4294967296 ∧ (appended = 0 → receipt.root = seed.root)

instance (seed : NoteSeed) (appended : Nat) (receipt : NoteReceipt) :
    Decidable (NoteReceiptFor seed appended receipt) := by
  unfold NoteReceiptFor
  infer_instance

/-- Exact leaf metadata: every proof/signature/input obligation has its source
count, pool, index and original-input binding. Self-reported equal counts alone
are not evidence. Cryptographic truth is a separately scoped foreign contract. -/
def ReceiptFor (context : PrimitiveContext) (job : Job) (receipt : Receipt) : Prop :=
  receipt.job = job ∧
  match job.kind, job.transactionIndex, receipt.output with
  | .headerHash, none, .headerHash hash =>
      ReceiptBase context job receipt [0] 1 none [] ∧ hash = context.blockId
  | .equihash, none, .equihash size =>
      ReceiptBase context job receipt [1] 1 (some .header) [] ∧
        size = Zcash.Network.Offline.equihashSolutionBytes ∧
        size = context.header.solution.length
  | .transactionMerkleRoot, none, .transactionMerkleRoot root =>
      ReceiptBase context job receipt [3] (context.transactions.length + 1) (some .header) [] ∧
        digestBytes root = context.header.merkleRoot
  | .transactionDigests, some index, .transactionDigests id auth =>
      match context.transactions[index.toNat]?, context.transactionAuthDigests[index.toNat]? with
      | some tx, some expectedAuth =>
          ReceiptBase context job receipt [2] 1 none [] ∧ id = tx.core.id ∧ auth = expectedAuth
      | _, _ => False
  | .transparent, some index, .transparent _ _ =>
      match context.transactions[index.toNat]? with
      | none => False
      | some tx =>
          let count := if index = 0 then 0 else tx.core.inputs.length
          ReceiptBase context job receipt [4, 5] (count + 1) (some .transparent)
            ((List.range count).map UInt32.ofNat)
  | .sapling, some index, .shielded .sapling proofs signatures bindings =>
      match context.transactions[index.toNat]? with
      | none => False
      | some tx =>
          match tx.sapling with
          | none => False
          | some bundle =>
              ReceiptBase context job receipt [6]
                (bundle.spends.length + bundle.commitments.length + bundle.spends.length + 1) (some .sapling) [] ∧
                  proofs = bundle.spends.length + bundle.commitments.length ∧
                    signatures = bundle.spends.length ∧ bindings = 1
  | .orchard, some index, .shielded .orchard proofs signatures bindings =>
      match context.transactions[index.toNat]? with
      | none => False
      | some tx =>
          match tx.orchard with
          | none => False
          | some bundle =>
              ReceiptBase context job receipt [7] (bundle.nullifiers.length + 2) (some .orchard) [] ∧
                proofs = 1 ∧ signatures = bundle.nullifiers.length ∧ bindings = 1
  | .ironwood, some index, .shielded .ironwood proofs signatures bindings =>
      match context.transactions[index.toNat]? with
      | none => False
      | some tx =>
          match tx.ironwood with
          | none => False
          | some bundle =>
              ReceiptBase context job receipt [8] (bundle.nullifiers.length + 2) (some .ironwood) [] ∧
                proofs = 1 ∧ signatures = bundle.nullifiers.length ∧ bindings = 1
  | .coinbaseRecovery, some index, .coinbase count actualHeight script =>
      match context.transactions[index.toNat]? with
      | none => False
      | some tx =>
          match tx.core.inputs with
          | [coinbase] =>
              index = 0 ∧ ReceiptBase context job receipt [9]
                (1 + (Zcash.Pools.Offline.saplingCommitments tx).length +
                  Zcash.Pools.Offline.actionCount tx.orchard + Zcash.Pools.Offline.actionCount tx.ironwood)
                (some .transparent) [0] ∧ count = 1 ∧ actualHeight = some (nextHeight context.parent) ∧
                  script = some coinbase.script
          | _ => False
  | .appendSapling, none, .note .sapling note =>
      ReceiptBase context job receipt [10] (saplingAppendCount context.transactions + 1) (some .sapling) [] ∧
        NoteReceiptFor context.sapling (saplingAppendCount context.transactions) note
  | .appendOrchard, none, .note .orchard note =>
      ReceiptBase context job receipt [10] (orchardCount context.transactions + 1) (some .orchard) [] ∧
        NoteReceiptFor context.orchard (orchardCount context.transactions) note
  | .appendIronwood, none, .note .ironwood note =>
      ReceiptBase context job receipt [10] (ironwoodCount context.transactions + 1) (some .ironwood) [] ∧
        NoteReceiptFor context.ironwood (ironwoodCount context.transactions) note
  | .history, none, .history history =>
      ReceiptBase context job receipt [11] 1 (some .history) [] ∧ history.format = historyFormat ∧
        history.cache.isEmpty = false ∧ history.height = nextHeight context.parent ∧ 0 < history.size
  | .authData, none, .authData _ => ReceiptBase context job receipt [12] 1 (some .authData) []
  | .blockCommitment, none, .blockCommitment root =>
      ReceiptBase context job receipt [13] 1 (some .header) [] ∧
        digestBytes root = context.header.commitment
  | _, _, _ => False

/-- Structural recursion on the finite decoded job/output, never classical choice. -/
instance (context : PrimitiveContext) (job : Job) (receipt : Receipt) :
    Decidable (ReceiptFor context job receipt) := by
  unfold ReceiptFor
  split <;> try infer_instance
  all_goals repeat first | split | infer_instance

/-- A genuinely computed Merkle/commitment value disagrees with the candidate,
while all receipt identity and coverage metadata is exact. Other receipt failures
are backend/protocol failures, not completed candidate consensus rejections. -/
def ConsensusCommitmentMismatch (context : PrimitiveContext) (job : Job) (receipt : Receipt) : Prop :=
  receipt.job = job ∧
  match job.kind, job.transactionIndex, receipt.output with
  | .transactionMerkleRoot, none, .transactionMerkleRoot root =>
      ReceiptBase context job receipt [3] (context.transactions.length + 1) (some .header) [] ∧
        digestBytes root ≠ context.header.merkleRoot
  | .blockCommitment, none, .blockCommitment root =>
      ReceiptBase context job receipt [13] 1 (some .header) [] ∧
        digestBytes root ≠ context.header.commitment
  | _, _, _ => False

instance (context : PrimitiveContext) (job : Job) (receipt : Receipt) :
    Decidable (ConsensusCommitmentMismatch context job receipt) := by
  unfold ConsensusCommitmentMismatch
  split <;> infer_instance


end Zcash.Primitives.Offline
