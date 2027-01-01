module

public import Zcash.Validation.Historical.ConcreteEquihash
public import Zcash.Primitives.Blake2b256.Exec
public import Zcash.Primitives.EthLib.Base.Hex

@[expose] public section

namespace Zcash.Validation.Historical.LocalHeader

open Zcash.Types (Hash32)
open Zcash.Network.Historical (Profile validDeployment)
open Zcash.Primitives.Historical
open Zcash.Header.Compact (decodeCompact)
open Zcash.Pools.Transparent.Script (count)

inductive Error where
  | association
  | equihash (error : ConcreteEquihash.Refusal)
  | proofOfWork | merkle | mutated
  | projection (error : MixedBlockProjection.Error)
  | genesis (error : RejectReason)

def Error.toHistorical : Error → MixedBlockValidation.Error
  | .association => .completion .receipt
  | .equihash .unsupportedProfile => .completion .profile
  | .equihash _ => .completion .nativeInvalid
  | .proofOfWork => .completion .pow
  | .merkle => .transactionRoot
  | .mutated => .completion .nativeInvalid
  | .projection error => .commitments (.projection error)
  | .genesis error => .completion error

/-- The noncontextual difficulty filter includes the network limit, even
    when the candidate carries the expected compact difficulty. -/
def checkTarget (powLimit bits : Nat) (hash : Hash32) : Except Error Nat :=
  match decodeCompact bits with
  | none => .error .proofOfWork
  | some target =>
    if target ≤ powLimit ∧ hash.value ≤ target then .ok target else .error .proofOfWork

def checkMerkle (claim : Hash32) (tree : Zcash.Commitments.TransactionMerkle.Result) : Except Error Unit :=
  if tree.root ≠ claim then .error .merkle
  else if tree.mutated then .error .mutated
  else .ok ()

/-- Header counting does not look up spent outputs or scan P2SH redeem
    scripts. The latter counts belong exclusively to the Script jobs. -/
def transactionLegacy (raw : ByteArray) (tx : Zcash.Transaction.Supported.View) : Nat :=
  tx.inputs.foldl (fun n wire => n + count .legacy (wire.scriptSig.extract raw)) 0 +
    tx.outputs.foldl (fun n wire => n + count .legacy (wire.scriptPubKey.extract raw)) 0

def legacyCount (view : Zcash.Block.Supported.View) : Nat :=
  view.transactions.foldl (fun n tx => n + transactionLegacy view.cursor.bytes tx) 0

structure Observation where
  target : Nat
  tree : Zcash.Commitments.TransactionMerkle.Result
  legacySigops : Nat

structure Witness extends Observation where
  job : Job

def Witness.receipt (w : Witness) : Receipt where
  job := w.job
  ok := true
  code := .ok
  sigops := w.legacySigops
  merkleRoot := some w.tree.root
  mutated := w.tree.mutated
  sproutRoot := none
  sproutFrontier := none
  saplingRoot := none
  saplingFrontier := none
  anchorTrace := []
  history := none
  recoveredOutputs := []
  proofs := 0
  spendSignatures := 0
  bindingSignatures := 0

theorem Witness.receipt_unsigned (w : Witness) : w.receipt.sproutSignature = none := rfl

def expected (scope : MixedBlockValidation.Prepared) : Job :=
  baseJob scope.prepared.before scope.prepared.block .header 0 0 [] ByteArray.empty ByteArray.empty [] none

def Bound (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  job = expected scope ∧ scope.prepared.jobs.head? = some job

instance (scope : MixedBlockValidation.Prepared) (job : Job) : Decidable (Bound scope job) := by
  unfold Bound
  infer_instance

/-- Consume the tree already computed over the exact ordered TxIDs in
    preparation; do not make a second pass for transaction hashing. -/
def observe (profile : Profile) (block : Block) (view : Zcash.Block.Supported.View)
    (tree : Zcash.Commitments.TransactionMerkle.Result) : Except Error Observation := do
  let _ ← (ConcreteEquihash.checkView profile view.header).mapError .equihash
  let target ← checkTarget profile.consensus.pow.powLimit block.nBits block.hash
  checkMerkle block.merkleRoot tree
  pure ⟨target, tree, legacyCount view⟩

def produce (scope : MixedBlockValidation.Prepared) (job : Job) : Except Error Witness := do
  unless Bound scope job do throw .association
  let seen ← observe scope.prepared.before.profile scope.prepared.block scope.commitments.projection.view
    scope.commitments.transactionTree
  pure ⟨seen, job⟩

def GenesisBinding (profile : Profile) (block : Block) : Prop :=
  block.hash = profile.consensus.genesis.blockHash ∧
    block.rawSha256 = profile.consensus.genesis.rawSha256 ∧ block.parentHash = Hash32.zero

instance (profile : Profile) (block : Block) : Decidable (GenesisBinding profile block) := by
  unfold GenesisBinding
  infer_instance

/-- Derive the founding state from the configured deployment and a complete
    original genesis. No native header, DTO, snapshot or receipt is accepted. -/
def initializeGenesis (profile : Profile) (raw : ByteArray) : Except Error State := do
  unless validDeployment profile do throw (.genesis .profile)
  unless raw.size ≤ Zcash.Types.maxBlockBytes do throw (.genesis .blockShape)
  unless EthLib.Base.hexBytes? profile.consensus.genesis.rawHex.toList = some raw do throw (.genesis .profile)
  let projection ← (MixedBlockProjection.decodeExact Zcash.Primitives.Sha256.hash
    Zcash.Primitives.Blake2b256.hash ⟨raw, 0, raw.size⟩).mapError .projection
  let block := projection.block
  unless GenesisBinding profile block do throw (.genesis .profile)
  unless !projection.view.transactions.isEmpty do throw (.genesis .blockShape)
  let tree := Zcash.Commitments.TransactionMerkle.reduce Zcash.Primitives.Sha256.hash projection.transactionLeaves
  let seen ← observe profile block projection.view tree
  unless seen.legacySigops ≤ Zcash.Types.maxBlockSigops do throw (.genesis .sigops)
  pure (genesisState profile block (2 ^ 256 / (seen.target + 1)))

end Zcash.Validation.Historical.LocalHeader
