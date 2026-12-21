module

public import Std
public import Zcash.Types
public import Zcash.Network.Historical
public import Zcash.Upgrades.Historical
public import Zcash.Commitments.Historical
public import Zcash.Pools.Transparent.Historical
public import Zcash.Primitives.Historical.Types
public import Zcash.Accounting.Historical.Nsm

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Commitments.Historical
open Zcash.Primitives.Historical


structure PrefixEntry where
  height : Nat
  blockHash : Hash32
  rawSha256 : Hash32
  deriving DecidableEq, BEq

/-- Complete appendable tree state is retained for every historical Sprout
anchor. The `frontier` value is the canonical source CDataStream projection. -/
structure TreeState where
  root : Hash32
  frontier : ByteArray
  leafCount : Nat
  deriving DecidableEq, BEq

structure SproutState where
  current : TreeState
  anchors : Std.TreeMap Hash32 TreeState
  nullifiers : HashSet
  valueBalance : Int

structure NotePoolState where
  active : Bool
  current : TreeState
  anchors : HashSet
  nullifiers : HashSet
  valueBalance : Int

/-- The Orchard state is constructed at local genesis and stays empty until
NU5. Its initial empty anchor is available to the activation block. -/
def emptyOrchardState : NotePoolState :=
  let root := Zcash.Pools.Orchard.Historical.emptyRoot
  { active := false
    current := ⟨root, Zcash.Pools.Orchard.Historical.emptyFrontier, 0⟩
    anchors := (∅ : HashSet).insert root root
    nullifiers := ∅
    valueBalance := 0 }


structure State where
  profile : Profile
  height : Nat
  tip : Hash32
  chainWork : Nat
  /-- Retained difficulty context, oldest first, sized for the largest supported window. -/
  headers : Array HeaderRecord
  utxos : UtxoTable
  sprout : SproutState
  sapling : NotePoolState
  orchard : NotePoolState := emptyOrchardState
  /-- The independent genesis empty tree and anchor stay unchanged until NU6.3. -/
  ironwood : NotePoolState := emptyOrchardState
  history : Option History
  transparentValueBalance : Int
  /-- Value accumulated by deferred NU6 funding obligations. -/
  deferredValueBalance : Int
  /-- Stored NSM reserve, separate from all six issued-value pools. -/
  nsmValueBalance : Int := 0
  /-- Persistent provenance shares unchanged ancestry across rejection-safe states. -/
  «prefix» : Std.TreeMap Nat PrefixEntry

/-- ZIP 237's seed is already logical at the activation predecessor; it is
installed in storage only on acceptance of the activation block. -/
def State.logicalNsmValueBalance (state : State) : Int :=
  match state.profile.consensus.nu7, state.profile.consensus.activations.nu7 with
  | some parameters, some activation =>
      Zcash.Accounting.Historical.nsmLogicalReserve activation parameters.initialNsmValueBalance
        state.nsmValueBalance state.height
  | _, _ => state.nsmValueBalance



inductive RejectReason where
  | profile
  | blockShape
  | parent
  | headerVersion
  | headerTime
  | difficulty
  | pow
  | coinbase
  | bip34
  | founders
  | funding
  | orchardRestricted
  | orchardProofLength
  | ironwoodProofLength
  | transactionShape
  | transactionVersion
  | timing
  | amount
  | duplicateInput
  | missingUtxo
  | immatureCoinbase
  | bip30
  | shieldedBudget
  | unknownAnchor
  | duplicateNullifier
  | conservation
  | subsidy
  | sigops
  | commitment
  | history
  | receipt
  | nativeInvalid
  deriving DecidableEq, BEq

inductive Unsupported where
  | nu7
  | nu8
  | invalidActivationPlan
  | unresolvedCandidate
  deriving DecidableEq, BEq

inductive Stage where
  | initialize
  | prepare
  | finalize
  deriving DecidableEq, BEq

inductive RuleError where
  | unsupported (reason : Unsupported)
  | rejected (stage : Stage) (reason : RejectReason)
  | localFuture
  deriving DecidableEq, BEq

structure Prepared where
  block : Block
  before : State
  era : Era
  candidateUtxos : UtxoTable
  candidateSproutNullifiers : HashSet
  candidateSaplingNullifiers : HashSet
  scriptContexts : List (List Output)
  feeTotal : Int
  /-- Signed deferred-pool delta for this candidate: contribution minus payout. -/
  deferredNetChange : Int
  sproutDelta : Int
  saplingDelta : Int
  transparentDelta : Int
  sproutCommitments : Nat
  saplingCommitments : Nat
  jobs : List Job
  candidateOrchardNullifiers : HashSet := ∅
  orchardDelta : Int := 0
  orchardCommitments : Nat := 0
  candidateIronwoodNullifiers : HashSet := ∅
  ironwoodDelta : Int := 0
  ironwoodCommitments : Nat := 0
  /-- The checked reward context is fixed at preparation, before native work. -/
  totalSubsidy : Int := 0
  nextNsmValueBalance : Int := 0


@[inline] def Prepared.effective (prepared : Prepared) : Policy :=
  policy prepared.before.profile.consensus (prepared.before.height + 1) prepared.era

@[simp] theorem Prepared.history_required (prepared : Prepared) :
    prepared.effective.history.required = historyRequired prepared.before.profile.consensus (prepared.before.height + 1) := rfl

@[simp] theorem Prepared.history_reset (prepared : Prepared) :
    prepared.effective.history.reset = historyResets prepared.before.profile.consensus (prepared.before.height + 1) := rfl

@[simp] theorem Prepared.history_branch (prepared : Prepared) :
    prepared.effective.history.branch = branchId prepared.era := rfl

/-- Preparation's pure ordered state, shared by source relations and execution. -/
structure Fold where
  utxos : UtxoTable
  sproutNullifiers : HashSet
  saplingNullifiers : HashSet
  contextsRev : List (List Output)
  fees : Int
  sproutValueDelta : Int
  saplingValueDelta : Int
  transparentValueDelta : Int
  orchardNullifiers : HashSet := ∅
  orchardValueDelta : Int := 0
  ironwoodNullifiers : HashSet := ∅
  ironwoodValueDelta : Int := 0

/-- Receipt-derived data installed during finalization. -/
structure Completion where
  sigops : Nat
  sprout : TreeState
  sapling : TreeState
  trace : List AnchorTrace
  history : Option History
  recovered : List RecoveredOutput
  orchard : TreeState := emptyOrchardState.current
  orchardRecovered : List RecoveredOutput := []
  blockCommitment : Option Hash32 := none
  ironwood : TreeState := emptyOrchardState.current
  ironwoodRecovered : List RecoveredOutput := []

inductive WorkerResponse where
  | initialized (height : Nat) (blockHash : Hash32)
  | prepared (jobs : List Job)
  | accepted (height : Nat) (blockHash : Hash32)
  | rejected (stage : Stage) (reason : RejectReason)
  | unsupported (reason : Unsupported)
  | operational (reason : String)
  | snapshotBegin (state : State)
  | closed

inductive Worker where
  | cold
  | ready (state : State) (pending : Option Prepared)
  | closed

end Zcash.Validation.Historical
