module

public import Zcash.Validation.Historical.JoinSplitPlan.Inputs
public import Zcash.Validation.Historical.SproutSource
public import Zcash.Validation.Historical.Exec
public import Zcash.Transaction.SignatureDigest.Sprout.Exec
public import Zcash.Transaction.SignatureDigest.V4.Batches
public import Zcash.Primitives.Sha256.Batch.Exec
public import Zcash.Primitives.Groth16.Errors
public import Zcash.Primitives.PHGR.Errors

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Encoding.Fields (Span)
open Zcash.Pools.Sprout (ProofRevision)
open Zcash.Primitives.Historical (Job JobKind Receipt SproutProofCall SproutSignatureCall)
open Zcash.Transaction
open Zcash.Transaction.JoinSplitAuthorization (AuthorizationView AuthorizationValue)
open Zcash.Transaction.SignatureDigest (Context)
open Zcash.Upgrades.Historical (Era branchId)
open Zcash.Types (Hash32)

abbrev Sha := Zcash.Primitives.Sha256.Interpretation
abbrev Blake := Zcash.Primitives.Blake2b256.Interpretation
abbrev HDigest := Zcash.Primitives.Blake2b256.Digest

namespace Description

def proofSpan : SproutSource.Description → Span
  | .phgr v => v.proofSpan
  | .groth16 v => v.proofSpan

def revision : SproutSource.Description → ProofRevision
  | .phgr _ => .phgr
  | .groth16 _ => .groth16

end Description

/-- The selected wire format, distinct from the contextual signature revision
and digest's branch. No raw-version threshold selects a proof. -/
inductive TransactionView where
  | effectiveV2 (view : EffectiveV2.View)
  | v3 (view : V3.View)
  | v4 (view : V4.View)

namespace TransactionView

def select : Supported.View → Option TransactionView
  | .legacy (.effectiveV2 view) => some (.effectiveV2 view)
  | .v3 view => some (.v3 view)
  | .v4 view => some (.v4 view)
  | .legacy (.v1 _) | .v5 _ | .v6 _ => none

def supported : TransactionView → Supported.View
  | .effectiveV2 view => .legacy (.effectiveV2 view)
  | .v3 view => .v3 view
  | .v4 view => .v4 view

def format : TransactionView → Nat
  | .effectiveV2 _ => 2
  | .v3 _ => 3
  | .v4 _ => 4

def descriptions : TransactionView → List SproutSource.Description
  | .effectiveV2 view => view.joinSplits.map .phgr
  | .v3 view => view.joinSplits.map .phgr
  | .v4 view => view.joinSplits.map .groth16

def isEmpty : TransactionView → Bool
  | .effectiveV2 view => view.joinSplits.isEmpty
  | .v3 view => view.joinSplits.isEmpty
  | .v4 view => view.joinSplits.isEmpty

def authorization : TransactionView → Option AuthorizationView
  | .effectiveV2 view => view.authorization
  | .v3 view => view.authorization
  | .v4 view => view.authorization

def bytes (view : TransactionView) : ByteArray :=
  view.supported.cursor.bytes

def span (view : TransactionView) : Span :=
  ⟨view.supported.cursor.position, view.supported.next.position⟩

end TransactionView

def signatureRevision : Era → SignatureRevision
  | .sprout | .overwinter | .sapling | .blossom | .heartwood => .preCanopy
  | .canopy | .nu5 | .nu6 | .nu6_1 | .nu6_2 | .nu6_3 | .nu7 | .unsupportedNu7 => .canopy

def SignatureRevision.label : SignatureRevision → String
  | .preCanopy => "pre-canopy"
  | .canopy => "canopy"

def proofLabel : ProofRevision → String
  | .phgr => "phgr"
  | .groth16 => "groth16"

def proofKind : ProofRevision → JobKind
  | .phgr => .phgr
  | .groth16 => .sproutGroth16

/-- One transaction scope; the authorization tail is shared by all its proofs. -/
structure Target where
  txIndex : Nat
  view : TransactionView
  authorization : AuthorizationView

inductive LocalGroth16Error where
  | profile
  | keyIdentity
  | hSig
  | verifier (error : Zcash.Primitives.Groth16.CheckError)
  deriving Repr, DecidableEq

inductive LocalPhgrError where
  | profile
  | keyIdentity
  | hSig
  | verifier (error : Zcash.Primitives.PHGR.CheckError)
  deriving Repr, DecidableEq

/-- The selected proof itself, not the authority or schedule that supplies it, failed. -/
def LocalGroth16Error.isInvalidProof : LocalGroth16Error → Bool
  | .verifier (.proof _) | .verifier .equation => true
  | _ => false

def LocalPhgrError.isInvalidProof : LocalPhgrError → Bool
  | .verifier (.proof _) | .verifier .commitmentA | .verifier .commitmentB
  | .verifier .commitmentC | .verifier .divisibility | .verifier .consistency => true
  | _ => false

inductive Error where
  | source (txIndex : Nat)
  | signatureDigest (txIndex : Nat)
  | shaBatch (error : Zcash.Primitives.Sha256.Batch.Error)
  | hashBatch (error : Zcash.Primitives.Blake2b256.Batch.Error)
  | receipt
  | signature (txIndex : Nat)
  | localSignatureUnsupported (txIndex : Nat)
  | localSignatureDisagreement (txIndex : Nat) (adapter : String) (input : SignatureInput)
  | localSignatureInvalid (txIndex : Nat) (adapter : String) (input : SignatureInput)
  | localGroth16Invalid (txIndex joinSplitIndex : Nat) (reason : LocalGroth16Error)
  | localGroth16Disagreement (txIndex joinSplitIndex : Nat)
  | localPhgrInvalid (txIndex joinSplitIndex : Nat) (reason : LocalPhgrError)
  | localPhgrDisagreement (txIndex joinSplitIndex : Nat)
  | proof (txIndex joinSplitIndex : Nat)
  deriving DecidableEq, Repr

def targetsFrom : Nat → List Supported.View → Except Error (List Target)
  | _, [] => .ok []
  | index, head :: tail =>
    match TransactionView.select head with
    | none => targetsFrom (index + 1) tail
    | some view =>
      if view.isEmpty then targetsFrom (index + 1) tail else
      match view.authorization with
      | none => .error (.source index)
      | some auth => (targetsFrom (index + 1) tail).map (fun rest => ⟨index, view, auth⟩ :: rest)

def targets (projection : MixedBlockProjection.Projection) : Except Error (List Target) :=
  targetsFrom 0 projection.view.transactions

def signingContext (era : Era) : Context :=
  ⟨UInt32.ofNat (branchId era), 1, .noTransparentInput⟩

/-- A raw SHA256d preimage or the existing ZIP 143/243 component schedule. -/
inductive SigningSchedule where
  | sha256d (preimage : ByteArray)
  | personalized (schedule : SignatureDigest.Plan)

def signingSchedule (era : Era) (target : Target) : Except Error SigningSchedule :=
  let error := Error.signatureDigest target.txIndex
  let context := signingContext era
  match target.view with
  | .effectiveV2 view => ((SignatureDigest.Sprout.preimage (.effectiveV2 view) context).map
      SigningSchedule.sha256d).mapError (fun _ => error)
  | .v3 view => ((SignatureDigest.V3.plan view context).map SigningSchedule.personalized).mapError (fun _ => error)
  | .v4 view => ((SignatureDigest.V4.plan view context).map SigningSchedule.personalized).mapError (fun _ => error)

def SigningSchedule.evaluate (sha : Sha) (blake : Blake) (index : Nat) :
    SigningSchedule → Except Error ByteArray
  | .sha256d bytes => .ok (sha (sha bytes).val).val
  | .personalized schedule =>
    let digests := schedule.componentMessages.map fun (_, person, bytes) => blake person bytes
    match schedule.finalMessage digests with
    | none => .error (.signatureDigest index)
    | some bytes => .ok (blake schedule.finalPerson bytes).val

def signingMessage (sha : Sha) (blake : Blake) (era : Era) (target : Target) :
    Except Error ByteArray :=
  (signingSchedule era target).bind (SigningSchedule.evaluate sha blake target.txIndex)

structure AuthorizationCall where
  job : Job
  transaction : Span
  authorization : AuthorizationView
  format : Nat
  branchId : Nat
  input : SignatureInput

structure ProofCall where
  job : Job
  site : SproutSource.Occurrence
  proofSpan : Span
  format : Nat
  branchId : Nat
  hSigMessage : ByteArray
  hSig : HDigest
  publicBytes : ByteArray
  input : ProofInput

structure TransactionCalls where
  authorization : AuthorizationCall
  proofs : List ProofCall

abbrev Inventory := List TransactionCalls

def makeJob (prepared : Prepared) (kind : JobKind) (txIndex joinSplitIndex : Nat) : Job :=
  baseJob prepared.before prepared.block kind txIndex joinSplitIndex [] .empty .empty [] none

def makeAuthorization (prepared : Prepared) (target : Target) (auth : AuthorizationValue)
    (message : ByteArray) : AuthorizationCall :=
  ⟨makeJob prepared .joinSplitSignature target.txIndex 0, target.view.span, target.authorization,
    target.view.format, branchId prepared.era,
    ⟨signatureRevision prepared.era, auth.publicKey, auth.signature, message⟩⟩

def logicalInputs (description : SproutSource.Description) (digest : HDigest) : PublicInputs :=
  let s := description.scalars
  { anchor := s.anchor
    nullifier0 := s.nullifiers.1
    nullifier1 := s.nullifiers.2
    commitment0 := s.commitments.1
    commitment1 := s.commitments.2
    vpubOld := s.vpubOld
    vpubNew := s.vpubNew
    hSig := Hash32.ofWireBytes32 digest.val digest.property
    mac0 := s.macs.1
    mac1 := s.macs.2 }

def messageFor (key : ByteArray) (description : SproutSource.Description) : ByteArray :=
  let s := description.scalars
  hSigMessage s.randomSeed s.nullifiers.1 s.nullifiers.2 key

def makeProof (prepared : Prepared) (target : Target) (index : Nat)
    (description : SproutSource.Description) (message : ByteArray) (digest : HDigest) : ProofCall :=
  let revision := Description.revision description
  let span := Description.proofSpan description
  let inputs := logicalInputs description digest
  let bytes := inputs.packingBytes
  { job := makeJob prepared (proofKind revision) target.txIndex index
    site := ⟨target.txIndex, index, description⟩
    proofSpan := span
    format := target.view.format
    branchId := branchId prepared.era
    hSigMessage := message
    hSig := digest
    publicBytes := bytes
    input := ⟨revision, keySha256 revision, span.extract target.view.bytes, inputs, pack revision bytes⟩ }

/-- Fail-fast ordered traversal. Both computation routes use the same source
selection, proof construction and consumer, not two parsers. -/
def collectM [Monad m] (f : α → m (Except Error β)) : List α → m (Except Error (List β))
  | [] => pure (.ok [])
  | head :: tail => do
    match ← f head with
    | .error e => return .error e
    | .ok value => return (← collectM f tail).map (value :: ·)

def buildTransactionM [Monad m] (prepared : Prepared)
    (signing : Target → m (Except Error ByteArray))
    (hSig : Nat → Nat → ByteArray → m (Except Error HDigest))
    (target : Target) : m (Except Error TransactionCalls) := do
  let auth := target.authorization.materialize target.view.bytes
  match ← signing target with
  | .error e => return .error e
  | .ok message =>
    let proofResults ← collectM (fun (description, index) => do
      let input := messageFor auth.publicKey description
      let digest ← hSig target.txIndex index input
      return digest.map (makeProof prepared target index description input)) target.view.descriptions.zipIdx
    return proofResults.map (fun proofs => ⟨makeAuthorization prepared target auth message, proofs⟩)

def buildM [Monad m] (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (signing : Target → m (Except Error ByteArray))
    (hSig : Nat → Nat → ByteArray → m (Except Error HDigest)) : m (Except Error Inventory) :=
  match targets projection with
  | .error e => pure (.error e)
  | .ok scope => collectM (buildTransactionM prepared signing hSig) scope

def plan (sha : Sha) (blake : Blake) (prepared : Prepared) (projection : MixedBlockProjection.Projection) :
    Except Error Inventory :=
  buildM (m := Id) prepared projection (signingMessage sha blake prepared.era)
    (fun _ _ input => .ok (blake hSigPersonalization input))

def AuthorizationCall.observation (call : AuthorizationCall) : SproutSignatureCall :=
  ⟨call.format, call.branchId, call.input.revision.label,
    call.input.key, call.input.signature, call.input.message⟩

def ProofCall.observation (call : ProofCall) : SproutProofCall :=
  { format := call.format
    branchId := call.branchId
    revision := proofLabel call.input.revision
    keySha256 := call.input.keySha256
    proof := call.input.proof
    hSig := call.hSig.val
    hSigPersonalization := hSigPersonalization.val
    hSigMessage := call.hSigMessage
    publicBytes := call.publicBytes
    inputs := call.input.packed }

inductive Call where
  | signature (call : AuthorizationCall)
  | proof (call : ProofCall)

def Inventory.calls (inventory : Inventory) : List Call :=
  inventory.flatMap fun tx => .signature tx.authorization :: tx.proofs.map .proof

def receiptSelected (receipt : Receipt) : Bool :=
  match receipt.job.kind with
  | .joinSplitSignature | .phgr | .sproutGroth16 => true
  | _ => receipt.sproutSignature.isSome || receipt.sproutProof.isSome

def Call.matches (call : Call) (receipt : Receipt) : Prop :=
  receipt.ok = true ∧ receipt.code = .ok ∧
  match call with
  | .signature auth => receipt.job = auth.job ∧ receipt.sproutSignature = some auth.observation ∧
      receipt.sproutProof = none
  | .proof row => receipt.job = row.job ∧ receipt.sproutProof = some row.observation ∧
      receipt.sproutSignature = none

instance (call : Call) (receipt : Receipt) : Decidable (call.matches receipt) := by
  cases call <;> unfold Call.matches <;> infer_instance

def Call.mismatch : Call → Error
  | .signature auth => .signature auth.job.txIndex
  | .proof row => .proof row.job.txIndex row.job.joinSplitIndex

def compareCalls : List Call → List Receipt → Except Error Unit
  | [], [] => .ok ()
  | call :: calls, receipt :: receipts =>
    if call.matches receipt then compareCalls calls receipts else .error call.mismatch
  | _, _ => .error .receipt

/-- The mixed finisher still checks the exact full receipt schedule. This
comparison additionally insists that its Sprout subsequence has just the
original selected calls and no payloads smuggled in through another job. -/
def compare (inventory : Inventory) (receipts : List Receipt) : Except Error Inventory := do
  compareCalls inventory.calls (receipts.filter receiptSelected)
  pure inventory

def check (sha : Sha) (blake : Blake) (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (receipts : List Receipt) : Except Error Inventory :=
  (plan sha blake prepared projection).bind (compare · receipts)

end Zcash.Validation.Historical.JoinSplitPlan
