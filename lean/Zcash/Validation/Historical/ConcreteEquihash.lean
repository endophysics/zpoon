module

public import Zcash.Header.Equihash
public import Zcash.Primitives.Sha256.Exec
public import Zcash.Validation.Historical.MixedBlockValidationExec

@[expose] public section

namespace Zcash.Validation.Historical.ConcreteEquihash

open Zcash.Primitives.Historical Zcash.Encoding.Fields
open Zcash.Primitives.Equihash (Profile)

inductive Refusal where
  | unsupportedProfile | association | invalidSolution | nativeDisagreement
  | header (error : Zcash.Header.Equihash.Refusal)
  | genesis (error : RejectReason)

def selected (profile : Zcash.Network.Historical.Profile) : Option Profile :=
  Profile.select profile.consensus.pow.equihashN profile.consensus.pow.equihashK

/-- The selected validation worker reserves exactly the required number of leaves. -/
def checkView (profile : Zcash.Network.Historical.Profile) (view : Zcash.Header.Wire.View) :
    Except Refusal Profile := do
  let some p := selected profile | throw .unsupportedProfile
  let valid ← (Zcash.Header.Equihash.verifyView p p.count view).mapError .header
  if valid then pure p else throw .invalidSolution

/-- The original preparation determines both header and deployment. The exact native header job
    stays mandatory; rejection solely from the native Equihash classifier is a disagreement
    if local reconstruction succeeds. Other receipt fields still go through normal finishing. -/
def checkCandidate (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) : Except Refusal Unit := do
  let job :: _ := scope.prepared.jobs | throw .association
  let receipt :: _ := receipts | throw .association
  unless job.kind = .header ∧ receipt.job = job do throw .association
  let _ ← checkView scope.prepared.before.profile scope.commitments.projection.view.header
  if !receipt.ok && receipt.code == .equihash then throw .nativeDisagreement

/-- Bind original genesis bytes to the accepted identity, including the complete header hash
    used by compact-target checking. The generator itself never hashes the solution framing. -/
def genesisBinding (raw : ByteArray) (view : Zcash.Header.Wire.View) (block : Block) : Prop :=
  raw.size = block.rawSize ∧
  MixedBlockProjection.fingerprintValue (Zcash.Primitives.Sha256.hash raw) = block.rawSha256 ∧
  MixedBlockProjection.headerIdentity Zcash.Primitives.Sha256.hash
    (BlockProjection.originalHeaderBytes view) = block.hash ∧
  view.parentHash = block.parentHash ∧ Zcash.Header.Wire.signedVersion view.rawVersion = block.version ∧
  view.time.toNat = block.time ∧ view.nBits.toNat = block.nBits ∧ view.merkleRoot = block.merkleRoot ∧
  view.commitment = block.commitment

instance (raw : ByteArray) (view : Zcash.Header.Wire.View) (block : Block) :
    Decidable (genesisBinding raw view block) := by unfold genesisBinding; infer_instance

/-- Check the original solution before the general genesis receipt gate collapses
    an unsupported profile, a foreign job or an Equihash disagreement into a
    generic rejection. Only the ordinary genesis initializer can produce a state. -/
def initializeRaw (profile : Zcash.Network.Historical.Profile) (raw : ByteArray) (block : Block)
    (receipt : Receipt) : Except Refusal State := do
  let (view, _) ← (Zcash.Header.Wire.decodePrefix ⟨raw, 0, raw.size⟩).mapError
    (fun e => .header (.framing e))
  unless receipt.job = genesisJob profile block ∧ genesisBinding raw view block do throw .association
  let _ ← checkView profile view
  if !receipt.ok && receipt.code == .equihash then throw .nativeDisagreement
  (initializeGenesis profile block receipt).mapError .genesis

end Zcash.Validation.Historical.ConcreteEquihash
