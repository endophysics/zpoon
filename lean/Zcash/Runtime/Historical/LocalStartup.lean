module

public import Zcash.Runtime.Historical.BranchState
public import Zcash.Validation.Historical.LocalHeaderGenesisProofs
public import Zcash.Runtime.Historical.RedJubjub.Gate

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch Zcash.Validation.Historical

/-- The selected local producers are fixed before keys or handles are
allocated. Hybrid proof receipts are supplied over the existing actor wire,
not by opening a proof process. -/
def createProviders
    (check : Zcash.Primitives.Ironwood.Input → Zcash.Validation.Historical.Ironwood.LocalAuthorization.Verdict)
    (config : ExecutionConfig) : IO Providers := do
  let auth := config.authorization
  let keys ← Zcash.Runtime.Historical.RedJubjub.selectedKeys
  let groth16 ← JoinSplitProofs.initializeRoute auth.sproutGroth16
  let phgr ← JoinSplitProofs.initializePhgrRoute auth.sproutPhgr
  return {
    sha := "", blake := "", localHash := config.hashMode == .local
    history := ← History.Backend.create "", note := ← NoteTree.Backend.create ""
    sapling := ← NoteTree.Backend.createSapling "", sequence := ← IO.mkRef 0
    script := ScriptLocal.combined, state := auth.state, localSprout := true
    joinSplitSignatures := some config.signatureMode, localSapling := some keys
    actionMode := auth.action, checkAction := check, sproutGroth16 := groth16, sproutPhgr := phgr
    config := some config }

inductive LocalStartupError where
  | configuration (error : ExecutionConfig.Error)
  | genesis (error : LocalHeader.Error)
  | sproutProfile
  | saplingProfile

def LocalStartupError.message : LocalStartupError → String
  | .configuration error => "configuration: " ++ error.message
  | .genesis error => "local genesis: " ++ code (.finish error.toHistorical)
  | .sproutProfile => "initialize: sprout-empty-tree"
  | .saplingProfile => "initialize: sapling-empty-tree"

/-- Validate the configured genesis and the actual local tree openings before
loading any proving-system parameters or allocating the worker's handles. -/
def initializeLocal (config : ExecutionConfig) (profile : Zcash.Network.Historical.Profile) (raw : ByteArray) :
    Except LocalStartupError State := do
  (config.checkProfile profile).mapError .configuration
  let initial ← (LocalHeader.initializeGenesis profile raw).mapError .genesis
  unless ConcreteSprout.checkProfile profile do throw .sproutProfile
  unless ConcretePedersen.checkProfile profile do throw .saplingProfile
  return initial

theorem initializeLocal_source {config profile raw state}
    (started : initializeLocal config profile raw = .ok state) :
    config.checkProfile profile = .ok () ∧ LocalHeader.GenesisSource profile raw state := by
  cases cfg : config.checkProfile profile with
  | error e => simp [initializeLocal, cfg, Except.mapError, bind, Except.bind] at started
  | ok result =>
    cases result
    cases rawResult : LocalHeader.initializeGenesis profile raw with
    | error e => simp [initializeLocal, cfg, rawResult, Except.mapError, bind, Except.bind] at started
    | ok initial =>
      cases hs : ConcreteSprout.checkProfile profile <;> cases hp : ConcretePedersen.checkProfile profile <;>
        simp [initializeLocal, cfg, rawResult, hs, hp, Except.mapError, bind, Except.bind, pure, Except.pure] at started
      subst state
      exact ⟨rfl, LocalHeader.initializeGenesis_sound rawResult⟩

/-- Start the actual retained worker with an original genesis and the same
source-bound deployment used on subsequent preparation and replacement. -/
def startLocal
    (check : Zcash.Primitives.Ironwood.Input → Zcash.Validation.Historical.Ironwood.LocalAuthorization.Verdict)
    (config : ExecutionConfig) (profile : Zcash.Network.Historical.Profile) (raw : ByteArray) :
    IO (Except LocalStartupError (Providers × Controller)) := do
  match initializeLocal config profile raw with
  | .error error => return .error error
  | .ok initial =>
    let providers ← createProviders check config
    return .ok (providers, ⟨⟨initial, []⟩, 0⟩)

end Zcash.Runtime.Historical.BranchProbe
