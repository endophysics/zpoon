module

public import Zcash.Runtime.NU8ServeProof
public import Zcash.Runtime.Historical.RawLocalOpeningSource
public import Zcash.Runtime.FeesProfile
import all Zcash.Runtime.NU8ServeProof
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8Prefix
import all Zcash.Runtime.Historical.RedJubjub.Gate
import all Zcash.Runtime.Historical.JoinSplitProofs
import all Zcash.Runtime.Historical.History
import all Zcash.Runtime.Historical.NoteTree
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8SourceOpening
open Lean Zcash.Runtime.Historical Zcash.Runtime.NU8Prefix NU8Capacity
open NU8Capacity.Selection (WorkerOpening)
open Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical
open Zcash.Upgrades.Historical
open Zcash.Network.Historical (Profile)
open BranchProbe.RawLocalOpening

/-- The selected typed profile is tied to the exact input bytes, including the
original JSON payload used for the replay report. These are document/field
bindings, not successful admission or startup. -/
structure ProfileDocument (bytes : ByteArray) (profile : Profile) (consensus : Json) : Prop where
  fields : ∃ (text : String) (json network : Json), String.fromUTF8? bytes = some text ∧
    Json.parse text = .ok json ∧ json.getObjVal? "network" = .ok network ∧
    json.getObjVal? "consensus" = .ok consensus ∧
    json.getObjValAs? String "profileId" = .ok profile.profileId ∧
    Protocol.decodeConsensus consensus = .ok profile.consensus ∧
    network.getObjValAs? Bool "zebraCompatible" = .ok profile.zebraCompatible
  digest : profile.profileSha256 = Protocol.hexOfBytes (Digest.sha bytes).val

private theorem ProfileDocument.decode {bytes profile consensus} (source : ProfileDocument bytes profile consensus) :
    profileDocument bytes = .ok (profile,consensus) := by
  obtain ⟨text,json,network,utf,parse,net,doc,id,decoded,compatible⟩ := source.fields
  simp [profileDocument,utf,parse,net,doc,id,decoded,compatible,bind,Except.bind,pure,Except.pure,← source.digest]

/-- Ordinary execution uses the original deployment. The explicit test
fixture overlay may change only the pinned unscheduled document's NU8
field; its new typed consensus remains associated with those patched bytes. -/
inductive ProfileSelection : Bool → Profile → Json → Profile → Json → Prop where
  | scheduled : ProfileSelection false p json p json
  | fixture {p json activations consensus}
      (pin : p.profileSha256 = FeesProfile.baseSha256)
      (unset : p.consensus.activations.nu8 = none)
      (field : json.getObjVal? "activations" = .ok activations)
      (typed : Protocol.decodeConsensus
        (json.setObjVal! "activations" (activations.setObjVal! "nu8" (toJson (600 : Nat)))) = .ok consensus) :
      ProfileSelection true p json {p with consensus := consensus}
        (json.setObjVal! "activations" (activations.setObjVal! "nu8" (toJson (600 : Nat))))

/-- Original deployment input, its independent modern applicability and a
historical cut with independently supported signature authority. The genesis
source supplies the exact canonical cache values; no preflight has run. -/
structure DeploymentSource (sdk : JoinSplitPlan.Ed25519Deployment) (profileBytes raw : ByteArray)
    (overlay : Bool) (cut : Option Nat) where
  original : Profile
  originalConsensus : Json
  deployment : Profile
  consensus : Json
  document : ProfileDocument profileBytes original originalConsensus
  selection : ProfileSelection overlay original originalConsensus deployment consensus
  activation : Nat
  scheduled : deployment.consensus.activations.nu8 = some activation
  enabled : Deployment.Admissible deployment activation
  within : Deployment.Within deployment activation
  historical : cut.getD (activation - 1) < activation
  era : Era
  eraAtCut : sourceEraAt deployment.consensus (cut.getD (activation - 1)) = some era
  sdkAtCut : SupportsEra sdk era
  genesis : Source sdk deployment raw

@[no_expose] def DeploymentSource.admission {sdk profileBytes raw overlay cut}
    (source : DeploymentSource sdk profileBytes raw overlay cut) : Admission :=
  ⟨source.consensus,source.deployment,cut.getD (source.activation-1)⟩

private theorem admitSelected {overlay p original deploy json activation cut}
    (selection : ProfileSelection overlay p original deploy json)
    (active : deploy.consensus.activations.nu8 = some activation)
    (enabled : Deployment.Admissible deploy activation) (within : Deployment.Within deploy activation)
    (historical : cut.getD (activation-1) < activation) :
    NU8Prefix.admit p original overlay cut = .ok ⟨json,deploy,cut.getD (activation-1)⟩ := by
  have selected := (Deployment.select_iff deploy activation activation).mpr ⟨enabled,within,Nat.le_refl _⟩
  cases selection with
  | scheduled =>
    simp [NU8Prefix.admit,active,selected,Nat.not_le_of_lt historical,bind,Except.bind,pure,Except.pure]
  | fixture pin unset field typed =>
    rename_i activations consensus
    change consensus.activations.nu8 = some activation at active
    simp only [pin] at selected
    simp [NU8Prefix.admit,pin,unset,field,typed,active,selected,historical,bind,Except.bind,pure,Except.pure,Except.mapError]

theorem DeploymentSource.admittedTyped {sdk profileBytes raw overlay cut}
    (source : DeploymentSource sdk profileBytes raw overlay cut) :
    admitReplayTyped profileBytes overlay cut = .ok source.admission := by
  simp only [admitReplayTyped,source.document.decode,Except.mapError,bind,Except.bind,DeploymentSource.admission]
  exact admitSelected source.selection source.scheduled source.enabled source.within source.historical

theorem DeploymentSource.admitted {sdk profileBytes raw overlay cut}
    (source : DeploymentSource sdk profileBytes raw overlay cut) :
    admitReplay profileBytes overlay cut = .ok source.admission := by
  simp [admitReplay,source.admittedTyped,Except.mapError]

theorem DeploymentSource.supported {sdk profileBytes raw overlay cut}
    (source : DeploymentSource sdk profileBytes raw overlay cut) :
    ∃ checked, checkLocalReplay (.local sdk) source.admission = .ok checked := by
  have atEra : eraAt source.admission.deployment.consensus source.admission.last = some source.era := by
    exact (eraAt_matches_source ..).trans source.eraAtCut
  have genesis : (ExecutionConfig.local sdk).checkProfile source.admission.deployment = .ok () :=
    source.genesis.checkProfile
  unfold checkLocalReplay
  split
  · rename_i error refused
    rw [genesis] at refused
    cases refused
  · split
    · rename_i absent
      rw [atEra] at absent
      cases absent
    · rename_i era found
      have same := Option.some.inj (atEra.symm.trans found)
      subst era
      have sprout : ConcreteSprout.checkProfile source.admission.deployment = true := source.genesis.caches.sprout
      have sapling : ConcretePedersen.checkProfile source.admission.deployment = true := source.genesis.caches.sapling
      have authority := (supportsEra_iff _ _).mpr source.sdkAtCut
      simp only [dite_eq_left authority,dite_eq_left sprout,dite_eq_left sapling]
      exact ⟨⟨⟨genesis,⟨source.era,atEra,authority⟩,sprout,sapling⟩⟩,trivial⟩

/-- Availability of only the original files and primitive allocations. None
of these effects return a decoded profile, key route, accepted genesis,
constructed provider, replay head or validator result. -/
structure OpeningHost (startup : ExecutionConfig.Startup) (profileBytes raw : ByteArray) (live : World → Prop) where
  profile : Service live (IO.FS.readBinFile startup.profile) profileBytes
  rawFile : Service live (IO.FS.withFile startup.raw .read fun file =>
    file.read (USize.ofNat (Zcash.Types.maxBlockBytes + 1))) raw
  allocate : ∀ {α : Type} (value : α) s, live s → At (IO.mkRef value : IO (IO.Ref α)) s (fun _ t => live t)

abbrev localOptions (startup : ExecutionConfig.Startup) (check : NU8Acceptance.ActionCheck)
    (workers : Option Nat) (frames : Nat) (batch : Option NU8BatchOwner.Options) (overlay : Bool) :=
  NU8Acceptance.localWorkerOptions startup check workers frames batch overlay

variable {sdk : JoinSplitPlan.Ed25519Deployment} {startup : ExecutionConfig.Startup}
  {profileBytes raw : ByteArray} {overlay : Bool} {cut : Option Nat} {live : World → Prop}
  {check : NU8Acceptance.ActionCheck} {workers : Option Nat} {frames : Nat} {batch : Option NU8BatchOwner.Options}

attribute [local irreducible] Zcash.Primitives.Groth16.selectedSproutKey Zcash.Primitives.Groth16.selectedKey
  Zcash.Primitives.PHGR.selectedKey

private theorem io_pure_at (value : α) (s : World) : (pure value : IO α) s = .ok value s := rfl

private theorem ofExcept_at {decode : Except ε α} {value : α} {s : World}
    (known : decode = .ok value) (message : ε → String) :
    IO.ofExcept (decode.mapError message) s = .ok value s := by
  cases known
  rfl

private theorem saplingKeys_at (keys : KeySource) (s : World) :
    Zcash.Runtime.Historical.RedJubjub.selectedKeys s = .ok keys.sapling s := by
  delta Zcash.Runtime.Historical.RedJubjub.selectedKeys
  refine bind_run (ofExcept_at keys.spend_eq _) ?_
  refine bind_run (ofExcept_at keys.output_eq _) ?_
  exact io_pure_at _ _

private theorem loadDecoded_at [Repr ε] {decode : Except ε κ} {key : κ}
    (known : decode = .ok key) (label : String) (make : κ → α) (s : World) :
    JoinSplitProofs.loadDecoded label decode make s = .ok (make key) s := by
  cases known
  rfl

private theorem initGroth (keys : KeySource) (execution : startup.config = .local sdk) (s : World) :
    JoinSplitProofs.initializeRoute (localOptions startup check workers frames batch overlay).authorization.sproutGroth16
      s = .ok (.standalone keys.groth16) s := by
  have mode : (localOptions startup check workers frames batch overlay).authorization.sproutGroth16 = .standalone := by
    change startup.config.authorization.sproutGroth16 = _
    rw [execution]
    rfl
  exact (congrArg (fun mode => JoinSplitProofs.initializeRoute mode s) mode).trans
    (loadDecoded_at keys.groth16_eq "sprout-groth16-key" JoinSplitPlan.Groth16Route.standalone s)

private theorem initSapling (keys : KeySource) (execution : startup.config = .local sdk) (s : World) :
    (localOptions startup check workers frames batch overlay).authorization.saplingKeys s =
      .ok (some keys.sapling) s := by
  have mode : (localOptions startup check workers frames batch overlay).authorization.sapling = .fullLocal := by
    change startup.config.authorization.sapling = _
    rw [execution]
    rfl
  have mapped {act : IO SaplingGroth16.Keys} {keys : SaplingGroth16.Keys} (read : act s = .ok keys s) :
      (some <$> act : IO (Option SaplingGroth16.Keys)) s = .ok (some keys) s := by
    change EST.bind act (fun x => EST.pure (some x)) s = _
    simp only [EST.bind,read,EST.pure]
  have chosen : ((SaplingMode.fullLocal == SaplingMode.fullLocal) = true) := rfl
  simpa only [NU8Acceptance.AuthorizationOptions.saplingKeys,mode,chosen,↓reduceIte] using
    mapped (saplingKeys_at keys s)

private theorem initPhgr (keys : KeySource) (execution : startup.config = .local sdk) (s : World) :
    JoinSplitProofs.initializePhgrRoute startup.config.authorization.sproutPhgr s =
      .ok (.standalone keys.phgr) s := by
  have mode : startup.config.authorization.sproutPhgr = .standalone := by rw [execution]; rfl
  exact (congrArg (fun mode => JoinSplitProofs.initializePhgrRoute mode s) mode).trans
    (loadDecoded_at keys.phgr_eq "sprout-phgr-key" JoinSplitPlan.PhgrRoute.standalone s)

private theorem allocateProviders (keys : KeySource) (host : OpeningHost startup profileBytes raw live) {monitor s config}
    (initial : live s) : At
      (allocateLocalReplayProviders monitor keys.sapling (.standalone keys.groth16) (.standalone keys.phgr) config)
      s (fun _ t => live t) := by
  unfold allocateLocalReplayProviders History.Backend.create NoteTree.Backend.createLocal
  simp only [NU8AttemptCapacity.io_bind_assoc,NU8AttemptCapacity.io_pure_bind]
  repeat' (first | exact At.pure (by assumption) | (apply (host.allocate _ _ (by assumption)).bind; intro _ _ _))

/-- The actual typed `--local` opening. Pinned artifact encodings prove the
three pure key initializers; the byte/deployment relation proves admission and
the historical cut checks. Only the original file reads and reference creation
are delegated to the host. -/
@[no_expose] def workerOpening
    (source : DeploymentSource sdk profileBytes raw overlay cut) (keys : KeySource)
    (execution : startup.config = .local sdk) (host : OpeningHost startup profileBytes raw live) :
    WorkerOpening (localOptions startup check workers frames batch overlay) startup profileBytes raw cut live where
  keys := keys.sapling
  sprout := .standalone keys.groth16
  phgr := .standalone keys.phgr
  admission := source.admission
  selected := rfl
  grothKeys := fun s live => ⟨_,s,initGroth keys execution s,rfl,live⟩
  saplingKeys := fun s live => ⟨_,s,initSapling keys execution s,rfl,live⟩
  phgrKeys := fun s live => ⟨_,s,initPhgr keys execution s,rfl,live⟩
  profile := host.profile
  admitted := source.admitted
  supported := execution.symm ▸ source.supported
  genesis := source.genesis.genesis
  rawFile := host.rawFile
  allocate := fun _ _ initial => allocateProviders keys host initial

/-- The exact typed deployment, report document, genesis and cut of this
startup. The values come from the original profile admission, not from a
second parse or an unrelated initialized state. -/
theorem workerOpening.coordinates
    (source : DeploymentSource sdk profileBytes raw overlay cut) (keys : KeySource)
    (execution : startup.config = .local sdk) (host : OpeningHost startup profileBytes raw live)
    {setup : ReplaySetup}
    (established : (workerOpening (check := check) (workers := workers) (frames := frames) (batch := batch)
      source keys execution host).Established setup) :
    setup.deployment = source.deployment ∧ setup.consensus = source.consensus ∧ setup.last = source.admission.last ∧
      setup.initial.profile = source.deployment ∧ setup.initial.height = 0 ∧
      LocalHeader.GenesisSource source.deployment raw setup.initial := by
  let genesis := established.2.2.1
  obtain ⟨a,admitted,actual,document,last⟩ := genesis.admission
  cases Except.ok.inj (admitted.symm.trans source.admitted)
  obtain ⟨height,profile⟩ := genesis.coordinates
  change setup.deployment = source.deployment at actual
  exact ⟨actual,document,last,profile.trans actual,height,actual ▸ genesis.genesis⟩

/-- The profile facts obtained from the one real returned provider value.
No protected source association can be exchanged for a provider setting. -/
structure ProviderProfile (p : BranchProbe.Providers) (sdk : JoinSplitPlan.Ed25519Deployment)
    (keys : KeySource) : Prop where
  execution : p.execution = some (.local sdk)
  localHash : p.localHash = true
  script : p.script = ScriptLocal.combined
  challenge : p.scriptChallenge = none
  state : p.state = (ExecutionConfig.local sdk).authorization.state
  signatures : p.joinSplitSignatures = some (.standalone sdk)
  sapling : p.localSapling = some keys.sapling
  phgr : p.sproutPhgr = .standalone keys.phgr
  groth : p.sproutGroth16 = .standalone keys.groth16

/-- Read back the fixed provider choices by inverting the original startup
return in `Established`. This proves identity of the reached provider's keys,
configuration and authority, not mere existence of compatible choices. -/
theorem workerOpening.providers
    (source : DeploymentSource sdk profileBytes raw overlay cut) (keys : KeySource)
    (execution : startup.config = .local sdk) (host : OpeningHost startup profileBytes raw live)
    {setup : ReplaySetup}
    (established : (workerOpening (check := check) (workers := workers) (frames := frames) (batch := batch)
      source keys execution host).Established setup) : ProviderProfile setup.providers sdk keys := by
  obtain ⟨_,_,_,paths,monitor,s,t,_,ran⟩ := established
  unfold NU8Acceptance.prepareWorkerReplay NU8Acceptance.prepareSelectedReplay at ran
  change (do
    let opening ← openLocalReplay startup.profile startup.raw overlay cut startup.config
    let groth ← JoinSplitProofs.initializeRoute (localOptions startup check workers frames batch overlay).authorization.sproutGroth16
    let some sapling ← (localOptions startup check workers frames batch overlay).authorization.saplingKeys
      | throw (IO.userError "local Sapling authorization unavailable")
    let phgr ← JoinSplitProofs.initializePhgrRoute startup.config.authorization.sproutPhgr
    prepareLocalReplay opening monitor sapling groth phgr : IO ReplaySetup) s = .ok setup t at ran
  obtain ⟨opening,u,_,tail⟩ := returned_bind ran
  obtain ⟨groth,v,allocatedGroth,tail⟩ := returned_bind tail
  obtain ⟨route,world⟩ := EST.Out.ok.inj (allocatedGroth.symm.trans (initGroth keys execution u))
  subst groth v
  obtain ⟨sapling,w,allocatedSapling,tail⟩ := returned_bind tail
  obtain ⟨route,world⟩ := EST.Out.ok.inj (allocatedSapling.symm.trans (initSapling keys execution u))
  subst sapling w
  obtain ⟨phgr,z,allocatedPhgr,tail⟩ := returned_bind tail
  obtain ⟨route,world⟩ := EST.Out.ok.inj (allocatedPhgr.symm.trans (initPhgr keys execution u))
  subst phgr z
  unfold prepareLocalReplay at tail
  obtain ⟨providers,_,allocated,result⟩ := returned_bind tail
  obtain ⟨rfl,_⟩ := EST.Out.ok.inj result
  unfold allocateLocalReplayProviders at allocated
  obtain ⟨_,_,_,allocated⟩ := returned_bind allocated
  obtain ⟨_,_,_,allocated⟩ := returned_bind allocated
  obtain ⟨_,_,_,allocated⟩ := returned_bind allocated
  obtain ⟨_,_,_,allocated⟩ := returned_bind allocated
  obtain ⟨rfl,_⟩ := EST.Out.ok.inj allocated
  refine ⟨congrArg some execution,rfl,rfl,rfl,congrArg (fun c => c.authorization.state) execution,?_,rfl,rfl,rfl⟩
  change some startup.config.signatureMode = some (.standalone sdk)
  rw [execution]
  rfl

end Zcash.Runtime.NU8SourceOpening
