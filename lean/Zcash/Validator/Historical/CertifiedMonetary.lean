import Zcash.Validator.Historical.MonetaryPublication
import Zcash.Pools.Orchard.Statement.Ironwood.Poseidon

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Monetary
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open WorkerReplay WorkerPublication WorkerAttempt WorkerAuthorization
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Orchard
open Zcash.Pools.Orchard.Statement (Primitives decodeBase)
open Zcash.Pools.Sapling.Statement (SpendMeaning)
open Zcash.Network.Historical
open UtxoProvenance ShieldedInventory

local notation "Concrete" => WorkerLocalExecution.interpretations
local notation "CertifiedCircuit" => JoinSplitPlan.CertifiedCircuit

/-- An inherited cut with the selected Action operations by construction.
The fallback is used only outside the supported call profiles. -/
structure ConcreteMonetaryBoundary (fallback : Primitives) where
  base : Path
  notes : List Note
  witnesses : Occurrence → InitialWitness
  subsequent : Occurrence → InitialWitness
  initialSprout : SproutInventory
  cutOpenings : SproutInventory.CutOpenings
  certified : CertifiedCut Concrete (Nullifier.primitives fallback) base notes witnesses
  secure : MonetaryEraFrom base.state.profile.consensus (base.state.height + 1)

abbrev ConcreteMonetaryBoundary.toMonetaryBoundary {fallback} (cut : ConcreteMonetaryBoundary fallback) :
    MonetaryBoundary :=
  ⟨cut.base, Nullifier.primitives fallback, cut.notes, cut.witnesses, cut.subsequent,
    cut.initialSprout, cut.cutOpenings, cut.certified, cut.secure⟩

/-- Initial coverage, private authority and collision/binding exclusions
for the already selected openings. Canonical tree compatibility is not a
security assumption. -/
structure ConcreteOpeningOrigins {fallback : Primitives} (cut : ConcreteMonetaryBoundary fallback)
    (parent : Path) (current : Inventory)
    (inventory : CreatorInventory Concrete (Nullifier.primitives fallback) cut.base cut.notes cut.witnesses
      cut.toMonetaryBoundary.authority parent current)
    {e : Edge} (family : BlockOpenings e Pallas.group (Nullifier.primitives fallback) (Concrete).blake) : Prop where
  saplingPath : ∀ {s i w k anchor}, SaplingSpendSource family.sapling s i w → w.value ≠ 0 →
    (SaplingHistory.anchorValues parent.state.profile (occurrences parent))[k]? = some anchor →
    Zcash.Pools.Sapling.Statement.decodeBase anchor = some i.anchor →
    ¬ SaplingPathCollision ((occurrences parent).take k) w
  actionPath : ∀ {pool s r i w k anchor}, ActionSpendSource family.actions pool s r i w → w.oldValue ≠ 0 →
    Lifecycle.AnchorPolicy parent pool anchor k → decodeBase anchor = some i.anchor →
    ¬ Lifecycle.OriginFailure Concrete (Nullifier.primitives fallback) parent pool k w
  saplingBoundary : ∀ {s i w k site}, SaplingSpendSource family.sapling s i w → w.value ≠ 0 →
    SaplingOutputAt (Concrete).sha (Concrete).blake ((occurrences parent).take k) w.path.position.toNat w.oldCommitment.u site →
    site.blockIndex < cut.base.records.length → CutPositionCovered cut.notes .sapling w.path.position.toNat
  actionBoundary : ∀ {pool s r i w k creator}, ActionSpendSource family.actions pool s r i w → w.oldValue ≠ 0 →
    Lifecycle.Located Concrete parent pool k w creator → creator.blockIndex < cut.base.records.length →
    CutPositionCovered cut.notes (actionPool pool) w.path.position.toNat
  saplingBinding : ∀ {s i w n o}, SaplingSpendSource family.sapling s i w → w.value ≠ 0 →
    (SelectedSaplingOutput inventory n o ∨ ∃ oi canonical, n ∈ cut.notes ∧
      cut.toMonetaryBoundary.authority n.occurrence = .sapling o oi canonical ∧
      InitialOpening (Nullifier.primitives fallback) n (.sapling o oi canonical)) →
    SaplingCreatorAtAnchor parent i n → w.path.position.toNat = n.occurrence.position →
    (SaplingOpening.outputCommitment o).u = w.oldCommitment.u →
    ¬ SaplingOpening.ExtractionAmbiguity o w ∧ ¬ SaplingOpening.BindingFailure o w
  saplingKey : ∀ {s i w n o oi canonical}, SaplingSpendSource family.sapling s i w → w.value ≠ 0 →
    ((∃ selected, SelectedSaplingOutput inventory n selected ∧ SaplingAuthorityMatches selected o) ∨ n ∈ cut.notes) →
    SaplingCreatorAtAnchor parent i n →
    cut.toMonetaryBoundary.authority n.occurrence = .sapling o oi canonical →
    SpendMeaning Zcash.Pools.Sapling.Statement.Coordinates.group Zcash.Pools.Sapling.Statement.Concrete.primitives oi canonical →
    SaplingOpening.Agrees o w → SaplingOpening.Agrees o canonical →
    w.path.position.toNat = n.occurrence.position → canonical.path.position.toNat = n.occurrence.position →
    SaplingNullifier.KeyConsistent w canonical
  saplingAuthority : ∀ {s i w n o}, SaplingSpendSource family.sapling s i w → w.value ≠ 0 →
    SelectedSaplingOutput inventory n o → SaplingCreatorAtAnchor parent i n → w.path.position.toNat = n.occurrence.position →
    SaplingOpening.Agrees o w → ∃ registered oi canonical,
      cut.toMonetaryBoundary.authority n.occurrence = .sapling registered oi canonical ∧
      SaplingAuthorityMatches o registered ∧
      SpendMeaning Zcash.Pools.Sapling.Statement.Coordinates.group Zcash.Pools.Sapling.Statement.Concrete.primitives oi canonical ∧
      SaplingOpening.Agrees registered canonical ∧ canonical.path.position.toNat = n.occurrence.position
  actionBinding : ∀ {pool s r i w n use aux}, ActionSpendSource family.actions pool s r i w → w.oldValue ≠ 0 →
    SelectedActionOutput inventory n use aux → ActionCreatorAtAnchor parent pool i n →
    n.occurrence.pool = actionPool pool → w.path.position.toNat = n.occurrence.position →
    use.inputs.cmx = w.cmOld.extract → ¬ Lifecycle.OpeningFailure (Nullifier.primitives fallback) use.inputs aux w
  actionInitialBinding : ∀ {pool s r i w n opening nk cm}, ActionSpendSource family.actions pool s r i w → w.oldValue ≠ 0 →
    n ∈ cut.notes → cut.toMonetaryBoundary.authority n.occurrence = .action opening nk cm →
    InitialOpening (Nullifier.primitives fallback) n (.action opening nk cm) →
    ActionCreatorAtAnchor parent pool i n → w.path.position.toNat = n.occurrence.position → cm.extract = w.cmOld.extract →
    ¬ (cm ≠ w.cmOld) ∧ ¬ (opening.commit (Nullifier.primitives fallback) = some w.cmOld ∧ opening ≠ Lifecycle.old w)
  actionInitialKey : ∀ {pool s r i w n opening nk cm}, ActionSpendSource family.actions pool s r i w → w.oldValue ≠ 0 →
    n ∈ cut.notes → cut.toMonetaryBoundary.authority n.occurrence = .action opening nk cm →
    InitialOpening (Nullifier.primitives fallback) n (.action opening nk cm) →
    ActionCreatorAtAnchor parent pool i n → w.path.position.toNat = n.occurrence.position →
    Lifecycle.old w = opening → w.nk = nk
  actionAuthority : ∀ {pool s r i w n use aux}, ActionSpendSource family.actions pool s r i w → w.oldValue ≠ 0 →
    SelectedActionOutput inventory n use aux → ActionCreatorAtAnchor parent pool i n →
    n.occurrence.pool = actionPool pool → w.path.position.toNat = n.occurrence.position →
    Lifecycle.created use.inputs aux = Lifecycle.old w → w.oldCommitment (Nullifier.primitives fallback) = some w.cmOld →
    cut.toMonetaryBoundary.authority n.occurrence = .action (Lifecycle.created use.inputs aux) w.nk w.cmOld ∧
    w.incomingViewingKey (Nullifier.primitives fallback) ≠ none

/-- Add the implementation's canonical compression law to the residual
opening conditions, without any extra condition on the fallback. -/
theorem ConcreteOpeningOrigins.security {fallback cut parent current inventory e family}
    (origins : @ConcreteOpeningOrigins fallback cut parent current inventory e family) :
    OpeningSecurity Concrete (Nullifier.primitives fallback) cut.base cut.notes cut.witnesses
      cut.toMonetaryBoundary.authority parent current inventory family :=
  ⟨fun level left right => Sinsemilla.canonical _ level left right,
    origins.saplingPath, origins.actionPath, origins.saplingBoundary, origins.actionBoundary,
    origins.saplingBinding, origins.saplingKey, origins.saplingAuthority, origins.actionBinding,
    origins.actionInitialBinding, origins.actionInitialKey, origins.actionAuthority⟩

/-- Setup and designated Sapling returns, and the represented Action
producer with its five pointwise exclusions and Binding residual, only
at a reached full-local slot. -/
structure CertifiedMonetaryOpenings (fallback : Primitives) (keys : SaplingGroth16.Keys) (e : Edge) where
  sapling : JointSaplingSecurity keys e
  action : ∀ {result}, result = e.result → ∀ (slot : Nat) (site : Zcash.Chain.Historical.Ironwood.LocalSite result),
    ReturnedActionAt slot site → ReturnedActionSecurity site (Nullifier.primitives fallback)

def CertifiedMonetaryOpenings.fullLocal {fallback keys e}
    (h : CertifiedMonetaryOpenings fallback keys e) (era : ActionEra e.result.prepared) :
    FullLocalOpeningSecurity keys (Nullifier.primitives fallback) e :=
  FullLocalOpeningSecurity.ofProducer era
    (Zcash.Pools.Orchard.Statement.Ironwood.poseidonCompatible fallback) h.sapling h.action

/-- Select exactly one circuit assignment at the original call from the
reached Groth16 equation. Packing, setup association and circuit witness
correspondence are derived by the certified-call bridge. -/
noncomputable def certifiedSproutExtract {p : Interpreters} {book key chosen} (c : CertifiedCircuit)
    (knowledge : ReplaySproutKnowledge p c book key chosen)
    (accepted : ∀ {i j} (call : SproutProofAt p.blake chosen.book.current.active i j),
      ReplayScope book key chosen call.edge → call.row.LocalGroth16)
    {i j} (call : SproutProofAt p.blake chosen.book.current.active i j)
    (member : ReplayScope book key chosen call.edge) : SproutExtractionReturn (JoinSplitPlan.selectedCircuit c.artifact) call.row :=
  let meaning := call.certifiedMeaning c (knowledge call member)
  .ofKnowledge (accepted call member) meaning.1 meaning.2

/-- Residual monetary assumptions at the exact reached replay. The era and
Sprout equation parameters identify derived readbacks, not new obligations
on the caller. The origin laws apply to the single selected family. -/
structure CertifiedMonetarySecurity {i : Index} {fallback cut native} (c : CertifiedCircuit)
    (previous : MonetaryHistory (@ConcreteMonetaryBoundary.toMonetaryBoundary fallback cut) i.provider.script native
      (JoinSplitPlan.selectedCircuit c.artifact) i.book.current.active)
    (winner : Selection.Tip) (chosen : Selection.Result) (keys : SaplingGroth16.Keys)
    (era : ∀ e, ReplayScope i.book (Selection.ticket i.book winner) chosen e → ActionEra e.result.prepared)
    (accepted : ∀ {a b} (call : SproutProofAt (Concrete).blake chosen.book.current.active a b),
      ReplayScope i.book (Selection.ticket i.book winner) chosen call.edge → call.row.LocalGroth16) where
  openings : ∀ e, ReplayScope i.book (Selection.ticket i.book winner) chosen e → CertifiedMonetaryOpenings fallback keys e
  knowledge : ReplaySproutKnowledge Concrete c i.book (Selection.ticket i.book winner) chosen
  origin : ∀ {e} (_member : ReplayScope i.book (Selection.ticket i.book winner) chosen e)
    {parent edges current}
    (retained : ExtractedSuffix Concrete (Nullifier.primitives fallback) cut.toMonetaryBoundary.authority
      cut.base cut.toMonetaryBoundary.initial parent edges current),
    parent.state = e.before → (∃ after, Suffix ⟨e.after, e :: parent.records⟩ after chosen.book.current.active) →
    let k := previous.edges.length - (i.book.current.active.records.length - (Selection.ticket i.book winner).ancestor)
    let extract := fun edge scope => (openings edge scope).fullLocal (era edge scope)
    let selection := FullLocalReplay.extractionChoice (p := Concrete) extract
    retained.trace.take k = previous.source.trace.take k →
    (∀ block ∈ retained.trace.drop k, selection.Chosen block.selected) →
    ∀ family : SelectedFamily Concrete (Nullifier.primitives fallback) e, selection.Chosen family →
      ConcreteOpeningOrigins cut parent current (retained.creators cut.certified) family.authorized.openings
  sproutOrigin : ∀ route : ReturnedSproutReplay Concrete i.provider.script (JoinSplitPlan.selectedCircuit c.artifact)
      Zcash.Pools.Sprout.Statement.Ed25519.concreteSha512 i.book (Selection.ticket i.book winner) chosen,
    (∀ {a b} (call : SproutProofAt (Concrete).blake chosen.book.current.active a b)
      (member : ReplayScope i.book (Selection.ticket i.book winner) chosen call.edge),
      route.extract call member = certifiedSproutExtract (p := Concrete) c knowledge accepted call member) →
    ReturnedSproutSecurity previous.sproutContext route cut.base cut.initialSprout cut.cutOpenings

noncomputable def CertifiedMonetarySecurity.toMonetarySecurity {i fallback cut native c previous winner chosen keys era accepted}
    (h : @CertifiedMonetarySecurity i fallback cut native c previous winner chosen keys era accepted) :
    MonetarySecurity previous winner chosen keys where
  extract e member := (h.openings e member).fullLocal (era e member)
  origin := by
    intro e member parent edges current retained before installed
    dsimp only
    intro common fresh family selected
    exact (h.origin member retained before installed common fresh family selected).security
  sproutExtract := certifiedSproutExtract (p := Concrete) c h.knowledge accepted
  sproutOrigin := h.sproutOrigin

private theorem replayBook {i j winner chosen} (reached : MonetaryReplayAt i j winner chosen) : chosen.book = j.book := by
  obtain ⟨_, _, _, _, _, _, _, _, book, _, _, _⟩ := reached
  exact book

private theorem reachedGroth16 {sdk i j winner chosen}
    (selected : LocalSource.StartupSelection sdk i.provider) (reached : MonetaryReplayAt i j winner chosen)
    (era : ∀ e, ReplayScope i.book (Selection.ticket i.book winner) chosen e → ActionEra e.result.prepared) :
    ∀ {a b} (call : SproutProofAt (Concrete).blake chosen.book.current.active a b),
      ReplayScope i.book (Selection.ticket i.book winner) chosen call.edge → call.row.LocalGroth16 := by
  obtain ⟨ctx, spool, failed, entry, picked, _, _, published, _, _, ran, _⟩ := reached
  have observed : Returned (chooseRetained i.provider (configured i.provider false false) (persistAttempt ctx spool failed)
      (i.generation + (Selection.replacement i.book winner).length) i.book (Selection.ticket i.book winner)) chosen :=
    ⟨entry, picked, ran⟩
  have localSelection := WorkerLocalExecution.LocalSelection.ofStartup selected.startup
  have laws := WorkerLocalExecution.configuredLocalIO localSelection false true
  have owns : i.provider.sproutGroth16.mode ≠ .native := by
    change i.provider.proofRoute.groth16.mode ≠ .native
    rw [selected.startup.groth16]
    change (JoinSplitPlan.Groth16Mode.standalone : JoinSplitPlan.Groth16Mode) ≠ .native
    decide
  have proofOwner {b} (issued : Returned (backend i.provider) b) :
      JoinSplitProofAuthorizer i.provider (replayBackend i.provider (configured i.provider false false) b) := by
    apply replayBackend_sproutAuthorizer
    intro scope rows calls returned
    exact worker_sproutAuthorizer owns issued false scope rows calls (by simpa using selectedState_returned returned)
  have signatureOwner {b} (issued : Returned (backend i.provider) b) :
      JoinSplitSignatureAuthorizer sdk (configured i.provider false false b) := by
    intro scope rows calls returned
    exact worker_signatureAuthorizer selected.startup.signatures issued false scope rows calls
      (by simpa using selectedState_returned returned)
  intro a b call member
  exact (streamedReturnedSproutChecks (signatureMode := .standalone sdk)
    ⟨laws.resources, laws.preparation, laws.completion⟩ selected.startup.sprout
    (fun _ => proofOwner) (fun _ => signatureOwner) localSelection.blake observed published era).2.1 call member

/-- Supply only the setup-indexed knowledge and producer/origin laws for the
actual typed replay. The secure-cut era and local proof equation are read
from the same installed result used by the monetary theorem. -/
abbrev CertifiedMonetarySupply (sdk : Deployment) {i : Index} {fallback} {cut : ConcreteMonetaryBoundary fallback} {native}
    (c : CertifiedCircuit)
    (previous : MonetaryHistory cut.toMonetaryBoundary i.provider.script native (JoinSplitPlan.selectedCircuit c.artifact)
      i.book.current.active) (winner : Selection.Tip)
    (floor : cut.base.records.length ≤ i.book.limits.retainedFrom) :=
  ∀ (selected : LocalSource.StartupSelection sdk i.provider) {j result chosen}
    (installed : InstalledAt i j winner result) (reached : MonetaryReplayAt i j winner chosen),
    let era := installed.monetaryEra (replayBook reached) cut.certified previous.source floor cut.secure
    CertifiedMonetarySecurity c previous winner chosen selected.saplingKey era (reachedGroth16 selected reached era)

noncomputable def CertifiedMonetarySupply.toMonetarySupply {sdk i fallback cut native c previous winner floor}
    (security : @CertifiedMonetarySupply sdk i fallback cut native c previous winner floor) :
    MonetarySupply sdk previous winner :=
  fun selected {_ _ _} installed reached => (security selected installed reached).toMonetarySecurity

/-- The selected replay directly supplies the publication, subsequent
observation and bound. Initial backing and the private producer hypotheses
are independent of any post-publication delivery failure. -/
theorem install_certified_monetary_bound {memory : Memory} {sdk root h i s ticket winner fallback native}
    {cut : ConcreteMonetaryBoundary fallback}
    (c : Zcash.Validation.Historical.JoinSplitPlan.CertifiedCircuit)
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (host : PublishHost memory sdk root h i winner current.registry nomination.chosen)
    (finish : Finalize memory h i (publicationCommand i winner))
    (previous : MonetaryHistory cut.toMonetaryBoundary i.provider.script native
      (Zcash.Validation.Historical.JoinSplitPlan.selectedCircuit c.artifact) i.book.current.active)
    (floor : cut.base.records.length ≤ i.book.limits.retainedFrom)
    (security : CertifiedMonetarySupply sdk c previous winner floor)
    (backed : 0 ≤ openedLedgerDeficit cut.base.state cut.toMonetaryBoundary.initial cut.initialSprout) :
    At (do
      let publication ← install h ticket
      let observed ← observe h
      pure (publication, observed)) s (fun out t => ∃ result j chosen next,
      out = (.ok result, .ok result.installed) ∧ LiveAt memory sdk root h j t ∧
      MonetaryInstalledAt (j := j) (chosen := chosen) (result := result) security.toMonetarySupply next ∧
      (result.delivery = .incomplete → result.installed.incomplete = result.installed.last) ∧
      openedAssetValue result.installed.state next.live next.liveSprout +
        skippedValue next.edges + permittedLoss next.edges =
        openedAssetValue cut.base.state cut.toMonetaryBoundary.initial cut.initialSprout +
          scheduledIssuance cut.base.state result.installed.state + seedCredit cut.base.state result.installed.state ∧
      openedAssetValue result.installed.state next.live next.liveSprout ≤
        scheduledTotal (sourceBlockSubsidy cut.base.state.profile.consensus) result.installed.state.height +
          storedNsmSeedCredit cut.base.state.profile.consensus result.installed.state.height) := by
  refine (install_monetary_observe current nomination host finish previous floor security.toMonetarySupply).weaken ?_
  rintro _ _ ⟨result, j, chosen, next, out, live, monetary⟩
  exact ⟨result, j, chosen, next, out, live, monetary, monetary.incomplete_observed, monetary.conservation,
    monetary.absoluteBound backed⟩

end Zcash.Validator.Historical.Proofs
