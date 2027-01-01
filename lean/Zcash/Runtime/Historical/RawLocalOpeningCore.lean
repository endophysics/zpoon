module

public import Zcash.Runtime.Historical.RawLocalOpeningSource
public import Zcash.Runtime.Historical.LocalStartupProofs
public import Zcash.Runtime.Historical.WorkerWorld
public import Zcash.Chain.Historical.WorkProofs
public import Zcash.Validation.Historical.StateInvariant
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Runtime.Historical.JoinSplitProofs
import all Zcash.Runtime.Historical.History
import all Zcash.Runtime.Historical.NoteTree
import all Zcash.Runtime.Historical.RedJubjub.Gate
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.RawLocalOpening

open WorkerReplay (World)
open Zcash.Network.Historical (Profile)
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical JoinSplitPlan
open Zcash.Chain.Historical.Branch
open Zcash.Chain.Historical.Selection (GenesisWork genesis_work)

abbrev ActionCheck := Zcash.Primitives.Ironwood.Input →
  Zcash.Validation.Historical.Ironwood.LocalAuthorization.Verdict

/-- The four reference payload types used by local provider startup. -/
inductive ReferenceFamily where
  | historySession
  | noteSession
  | counter
  | activeJob

abbrev ReferenceFamily.Value : ReferenceFamily → Type
  | .historySession => Option History.Session
  | .noteSession => Option NoteTree.Session
  | .counter => Nat
  | .activeJob => Option Nat

/-- Only the actual startup initializers. Job and sequence counters share a
family so allocation must establish freshness across the two initializers. -/
inductive ReferenceFamily.Initial : ReferenceFamily → Type where
  | historySession : Initial .historySession
  | noteSession : Initial .noteSession
  | nextJob : Initial .counter
  | sequence : Initial .counter
  | activeJob : Initial .activeJob

def ReferenceFamily.Initial.value {family : ReferenceFamily} : Initial family → family.Value
  | .historySession => none
  | .noteSession => none
  | .nextJob => 1
  | .sequence => 0
  | .activeJob => none

/-- The selected control path uses only primitive reference allocation after
checking the immutable key artifacts. Fuel here counts those allocations;
it is not a block quota. `contents` tracks only the initialized startup
store, not arbitrary values or later writes. -/
structure ReferenceHost where
  live : Nat → World → Prop
  contents : {family : ReferenceFamily} → family.Initial → IO.Ref family.Value → World → Prop
  allocate : ∀ {family n s}, live (n + 1) s → ∀ init : ReferenceFamily.Initial family, ∃ ref t,
    IO.mkRef init.value s = .mk ref t ∧ live n t ∧ contents init ref t ∧
    (∀ {otherFamily} (old : ReferenceFamily.Initial otherFamily) other,
      contents old other s → contents old other t) ∧
    (∀ (old : ReferenceFamily.Initial family) other, contents old other s → ref ≠ other)
  read : ∀ {family} {init : ReferenceFamily.Initial family} {ref s}, contents init ref s →
    ∃ t, (ref.get : IO family.Value) s = .ok init.value t

/-- Startup's reference owners are fresh; no session has opened a native
child and no attempt identifier was charged. -/
structure ReferencesReady (host : ReferenceHost) (p : Providers) (t : World) : Prop where
  historySession : host.contents .historySession p.history.session t
  historyNext : host.contents .nextJob p.history.nextJob t
  noteSession : host.contents .noteSession p.note.session t
  noteNext : host.contents .nextJob p.note.nextJob t
  noteActive : host.contents .activeJob p.note.activeJob t
  saplingSession : host.contents .noteSession p.sapling.session t
  saplingNext : host.contents .nextJob p.sapling.nextJob t
  saplingActive : host.contents .activeJob p.sapling.activeJob t
  sequence : host.contents .sequence p.sequence t
  distinctCounters : [p.sequence, p.sapling.nextJob, p.note.nextJob, p.history.nextJob].Nodup
  distinctSessions : p.sapling.session ≠ p.note.session
  distinctActive : p.sapling.activeJob ≠ p.note.activeJob

def KeySource.proofRoute (keys : KeySource) : ProofRoute :=
  ⟨.standalone keys.groth16, .standalone keys.phgr⟩

/-- Exact selected provider fields, including the loaded keys, and the
starting capability for the live world returned by this invocation. -/
structure CapabilityFor (check : ActionCheck) (host : ReferenceHost) (keys : KeySource)
    (deployment : Ed25519Deployment) (p : Providers) (t : World) : Prop where
  selection : LocalSelection check (.local deployment) p
  sapling : p.localSapling = some keys.sapling
  proofRoute : p.proofRoute = keys.proofRoute
  script : p.script = ScriptLocal.combined
  noScriptChallenge : p.scriptChallenge = none
  references : ReferencesReady host p t
  live : host.live 0 t

structure OpenedFor (check : ActionCheck) (host : ReferenceHost) (keys : KeySource)
    (deployment : Ed25519Deployment) (profile : Profile) (raw : ByteArray)
    (p : Providers) (initial : State) (t : World) : Prop
    extends CapabilityFor check host keys deployment p t where
  genesis : LocalHeader.GenesisSource profile raw initial
  derived : GenesisDerived profile initial
  invariant : StateInvariant initial
  work : GenesisWork initial initial.chainWork
  caches : EmptyCaches profile
  profileOk : (ExecutionConfig.local deployment).checkProfile profile = .ok ()

theorem OpenedFor.coordinates {check host keys deployment profile raw p initial t}
    (opening : OpenedFor check host keys deployment profile raw p initial t) :
    initial.profile = profile ∧ initial.height = 0 := by
  obtain ⟨_, _, _, _, _, origin, _⟩ := opening.genesis.original
  exact ⟨origin.1, origin.2.1⟩

/-- No runtime cutoff is overridden: these are precisely the eras the
selected signature deployment allows once a caller has selected an era. -/
theorem CapabilityFor.checkEra_iff {check host keys deployment p t scope}
    (cap : CapabilityFor check host keys deployment p t) :
    p.checkEra scope = .ok () ↔ SupportsEra deployment scope.prepared.era := by
  rw [← supportsEra_iff]
  cases supported : (ExecutionConfig.local deployment).supportsEra scope.prepared.era <;>
    simp [Providers.checkEra, cap.selection.selected, supported, pure, Except.pure, throw,
      MonadExceptOf.throw]

theorem CapabilityFor.allowsNext {check host keys deployment p t parent policy}
    (cap : CapabilityFor check host keys deployment p t)
    (selected : MixedBlockValidation.selectNextPolicy parent = .ok policy)
    (allowed : SupportsEra deployment policy.era) : p.rejectsNextEra parent = false := by
  simp [Providers.rejectsNextEra, cap.selection.selected, selected, (supportsEra_iff _ _).mpr allowed]

/-- At a source-selected historical successor, the selected authority is
sufficient to pass the worker's early signature-deployment gate. -/
theorem CapabilityFor.allowsScheduled {check host keys deployment p t parent era}
    (cap : CapabilityFor check host keys deployment p t) (valid : StateInvariant parent)
    (scheduled : sourceEraAt parent.profile.consensus (parent.height + 1) = some era)
    (supported : era ≠ .unsupportedNu7) (allowed : SupportsEra deployment era) :
    p.rejectsNextEra parent = false := by
  rw [← eraAt_matches_source] at scheduled
  have selected : MixedBlockValidation.selectNextPolicy parent =
      .ok (policy parent.profile.consensus (parent.height + 1) era) := by
    simp only [MixedBlockValidation.selectNextPolicy, selectPolicy,
      Zcash.Network.Historical.checkDeployment, dite_eq_left valid.profile, MixedBlockValidation.candidate,
      selectAt_next, scheduled]
  exact cap.allowsNext selected allowed

private theorem refIO_at {value : α} {s ref t} (run : IO.mkRef value s = .mk ref t) :
    (liftM (IO.mkRef value) : IO (IO.Ref α)) s = .ok ref t := by
  change BaseIO.toEIO (IO.mkRef value) s = _
  unfold BaseIO.toEIO
  rw [run]

private theorem io_bind (action : IO α) (next : α → IO β) (s : World) :
    (action >>= next) s = EST.bind action next s := rfl

private theorem io_pure (value : α) (s : World) : (pure value : IO α) s = .ok value s := rfl

private theorem io_step {action : IO α} {next : α → IO β} {s a u b t}
    (first : action s = .ok a u) (last : next a u = .ok b t) :
    (action >>= next) s = .ok b t := by
  simpa only [io_bind, EST.bind, first] using last

-- Use only the constructor equations of the four checked key decoders.
attribute [local irreducible] Zcash.Primitives.Groth16.selectedKey
  Zcash.Primitives.Groth16.selectedSproutKey Zcash.Primitives.PHGR.selectedKey

private theorem ofExcept_at {decode : Except ε α} {value : α} {s : World}
    (known : decode = .ok value) (message : ε → String) :
    IO.ofExcept (decode.mapError message) s = .ok value s := by
  cases known
  rfl

private theorem saplingKeys_at (keys : KeySource) (s : World) :
    Zcash.Runtime.Historical.RedJubjub.selectedKeys s = .ok keys.sapling s := by
  delta Zcash.Runtime.Historical.RedJubjub.selectedKeys
  refine io_step (ofExcept_at keys.spend_eq _) ?_
  refine io_step (ofExcept_at keys.output_eq _) ?_
  exact io_pure _ _

private theorem loadDecoded_at [Repr ε] {decode : Except ε κ} {key : κ}
    (known : decode = .ok key) (label : String) (make : κ → α) (s : World) :
    JoinSplitProofs.loadDecoded label decode make s = .ok (make key) s := by
  cases known
  rfl

private theorem groth16Route_at (keys : KeySource) (s : World) :
    JoinSplitProofs.initializeRoute .standalone s = .ok (.standalone keys.groth16) s := by
  exact loadDecoded_at keys.groth16_eq "sprout-groth16-key" Groth16Route.standalone s

private theorem phgrRoute_at (keys : KeySource) (s : World) :
    JoinSplitProofs.initializePhgrRoute .standalone s = .ok (.standalone keys.phgr) s := by
  exact loadDecoded_at keys.phgr_eq "sprout-phgr-key" PhgrRoute.standalone s

private theorem history_at {s u t hs hn}
    (session : IO.mkRef (none : Option History.Session) s = .mk hs u)
    (counter : IO.mkRef (1 : Nat) u = .mk hn t) :
    History.Backend.create "" s = .ok ⟨"", hs, hn⟩ t := by
  simp only [History.Backend.create, io_bind, EST.bind, refIO_at session, refIO_at counter, io_pure]

private theorem note_at {s u v t ns nn na}
    (session : IO.mkRef (none : Option NoteTree.Session) s = .mk ns u)
    (counter : IO.mkRef (1 : Nat) u = .mk nn v)
    (active : IO.mkRef (none : Option Nat) v = .mk na t) :
    NoteTree.Backend.create "" s = .ok ⟨"", "--note-tree-lines", ns, nn, na⟩ t := by
  simp only [NoteTree.Backend.create, io_bind, EST.bind, refIO_at session, refIO_at counter,
    refIO_at active, io_pure]

private theorem saplingTree_at {s u v t ns nn na}
    (session : IO.mkRef (none : Option NoteTree.Session) s = .mk ns u)
    (counter : IO.mkRef (1 : Nat) u = .mk nn v)
    (active : IO.mkRef (none : Option Nat) v = .mk na t) :
    NoteTree.Backend.createSapling "" s = .ok ⟨"", "--sapling-tree-lines", ns, nn, na⟩ t := by
  simp only [NoteTree.Backend.createSapling, io_bind, EST.bind, refIO_at session, refIO_at counter,
    refIO_at active, io_pure]

-- Compose the actual IO binds with abstract component returns. The caller
-- proves those returns separately, without reducing any embedded artifact.
private theorem providers_at (check : ActionCheck) (deployment : Ed25519Deployment)
    {s u v w t keys groth16 phgr history note sapling seq}
    (loaded : Zcash.Runtime.Historical.RedJubjub.selectedKeys s = .ok keys s)
    (g : JoinSplitProofs.initializeRoute .standalone s = .ok groth16 s)
    (f : JoinSplitProofs.initializePhgrRoute .standalone s = .ok phgr s)
    (hist : History.Backend.create "" s = .ok history u)
    (notes : NoteTree.Backend.create "" u = .ok note v)
    (trees : NoteTree.Backend.createSapling "" v = .ok sapling w)
    (seqRead : (liftM (IO.mkRef (0 : Nat)) : IO (IO.Ref Nat)) w = .ok seq t) :
    createProviders check (.local deployment) s = .ok {
      sha := "", blake := "", localHash := true
      history := history, note := note, sapling := sapling, sequence := seq
      script := ScriptLocal.combined, state := AuthorizationMode.covered.state, localSprout := true
      joinSplitSignatures := some (.standalone deployment), localSapling := some keys
      actionMode := .fullLocal, checkAction := check, sproutGroth16 := groth16, sproutPhgr := phgr
      config := some (.local deployment) } t := by
  delta createProviders
  refine io_step loaded ?_
  refine io_step g ?_
  refine io_step f ?_
  refine io_step hist ?_
  refine io_step notes ?_
  refine io_step trees ?_
  refine io_step seqRead ?_
  exact io_pure _ _

private theorem genesis_at {deployment profile raw} (source : Source deployment profile raw) :
    ∃ initial, LocalHeader.initializeGenesis profile raw = .ok initial ∧
      initializeLocal (.local deployment) profile raw = .ok initial ∧ LocalHeader.GenesisSource profile raw initial := by
  obtain ⟨initial, initialized, genesis⟩ := LocalHeader.initializeGenesis_complete source.genesis
  refine ⟨initial, initialized, ?_, genesis⟩
  simp only [initializeLocal, source.checkProfile, initialized, source.caches.sprout,
    source.caches.sapling, Except.mapError, bind, Except.bind, ↓reduceIte, pure, Except.pure]

/-- Bare startup only allocates references. As `BaseIO` has no exception
constructor, this return needs no law about later reads or aliasing. -/
theorem startLocal_returns_for {deployment profile raw} (s : World) (check : ActionCheck)
    (source : Source deployment profile raw) (keys : KeySource) :
    ∃ (p : Providers) (initial : State) (t : World),
      startLocal check (.local deployment) profile raw s = .ok (.ok (p, ⟨⟨initial, []⟩, 0⟩)) t ∧
      LocalHeader.GenesisSource profile raw initial := by
  obtain ⟨initial, _, admitted, genesis⟩ := genesis_at source
  have alloc {α : Type} (x : α) (u : World) : ∃ r v, IO.mkRef x u = .mk r v := by
    exact ⟨(IO.mkRef x u).val, (IO.mkRef x u).state, rfl⟩
  obtain ⟨_,s₁,a₁⟩ := alloc (none : Option History.Session) s
  obtain ⟨_,s₂,a₂⟩ := alloc (1 : Nat) s₁
  obtain ⟨_,s₃,a₃⟩ := alloc (none : Option NoteTree.Session) s₂
  obtain ⟨_,s₄,a₄⟩ := alloc (1 : Nat) s₃
  obtain ⟨_,s₅,a₅⟩ := alloc (none : Option Nat) s₄
  obtain ⟨_,s₆,a₆⟩ := alloc (none : Option NoteTree.Session) s₅
  obtain ⟨_,s₇,a₇⟩ := alloc (1 : Nat) s₆
  obtain ⟨_,s₈,a₈⟩ := alloc (none : Option Nat) s₇
  obtain ⟨_,t,a₉⟩ := alloc (0 : Nat) s₈
  have created : ∃ p, createProviders check (.local deployment) s = .ok p t :=
    ⟨_, providers_at check deployment (saplingKeys_at keys s) (groth16Route_at keys s) (phgrRoute_at keys s)
      (history_at a₁ a₂) (note_at a₃ a₄ a₅) (saplingTree_at a₆ a₇ a₈) (refIO_at a₉)⟩
  obtain ⟨p, ran⟩ := created
  refine ⟨p, initial, t, ?_, genesis⟩
  delta startLocal
  rw [admitted]
  exact io_step ran (io_pure _ _)

private theorem create_at {host : ReferenceHost} {s : World} (check : ActionCheck) (keys : KeySource)
    (deployment : Ed25519Deployment) (ready : host.live 9 s) :
    ∃ (p : Providers) (t : World),
      createProviders check (.local deployment) s = .ok p t ∧
      CapabilityFor check host keys deployment p t := by
  obtain ⟨hs, s₁, a₁, l₁, h₁, _, _⟩ := host.allocate ready .historySession
  obtain ⟨hn, s₂, a₂, l₂, h₂, k₂, _⟩ := host.allocate l₁ .nextJob
  obtain ⟨ns, s₃, a₃, l₃, h₃, k₃, _⟩ := host.allocate l₂ .noteSession
  obtain ⟨nn, s₄, a₄, l₄, h₄, k₄, f₄⟩ := host.allocate l₃ .nextJob
  obtain ⟨na, s₅, a₅, l₅, h₅, k₅, _⟩ := host.allocate l₄ .activeJob
  obtain ⟨ss, s₆, a₆, l₆, h₆, k₆, f₆⟩ := host.allocate l₅ .noteSession
  obtain ⟨sn, s₇, a₇, l₇, h₇, k₇, f₇⟩ := host.allocate l₆ .nextJob
  obtain ⟨sa, s₈, a₈, l₈, h₈, k₈, f₈⟩ := host.allocate l₇ .activeJob
  obtain ⟨seq, t, a₉, l₉, h₉, k₉, f₉⟩ := host.allocate l₈ .sequence
  let p : Providers := {
    sha := "", blake := "", localHash := true
    history := ⟨"", hs, hn⟩, note := ⟨"", "--note-tree-lines", ns, nn, na⟩
    sapling := ⟨"", "--sapling-tree-lines", ss, sn, sa⟩, sequence := seq
    script := ScriptLocal.combined, state := AuthorizationMode.covered.state, localSprout := true
    joinSplitSignatures := some (.standalone deployment), localSapling := some keys.sapling
    actionMode := .fullLocal, checkAction := check
    sproutGroth16 := .standalone keys.groth16, sproutPhgr := .standalone keys.phgr
    config := some (.local deployment) }
  refine ⟨p, t, ?_, ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl,rfl,rfl,rfl,?_,l₉⟩⟩
  · exact providers_at check deployment (saplingKeys_at keys s) (groth16Route_at keys s) (phgrRoute_at keys s)
      (history_at a₁ a₂) (note_at a₃ a₄ a₅) (saplingTree_at a₆ a₇ a₈) (refIO_at a₉)
  · have hn₃ := k₃ _ _ h₂
    have hn₄ := k₄ _ _ hn₃
    have hn₆ := k₆ _ _ (k₅ _ _ hn₄)
    have nn₆ := k₆ _ _ (k₅ _ _ h₄)
    have hn₈ := k₈ _ _ (k₇ _ _ hn₆)
    have nn₈ := k₈ _ _ (k₇ _ _ nn₆)
    have sn₈ := k₈ _ _ h₇
    refine ⟨k₉ _ _ (k₈ _ _ (k₇ _ _ (k₆ _ _ (k₅ _ _ (k₄ _ _ (k₃ _ _ (k₂ _ _ h₁))))))),
      k₉ _ _ hn₈, k₉ _ _ (k₈ _ _ (k₇ _ _ (k₆ _ _ (k₅ _ _ (k₄ _ _ h₃))))), k₉ _ _ nn₈,
      k₉ _ _ (k₈ _ _ (k₇ _ _ (k₆ _ _ h₅))), k₉ _ _ (k₈ _ _ (k₇ _ _ h₆)), k₉ _ _ sn₈,
      k₉ _ _ h₈, h₉, ?_, f₆ _ _ (k₅ _ _ (k₄ _ _ h₃)), f₈ _ _ (k₇ _ _ (k₆ _ _ h₅))⟩
    simp [p, List.nodup_cons, f₉ _ _ sn₈, f₉ _ _ nn₈, f₉ _ _ hn₈, f₇ _ _ nn₆, f₇ _ _ hn₆, f₄ _ _ hn₃]

/-- Actual in-process opening from source facts and the nine causal primitive
allocations. No startup or provider-construction return is an input. -/
theorem startLocal_complete_for {deployment profile raw s} (check : ActionCheck)
    (source : Source deployment profile raw) (keys : KeySource) (host : ReferenceHost) (ready : host.live 9 s) :
    ∃ (p : Providers) (initial : State) (t : World),
      startLocal check (.local deployment) profile raw s = .ok (.ok (p, ⟨⟨initial, []⟩, 0⟩)) t ∧
      OpenedFor check host keys deployment profile raw p initial t := by
  obtain ⟨initial, initialized, admitted, genesis⟩ := genesis_at source
  obtain ⟨p, t, created, cap⟩ := create_at check keys deployment ready
  have branch := LocalHeader.initializeGenesis_branchHistory initialized Zcash.Primitives.Sinsemilla.tree
    Zcash.Primitives.Pedersen.Protocol.tree
  have invariant : StateInvariant initial := by
    cases branch with
    | genesis compat => exact initializeGenesis_stateInvariant _ _ _ _ compat
  have work : GenesisWork initial initial.chainWork := by
    obtain ⟨_, _, _, _, _, origin, _⟩ := genesis.original
    exact genesis_work origin
  refine ⟨p, initial, t, ?_,
    ⟨cap, genesis, LocalHeader.initializeGenesis_derived initialized, invariant, work, source.caches,
      source.checkProfile⟩⟩
  delta startLocal
  rw [admitted]
  exact io_step created (io_pure _ _)

end Zcash.Runtime.Historical.BranchProbe.RawLocalOpening
