module

public import Zcash.Experimental.NU8.Acceptance.Source
public import Zcash.Experimental.NU8.Acceptance.EffectsProofs
public import Zcash.Experimental.NU8.Acceptance.ConstructionHistoryProgress

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance

open Zcash.Primitives Zcash.Pools Zcash.Validation.Historical ShieldedState

/-- Independent pool admission, representation, canonicality and operational bounds.
The frontier witnesses describe the retained caches, not a successful tree operation. -/
structure EffectsAdmissible (s : State) (p : Policy.Prepared)
    (fresh : Triple HashSet) where
  activeS : s.sapling.active = true
  activeO : s.orchard.active = true
  activeI : s.ironwood.active = true
  orchard : ∀ r ∈ p.proposal.rows.map events, OrchardRule r
  inventory : Inventory.Valid s.asState (p.proposal.rows.map events) fresh
  sf : Orchard.NoteTree.Frontier Sapling.NoteTree.Node Sapling.NoteTree.depth
  ofr : Orchard.NoteTree.Frontier Orchard.NoteTree.Node Orchard.NoteTree.depth
  ifr : Orchard.NoteTree.Frontier Orchard.NoteTree.Node Orchard.NoteTree.depth
  saplingFormat : Sapling.NoteTree.Codec.Format s.sapling.current.frontier sf
  orchardFormat : Orchard.NoteTree.Codec.Format s.orchard.current.frontier ofr
  ironwoodFormat : Orchard.NoteTree.Codec.Format s.ironwood.current.frontier ifr
  saplingCount : sf.count = s.sapling.current.leafCount
  orchardCount : ofr.count = s.orchard.current.leafCount
  ironwoodCount : ifr.count = s.ironwood.current.leafCount
  saplingBound : sf.count + (ShieldedState.commitments .sapling (p.proposal.rows.map events)).length ≤ Orchard.NoteTree.capacity Sapling.NoteTree.depth
  orchardBound : ofr.count + (ShieldedState.commitments .orchard (p.proposal.rows.map events)).length ≤ Orchard.NoteTree.capacity Orchard.NoteTree.depth
  ironwoodBound : ifr.count + (ShieldedState.commitments .ironwood (p.proposal.rows.map events)).length ≤ Orchard.NoteTree.capacity Orchard.NoteTree.depth
  saplingResource : (ShieldedState.commitments .sapling (p.proposal.rows.map events)).length ≤ SaplingTreeStaged.maxCommitments
  modernResource : (ShieldedState.commitments .orchard (p.proposal.rows.map events)).length + (ShieldedState.commitments .ironwood (p.proposal.rows.map events)).length ≤ NoteTreeStaged.maxCommitments
  saplingCanonical : ∀ site ∈ ShieldedState.commitments .sapling (p.proposal.rows.map events), ∃ node, Sapling.Statement.decodeBase site.field.value = some node
  orchardCanonical : ∀ site ∈ ShieldedState.commitments .orchard (p.proposal.rows.map events), ∃ node, Orchard.Statement.decodeBase site.field.value = some node
  ironwoodCanonical : ∀ site ∈ ShieldedState.commitments .ironwood (p.proposal.rows.map events), ∃ node, Orchard.Statement.decodeBase site.field.value = some node

/-- Proposition-valued admission for composition with source relations. -/
def EffectsAdmission (s : State) (p : Policy.Prepared) (fresh : Triple HashSet) : Prop :=
  Nonempty (EffectsAdmissible s p fresh)

/-- The output is fixed by the selected proposal, fresh inventory and prepared
inputs; no successful effects or preparation operation is assumed. -/
theorem effects_progress {s : State} {p : Policy.Prepared} {fresh}
    (admit : EffectsAdmission s p fresh) :
    ∃ inputs, effects s p = .ok ⟨p.block, p.request, p.proposal,
      p.proposal.rows.map events, fresh, inputs⟩ ∧
      Trees.prepare s.asState (p.proposal.rows.map events) = .ok inputs := by
  obtain ⟨h⟩ := admit
  obtain ⟨inputs, built⟩ := Trees.prepare_exists s.asState (p.proposal.rows.map events)
    h.sf h.ofr h.ifr (by simp [State.asState, h.activeS]) (by simp [State.asState, h.activeO])
    (by simp [State.asState, h.activeI])
    h.saplingFormat h.orchardFormat h.ironwoodFormat h.saplingCount h.orchardCount h.ironwoodCount
    h.saplingBound h.orchardBound h.ironwoodBound h.saplingResource h.modernResource
    h.saplingCanonical h.orchardCanonical h.ironwoodCanonical
  have checked := (Inventory.check_iff _ _ _).mpr h.inventory
  have orchard : (p.proposal.rows.map events).find? (fun row => !decide (OrchardRule row)) = none :=
    List.find?_eq_none.mpr fun row mem => by simpa using h.orchard row mem
  refine ⟨inputs, ?_, built⟩
  simp only [effects, h.activeS, h.activeO, h.activeI, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, orchard, checked, built,
    bind, Except.bind, pure, Except.pure, Except.mapError]

theorem effects_unique {s : State} {p : Policy.Prepared} {a b : ShieldedState.Prepared}
    (left : effects s p = .ok a) (right : effects s p = .ok b) : a = b :=
  Except.ok.inj (left.symm.trans right)

/-- Independent tree postcondition over the actual retained leaves and the
ordered decoded commitment leaves. -/
def TreePost (m : Meaning) (leaves : Leaves) (inputs : Trees.Inputs)
    (trees : Triple TreeState) : Prop :=
  SaplingTreeValidation.TreeRepresents m.pedersen (leaves.sapling ++ inputs.sapling.leaves) trees.sapling ∧
  NoteTreeValidation.TreeRepresents m.sinsemilla (leaves.orchard ++ inputs.orchard.leaves) trees.orchard ∧
  NoteTreeValidation.TreeRepresents m.sinsemilla (leaves.ironwood ++ inputs.ironwood.leaves) trees.ironwood

/-- The leaves extend the exact physical commitments of the selected rows. -/
def TreeLeafSource (p : Policy.Prepared) (inputs : Trees.Inputs) : Prop :=
  inputs.sapling.leaves.map Sapling.Statement.encodeBase =
    (ShieldedState.commitments .sapling (p.proposal.rows.map events)).map (fun site => site.field.value) ∧
  inputs.orchard.leaves.map Orchard.Statement.encodeBase =
    (ShieldedState.commitments .orchard (p.proposal.rows.map events)).map (fun site => site.field.value) ∧
  inputs.ironwood.leaves.map Orchard.Statement.encodeBase =
    (ShieldedState.commitments .ironwood (p.proposal.rows.map events)).map (fun site => site.field.value)

/-- The same independently admitted events yield both pure and ideal staged
construction, with identical trees and exact represented leaf extensions. -/
theorem effects_tree_progress {m : Meaning} {s : State} {p : Policy.Prepared} {fresh}
    (admit : EffectsAdmission s p fresh) (prior : Fidelity m s)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen s.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (sc : SaplingTreeStaged.Context) (mc : NoteTreeStaged.Context)
    (jobS : sc.job < 2 ^ 64) (jobM : mc.job < 2 ^ 64) :
    ∃ (e : ShieldedState.Prepared) (trees : Triple TreeState) (leaves : Leaves), effects s p = .ok e ∧
      Trees.construct m.pedersen m.sinsemilla e.inputs = .ok trees ∧
      Trees.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen)
        (NoteTreeStaged.idealExchange m.sinsemilla) sc mc e.inputs = .ok trees ∧
      Represents m s leaves ∧ TreeLeafSource p e.inputs ∧ TreePost m leaves e.inputs trees := by
  obtain ⟨inputs, effect, prepared⟩ := effects_progress admit
  obtain ⟨leaves, represented⟩ := prior
  have sources := Trees.prepare_sources prepared
  have sp := (Trees.prepare_checks prepared).1
  have op := sources.2.2.2.2.2.1
  have ip := sources.2.2.2.2.2.2.2.2.2.1
  obtain ⟨trees, pureOk, sap, orch, iron⟩ := Trees.construct_exists m.pedersen m.sinsemilla prepared
    leaves.sapling leaves.orchard leaves.ironwood (sp.symm ▸ represented.sapling)
    (op.symm ▸ represented.orchard) (ip.symm ▸ represented.ironwood) initialS initialM
  exact ⟨_, trees, leaves, effect, pureOk,
    Trees.run_ideal_construct m.pedersen m.sinsemilla sc mc jobS jobM prepared pureOk,
    represented, ⟨sources.1, sources.2.2.2.2.2.2.1, sources.2.2.2.2.2.2.2.2.2.2.1⟩,
    sap, orch, iron⟩

/-- Exact prescribed output under an explicit pointwise agreement with the
source leaf interpretation and retained represented predecessor. -/
theorem effects_tree_prescribed {m : Meaning} {s : State} {p : Policy.Prepared} {fresh}
    (admit : EffectsAdmission s p fresh) (prior : Fidelity m s)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen s.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (sc : SaplingTreeStaged.Context) (mc : NoteTreeStaged.Context)
    (jobS : sc.job < 2 ^ 64) (jobM : mc.job < 2 ^ 64)
    (expected : Triple TreeState)
    (agreement : ∀ leaves inputs trees, Represents m s leaves → TreeLeafSource p inputs →
      TreePost m leaves inputs trees → trees = expected) :
    ∃ e leaves, effects s p = .ok e ∧ Represents m s leaves ∧
      TreeLeafSource p e.inputs ∧ TreePost m leaves e.inputs expected ∧
      Trees.construct m.pedersen m.sinsemilla e.inputs = .ok expected ∧
      Trees.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen)
        (NoteTreeStaged.idealExchange m.sinsemilla) sc mc e.inputs = .ok expected := by
  obtain ⟨e, trees, leaves, effect, pureOk, staged, represented, source, post⟩ :=
    effects_tree_progress admit prior initialS initialM sc mc jobS jobM
  have same := agreement leaves e.inputs trees represented source post
  subst trees
  exact ⟨e, leaves, effect, represented, source, post, pureOk, staged⟩

end Zcash.Experimental.NU8.Acceptance
