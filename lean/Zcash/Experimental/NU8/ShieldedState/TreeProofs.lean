module

public import Zcash.Experimental.NU8.ShieldedState.TreeExec
public import Zcash.Validation.Historical.SaplingTreeCompleteness
public import Zcash.Validation.Historical.NoteTreeCompleteness

@[expose] public section

namespace Zcash.Experimental.NU8.ShieldedState.Trees

open Zcash.Validation.Historical
open Zcash.Pools.Orchard.NoteTree (Plan)

/-- Source sites preserve all occurrences, including repeated values. -/
theorem commitment_sites (pool : Pool) (rows : List Events) :
    commitments pool rows = rows.flatMap (fun r =>
      ((r.bundle pool).toList.flatMap Bundle.commitments).map (Site.mk r.ordinal)) := rfl

theorem positioned_at (s : State) (pool : Pool) (rows : List Events) (index : Nat)
    (site : Site) (position : Nat)
    (found : (positioned s pool rows)[index]? = some (site, position)) :
    (commitments pool rows)[index]? = some site ∧ position = (pool.parent s).current.leafCount + index := by
  simp only [positioned, List.getElem?_zipIdx] at found
  cases h : (commitments pool rows)[index]? with
  | none => simp [h] at found
  | some original =>
    simp [h] at found
    obtain ⟨rfl, rfl⟩ := found
    exact ⟨rfl, rfl⟩

theorem positioned_length (s : State) (pool : Pool) (rows : List Events) :
    (positioned s pool rows).length = (commitments pool rows).length := by
  simp [positioned]
theorem positioned_of_at (s : State) (pool : Pool) (rows : List Events) (index : Nat)
    (site : Site) (found : (commitments pool rows)[index]? = some site) :
    (positioned s pool rows)[index]? = some (site, (pool.parent s).current.leafCount + index) := by
  simp [positioned, List.getElem?_zipIdx, found]

theorem decoded_site_at {α : Type} (encode : α → Zcash.Types.Hash32)
    {nodes : List α} {sites : List Site}
    (exact : nodes.map encode = sites.map (fun site => site.field.value))
    {index : Nat} {site : Site} (found : sites[index]? = some site) :
    ∃ node, nodes[index]? = some node ∧ encode node = site.field.value := by
  have h := congrArg (fun values => values[index]?) exact
  simp only [List.getElem?_map, found, Option.map_some] at h
  cases node : nodes[index]? with
  | none => simp [node] at h
  | some value =>
    simp [node] at h
    exact ⟨value, rfl, h⟩


theorem sapling_leaves_exact {sites : List Site} {nodes : List Zcash.Pools.Sapling.NoteTree.Node}
    (decoded : sites.mapM saplingLeaf = .ok nodes) :
    nodes.map Zcash.Pools.Sapling.Statement.encodeBase = sites.map (fun site => site.field.value) := by
  induction sites generalizing nodes with
  | nil => cases decoded; rfl
  | cons site rest ih =>
    cases head : Zcash.Pools.Sapling.Statement.decodeBase site.field.value with
    | none => simp [List.mapM_cons, saplingLeaf, head, bind, Except.bind] at decoded
    | some node =>
      cases tail : rest.mapM saplingLeaf with
      | error error => simp [List.mapM_cons, saplingLeaf, head, tail, bind, Except.bind] at decoded
      | ok leaves =>
        have same : node :: leaves = nodes := by
          simpa [List.mapM_cons, saplingLeaf, head, tail, bind, pure, Except.bind, Except.pure] using decoded
        subst nodes
        have encoded : Zcash.Pools.Sapling.Statement.encodeBase node = site.field.value :=
          BitVec.eq_of_toNat_eq <| (Zcash.Pools.Sapling.Statement.encodeBase_value node).trans
            ((Zcash.Pools.Sapling.Statement.decodeBase_eq_some_iff site.field.value node).mp head).symm
        simp only [List.map_cons, encoded, ih tail]

theorem modern_leaves_exact (pool : NoteTreeOccurrences.Pool)
    {sites : List Site} {nodes : List Zcash.Pools.Orchard.NoteTree.Node}
    (decoded : sites.mapM (modernLeaf pool) = .ok nodes) :
    nodes.map Zcash.Pools.Orchard.Statement.encodeBase = sites.map (fun site => site.field.value) := by
  induction sites generalizing nodes with
  | nil => cases decoded; rfl
  | cons site rest ih =>
    cases head : Zcash.Pools.Orchard.Statement.decodeBase site.field.value with
    | none => simp [List.mapM_cons, modernLeaf, head, bind, Except.bind] at decoded
    | some node =>
      cases tail : rest.mapM (modernLeaf pool) with
      | error error => simp [List.mapM_cons, modernLeaf, head, tail, bind, Except.bind] at decoded
      | ok leaves =>
        have same : node :: leaves = nodes := by
          simpa [List.mapM_cons, modernLeaf, head, tail, bind, pure, Except.bind, Except.pure] using decoded
        subst nodes
        simp only [List.map_cons, Zcash.Pools.Orchard.NoteTree.encodeBase_of_decodeBase head, ih tail]

theorem prepareModern_checks {pool : NoteTreeOccurrences.Pool} {parent : NotePoolState}
    {sites : List Site} {input : NoteTreeValidation.Input}
    (ok : prepareModern pool parent sites = .ok input) :
    input.pool = pool ∧ input.parent = parent.current ∧
    NoteTreeValidation.checkParent pool parent = .ok input.frontier ∧
    input.leaves.map Zcash.Pools.Orchard.Statement.encodeBase =
      sites.map (fun site => site.field.value) ∧
    input.frontier.count + input.leaves.length ≤
      Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Orchard.NoteTree.depth := by
  cases checked : NoteTreeValidation.checkParent pool parent with
  | error e => simp [prepareModern, checked, bind, Except.bind, Except.mapError] at ok
  | ok frontier =>
    by_cases fits : frontier.count + sites.length ≤
        Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Orchard.NoteTree.depth
    · cases decoded : sites.mapM (modernLeaf pool) with
      | error e =>
        simp [prepareModern, checked, Nat.not_lt.mpr fits, decoded, bind, Except.bind, Except.mapError] at ok
      | ok leaves =>
        have exactLeaves := modern_leaves_exact pool decoded
        have lengths : leaves.length = sites.length := by simpa using congrArg List.length exactLeaves
        simp [prepareModern, checked, Nat.not_lt.mpr fits, decoded, bind, pure,
          Except.bind, Except.pure, Except.mapError] at ok
        subst input
        simp [checked, exactLeaves, lengths, fits]
    · simp [prepareModern, checked, Nat.lt_of_not_ge fits, bind, Except.bind, Except.mapError] at ok

theorem sapling_decode_exists (sites : List Site)
    (canonical : ∀ site ∈ sites, ∃ node, Zcash.Pools.Sapling.Statement.decodeBase site.field.value = some node) :
    ∃ nodes, sites.mapM saplingLeaf = .ok nodes := by
  induction sites with
  | nil => exact ⟨[], rfl⟩
  | cons site rest ih =>
    obtain ⟨node, head⟩ := canonical site (by simp)
    obtain ⟨nodes, tail⟩ := ih (by
      intro entry member
      exact canonical entry (by simp [member]))
    exact ⟨node :: nodes, by
      simp [List.mapM_cons, saplingLeaf, head, tail, bind, pure, Except.bind, Except.pure]⟩

theorem modern_decode_exists (pool : NoteTreeOccurrences.Pool) (sites : List Site)
    (canonical : ∀ site ∈ sites, ∃ node, Zcash.Pools.Orchard.Statement.decodeBase site.field.value = some node) :
    ∃ nodes, sites.mapM (modernLeaf pool) = .ok nodes := by
  induction sites with
  | nil => exact ⟨[], rfl⟩
  | cons site rest ih =>
    obtain ⟨node, head⟩ := canonical site (by simp)
    obtain ⟨nodes, tail⟩ := ih (by
      intro entry member
      exact canonical entry (by simp [member]))
    exact ⟨node :: nodes, by
      simp [List.mapM_cons, modernLeaf, head, tail, bind, pure, Except.bind, Except.pure]⟩

/-- Completeness of hash-free preparation under explicit cache geometry,
canonical source nodes, capacity and operational resource bounds. Root
consistency is subsequently checked by the construction plans. -/
theorem prepare_exists (s : State) (rows : List Events)
    (sf : Zcash.Pools.Orchard.NoteTree.Frontier Zcash.Pools.Sapling.NoteTree.Node Zcash.Pools.Sapling.NoteTree.depth)
    (ofr ifr : Zcash.Pools.Orchard.NoteTree.Frontier Zcash.Pools.Orchard.NoteTree.Node Zcash.Pools.Orchard.NoteTree.depth)
    (saplingActivation : s.sapling.active = false → s.sapling.current = SaplingTreeValidation.initialTree s.profile)
    (orchardActivation : s.orchard.active = false → s.orchard.current = emptyOrchardState.current)
    (ironwoodActivation : s.ironwood.active = false → s.ironwood.current = emptyOrchardState.current)
    (saplingFormat : Zcash.Pools.Sapling.NoteTree.Codec.Format s.sapling.current.frontier sf)
    (orchardFormat : Zcash.Pools.Orchard.NoteTree.Codec.Format s.orchard.current.frontier ofr)
    (ironwoodFormat : Zcash.Pools.Orchard.NoteTree.Codec.Format s.ironwood.current.frontier ifr)
    (saplingCount : sf.count = s.sapling.current.leafCount)
    (orchardCount : ofr.count = s.orchard.current.leafCount)
    (ironwoodCount : ifr.count = s.ironwood.current.leafCount)
    (saplingBound : sf.count + (commitments .sapling rows).length ≤
      Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Sapling.NoteTree.depth)
    (orchardBound : ofr.count + (commitments .orchard rows).length ≤
      Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Orchard.NoteTree.depth)
    (ironwoodBound : ifr.count + (commitments .ironwood rows).length ≤
      Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Orchard.NoteTree.depth)
    (saplingResource : (commitments .sapling rows).length ≤ SaplingTreeStaged.maxCommitments)
    (modernResource : (commitments .orchard rows).length + (commitments .ironwood rows).length ≤ NoteTreeStaged.maxCommitments)
    (saplingCanonical : ∀ site ∈ commitments .sapling rows,
      ∃ node, Zcash.Pools.Sapling.Statement.decodeBase site.field.value = some node)
    (orchardCanonical : ∀ site ∈ commitments .orchard rows,
      ∃ node, Zcash.Pools.Orchard.Statement.decodeBase site.field.value = some node)
    (ironwoodCanonical : ∀ site ∈ commitments .ironwood rows,
      ∃ node, Zcash.Pools.Orchard.Statement.decodeBase site.field.value = some node) :
    ∃ inputs, prepare s rows = .ok inputs := by
  have sa : ¬(s.sapling.active = false ∧ s.sapling.current ≠ SaplingTreeValidation.initialTree s.profile) :=
    fun h => h.2 (saplingActivation h.1)
  have oa : ¬(s.orchard.active = false ∧ s.orchard.current ≠ emptyOrchardState.current) :=
    fun h => h.2 (orchardActivation h.1)
  have ia : ¬(s.ironwood.active = false ∧ s.ironwood.current ≠ emptyOrchardState.current) :=
    fun h => h.2 (ironwoodActivation h.1)
  have sc : SaplingTreeValidation.checkParent s.profile s.sapling = .ok sf := by
    simp [SaplingTreeValidation.checkParent, sa,
      Zcash.Pools.Sapling.NoteTree.Codec.decode_iff.mpr saplingFormat, saplingCount,
      bind, pure, Except.bind, Except.pure, Except.mapError]
  have oc : NoteTreeValidation.checkParent .orchard s.orchard = .ok ofr := by
    simp [NoteTreeValidation.checkParent, oa,
      Zcash.Pools.Orchard.NoteTree.Codec.decode_iff.mpr orchardFormat, orchardCount,
      bind, pure, Except.bind, Except.pure, Except.mapError]
  have ic : NoteTreeValidation.checkParent .ironwood s.ironwood = .ok ifr := by
    simp [NoteTreeValidation.checkParent, ia,
      Zcash.Pools.Orchard.NoteTree.Codec.decode_iff.mpr ironwoodFormat, ironwoodCount,
      bind, pure, Except.bind, Except.pure, Except.mapError]
  obtain ⟨sl, sd⟩ := sapling_decode_exists _ saplingCanonical
  obtain ⟨ol, od⟩ := modern_decode_exists .orchard _ orchardCanonical
  obtain ⟨il, id⟩ := modern_decode_exists .ironwood _ ironwoodCanonical
  refine ⟨⟨⟨s.sapling.current, sf, sl, s.profile.consensus.genesis.emptySaplingRoot⟩,
    ⟨.orchard, s.orchard.current, ofr, ol⟩, ⟨.ironwood, s.ironwood.current, ifr, il⟩⟩, ?_⟩
  simp [prepare, prepareModern, Nat.not_lt.mpr saplingResource, Nat.not_lt.mpr modernResource,
    sc, oc, ic, Nat.not_lt.mpr saplingBound, Nat.not_lt.mpr orchardBound, Nat.not_lt.mpr ironwoodBound,
    sd, od, id, bind, pure, Except.bind, Except.pure, Except.mapError]

theorem prepare_checks {s : State} {rows : List Events} {inputs : Inputs}
    (ok : prepare s rows = .ok inputs) :
    inputs.sapling.parent = s.sapling.current ∧
    inputs.sapling.initialRoot = s.profile.consensus.genesis.emptySaplingRoot ∧
    SaplingTreeValidation.checkParent s.profile s.sapling = .ok inputs.sapling.frontier ∧
    (commitments .sapling rows).mapM saplingLeaf = .ok inputs.sapling.leaves ∧
    inputs.sapling.frontier.count + (commitments .sapling rows).length ≤
      Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Sapling.NoteTree.depth ∧
    (commitments .sapling rows).length ≤ SaplingTreeStaged.maxCommitments ∧
    (commitments .orchard rows).length + (commitments .ironwood rows).length ≤ NoteTreeStaged.maxCommitments ∧
    prepareModern .orchard s.orchard (commitments .orchard rows) = .ok inputs.orchard ∧
    prepareModern .ironwood s.ironwood (commitments .ironwood rows) = .ok inputs.ironwood := by
  by_cases resourceS : (commitments .sapling rows).length ≤ SaplingTreeStaged.maxCommitments
  · by_cases resourceM : (commitments .orchard rows).length + (commitments .ironwood rows).length ≤
        NoteTreeStaged.maxCommitments
    · cases checked : SaplingTreeValidation.checkParent s.profile s.sapling with
      | error e =>
        simp [prepare, Nat.not_lt.mpr resourceS, Nat.not_lt.mpr resourceM, checked,
          bind, Except.bind, Except.mapError] at ok
      | ok frontier =>
        by_cases fits : frontier.count + (commitments .sapling rows).length ≤
            Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Sapling.NoteTree.depth
        · cases decoded : (commitments .sapling rows).mapM saplingLeaf with
          | error e =>
            simp [prepare, Nat.not_lt.mpr resourceS, Nat.not_lt.mpr resourceM, checked,
              Nat.not_lt.mpr fits, decoded, bind, Except.bind, Except.mapError] at ok
          | ok leaves =>
            cases orchard : prepareModern .orchard s.orchard (commitments .orchard rows) with
            | error e =>
              simp [prepare, Nat.not_lt.mpr resourceS, Nat.not_lt.mpr resourceM, checked,
                Nat.not_lt.mpr fits, decoded, orchard, bind, Except.bind, Except.mapError] at ok
            | ok oi =>
              cases ironwood : prepareModern .ironwood s.ironwood (commitments .ironwood rows) with
              | error e =>
                simp [prepare, Nat.not_lt.mpr resourceS, Nat.not_lt.mpr resourceM, checked,
                  Nat.not_lt.mpr fits, decoded, orchard, ironwood, bind, Except.bind, Except.mapError] at ok
              | ok ii =>
                simp [prepare, Nat.not_lt.mpr resourceS, Nat.not_lt.mpr resourceM, checked,
                  Nat.not_lt.mpr fits, decoded, orchard, ironwood, bind, pure,
                  Except.bind, Except.pure, Except.mapError] at ok
                subst inputs
                simp [checked, decoded, fits, resourceS, resourceM, orchard, ironwood]
        · simp [prepare, Nat.not_lt.mpr resourceS, Nat.not_lt.mpr resourceM, checked,
            Nat.lt_of_not_ge fits, bind, Except.bind, Except.mapError] at ok
    · simp [prepare, Nat.not_lt.mpr resourceS, Nat.lt_of_not_ge resourceM, bind, Except.bind] at ok
  · simp [prepare, Nat.lt_of_not_ge resourceS, bind, Except.bind] at ok

theorem prepare_sources {s : State} {rows : List Events} {inputs : Inputs}
    (ok : prepare s rows = .ok inputs) :
    inputs.sapling.leaves.map Zcash.Pools.Sapling.Statement.encodeBase =
      (commitments .sapling rows).map (fun site => site.field.value) ∧
    inputs.sapling.frontier.count + inputs.sapling.leaves.length ≤
      Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Sapling.NoteTree.depth ∧
    inputs.sapling.leaves.length ≤ SaplingTreeStaged.maxCommitments ∧
    (inputs.orchard.leaves.length + inputs.ironwood.leaves.length ≤ NoteTreeStaged.maxCommitments) ∧
    inputs.orchard.pool = .orchard ∧ inputs.orchard.parent = s.orchard.current ∧
    inputs.orchard.leaves.map Zcash.Pools.Orchard.Statement.encodeBase =
      (commitments .orchard rows).map (fun site => site.field.value) ∧
    inputs.orchard.frontier.count + inputs.orchard.leaves.length ≤
      Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Orchard.NoteTree.depth ∧
    inputs.ironwood.pool = .ironwood ∧ inputs.ironwood.parent = s.ironwood.current ∧
    inputs.ironwood.leaves.map Zcash.Pools.Orchard.Statement.encodeBase =
      (commitments .ironwood rows).map (fun site => site.field.value) ∧
    inputs.ironwood.frontier.count + inputs.ironwood.leaves.length ≤
      Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Orchard.NoteTree.depth := by
  obtain ⟨_, _, _, decoded, fits, resourceS, resourceM, orchard, ironwood⟩ := prepare_checks ok
  have se := sapling_leaves_exact decoded
  have oc := prepareModern_checks orchard
  have ic := prepareModern_checks ironwood
  have sl : inputs.sapling.leaves.length = (commitments .sapling rows).length := by
    simpa using congrArg List.length se
  have ol : inputs.orchard.leaves.length = (commitments .orchard rows).length := by
    simpa using congrArg List.length oc.2.2.2.1
  have il : inputs.ironwood.leaves.length = (commitments .ironwood rows).length := by
    simpa using congrArg List.length ic.2.2.2.1
  simp_all

theorem prepare_geometry {s : State} {rows : List Events} {inputs : Inputs}
    (ok : prepare s rows = .ok inputs) :
    Zcash.Pools.Sapling.NoteTree.Codec.Format inputs.sapling.parent.frontier inputs.sapling.frontier ∧
    inputs.sapling.frontier.count = inputs.sapling.parent.leafCount ∧
    Zcash.Pools.Orchard.NoteTree.Codec.Format inputs.orchard.parent.frontier inputs.orchard.frontier ∧
    inputs.orchard.frontier.count = inputs.orchard.parent.leafCount ∧
    Zcash.Pools.Orchard.NoteTree.Codec.Format inputs.ironwood.parent.frontier inputs.ironwood.frontier ∧
    inputs.ironwood.frontier.count = inputs.ironwood.parent.leafCount := by
  obtain ⟨parent, _, checked, _, _, _, _, orchard, ironwood⟩ := prepare_checks ok
  have sc := SaplingTreeValidation.checkParent_sound checked
  have oc := prepareModern_checks orchard
  have ic := prepareModern_checks ironwood
  have og := NoteTreeValidation.checkParent_sound oc.2.2.1
  have ig := NoteTreeValidation.checkParent_sound ic.2.2.1
  simpa [parent, oc.2.1, ic.2.1] using
    (show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨sc.2.1, sc.2.2, og.2.1, og.2.2, ig.2.1, ig.2.2⟩)

theorem prepare_capacity {s : State} {rows : List Events} {inputs : Inputs}
    (prepared : prepare s rows = .ok inputs) :
    s.sapling.current.leafCount + (commitments .sapling rows).length ≤
      Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Sapling.NoteTree.depth ∧
    s.orchard.current.leafCount + (commitments .orchard rows).length ≤
      Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Orchard.NoteTree.depth ∧
    s.ironwood.current.leafCount + (commitments .ironwood rows).length ≤
      Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Orchard.NoteTree.depth := by
  have sources := prepare_sources prepared
  have geometry := prepare_geometry prepared
  have checks := prepare_checks prepared
  have sl := congrArg List.length sources.1
  have ol := congrArg List.length sources.2.2.2.2.2.2.1
  have il := congrArg List.length sources.2.2.2.2.2.2.2.2.2.2.1
  simp only [List.length_map] at sl ol il
  refine ⟨?_, ?_, ?_⟩
  · simpa [geometry.2.1, checks.1, sl] using sources.2.1
  · simpa [geometry.2.2.2.1, sources.2.2.2.2.2.1, ol] using sources.2.2.2.2.2.2.2.1
  · simpa [geometry.2.2.2.2.2, sources.2.2.2.2.2.2.2.2.2.1, il] using
      sources.2.2.2.2.2.2.2.2.2.2.2

/-- One-past-capacity cannot prepare, including when the supplied parent
is already full. The inclusive bound still allows a full parent with no
new sites. -/
theorem prepare_over_capacity (s : State) (rows : List Events) (pool : Pool)
    (overflow : (pool.parent s).current.leafCount + (commitments pool rows).length >
      Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Orchard.NoteTree.depth) :
    ∃ error, prepare s rows = .error error := by
  cases h : prepare s rows with
  | error e => exact ⟨e, rfl⟩
  | ok inputs =>
    have bounds := prepare_capacity h
    cases pool <;> simp [Pool.parent, Zcash.Pools.Sapling.NoteTree.depth,
      Zcash.Pools.Orchard.NoteTree.depth] at overflow bounds <;> omega

/-- Given represented retained parents and agreement on the selected empty
roots, preparation's checked geometry and capacity imply pure construction
of the three ordered extensions. -/
theorem construct_exists
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    {s : State} {rows : List Events} {inputs : Inputs}
    (prepared : prepare s rows = .ok inputs)
    (oldS : List Zcash.Pools.Sapling.NoteTree.Node)
    (oldO oldI : List Zcash.Pools.Orchard.NoteTree.Node)
    (repS : SaplingTreeValidation.TreeRepresents pedersen oldS inputs.sapling.parent)
    (repO : NoteTreeValidation.TreeRepresents sinsemilla oldO inputs.orchard.parent)
    (repI : NoteTreeValidation.TreeRepresents sinsemilla oldI inputs.ironwood.parent)
    (initialS : SaplingTreeValidation.InitialRootAgreement pedersen s.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement sinsemilla) :
    ∃ result, construct pedersen sinsemilla inputs = .ok result ∧
      SaplingTreeValidation.TreeRepresents pedersen (oldS ++ inputs.sapling.leaves) result.sapling ∧
      NoteTreeValidation.TreeRepresents sinsemilla (oldO ++ inputs.orchard.leaves) result.orchard ∧
      NoteTreeValidation.TreeRepresents sinsemilla (oldI ++ inputs.ironwood.leaves) result.ironwood := by
  have sources := prepare_sources prepared
  have geometry := prepare_geometry prepared
  have checks := prepare_checks prepared
  have rootS : Zcash.Pools.Sapling.Statement.encodeBase
      (Zcash.Pools.Sapling.NoteTree.referenceRoot pedersen []) = inputs.sapling.initialRoot := by
    rw [checks.2.1, initialS.1]
  obtain ⟨sapling, sa, sr⟩ := SaplingTreeValidation.build_exists pedersen inputs.sapling oldS
    repS geometry.1 sources.2.1 rootS
  obtain ⟨orchard, oa, orp⟩ := NoteTreeValidation.buildPool_exists sinsemilla inputs.orchard oldO
    repO geometry.2.2.1 sources.2.2.2.2.2.2.2.1
  obtain ⟨ironwood, ia, irp⟩ := NoteTreeValidation.buildPool_exists sinsemilla inputs.ironwood oldI
    repI geometry.2.2.2.2.1 sources.2.2.2.2.2.2.2.2.2.2.2
  have rootM : Zcash.Pools.Orchard.Statement.encodeBase
      (Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) NoteTreeValidation.emptyRoots).root =
      Zcash.Pools.Orchard.Historical.emptyRoot := by
    rw [(NoteTreeValidation.emptyRoots_correct sinsemilla).root]
    exact initialM
  refine ⟨⟨sapling, orchard, ironwood⟩, ?_, sr, orp, irp⟩
  simp [construct, saplingPlan, modernPlan, Plan.eval_bind, Plan.eval_pure, sa, oa, ia, rootM,
    Except.bind, Except.pure, Except.mapError]
  rfl

theorem sapling_build_empty
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) (input : SaplingTreeValidation.Input)
    (built : TreeState) (empty : input.leaves = [])
    (success : Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen)
      (SaplingTreeValidation.build input) = .ok built) :
    built = input.parent := by
  simp [SaplingTreeValidation.build, Plan.eval_bind, Plan.eval_pure, empty] at success
  split at success <;> simp_all
  split at success <;> simp_all

theorem modern_build_empty
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla) (input : NoteTreeValidation.Input)
    (built : TreeState) (empty : input.leaves = [])
    (success : Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla)
      (NoteTreeValidation.buildPool
        (Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) NoteTreeValidation.emptyRoots) input) = .ok built) :
    built = input.parent := by
  simp [NoteTreeValidation.buildPool, Plan.eval_bind, Plan.eval_pure, empty] at success
  split at success <;> simp_all

theorem sapling_plan_parts (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) (inputs : Inputs)
    {built : TreeState}
    (success : Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen) (saplingPlan inputs) = .ok built) :
    Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen)
      (SaplingTreeValidation.build inputs.sapling) = .ok built := by
  cases h : Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen)
      (SaplingTreeValidation.build inputs.sapling) with
  | error e => simp [saplingPlan, Plan.eval_bind, Plan.eval_pure, h, Except.mapError] at success
  | ok tree =>
    simp [saplingPlan, Plan.eval_bind, Plan.eval_pure, h, Except.mapError] at success
    simp [h, success]

theorem modern_plan_parts (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla) (inputs : Inputs)
    {orchard ironwood : TreeState}
    (success : Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) (modernPlan inputs) =
      .ok (orchard, ironwood)) :
    Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla)
      (NoteTreeValidation.buildPool
        (Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) NoteTreeValidation.emptyRoots) inputs.orchard) = .ok orchard ∧
    Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla)
      (NoteTreeValidation.buildPool
        (Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) NoteTreeValidation.emptyRoots) inputs.ironwood) = .ok ironwood := by
  let empty := Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) NoteTreeValidation.emptyRoots
  by_cases root : Zcash.Pools.Orchard.Statement.encodeBase empty.root = Zcash.Pools.Orchard.Historical.emptyRoot
  · cases oa : Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla)
        (NoteTreeValidation.buildPool empty inputs.orchard) with
    | error e => simp [empty] at root oa; simp [modernPlan, Plan.eval_bind, Plan.eval_pure, root, oa] at success
    | ok o =>
      cases ia : Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla)
          (NoteTreeValidation.buildPool empty inputs.ironwood) with
      | error e => simp [empty] at root oa ia; simp [modernPlan, Plan.eval_bind, Plan.eval_pure, root, oa, ia] at success
      | ok i =>
        simp [empty] at root oa ia
        simp [modernPlan, Plan.eval_bind, Plan.eval_pure, root, oa, ia] at success
        simp_all [empty]
  · simp [empty] at root
    simp [modernPlan, Plan.eval_bind, Plan.eval_pure, root] at success

/-- Empty appends preserve each complete parent tree object, including its
original serialized frontier bytes, whenever construction succeeds. -/
theorem construct_empty
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (inputs : Inputs) (result : Triple TreeState)
    (success : construct pedersen sinsemilla inputs = .ok result) :
    (inputs.sapling.leaves = [] → result.sapling = inputs.sapling.parent) ∧
    (inputs.orchard.leaves = [] → result.orchard = inputs.orchard.parent) ∧
    (inputs.ironwood.leaves = [] → result.ironwood = inputs.ironwood.parent) := by
  cases sa : Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen) (saplingPlan inputs) with
  | error e => simp [construct, sa, bind, Except.bind] at success
  | ok sapling =>
    cases ma : Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) (modernPlan inputs) with
    | error e => simp [construct, sa, ma, bind, Except.bind] at success
    | ok pair =>
      cases pair with
      | mk orchard ironwood =>
        simp only [construct, sa, ma, bind, pure, Except.bind, Except.pure] at success
        have eq := Except.ok.inj success
        subst result
        obtain ⟨oa, ia⟩ := modern_plan_parts sinsemilla inputs ma
        exact ⟨fun h => sapling_build_empty pedersen _ _ h (sapling_plan_parts pedersen inputs sa),
          fun h => modern_build_empty sinsemilla _ _ h oa,
          fun h => modern_build_empty sinsemilla _ _ h ia⟩

theorem construct_represents
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    {s : State} {rows : List Events} {inputs : Inputs} (prepared : prepare s rows = .ok inputs)
    (oldS : List Zcash.Pools.Sapling.NoteTree.Node) (oldO oldI : List Zcash.Pools.Orchard.NoteTree.Node)
    (repS : SaplingTreeValidation.TreeRepresents pedersen oldS inputs.sapling.parent)
    (repO : NoteTreeValidation.TreeRepresents sinsemilla oldO inputs.orchard.parent)
    (repI : NoteTreeValidation.TreeRepresents sinsemilla oldI inputs.ironwood.parent)
    {result : Triple TreeState} (success : construct pedersen sinsemilla inputs = .ok result) :
    SaplingTreeValidation.TreeRepresents pedersen (oldS ++ inputs.sapling.leaves) result.sapling ∧
    NoteTreeValidation.TreeRepresents sinsemilla (oldO ++ inputs.orchard.leaves) result.orchard ∧
    NoteTreeValidation.TreeRepresents sinsemilla (oldI ++ inputs.ironwood.leaves) result.ironwood := by
  have geometry := prepare_geometry prepared
  cases sa : Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen) (saplingPlan inputs) with
  | error e => simp [construct, sa, bind, Except.bind] at success
  | ok sapling =>
    cases ma : Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) (modernPlan inputs) with
    | error e => simp [construct, sa, ma, bind, Except.bind] at success
    | ok pair =>
      cases pair with
      | mk orchard ironwood =>
        simp only [construct, sa, ma, bind, pure, Except.bind, Except.pure] at success
        have eq := Except.ok.inj success
        subst result
        obtain ⟨oa, ia⟩ := modern_plan_parts sinsemilla inputs ma
        exact ⟨SaplingTreeValidation.build_represents repS geometry.1 (sapling_plan_parts pedersen inputs sa),
          NoteTreeValidation.buildPool_represents repO
            (Zcash.Pools.Orchard.NoteTree.Codec.decode_iff.mpr geometry.2.2.1) oa,
          NoteTreeValidation.buildPool_represents repI
            (Zcash.Pools.Orchard.NoteTree.Codec.decode_iff.mpr geometry.2.2.2.2.1) ia⟩

theorem construct_counts
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    {s : State} {rows : List Events} {inputs : Inputs} (prepared : prepare s rows = .ok inputs)
    (oldS : List Zcash.Pools.Sapling.NoteTree.Node) (oldO oldI : List Zcash.Pools.Orchard.NoteTree.Node)
    (repS : SaplingTreeValidation.TreeRepresents pedersen oldS inputs.sapling.parent)
    (repO : NoteTreeValidation.TreeRepresents sinsemilla oldO inputs.orchard.parent)
    (repI : NoteTreeValidation.TreeRepresents sinsemilla oldI inputs.ironwood.parent)
    {result : Triple TreeState} (success : construct pedersen sinsemilla inputs = .ok result) :
    result.sapling.leafCount = s.sapling.current.leafCount + (commitments .sapling rows).length ∧
    result.orchard.leafCount = s.orchard.current.leafCount + (commitments .orchard rows).length ∧
    result.ironwood.leafCount = s.ironwood.current.leafCount + (commitments .ironwood rows).length := by
  obtain ⟨sr, orp, irp⟩ := construct_represents pedersen sinsemilla prepared oldS oldO oldI repS repO repI success
  obtain ⟨_, _, oldSc, _, _⟩ := repS
  obtain ⟨_, _, oldOc, _, _⟩ := repO
  obtain ⟨_, _, oldIc, _, _⟩ := repI
  obtain ⟨_, _, newSc, _, _⟩ := sr
  obtain ⟨_, _, newOc, _, _⟩ := orp
  obtain ⟨_, _, newIc, _, _⟩ := irp
  have source := prepare_sources prepared
  have checks := prepare_checks prepared
  have sl := congrArg List.length source.1
  have ol := congrArg List.length source.2.2.2.2.2.2.1
  have il := congrArg List.length source.2.2.2.2.2.2.2.2.2.2.1
  simp only [List.length_map] at sl ol il
  simp only [List.length_append] at newSc newOc newIc
  simp_all

/-- Absence of events means absence of decoded leaves, including for a
full parent tree; no frontier normalization is performed. -/
theorem prepare_empty {s : State} {rows : List Events} {inputs : Inputs}
    (prepared : prepare s rows = .ok inputs) :
    (commitments .sapling rows = [] → inputs.sapling.leaves = []) ∧
    (commitments .orchard rows = [] → inputs.orchard.leaves = []) ∧
    (commitments .ironwood rows = [] → inputs.ironwood.leaves = []) := by
  have source := prepare_sources prepared
  constructor
  · intro h
    have length := congrArg List.length source.1
    simp [h] at length
    exact length
  constructor
  · intro h
    have length := congrArg List.length source.2.2.2.2.2.2.1
    simp [h] at length
    exact length
  · intro h
    have length := congrArg List.length source.2.2.2.2.2.2.2.2.2.2.1
    simp [h] at length
    exact length

/-- A staged success agrees with the pure construction when each granular
compression exchange is truthful. This assumes no whole-tree receipt. -/
theorem run_agrees
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (modernExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    (modernTruth : NoteTreeStaged.Truthful sinsemilla modernExchange)
    (saplingContext : SaplingTreeStaged.Context) (modernContext : NoteTreeStaged.Context)
    (inputs : Inputs) (result : Triple TreeState)
    (accepted : run (m := Id) saplingExchange modernExchange saplingContext modernContext inputs = .ok result) :
    construct pedersen sinsemilla inputs = .ok result := by
  cases hs : SaplingTreeStaged.run (m := Id) saplingExchange saplingContext (saplingPlan inputs) with
  | error e => simp [run, hs] at accepted
  | ok sr =>
    cases sr with
    | error e => simp [run, hs] at accepted
    | ok sapling =>
      cases hm : NoteTreeStaged.run (m := Id) modernExchange modernContext (modernPlan inputs) with
      | error e => simp [run, hs, hm] at accepted
      | ok mr =>
        cases mr with
        | error e => simp [run, hs, hm] at accepted
        | ok pair =>
          cases pair with
          | mk orchard ironwood =>
            have sa := SaplingTreeStaged.run_sound saplingTruth saplingContext hs
            have ma := NoteTreeStaged.run_sound modernTruth modernContext hm
            simp only [run, hs, hm, bind, pure] at accepted
            have eq := Except.ok.inj accepted
            simp [construct, sa, ma, bind, pure, Except.bind, Except.pure, eq]

theorem staged_represents
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (modernExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    (modernTruth : NoteTreeStaged.Truthful sinsemilla modernExchange)
    (saplingContext : SaplingTreeStaged.Context) (modernContext : NoteTreeStaged.Context)
    {s : State} {rows : List Events} {inputs : Inputs} (prepared : prepare s rows = .ok inputs)
    (oldS : List Zcash.Pools.Sapling.NoteTree.Node) (oldO oldI : List Zcash.Pools.Orchard.NoteTree.Node)
    (repS : SaplingTreeValidation.TreeRepresents pedersen oldS inputs.sapling.parent)
    (repO : NoteTreeValidation.TreeRepresents sinsemilla oldO inputs.orchard.parent)
    (repI : NoteTreeValidation.TreeRepresents sinsemilla oldI inputs.ironwood.parent)
    {result : Triple TreeState}
    (accepted : run (m := Id) saplingExchange modernExchange saplingContext modernContext inputs = .ok result) :
    SaplingTreeValidation.TreeRepresents pedersen (oldS ++ inputs.sapling.leaves) result.sapling ∧
    NoteTreeValidation.TreeRepresents sinsemilla (oldO ++ inputs.orchard.leaves) result.orchard ∧
    NoteTreeValidation.TreeRepresents sinsemilla (oldI ++ inputs.ironwood.leaves) result.ironwood :=
  construct_represents pedersen sinsemilla prepared oldS oldO oldI repS repO repI
    (run_agrees pedersen sinsemilla saplingExchange modernExchange saplingTruth modernTruth
      saplingContext modernContext inputs result accepted)

theorem staged_counts
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (modernExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    (modernTruth : NoteTreeStaged.Truthful sinsemilla modernExchange)
    (saplingContext : SaplingTreeStaged.Context) (modernContext : NoteTreeStaged.Context)
    {s : State} {rows : List Events} {inputs : Inputs} (prepared : prepare s rows = .ok inputs)
    (oldS : List Zcash.Pools.Sapling.NoteTree.Node) (oldO oldI : List Zcash.Pools.Orchard.NoteTree.Node)
    (repS : SaplingTreeValidation.TreeRepresents pedersen oldS inputs.sapling.parent)
    (repO : NoteTreeValidation.TreeRepresents sinsemilla oldO inputs.orchard.parent)
    (repI : NoteTreeValidation.TreeRepresents sinsemilla oldI inputs.ironwood.parent)
    {result : Triple TreeState}
    (accepted : run (m := Id) saplingExchange modernExchange saplingContext modernContext inputs = .ok result) :
    result.sapling.leafCount = s.sapling.current.leafCount + (commitments .sapling rows).length ∧
    result.orchard.leafCount = s.orchard.current.leafCount + (commitments .orchard rows).length ∧
    result.ironwood.leafCount = s.ironwood.current.leafCount + (commitments .ironwood rows).length :=
  construct_counts pedersen sinsemilla prepared oldS oldO oldI repS repO repI
    (run_agrees pedersen sinsemilla saplingExchange modernExchange saplingTruth modernTruth
      saplingContext modernContext inputs result accepted)

theorem staged_empty
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (modernExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    (modernTruth : NoteTreeStaged.Truthful sinsemilla modernExchange)
    (saplingContext : SaplingTreeStaged.Context) (modernContext : NoteTreeStaged.Context)
    (inputs : Inputs) (result : Triple TreeState)
    (accepted : run (m := Id) saplingExchange modernExchange saplingContext modernContext inputs = .ok result) :
    (inputs.sapling.leaves = [] → result.sapling = inputs.sapling.parent) ∧
    (inputs.orchard.leaves = [] → result.orchard = inputs.orchard.parent) ∧
    (inputs.ironwood.leaves = [] → result.ironwood = inputs.ironwood.parent) := by
  exact construct_empty pedersen sinsemilla inputs result
    (run_agrees pedersen sinsemilla saplingExchange modernExchange saplingTruth modernTruth
      saplingContext modernContext inputs result accepted)

theorem staged_empty_events
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (modernExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    (modernTruth : NoteTreeStaged.Truthful sinsemilla modernExchange)
    (saplingContext : SaplingTreeStaged.Context) (modernContext : NoteTreeStaged.Context)
    {s : State} {rows : List Events} {inputs : Inputs} (prepared : prepare s rows = .ok inputs)
    {result : Triple TreeState}
    (accepted : run (m := Id) saplingExchange modernExchange saplingContext modernContext inputs = .ok result) :
    (commitments .sapling rows = [] → result.sapling = s.sapling.current) ∧
    (commitments .orchard rows = [] → result.orchard = s.orchard.current) ∧
    (commitments .ironwood rows = [] → result.ironwood = s.ironwood.current) := by
  have empty := prepare_empty prepared
  have checks := prepare_checks prepared
  have sources := prepare_sources prepared
  have preserved := staged_empty pedersen sinsemilla saplingExchange modernExchange saplingTruth modernTruth
    saplingContext modernContext inputs result accepted
  exact ⟨fun h => (preserved.1 (empty.1 h)).trans checks.1,
    fun h => (preserved.2.1 (empty.2.1 h)).trans sources.2.2.2.2.2.1,
    fun h => (preserved.2.2 (empty.2.2 h)).trans sources.2.2.2.2.2.2.2.2.2.1⟩

theorem sapling_plan_positions (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) (inputs : Inputs)
    (bound : inputs.sapling.frontier.count + inputs.sapling.leaves.length ≤
      Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Sapling.NoteTree.depth) :
    SaplingTreeStaged.PositionsBounded pedersen (saplingPlan inputs) := by
  apply TreeRoundBounds.bind _ _ _ _ (SaplingTreeValidation.build_positions pedersen inputs.sapling bound)
  trivial

theorem sapling_plan_cost (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) (inputs : Inputs) :
    Plan.cost (Zcash.Pools.Sapling.NoteTree.combine pedersen) (saplingPlan inputs) ≤
      Zcash.Pools.Sapling.NoteTree.depth * (3 + inputs.sapling.leaves.length) := by
  have cost := SaplingTreeValidation.build_cost pedersen inputs.sapling
  simpa only [saplingPlan, Plan.cost_bind, Plan.cost_pure, Nat.add_zero] using cost

theorem modern_pool_positions (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (empty : Zcash.Pools.Orchard.NoteTree.EmptyRoots Zcash.Pools.Orchard.NoteTree.Node Zcash.Pools.Orchard.NoteTree.depth)
    (input : NoteTreeValidation.Input)
    (bound : input.frontier.count + input.leaves.length ≤
      Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Orchard.NoteTree.depth) :
    NoteTreeStaged.PositionsBounded sinsemilla (NoteTreeValidation.buildPool empty input) := by
  open Zcash.Pools.Orchard.NoteTree in
  apply TreeRoundBounds.bind (combine sinsemilla) _ _ _ (TreeRoundBounds.root (combine sinsemilla) _ _ (by
    simp only [NoteTreeStaged.Site.position]; have h := input.frontier.count_le; have p := capacity_pos depth; omega) _ _)
  split
  · trivial
  · split
    · trivial
    · apply TreeRoundBounds.bind (combine sinsemilla) _ _ _ (TreeRoundBounds.many (combine sinsemilla) _
        (NoteTreeStaged.Site.append input.pool) (by intro position h; simpa [NoteTreeStaged.Site.position] using h) _ _ bound)
      split
      · trivial
      · rename_i next _
        apply TreeRoundBounds.bind (combine sinsemilla) _ _ _ (TreeRoundBounds.root (combine sinsemilla) _ _ (by
          simp only [NoteTreeStaged.Site.position]; have h := next.count_le; have p := capacity_pos depth; omega) _ _)
        trivial

theorem modern_plan_positions (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla) (inputs : Inputs)
    (orchard : inputs.orchard.frontier.count + inputs.orchard.leaves.length ≤
      Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Orchard.NoteTree.depth)
    (ironwood : inputs.ironwood.frontier.count + inputs.ironwood.leaves.length ≤
      Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Orchard.NoteTree.depth) :
    NoteTreeStaged.PositionsBounded sinsemilla (modernPlan inputs) := by
  open Zcash.Pools.Orchard.NoteTree in
  apply TreeRoundBounds.bind (combine sinsemilla) _ NoteTreeValidation.emptyRoots _
    (TreeRoundBounds.empty (combine sinsemilla) _ NoteTreeStaged.Site.empty
      (by simp [NoteTreeStaged.Site.position, capacity, depth]) uncommitted depth (Nat.le_refl depth))
  split
  · trivial
  · apply TreeRoundBounds.bind (combine sinsemilla) _ _ _ (modern_pool_positions sinsemilla _ _ orchard)
    split
    · trivial
    · apply TreeRoundBounds.bind (combine sinsemilla) _ _ _ (modern_pool_positions sinsemilla _ _ ironwood)
      split <;> trivial

theorem modern_plan_cost (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla) (inputs : Inputs) :
    Plan.cost (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) (modernPlan inputs) ≤
      Zcash.Pools.Orchard.NoteTree.depth * (5 + inputs.orchard.leaves.length + inputs.ironwood.leaves.length) := by
  open Zcash.Pools.Orchard.NoteTree in
  have initial : Plan.cost (combine sinsemilla) NoteTreeValidation.emptyRoots = depth :=
    EmptyRoots.build_cost _ _ _ _ _
  have orchard := NoteTreeValidation.buildPool_cost sinsemilla
    (Plan.eval (combine sinsemilla) NoteTreeValidation.emptyRoots) inputs.orchard
  have ironwood := NoteTreeValidation.buildPool_cost sinsemilla
    (Plan.eval (combine sinsemilla) NoteTreeValidation.emptyRoots) inputs.ironwood
  simp only [Nat.mul_add] at orchard ironwood
  simp only [modernPlan, Nat.mul_add, Plan.cost_bind, initial]
  split
  · simp only [Plan.cost_pure]; omega
  · simp only [Plan.cost_bind]
    split
    · simp only [Plan.cost_pure]; omega
    · simp only [Plan.cost_bind]
      split <;> simp only [Plan.cost_pure] <;> omega

/-- Ideal granular exchanges complete the two plans under explicit scheduler
position and cost bounds. These bounds are not a claim of provider liveness. -/
theorem sapling_ideal (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (context : SaplingTreeStaged.Context) (job : context.job < 2 ^ 64) (inputs : Inputs)
    (positions : SaplingTreeStaged.PositionsBounded pedersen (saplingPlan inputs))
    (budget : Plan.cost (Zcash.Pools.Sapling.NoteTree.combine pedersen) (saplingPlan inputs) ≤
      SaplingTreeStaged.maxRounds) :
    SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange pedersen) context (saplingPlan inputs) =
      .ok (Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen) (saplingPlan inputs)) :=
  SaplingTreeStaged.run_ideal pedersen context job _ positions budget

theorem modern_ideal (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (context : NoteTreeStaged.Context) (job : context.job < 2 ^ 64) (inputs : Inputs)
    (positions : NoteTreeStaged.PositionsBounded sinsemilla (modernPlan inputs))
    (budget : Plan.cost (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) (modernPlan inputs) ≤
      NoteTreeStaged.maxRounds) :
    NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange sinsemilla) context (modernPlan inputs) =
      .ok (Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) (modernPlan inputs)) :=
  NoteTreeStaged.run_ideal sinsemilla context job _ positions budget

theorem prepare_sapling_ideal (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (context : SaplingTreeStaged.Context) (job : context.job < 2 ^ 64)
    {s : State} {rows : List Events} {inputs : Inputs} (prepared : prepare s rows = .ok inputs) :
    SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange pedersen) context (saplingPlan inputs) =
      .ok (Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen) (saplingPlan inputs)) := by
  have source := prepare_sources prepared
  apply sapling_ideal pedersen context job inputs (sapling_plan_positions pedersen inputs source.2.1)
  apply Nat.le_trans (sapling_plan_cost pedersen inputs)
  unfold SaplingTreeStaged.maxRounds
  exact Nat.mul_le_mul_left _ (by omega)

theorem prepare_modern_ideal (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (context : NoteTreeStaged.Context) (job : context.job < 2 ^ 64)
    {s : State} {rows : List Events} {inputs : Inputs} (prepared : prepare s rows = .ok inputs) :
    NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange sinsemilla) context (modernPlan inputs) =
      .ok (Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) (modernPlan inputs)) := by
  have source := prepare_sources prepared
  apply modern_ideal sinsemilla context job inputs
    (modern_plan_positions sinsemilla inputs source.2.2.2.2.2.2.2.1 source.2.2.2.2.2.2.2.2.2.2.2)
  apply Nat.le_trans (modern_plan_cost sinsemilla inputs)
  unfold NoteTreeStaged.maxRounds
  exact Nat.mul_le_mul_left _ (by omega)

theorem run_ideal_construct
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (saplingContext : SaplingTreeStaged.Context) (modernContext : NoteTreeStaged.Context)
    (jobS : saplingContext.job < 2 ^ 64) (jobM : modernContext.job < 2 ^ 64)
    {s : State} {rows : List Events} {inputs : Inputs} {result : Triple TreeState}
    (prepared : prepare s rows = .ok inputs)
    (constructed : construct pedersen sinsemilla inputs = .ok result) :
    run (m := Id) (SaplingTreeStaged.idealExchange pedersen) (NoteTreeStaged.idealExchange sinsemilla)
      saplingContext modernContext inputs = .ok result := by
  have sa := prepare_sapling_ideal pedersen saplingContext jobS prepared
  have ma := prepare_modern_ideal sinsemilla modernContext jobM prepared
  cases hs : Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen) (saplingPlan inputs) with
  | error e => simp [construct, hs, bind, Except.bind] at constructed
  | ok sapling =>
    cases hm : Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) (modernPlan inputs) with
    | error e => simp [construct, hs, hm, bind, Except.bind] at constructed
    | ok pair =>
      cases pair with
      | mk orchard ironwood =>
        simp only [construct, hs, hm, bind, pure, Except.bind, Except.pure] at constructed
        have eq := Except.ok.inj constructed
        simp [run, sa, ma, hs, hm, bind, pure, eq]

/-- End-to-end supported construction from represented parents with ideal
granular providers and checked original-event input. -/
theorem run_ideal_exists
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (saplingContext : SaplingTreeStaged.Context) (modernContext : NoteTreeStaged.Context)
    (jobS : saplingContext.job < 2 ^ 64) (jobM : modernContext.job < 2 ^ 64)
    {s : State} {rows : List Events} {inputs : Inputs} (prepared : prepare s rows = .ok inputs)
    (oldS : List Zcash.Pools.Sapling.NoteTree.Node)
    (oldO oldI : List Zcash.Pools.Orchard.NoteTree.Node)
    (repS : SaplingTreeValidation.TreeRepresents pedersen oldS inputs.sapling.parent)
    (repO : NoteTreeValidation.TreeRepresents sinsemilla oldO inputs.orchard.parent)
    (repI : NoteTreeValidation.TreeRepresents sinsemilla oldI inputs.ironwood.parent)
    (initialS : SaplingTreeValidation.InitialRootAgreement pedersen s.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement sinsemilla) :
    ∃ result, run (m := Id) (SaplingTreeStaged.idealExchange pedersen) (NoteTreeStaged.idealExchange sinsemilla)
        saplingContext modernContext inputs = .ok result ∧
      SaplingTreeValidation.TreeRepresents pedersen (oldS ++ inputs.sapling.leaves) result.sapling ∧
      NoteTreeValidation.TreeRepresents sinsemilla (oldO ++ inputs.orchard.leaves) result.orchard ∧
      NoteTreeValidation.TreeRepresents sinsemilla (oldI ++ inputs.ironwood.leaves) result.ironwood := by
  obtain ⟨result, pureOk, sapling, orchard, ironwood⟩ :=
    construct_exists pedersen sinsemilla prepared oldS oldO oldI repS repO repI initialS initialM
  exact ⟨result, run_ideal_construct pedersen sinsemilla saplingContext modernContext jobS jobM prepared pureOk,
    sapling, orchard, ironwood⟩

end Zcash.Experimental.NU8.ShieldedState.Trees
