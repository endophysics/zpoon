module

public import Zcash.Chain.Historical.SproutLifecycle.Global

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Types (Hash32)
open Zcash.Validation.Historical
open SproutConstruction (TreeInterprets)

/-- Replay the registration of one key on the newest-first retained spine.
The newest equal root replaces the *entire* value and its lineage, even on a
no-work block. No equality of trees is inferred from equality of roots. -/
inductive AnchorRegistration (root : Hash32) : List Edge → TreeState → List TaggedLeaf → Prop where
  | genesis {profile block receipt state} :
      initializeGenesis profile block receipt = .ok state →
      ConcreteSprout.checkProfile profile = true →
      state.sprout.current.root = root →
      AnchorRegistration root [] state.sprout.current []
  | replaced {edge rest} :
      edge.after.sprout.current.root = root →
      AnchorRegistration root (edge :: rest) edge.after.sprout.current
        (Path.mk edge.after (edge :: rest)).sproutTags
  | retained {edge rest state tags} :
      edge.after.sprout.current.root ≠ root →
      AnchorRegistration root rest state tags →
      AnchorRegistration root (edge :: rest) state tags

/-- A retained registration either comes from genesis or names an actual
record whose full cache and chronological outputs were saved. All newer
records are explicitly excluded from having overwritten that key. -/
theorem AnchorRegistration.origin {root records state tags}
    (registered : AnchorRegistration root records state tags) :
    (tags = [] ∧ (∀ edge ∈ records, edge.after.sprout.current.root ≠ root) ∧
      ∃ genesis profile block receipt, initializeGenesis profile block receipt = .ok genesis ∧
        ConcreteSprout.checkProfile profile = true ∧ state = genesis.sprout.current) ∨
    ∃ (newer : List Edge) (edge : Edge) (earlier : List Edge),
      records = newer ++ edge :: earlier ∧ state = edge.after.sprout.current ∧
        tags = (Path.mk edge.after (edge :: earlier)).sproutTags ∧
        (∀ e ∈ newer, e.after.sprout.current.root ≠ root) := by
  induction registered with
  | genesis init profile _ => exact .inl ⟨rfl, by simp, _, _, _, _, init, profile, rfl⟩
  | replaced _ => exact .inr ⟨[], _, _, rfl, rfl, rfl, by simp⟩
  | @retained edge _ _ _ other _ ih =>
    rcases ih with ⟨empty, unchanged, genesis⟩ | ⟨newer, registering, earlier, records, state, tags, unchanged⟩
    · refine .inl ⟨empty, ?_, genesis⟩
      intro e member
      rcases List.mem_cons.mp member with rfl | old
      · exact other
      · exact unchanged e old
    · refine .inr ⟨edge :: newer, registering, earlier, by simp [records], state, tags, ?_⟩
      intro e member
      rcases List.mem_cons.mp member with rfl | old
      · exact other
      · exact unchanged e old

/-- Exactly the cache found in the owning parent's map, with a represented
prefix of the original tagged global history. -/
structure AnchorLineage (path : Path) (state : TreeState) (tags : List TaggedLeaf) : Prop where
  stored : path.state.sprout.anchors[state.root]? = some state
  interprets : TreeInterprets state (tags.map TaggedLeaf.commitment)
  «prefix» : ∃ tail, path.sproutTags = tags ++ tail
  registration : AnchorRegistration state.root path.records state tags

theorem AnchorLineage.tags_eq_take {path state tags} (lineage : AnchorLineage path state tags) :
    tags = path.sproutTags.take state.leafCount := by
  obtain ⟨tail, whole⟩ := lineage.prefix
  obtain ⟨_, _, _, _, count⟩ := lineage.interprets
  rw [whole, count, List.length_map, List.take_left]

/-- Follow the exact accepted cache installation and lookup. Root equality
controls overwrite only; the two cases never exchange representations. -/
theorem SproutHistory.anchorLineage_keyed {p script path} (prior : SproutHistory p script path)
    {root : Hash32} {tree : TreeState} (found : path.state.sprout.anchors[root]? = some tree) :
    tree.root = root ∧ ∃ tags, AnchorLineage path tree tags := by
  induction prior with
  | @genesis profile block receipt state init checked =>
    have stored := found
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, current, anchors, _⟩ :=
      initializeGenesis_success_origin profile block receipt state init
    change state.sprout.current = ⟨profile.consensus.genesis.emptySproutRoot,
      profile.consensus.genesis.emptySproutFrontier, 0⟩ at current
    have registered : state.sprout.anchors = (∅ : Std.TreeMap Hash32 TreeState).insert
        state.sprout.current.root state.sprout.current := by
      rw [current]
      exact anchors
    rw [registered, Std.TreeMap.getElem?_insert] at found
    split at found
    · rename_i same
      obtain rfl := Std.LawfulEqCmp.eq_of_compare same
      obtain rfl := Option.some.inj found
      exact ⟨rfl, [], stored, (MixedBlockValidation.initializeGenesis_sproutInterprets init checked).current,
        ⟨[], rfl⟩, .genesis init checked rfl⟩
    · simp at found
  | @step parent issued source result older accepted _ ih =>
    let edge : Edge := ⟨issued, source, parent.state, result⟩
    let tip : Path := ⟨edge.after, edge :: parent.records⟩
    change tip.state.sprout.anchors[root]? = some tree at found
    have stored := found
    have registered : tip.state.sprout.anchors = parent.state.sprout.anchors.insert
        edge.after.sprout.current.root edge.after.sprout.current := by
      change result.after.sprout.anchors = parent.state.sprout.anchors.insert
        result.after.sprout.current.root result.after.sprout.current
      rw [accepted.effects.1, accepted.effects.2.1]
    rw [registered, Std.TreeMap.getElem?_insert] at found
    split at found
    · rename_i same
      obtain rfl := Std.LawfulEqCmp.eq_of_compare same
      obtain rfl := Option.some.inj found
      have meaning := accepted.current_extension older.currentTagLineage
      refine ⟨rfl, tip.sproutTags, stored, ?_, ⟨[], (List.append_nil _).symm⟩, .replaced rfl⟩
      change TreeInterprets result.after.sprout.current
        ((Path.mk edge.after (edge :: parent.records)).sproutTags.map TaggedLeaf.commitment)
      rw [Path.sproutTags_step, List.map_append, Edge.sproutTags_commitments]
      exact meaning
    · rename_i other
      obtain ⟨keyed, tags, lineage⟩ := ih found
      obtain ⟨tail, priorTags⟩ := lineage.prefix
      have different : edge.after.sprout.current.root ≠ root := by
        intro eq
        apply other
        simp [eq]
      refine ⟨keyed, tags, keyed ▸ stored, lineage.interprets, ⟨tail ++ edge.sproutTags, ?_⟩, ?_⟩
      · change tip.sproutTags = tags ++ (tail ++ edge.sproutTags)
        rw [show tip.sproutTags = _ from Path.sproutTags_step parent edge, priorTags, List.append_assoc]
      · rw [keyed]
        exact .retained different (keyed ▸ lineage.registration)

theorem SproutHistory.anchorLineage {p script path} (prior : SproutHistory p script path)
    {root : Hash32} {state : TreeState} (found : path.state.sprout.anchors[root]? = some state) :
    ∃ tags, AnchorLineage path state tags := (prior.anchorLineage_keyed found).2

/-- Every local position in a persistent anchor is its original global
position, since persistent anchors are prefixes rather than interstitial
branches. This need not hold for later leaves of an intermediate tree. -/
theorem AnchorLineage.creatorAt {p script path state tags} (lineage : AnchorLineage path state tags)
    (prior : SproutHistory p script path) {k : Nat} {tag : TaggedLeaf} (atTag : tags[k]? = some tag) :
    tag.Created path ∧ tag.globalIndex = k := by
  obtain ⟨tail, whole⟩ := lineage.prefix
  have atGlobal : path.sproutTags[k]? = some tag := by
    rw [whole, List.getElem?_append_left (List.getElem?_eq_some_iff.mp atTag).1]
    exact atTag
  have created := prior.createdOfIndexed atGlobal
  -- A tag at this position carries its coordinate by the indexed tag stream.
  exact ⟨created, prior.tagIndex atGlobal⟩

end Zcash.Chain.Historical.Branch
