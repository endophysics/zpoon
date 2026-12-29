module

public import Zcash.Chain.Historical.SproutLifecycle.Interstitial
public import Zcash.Chain.Historical.SproutLifecycle.History

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Types (Hash32)
open Zcash.Validation.Historical
open SproutConstruction
open Zcash.Chain.Historical.SproutLifecycle (TraceInput SelectedAt planInput_at planEarlierSameTx)

/-- Tags for the exact two slots of the local producer, using its absolute
installation indices, not its positions in any selected interstitial tree. -/
def Edge.localTagPair (edge : Edge) (index : Nat) (site : SproutSource.Occurrence) : List TaggedLeaf :=
  tagPair edge site (edge.before.sprout.current.leafCount + 2 * index)

private theorem Edge.localTagPair_member {edge : Edge} {index : Nat} {site : SproutSource.Occurrence}
    {tag : TaggedLeaf} (member : tag ∈ edge.localTagPair index site) :
    ∃ slot : Fin 2, tag = ⟨edge, site, slot, edge.before.sprout.current.leafCount + 2 * index + slot.val⟩ := by
  simp only [Edge.localTagPair, tagPair, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- Parent provenance uses the actual chronological cut. Interstitial
provenance uses a strictly earlier original row in the very same transaction. -/
def InputCreator (path : Path) (blockIndex : Nat) (edge : Edge) (rowIndex : Nat)
    (site : SproutSource.Occurrence) (tag : TaggedLeaf) : Prop :=
  (∃ older, older < blockIndex ∧ path.records.reverse[older]? = some tag.edge) ∨
    ∃ producerIndex, producerIndex < rowIndex ∧ tag.edge = edge ∧
      edge.sproutSites[producerIndex]? = some tag.site ∧ tag.site.txIndex = site.txIndex ∧
      tag.site.joinSplitIndex < site.joinSplitIndex

/-- The selected original row and its exact tag sequence. List positions in
`tags` are local to the row's input; `TaggedLeaf.globalIndex` is independent. -/
structure SelectedLineage (path : Path) (blockIndex : Nat) (edge : Edge) (rowIndex : Nat)
    (site : SproutSource.Occurrence) where
  built : Result
  row : TraceRow
  tags : List TaggedLeaf
  parent : Path
  edgeAt : path.records.reverse[blockIndex]? = some edge
  parentState : parent.state = edge.before
  parentRecords : parent.records.reverse = path.records.reverse.take blockIndex
  model : PlanSource edge.result.checked.scope built
  installedCurrent : edge.result.after.sprout.current = built.current
  comparedTrace : edge.result.completion.trace = built.trace
  atRow : built.rows[rowIndex]? = some row
  source : row.source = site
  lineage : TraceInput edge.before.sprout (AnchorLineage parent) edge.localTagPair built.rows rowIndex row tags
  origins : ∀ {tag}, tag ∈ tags → tag.Created path ∧ InputCreator path blockIndex edge rowIndex site tag

namespace SelectedLineage

variable {path blockIndex edge rowIndex site}

theorem selected (cert : SelectedLineage path blockIndex edge rowIndex site) :
    SelectedAt edge.before.sprout cert.built.rows rowIndex cert.row := cert.lineage.selected

theorem root (cert : SelectedLineage path blockIndex edge rowIndex site) :
    cert.row.input.state.root = site.description.scalars.anchor :=
  cert.lineage.root.trans (congrArg (fun s => s.description.scalars.anchor) cert.source)

theorem interprets (cert : SelectedLineage path blockIndex edge rowIndex site) :
    TreeInterprets cert.row.input.state (cert.tags.map TaggedLeaf.commitment) :=
  cert.lineage.interprets TaggedLeaf.commitment (fun base => base.interprets)
    (fun index site => tagPair_commitments edge site (edge.before.sprout.current.leafCount + 2 * index))

theorem extension (cert : SelectedLineage path blockIndex edge rowIndex site) :
    TreeExtension cert.row.input site.leaves cert.row.output :=
  (congrArg SproutSource.Occurrence.leaves cert.source) ▸
    cert.model.trace.each_extension (List.mem_of_getElem? cert.atRow)

/-- This row's local output appends precisely its two global-occurrence tags
to the selected input sequence, even if its local positions differ. -/
theorem outputInterprets (cert : SelectedLineage path blockIndex edge rowIndex site) :
    TreeInterprets cert.row.output.state ((cert.tags ++ edge.localTagPair rowIndex site).map TaggedLeaf.commitment) := by
  rw [List.map_append, Edge.localTagPair, tagPair_commitments]
  exact cert.extension.interprets cert.interprets

theorem created (cert : SelectedLineage path blockIndex edge rowIndex site)
    {localIndex : Nat} {tag : TaggedLeaf} (atTag : cert.tags[localIndex]? = some tag) : tag.Created path :=
  (cert.origins (List.mem_of_getElem? atTag)).1

theorem creatorSource (cert : SelectedLineage path blockIndex edge rowIndex site)
    {localIndex : Nat} {tag : TaggedLeaf} (atTag : cert.tags[localIndex]? = some tag) :
    InputCreator path blockIndex edge rowIndex site tag :=
  (cert.origins (List.mem_of_getElem? atTag)).2

/-- Turn the path bridge's indexed commitment at the *local* position into
its exact branch-relative original creator, including its global index. -/
theorem creatorAt (cert : SelectedLineage path blockIndex edge rowIndex site)
    {localIndex : Nat} {cm : Hash32} (atLeaf : (cert.tags.map TaggedLeaf.commitment)[localIndex]? = some cm) :
    ∃ tag, cert.tags[localIndex]? = some tag ∧ tag.commitment = cm ∧ tag.Created path ∧
      InputCreator path blockIndex edge rowIndex site tag := by
  rw [List.getElem?_map, Option.map_eq_some_iff] at atLeaf
  obtain ⟨tag, atTag, commit⟩ := atLeaf
  exact ⟨tag, atTag, commit, cert.created atTag, cert.creatorSource atTag⟩

private theorem samePath {a b : Path} (state : a.state = b.state)
    (records : a.records.reverse = b.records.reverse) : a = b := by
  cases a
  cases b
  simp only [List.reverse_inj] at records
  cases state
  cases records
  rfl

/-- When the row selects a retained parent anchor directly, every occupied
local position is still its global index and belongs strictly before this block. -/
theorem parentCreatorAt {p script} (cert : SelectedLineage path blockIndex edge rowIndex site)
    (prior : SproutHistory p script path) (origin : cert.row.origin = .parent)
    {localIndex : Nat} {tag : TaggedLeaf} (atTag : cert.tags[localIndex]? = some tag) :
    tag.globalIndex = localIndex ∧
      ∃ older, older < blockIndex ∧ path.records.reverse[older]? = some tag.edge := by
  obtain ⟨parent, history, state, records⟩ := prior.edgeParentAt cert.edgeAt
  have eq := samePath (state.trans cert.parentState.symm) (records.trans cert.parentRecords.symm)
  obtain ⟨created, position⟩ := (cert.lineage.parentBase origin).creatorAt (eq ▸ history) atTag
  obtain ⟨_, older, _, earlier, atOlder, _⟩ := created.liftBefore cert.parentRecords
  exact ⟨position, older, earlier, atOlder⟩

end SelectedLineage

/-- Select the actual installed trace row at the original ordinal. Trace
lineage follows the exact map lookup of that row; no anchor-equality, creator,
or local-versus-global index hypothesis is supplied by the caller. -/
theorem SproutHistory.selectedLineage {p script path} (prior : SproutHistory p script path)
    {blockIndex rowIndex : Nat} {edge : Edge} {site : SproutSource.Occurrence}
    (edgeAt : path.records.reverse[blockIndex]? = some edge)
    (siteAt : (SproutSource.fromOriginal edge.result.commitments.projection)[rowIndex]? = some site) :
    Nonempty (SelectedLineage path blockIndex edge rowIndex site) := by
  obtain ⟨parent, history, parentState, parentRecords⟩ := prior.edgeParentAt edgeAt
  have source := (prior.edgeSource (List.mem_reverse.mp (List.mem_of_getElem? edgeAt))).1
  obtain ⟨built, model, current, trace, _⟩ := source.trace
  have atMapped : (built.rows.map TraceRow.source)[rowIndex]? = some site := model.rows_sources.symm ▸ siteAt
  rw [List.getElem?_map, Option.map_eq_some_iff] at atMapped
  obtain ⟨row, atRow, same⟩ := atMapped
  have lookup (key : Hash32) (state : TreeState)
      (found : edge.result.checked.scope.prepared.before.sprout.anchors[key]? = some state) :
      ∃ tags, AnchorLineage parent state tags := by
    rw [source.prepared.binding.1, ← parentState] at found
    exact history.anchorLineage found
  obtain ⟨tags, lineage⟩ := planInput_at model edge.localTagPair lookup atRow
  rw [source.prepared.binding.1] at lineage
  refine ⟨built, row, tags, parent, edgeAt, parentState, parentRecords, model, current, trace, atRow, same, lineage, ?_⟩
  intro tag member
  rcases lineage.provenance member with ⟨_, _, anchor, atBase⟩ | ⟨j, producer, atProducer, earlier, sameTx, atPair⟩
  · obtain ⟨_, indexed⟩ := List.getElem?_of_mem atBase
    obtain ⟨created, older, _, earlier, atOlder, _⟩ :=
      (anchor.creatorAt history indexed).1.liftBefore parentRecords
    exact ⟨created, .inl ⟨older, earlier, atOlder⟩⟩
  · obtain ⟨slot, rfl⟩ := Edge.localTagPair_member atPair
    have original : edge.sproutSites[j]? = some producer.source := model.source_at atProducer
    have order := planEarlierSameTx model atProducer atRow earlier sameTx
    exact ⟨prior.createdTag edgeAt original slot, .inr ⟨j, earlier, rfl, original,
      sameTx.trans (congrArg SproutSource.Occurrence.txIndex same), same ▸ order⟩⟩

end Zcash.Chain.Historical.Branch
