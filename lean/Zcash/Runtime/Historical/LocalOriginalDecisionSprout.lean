module

public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Validation.Historical.SproutConstructionProofs
public import Zcash.Validation.Historical.ConcreteSprout
import all Zcash.Validation.Historical.SproutConstructionProofs

@[expose] public section

namespace Zcash.Validation.Historical.SproutConstruction

open Zcash.Pools.Sprout Zcash.Types
open SproutSource (Occurrence)

/-- Capacity for original work starting at the retained current tree or
any retained anchor actually named by these occurrences. No anchor is
required to exist; cache decoding and transaction-local trace extensions
are proved separately. -/
structure OriginalWorkRoom (parent : SproutState) (sources : List Occurrence) : Prop where
  current : parent.current.leafCount + (SproutSource.leaves sources).length ≤ NoteTree.capacity
  anchors : ∀ site ∈ sources, ∀ state, parent.anchors[site.description.scalars.anchor]? = some state →
    state.root = site.description.scalars.anchor ∧ state.leafCount + sources.length * 2 ≤ NoteTree.capacity

private theorem interpretedChecked {state : TreeState} {leaves : List Hash32}
    (source : TreeInterprets state leaves) : ∃ tree, readTree state = .ok tree := by
  obtain ⟨tree, decoded, _⟩ := NoteTree.interprets_iff.mp source
  exact ⟨tree,decoded⟩

private theorem traceCases {parent : SproutState}
    (anchors : ∀ (root : Hash32) state, parent.anchors[root]? = some state → ∃ leaves, TreeInterprets state leaves)
    {sources : List Occurrence} {tx : Option Nat} {saved : Intermediates}
    (read : saved.Readback)
    (room : ∀ site ∈ sources, ∀ state, parent.anchors[site.description.scalars.anchor]? = some state →
      state.root = site.description.scalars.anchor ∧ state.leafCount + sources.length * 2 ≤ NoteTree.capacity)
    (savedRoom : ∀ (key : Hash32) (index : Nat) (value : TreeValue), saved[key]? = some (index,value) →
      value.state.leafCount + sources.length * 2 ≤ NoteTree.capacity) :
    (∃ rows, traceGo parent tx saved sources = .ok rows) ∨
      ∃ i j, traceGo parent tx saved sources = .error (.unknownAnchor i j) := by
  induction sources generalizing tx saved with
  | nil => exact .inl ⟨[],rfl⟩
  | cons site sites ih =>
    let active := activeFor tx site.txIndex saved
    let root := site.description.scalars.anchor
    have readActive : active.Readback := active_readback read
    have roomActive : ∀ (key : Hash32) (index : Nat) (value : TreeValue), active[key]? = some (index,value) →
        value.state.leafCount + (site :: sites).length * 2 ≤ NoteTree.capacity := by
      intro key index value hit
      unfold active activeFor at hit
      split at hit
      · exact savedRoom key index value hit
      · simp at hit
    have finish {origin input} (selected : Selected parent active site origin input)
        (capacity : input.state.leafCount + (site :: sites).length * 2 ≤ NoteTree.capacity) :
        (∃ rows, traceGo parent tx saved (site :: sites) = .ok rows) ∨
          ∃ i j, traceGo parent tx saved (site :: sites) = .error (.unknownAnchor i j) := by
      obtain ⟨output,next⟩ := selected.extension_progress (by simp only [List.length_cons] at capacity; omega)
      let inserted := active.insert output.state.root (site.joinSplitIndex,output)
      have ready : output.Readback := by
        cases output with
        | mk state tree =>
          have enc : state = treeState tree := next.encoded
          rw [enc]
          exact encoded_readback tree
      have moreRoom : ∀ (key : Hash32) (index : Nat) (value : TreeValue), inserted[key]? = some (index,value) →
          value.state.leafCount + sites.length * 2 ≤ NoteTree.capacity := by
        intro key index value hit
        change (active.insert output.state.root (site.joinSplitIndex,output))[key]? = _ at hit
        rw [Std.TreeMap.getElem?_insert] at hit
        split at hit
        · obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
          rw [next.count]
          change input.state.leafCount + 2 + sites.length * 2 ≤ _
          simp only [List.length_cons] at capacity
          omega
        · have available := roomActive key index value hit
          simp only [List.length_cons] at available
          omega
      have tail := ih (tx := some site.txIndex) (insert_readback readActive ready) (fun atSite hit state seen => by
        obtain ⟨root,fit⟩ := room atSite (List.mem_cons_of_mem _ hit) state seen
        exact ⟨root, by simp only [List.length_cons] at fit; omega⟩) moreRoom
      have picked := selected.execute
      rcases tail with ⟨rows,done⟩ | ⟨i,j,failed⟩
      · exact .inl ⟨⟨site,origin,input,output⟩ :: rows, by
          simp [traceGo,← show active = activeFor tx site.txIndex saved from rfl,picked,next.append,
            ← next.encoded,done,bind,Except.bind,pure,Except.pure,Except.mapError]⟩
      · exact .inr ⟨i,j,by
          simp [traceGo,← show active = activeFor tx site.txIndex saved from rfl,picked,next.append,
            ← next.encoded,failed,bind,Except.bind,Except.mapError]⟩
    cases internal : active[root]? with
    | some entry =>
      obtain ⟨index,value⟩ := entry
      exact finish (.intermediate internal (readActive _ _ _ internal).2) (roomActive _ _ _ internal)
    | none =>
      cases retained : parent.anchors[root]? with
      | none =>
        have notFound := select_unknown_iff.mpr ⟨internal,retained⟩
        change selectInput parent (activeFor tx site.txIndex saved) site = _ at notFound
        exact .inr ⟨site.txIndex,site.joinSplitIndex,by simp [traceGo,notFound,bind,Except.bind]⟩
      | some state =>
        obtain ⟨same,available⟩ := room site List.mem_cons_self state retained
        obtain ⟨leaves,meaning⟩ := anchors root state retained
        obtain ⟨tree,decoded⟩ := interpretedChecked meaning
        exact finish (.parent (input := ⟨state,tree⟩) internal retained same (checked_readback decoded)) available

/-- Original Sprout capacity and readable caches leave exactly the anchor
eligibility decision. The failing branch does not ask any later phase to
succeed and can run on a block with additional unrelated defects. -/
theorem originalSproutCases {sha blake parent cursor time scope}
    (source : MixedBlockValidation.PreparedSource sha blake parent cursor time scope)
    (fold : SourcePreparedFold parent scope.prepared.block scope.prepared)
    (cache : ∃ leaves, TreeInterprets parent.sprout.current leaves)
    (anchors : ∀ (root : Hash32) state, parent.sprout.anchors[root]? = some state →
      ∃ leaves, TreeInterprets state leaves)
    (room : OriginalWorkRoom parent.sprout (SproutSource.fromOriginal scope.commitments.projection)) :
    (∃ ready, MixedBlockValidation.prepareSprout scope = .ok ready) ∨
      ∃ i j, MixedBlockValidation.prepareSprout scope = .error (.sproutConstruction (.unknownAnchor i j)) := by
  let sites := SproutSource.fromOriginal scope.commitments.projection
  have fields : SproutSource.fieldsAgree scope.commitments.projection.view.transactions
      scope.prepared.block.transactions = true := by
    rw [source.binding.2.1]
    exact SproutSource.mixed_fieldsAgree source.commitments.projection
  have count : scope.prepared.sproutCommitments = sites.length * 2 := by
    rw [SproutSource.prepared_count source fold, SproutSource.leaves_length]
  have current : ∃ tree, appendCurrent parent.sprout.current sites = .ok tree := by
    obtain ⟨leaves,read⟩ := cache
    obtain ⟨tree,decoded⟩ := interpretedChecked read
    have view := checked_readback decoded
    have capacity : NoteTree.count tree + (SproutSource.leaves sites).length ≤ NoteTree.capacity := by
      rw [view.count]
      exact room.current
    obtain ⟨next,built,_⟩ := NoteTree.append_progress capacity
    cases hs : sites with
    | nil => exact ⟨_,rfl⟩
    | cons site rest =>
      rw [hs] at built
      exact ⟨treeState next,by simp [appendCurrent, decoded, built, bind, Except.bind, Except.mapError, pure, Except.pure]⟩
  obtain ⟨current,currentAt⟩ := current
  have work := traceCases (sources := sites) (tx := none) (saved := ∅) anchors
    (by intro key index value hit; simp at hit) room.anchors (by intro key index value hit; simp at hit)
  rcases work with ⟨rows,done⟩ | ⟨i,j,failed⟩
  · have planned : plan scope = .ok ⟨current, rows⟩ := by
      simp [plan,construct,fields,count,source.binding.1, ← show sites = SproutSource.fromOriginal scope.commitments.projection from rfl,
        currentAt,done,bind,Except.bind,pure,Except.pure]
    refine .inl ?_
    unfold MixedBlockValidation.prepareSprout ConcreteSprout.prepare
    split
    · rename_i error failed
      rw [planned] at failed
      cases failed
    · exact ⟨_,rfl⟩
  · have planned : plan scope = .error (.unknownAnchor i j) := by
      simp [plan,construct,fields,count,source.binding.1, ← show sites = SproutSource.fromOriginal scope.commitments.projection from rfl,
        currentAt,failed,bind,Except.bind]
    refine .inr ⟨i,j,?_⟩
    unfold MixedBlockValidation.prepareSprout ConcreteSprout.prepare
    split
    · rename_i other reached
      cases Except.error.inj (reached.symm.trans planned)
      rfl
    · rename_i result reached
      rw [planned] at reached
      cases reached

end Zcash.Validation.Historical.SproutConstruction
