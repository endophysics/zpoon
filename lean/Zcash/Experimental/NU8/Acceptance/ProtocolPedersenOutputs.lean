module

public import Zcash.Experimental.NU8.Acceptance.ProtocolPedersenProofs
import Zcash.Transaction.V6.LayoutProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ProtocolPedersen

open Zcash.Pools Zcash.Validation.Historical ShieldedState
open Zcash.Primitives.Pedersen.Protocol (tree)

/-- The selected frame's original V5, V6, or V7 Sapling outputs, not its
projected event inventory. No balance predicate filters this list. -/
def originalSaplingOutputs (f : Coins.Frame) : List Sapling.WireV5.Output.View :=
  match f.body with
  | .old (.v5 b) => b.sapling.outputs
  | .old (.v6 b) => b.sapling.outputs
  | .modern v _ => v.shielded.sapling.elim [] (·.body.effects.outputs)

/-- The source occurrence consists of its owning transaction ordinal and its
actual field interval as well as the commitment bytes. -/
def outputSite (i j : Nat) (o : Sapling.WireV5.Output.View) : Site :=
  ⟨i,fieldAt j o.span.start 32 o.cmu⟩

private theorem absent_outputs {v : Sapling.WireV5.View} {start next}
    (wire : Sapling.WireV5.ViewWireSpec start v next) (absent : v.balance = none) :
    v.outputs = [] := by
  obtain ⟨_,_,_,_,_,_,tail⟩ := wire
  cases hs : v.spends <;> cases ho : v.outputs
  all_goals first | rfl | simp [hs, ho, Sapling.WireV5.ActiveTailWireSpec, absent] at tail

private theorem old_sites (v : Sapling.WireV5.View) (i : Nat)
    (absent : v.balance = none → v.outputs = []) :
    ((oldSapling v).toList.flatMap Bundle.commitments).map (Site.mk i) =
      v.outputs.zipIdx.map (fun (o,j) => outputSite i j o) := by
  cases balance : v.balance with
  | none => simp [oldSapling,balance,absent balance]
  | some amount => simp [oldSapling,balance,saplingFields,outputSite,List.map_map,Function.comp_def]

private theorem sites_of_row {p x row} (source : Coins.Original p x row.frame) :
    commitments .sapling [events row] =
      (originalSaplingOutputs row.frame).zipIdx.map (fun (o,j) => outputSite x.ordinal j o) := by
  rcases row with ⟨frame,spent⟩
  rcases source with old | ⟨out,_,_,rfl⟩
  · cases old with
    | v5 v id marker budget selection epoch branch source =>
      obtain ⟨cursor,start,stop,after,header,_,body⟩ := source.1
      have front : Zcash.Transaction.V5.FrontWireSpec x.source v {x.source with position := x.source.limit} :=
        ⟨cursor,start,stop,after,header,body⟩
      obtain ⟨_,_,wire,_,_⟩ := front.sapling_source
      simpa [commitments,sites,Events.bundle,events,originalSaplingOutputs,V5Projection.fields] using
        old_sites v.sapling x.ordinal (absent_outputs wire)
    | v6 v id marker budget selection epoch branch earlier source =>
      have empty (absent : v.sapling.balance = none) : v.sapling.outputs = [] := by
        by_contra active
        obtain ⟨_,_,present,_⟩ := source.1.sapling_active_balance_binding_present (Or.inr active)
        simp [absent] at present
      simpa [commitments,sites,Events.bundle,events,originalSaplingOutputs,V6Projection.fields,
        V6Projection.Body.sapling] using old_sites v.sapling x.ordinal empty
  · cases owned : out.view.shielded.sapling <;>
      simp [commitments,sites,Events.bundle,events,originalSaplingOutputs,modernSapling,owned,
        saplingFields,outputSite,List.map_map,Function.comp_def]

/-- Preceding transactions contribute every commitment, including repeated
values. The offset is measured in the original resolver proposal's order. -/
def outputOffset (c : Economics.Candidate) (i j : Nat) : Nat :=
  (commitments .sapling ((c.prepared.proposal.rows.map events).take i)).length + j

def outputPosition (q : Scope) (c : Economics.Candidate) (i j : Nat) : Nat :=
  q.before.sapling.current.leafCount + outputOffset c i j

private theorem commitment_at {rows : List Events} {i j : Nat} {e : Events} {site : Site}
    (atRow : rows[i]? = some e) (slot : (commitments .sapling [e])[j]? = some site) :
    (commitments .sapling rows)[(commitments .sapling (rows.take i)).length + j]? = some site := by
  obtain ⟨bound, read⟩ := List.getElem?_eq_some_iff.mp atRow
  have split : rows = rows.take i ++ e :: rows.drop (i+1) := by
    rw [← read, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  have joined : commitments .sapling rows = commitments .sapling (rows.take i) ++
      commitments .sapling [e] ++ commitments .sapling (rows.drop (i+1)) := by
    conv_lhs => rw [split]
    simp [commitments,sites,List.append_assoc]
  rw [joined, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left (List.getElem?_eq_some_iff.mp slot).1]
  exact slot

/-- The selected original output owns the matching resolved/event row and
canonical node at one absolute index in the sequence represented by the
actual installed child. -/
structure OutputAt (q : Scope) (s : Acceptance.State) (c : Economics.Candidate) (w : Work)
    (old : Leaves) (tx : Block.Wire.Tx) (f : Coins.Frame) (i j : Nat)
    (o : Sapling.WireV5.Output.View) (node : Sapling.NoteTree.Node) : Prop where
  transaction : c.prepared.block.view.transactions[i]? = some tx
  original : Coins.Original c.prepared.request.parameters ⟨i,tx.source,.all⟩ f
  output : (originalSaplingOutputs f)[j]? = some o
  owner : ∃ row, c.prepared.proposal.rows[i]? = some row ∧ row.frame = f ∧
    w.effects.rows[i]? = some (events row) ∧ EventReadback row (events row)
  positioned : (Trees.positioned q.before.asState .sapling w.effects.rows)[outputOffset c i j]? =
    some (outputSite i j o, outputPosition q c i j)
  encoded : Sapling.Statement.encodeBase node = o.cmu
  installed : (old.sapling ++ w.effects.inputs.sapling.leaves)[outputPosition q c i j]? = some node
  tree : SaplingTreeValidation.TreeRepresents tree
    (old.sapling ++ w.effects.inputs.sapling.leaves) s.sapling.current

/-- Forward readback starts from the original transaction and its original
frame/output, not a lookup or membership in a flattened commitment stream.
The frame is uniquely determined by the bounded source (via `readFrame_iff`). -/
theorem output_of_original {m q s build c w r a trees mmr}
    (step : Transition (meaning m) q s build c w r a trees mmr) {old : Leaves}
    (prior : Represents (meaning m) q.before old) {i j : Nat} {tx : Block.Wire.Tx} {f o}
    (transaction : c.prepared.block.view.transactions[i]? = some tx)
    (source : Coins.Original c.prepared.request.parameters ⟨i,tx.source,.all⟩ f)
    (output : (originalSaplingOutputs f)[j]? = some o) :
    ∃ node, OutputAt q s c w old tx f i j o node := by
  obtain ⟨br,atBlock,ordinal,bytes⟩ := step.original.bytes.ordered i tx transaction
  obtain ⟨_,_,_,_,_,t,_,walk,_,_⟩ := step.original.typed
  have occurrence : (Authorization.normalize c.prepared.request).transactions[i]? = some ⟨i,tx.source,.all⟩ := by
    rw [step.original.manifest]
    simp [Block.Resolver.manifest,Block.Resolver.occurrence,atBlock,ordinal,bytes]
  obtain ⟨row,atRow,eventAt,_,fromOriginal,readback⟩ := original_event_index walk occurrence
  have resolved : row.frame = f := Except.ok.inj
    (((Coins.readFrame_iff ..).mpr fromOriginal).symm.trans ((Coins.readFrame_iff ..).mpr source))
  have slot : (commitments .sapling [events row])[j]? = some (outputSite i j o) := by
    rw [sites_of_row fromOriginal,resolved]
    simp [List.getElem?_zipIdx,output]
  have found := commitment_at eventAt slot
  change (commitments .sapling (c.prepared.proposal.rows.map events))[outputOffset c i j]? = _ at found
  rw [← step.events] at found
  obtain ⟨node,leaf,value⟩ := Trees.decoded_site_at Sapling.Statement.encodeBase
    (Trees.prepare_sources step.contextual.trees).1 found
  have positioned := Trees.positioned_of_at q.before.asState .sapling _ _ _ found
  obtain ⟨_,_,count,_,_⟩ := prior.sapling
  refine ⟨node,transaction,source,output,⟨row,atRow,resolved,step.events.symm ▸ eventAt,readback⟩,
    positioned,value,?_,(step.extendsTrees old prior).sapling⟩
  unfold outputPosition
  rw [count,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact leaf

private theorem before_row {rows : List Events} {i j k : Nat} {e : Events} {site : Site}
    (atRow : rows[i]? = some e) (slot : (commitments .sapling [e])[j]? = some site) (earlier : i < k) :
    (commitments .sapling (rows.take i)).length + j < (commitments .sapling (rows.take k)).length := by
  have split := List.take_append_drop (i+1) (rows.take k)
  rw [List.take_take,Nat.min_eq_left earlier] at split
  have lengths := congrArg (fun rs => (commitments .sapling rs).length) split
  simp only [commitments,sites,List.flatMap_append,List.length_append] at lengths
  rw [List.take_add_one,atRow] at lengths
  simp only [Option.toList_some,List.flatMap_append,List.length_append] at lengths
  have inside := (List.getElem?_eq_some_iff.mp slot).1
  unfold commitments sites at inside ⊢
  omega

/-- Lexicographic source order is strict at the installed tree, even when
both commitment values are equal (within one transaction or across owners). -/
theorem OutputAt.ordered {q s c w old tx f i j o node i' j'}
    (first : OutputAt q s c w old tx f i j o node)
    (earlier : i < i' ∨ (i = i' ∧ j < j')) :
    outputPosition q c i j < outputPosition q c i' j' := by
  rcases earlier with before | ⟨rfl,before⟩
  · obtain ⟨row,atRow,same,_,_⟩ := first.owner
    have original : Coins.Original c.prepared.request.parameters ⟨i,tx.source,.all⟩ row.frame :=
      same ▸ first.original
    have slot : (commitments .sapling [events row])[j]? = some (outputSite i j o) := by
      rw [sites_of_row original,same]
      simp [List.getElem?_zipIdx,first.output]
    have bound := before_row (events_index _ atRow).1 slot before
    unfold outputPosition outputOffset
    omega
  · unfold outputPosition outputOffset
    omega

/-- Equal installed positions identify the same source coordinates, not
merely equal encoded commitment values. -/
theorem OutputAt.position_injective {q s c w old tx f i j o node tx' f' i' j' o' node'}
    (first : OutputAt q s c w old tx f i j o node) (second : OutputAt q s c w old tx' f' i' j' o' node')
    (same : outputPosition q c i j = outputPosition q c i' j') : i = i' ∧ j = j' := by
  rcases Nat.lt_trichotomy i i' with earlier | rfl | later
  · exact False.elim (Nat.ne_of_lt (first.ordered (Or.inl earlier)) same)
  · unfold outputPosition outputOffset at same
    exact ⟨rfl,by omega⟩
  · exact False.elim (Nat.ne_of_lt (second.ordered (Or.inl later)) same.symm)

end Zcash.Experimental.NU8.Acceptance.ProtocolPedersen
