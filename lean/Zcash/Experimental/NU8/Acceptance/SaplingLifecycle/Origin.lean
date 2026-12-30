module

public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.History
public import Zcash.Chain.Historical.SaplingLifecycle.Retained

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

open Zcash.Types Zcash.Chain.Historical Zcash.Validation.Historical UtxoProvenance
open Zcash.Pools.Sapling.Statement
open Zcash.Pools.Sapling.NoteTree (Node referenceRoot PathCollision concreteCompression)
open Zcash.Primitives.Pedersen.Protocol (tree onCurve_ne_uncommitted)
open Zcash.Primitives.Blake2b256.Model (hash)
open CheckedHistory (AcceptedOccurrence)
open ShieldedState (Bundle Events Site Field)

/-- Invert a flattened lookup by position, never by finding an equal value. -/
theorem locateFlat {xs : List α} {f : α → List β} {n : Nat} {b : β}
    (hit : (xs.flatMap f)[n]? = some b) :
    ∃ i j a, xs[i]? = some a ∧ (f a)[j]? = some b ∧ n = ((xs.take i).flatMap f).length + j := by
  induction xs generalizing n with
  | nil => simp at hit
  | cons first rest ih =>
    by_cases within : n < (f first).length
    · refine ⟨0,n,first,rfl,?_,by simp⟩
      simpa only [List.flatMap_cons, List.getElem?_append_left within] using hit
    · have after := Nat.le_of_not_gt within
      simp only [List.flatMap_cons, List.getElem?_append_right after] at hit
      obtain ⟨i,j,a,row,slot,index⟩ := ih hit
      refine ⟨i+1,j,a,row,slot,?_⟩
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
      omega

theorem indexFlat {xs : List α} {f : α → List β} {i j : Nat} {a : α} {b : β}
    (row : xs[i]? = some a) (slot : (f a)[j]? = some b) :
    (xs.flatMap f)[((xs.take i).flatMap f).length + j]? = some b := by
  obtain ⟨bound, read⟩ := List.getElem?_eq_some_iff.mp row
  have split : xs = xs.take i ++ a :: xs.drop (i+1) := by
    rw [← read, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  rw [congrArg (List.flatMap f) split, List.flatMap_append,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.flatMap_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.mp slot).1]
  exact slot

private theorem flatBefore {xs : List α} {f : α → List β} {i j k : Nat} {a : α} {b : β}
    (row : xs[i]? = some a) (slot : (f a)[j]? = some b) (earlier : i < k) :
    ((xs.take i).flatMap f).length + j < ((xs.take k).flatMap f).length := by
  have split := List.take_append_drop (i+1) (xs.take k)
  rw [List.take_take,Nat.min_eq_left earlier] at split
  have count := congrArg (fun ys => (ys.flatMap f).length) split
  simp only [List.flatMap_append,List.length_append] at count
  rw [List.take_add_one,row] at count
  simp only [Option.toList_some,List.flatMap_append,List.flatMap_singleton,List.length_append] at count
  have bound := (List.getElem?_eq_some_iff.mp slot).1
  omega

/-- Two source slots with the same flattened position are the same slots,
without a hypothesis that their payloads differ. -/
theorem flatPositionUnique {xs : List α} {f : α → List β} {i j i' j' : Nat} {a a' : α} {b b' : β}
    (first : xs[i]? = some a) (firstSlot : (f a)[j]? = some b)
    (second : xs[i']? = some a') (secondSlot : (f a')[j']? = some b')
    (same : ((xs.take i).flatMap f).length + j = ((xs.take i').flatMap f).length + j') :
    i = i' ∧ j = j' := by
  rcases Nat.lt_trichotomy i i' with earlier | rfl | later
  · have conflict := flatBefore first firstSlot earlier
    omega
  · exact ⟨rfl,Nat.add_left_cancel same⟩
  · have conflict := flatBefore second secondSlot later
    omega

private theorem byField {xs : List α} {ys : List Field} {offset start value j f}
    (source : ShieldedState.FieldStream xs offset start value ys) (hit : ys[j]? = some f) :
    ∃ x, xs[j]? = some x ∧ f = ShieldedState.fieldAt j (start x) offset (value x) := by
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  rw [source.1] at bound
  let x := xs[j]
  have selected : xs[j]? = some x := by simp [x]
  exact ⟨x, selected, Option.some.inj (hit.symm.trans (source.2 j x selected))⟩

private theorem outputField {row : Coins.Resolved} {b : Bundle} {j f}
    (owner : (ShieldedState.events row).sapling = some b) (field : b.commitments[j]? = some f) :
    ∃ o, (ProtocolPedersen.originalSaplingOutputs row.frame)[j]? = some o ∧
      f = ShieldedState.fieldAt j o.span.start 32 o.cmu := by
  have read := (ShieldedState.events_readback row).2.2.2.2
  cases h : row.frame.body with
  | old body =>
    cases body with
    | v5 v =>
      rw [h] at read
      have sapling := read.1
      cases balance : v.sapling.balance with
      | none => simp [owner,ShieldedState.OldSaplingReadback,balance] at sapling
      | some amount =>
        simp only [owner,ShieldedState.OldSaplingReadback,balance] at sapling
        simpa [ProtocolPedersen.originalSaplingOutputs,h] using byField sapling.2.2.2 field
    | v6 v =>
      rw [h] at read
      have sapling := read.1
      cases balance : v.sapling.balance with
      | none => simp [owner,ShieldedState.OldSaplingReadback,balance] at sapling
      | some amount =>
        simp only [owner,ShieldedState.OldSaplingReadback,balance] at sapling
        simpa [ProtocolPedersen.originalSaplingOutputs,h] using byField sapling.2.2.2 field
  | modern v digests =>
    rw [h] at read
    have sapling := read.1
    cases own : v.shielded.sapling with
    | none => simp [owner,ShieldedState.ModernSaplingReadback,own] at sapling
    | some b₀ =>
      simp only [owner,ShieldedState.ModernSaplingReadback,own] at sapling
      simpa [ProtocolPedersen.originalSaplingOutputs,h,own] using byField sapling.2.2.2 field

private theorem sourceSlot {m q s build c w r a trees mmr i}
    (step : Transition m q s build c w r a trees mmr) {row : Coins.Resolved}
    (selected : c.prepared.proposal.rows[i]? = some row) :
    ∃ tx, c.prepared.block.view.transactions[i]? = some tx ∧
      Coins.Original c.prepared.request.parameters ⟨i,tx.source,.all⟩ row.frame := by
  have inv := step.original.bytes.toInventory
  rw [← step.sameBlock] at inv
  have count := Block.Resolver.original_count inv step.contextual.manifest step.contextual.submitted
  rw [step.sameRows, step.sameBlock] at count
  have bound : i < c.prepared.block.view.transactions.length := count ▸ (List.getElem?_eq_some_iff.mp selected).1
  let tx := c.prepared.block.view.transactions[i]
  have atTx : c.prepared.block.view.transactions[i]? = some tx := by simp [tx,bound]
  obtain ⟨br, actual, _, _, _, atRow, _, _, ord, src, _, _, original, _, _⟩ := step.shielded.original _ _ atTx
  have eq := Option.some.inj (atRow.symm.trans selected)
  exact ⟨tx,atTx,by simpa only [Block.Resolver.occurrence,ord,src,eq] using original⟩

/-- The suffix creator is selected by block split, transaction index and
Output index. The same transition supplies the original resolver proposal,
actual call schedule and replies, and the absolute installed tree position. -/
structure ModernOutputAt (m : Meaning) (past : Branch.Path) (suffix : List SuffixOccurrence)
    (position : Nat) (leaf : Node) (e : SuffixOccurrence) (i j : Nat)
    (tx : Block.Wire.Tx) (row : Coins.Resolved) (o : Zcash.Pools.Sapling.WireV5.Output.View)
    (build : Authorization.PQ.Build) (c : Economics.Candidate) (w : Work) (r : Answers)
    (a : Authorized) (trees : TreesAt) (mmr : MMR) (old : Leaves) : Prop where
  selected : ∃ newer earlier, suffix = newer ++ e :: earlier ∧
    Parent m past earlier e.request.before
  step : Transition (ProtocolPedersen.meaning m) e.request e.child build c w r a trees mmr
  transcript : e = SuffixOccurrence.ofTransition e.request c w r e.child
  rowAt : c.prepared.proposal.rows[i]? = some row
  output : ProtocolPedersen.OutputAt e.request e.child c w old tx row.frame i j o leaf
  absolute : ProtocolPedersen.outputPosition e.request c i j = position

private theorem locateBlock {old : List AcceptedOccurrence} {xs : List SuffixOccurrence} {n : Nat} {cmu : Hash32}
    (hit : (commitments old xs)[n]? = some cmu) :
    (SaplingHistory.commitments old)[n]? = some cmu ∨
    ∃ newer e earlier offset, xs = newer ++ e :: earlier ∧ n = (commitments old earlier).length + offset ∧
      (commitmentsOf e)[offset]? = some cmu := by
  induction xs with
  | nil => exact .inl (by simpa [commitments] using hit)
  | cons e xs ih =>
    rw [commitments_cons] at hit
    by_cases prior : n < (commitments old xs).length
    · rw [List.getElem?_append_left prior] at hit
      obtain historical | ⟨newer, original, earlier, off, split, atPos, found⟩ := ih hit
      · exact .inl historical
      · exact .inr ⟨e :: newer,original,earlier,off,congrArg (e :: ·) split,atPos,found⟩
    · have after := Nat.le_of_not_gt prior
      rw [List.getElem?_append_right after] at hit
      exact .inr ⟨[],e,xs,_,rfl,(Nat.add_sub_of_le after).symm,hit⟩

theorem SuffixChain.edge {m start xs s e earlier} (trace : SuffixChain m start xs s) (n : Nat)
    (hit : xs.drop n = e :: earlier) :
    SuffixChain m start earlier e.request.before ∧
      ∃ build c w r a trees mmr, Transition m e.request e.child build c w r a trees mmr ∧
        e = SuffixOccurrence.ofTransition e.request c w r e.child := by
  induction trace generalizing n with
  | origin => simp at hit
  | @next prior q out build c w r a trees mmr trace step ih =>
    cases n with
    | zero =>
      have eq := List.cons.inj (show _ :: prior = e :: earlier from hit)
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨trace,build,c,w,r,a,trees,mmr,step,rfl⟩
    | succ n => exact ih n hit

private theorem modernOutput {m past suffix s newer e earlier n off leaf} (parent : Parent m past suffix s)
    (split : suffix = newer ++ e :: earlier) (position : n = (commitments (Branch.occurrences past) earlier).length + off)
    (found : (commitmentsOf e)[off]? = some (encodeBase leaf)) :
    ∃ i j tx row o build c w r a trees mmr old,
      ModernOutputAt m past suffix n leaf e i j tx row o build c w r a trees mmr old := by
  obtain ⟨trace,build,c,w,r,a,trees,mmr,step,transcript⟩ :=
    SuffixChain.edge (e := e) (earlier := earlier) parent.chain newer.length (by simp [split])
  have events : e.events = w.effects.rows := congrArg (fun x : SuffixOccurrence => x.events) transcript
  have prior : Parent m past earlier e.request.before := ⟨parent.history,parent.initial,parent.start,trace⟩
  obtain ⟨old, rep, enc⟩ := prior.represented
  have lifted : ∃ site, (ShieldedState.commitments .sapling w.effects.rows)[off]? = some site ∧
      site.field.value = encodeBase leaf := by
    rw [commitmentsOf, events,List.getElem?_map] at found
    cases hit : (ShieldedState.commitments .sapling w.effects.rows)[off]? with
    | none => simp [hit] at found
    | some site => exact ⟨site,rfl,by simpa [hit] using found⟩
  obtain ⟨site, atSite, value⟩ := lifted
  rw [step.events] at atSite
  obtain ⟨i,j,row,atRow,inRow,offset⟩ := locateFlat (f := fun row : Coins.Resolved =>
    (ShieldedState.sites .sapling Bundle.commitments [ShieldedState.events row])) (by
      simpa only [ShieldedState.commitments,ShieldedState.sites,List.flatMap_map,
        List.flatMap_singleton,Function.comp_def] using atSite)
  have offsetEq : off = ProtocolPedersen.outputOffset c i j := by
    rw [offset,ProtocolPedersen.outputOffset,← List.map_take]
    simp only [ShieldedState.commitments,ShieldedState.sites,List.flatMap_map,List.flatMap_singleton]
  have field : ∃ b, (ShieldedState.events row).sapling = some b ∧ b.commitments[j]? = some site.field := by
    cases h : (ShieldedState.events row).sapling with
    | none => simp [ShieldedState.sites,Events.bundle,h] at inRow
    | some b =>
      refine ⟨b,rfl,?_⟩
      have slot := congrArg (Option.map Site.field) inRow
      simpa [ShieldedState.sites,Events.bundle,h,List.getElem?_map,Option.map_map,Function.comp_def] using slot
  obtain ⟨b,own,field⟩ := field
  obtain ⟨o,atO,hField⟩ := outputField own field
  obtain ⟨tx,atTx,source⟩ := sourceSlot step atRow
  obtain ⟨node,installed⟩ := ProtocolPedersen.output_of_original step rep atTx source atO
  have sameValue : encodeBase node = encodeBase leaf := by
    rw [installed.encoded, ← value, hField]
    rfl
  have sameLeaf : node = leaf := by
    have decoded := congrArg decodeBase sameValue
    simpa only [decodeBase_encodeBase,Option.some.injEq] using decoded
  have parentCount := rep.sapling.choose_spec.2.1
  have size := congrArg List.length enc
  simp only [List.length_map] at size
  have absolute : ProtocolPedersen.outputPosition e.request c i j = n := by
    rw [ProtocolPedersen.outputPosition,parentCount,size,← offsetEq,position]
  exact ⟨i,j,tx,row,o,build,c,w,r,a,trees,mmr,old,
    ⟨⟨newer,earlier,split,prior⟩,step,transcript,atRow,sameLeaf ▸ installed,absolute⟩⟩

/-- The prefix and suffix alternatives retain different original-byte
adapters. Neither tries to reinterpret a historical V4 transaction as V5. -/
inductive OutputOrigin (m : Meaning) (past : Branch.Path) (old : List AcceptedOccurrence)
    (suffix : List SuffixOccurrence) (n : Nat) (leaf : Node) : Prop where
  | historical {site edge call} (source : SaplingOutputAt m.sha hash old n leaf site)
      (retained : RetainedSaplingCreator m.sha hash past old site edge call) :
      OutputOrigin m past old suffix n leaf
  | modern {e i j tx row o build c w r a trees mmr prior}
      (source : ModernOutputAt m past suffix n leaf e i j tx row o build c w r a trees mmr prior) :
      OutputOrigin m past old suffix n leaf

/-- Creator coordinates before reading any authorization verdict. Both
authorization modes use this one ordered projection of the anchor cut. -/
inductive PhysicalOutput (m : Meaning) (past : Branch.Path) (old : List AcceptedOccurrence)
    (suffix : List SuffixOccurrence) (n : Nat) (leaf : Node) : Prop where
  | historical {site} (source : SaplingOutputAt m.sha hash old n leaf site)
      (withinPath : old <+: Branch.occurrences past) : PhysicalOutput m past old suffix n leaf
  | modern {e i j tx row o build c w r a trees mmr prior}
      (source : ModernOutputAt m past suffix n leaf e i j tx row o build c w r a trees mmr prior) :
      PhysicalOutput m past old suffix n leaf

theorem AnchorCut.physicalOutput {m past recent s anchor old suffix n leaf}
    (parent : Parent m past recent s) (cut : AnchorCut m past recent anchor old suffix)
    (found : (commitments old suffix)[n]? = some (encodeBase leaf)) : PhysicalOutput m past old suffix n leaf := by
  cases cut.source with
  | historical _ trace _ _ _ =>
    obtain ⟨site,source⟩ := trace.byteOrigin (by simpa [commitments] using found)
    exact .historical source (List.take_prefix _ _)
  | modern _ trace _ =>
    rcases locateBlock found with historical | ⟨newer,e,earlier,off,split',position,hit⟩
    · obtain ⟨site,source⟩ := parent.history.byteOrigin historical
      exact .historical source ⟨[],List.append_nil _⟩
    · obtain ⟨i,j,tx,row,o,build,c,w,r,a,trees,mmr,prior,source⟩ := modernOutput
        (show Parent m past _ _ from ⟨parent.history,parent.initial,parent.start,trace⟩) split' position hit
      exact .modern source

theorem PhysicalOutput.nativeOrigin {m past old suffix n leaf}
    (physical : PhysicalOutput m past old suffix n leaf)
    (history : Branch.BranchHistory m.sha hash m.sinsemilla tree past)
    (initial : SaplingTreeValidation.InitialRootAgreement tree past.state.profile) :
    OutputOrigin m past old suffix n leaf := by
  cases physical with
  | historical source withinPath =>
    obtain ⟨_,_,retained⟩ := source.selectRetainedCreator history withinPath initial
    exact .historical source retained
  | modern source => exact .modern source

theorem AnchorCut.outputOrigin {m past recent s anchor old suffix n leaf}
    (parent : Parent m past recent s) (cut : AnchorCut m past recent anchor old suffix)
    (history : Branch.BranchHistory m.sha hash m.sinsemilla Zcash.Primitives.Pedersen.Protocol.tree past)
    (found : (commitments old suffix)[n]? = some (encodeBase leaf)) : OutputOrigin m past old suffix n leaf :=
  (cut.physicalOutput parent found).nativeOrigin history parent.initial

/-- A local Pedersen discrepancy on these particular path queries and
reference leaves, not a hypothesis of canonical circuit inputs. -/
def PathDiscrepancy (old : List AcceptedOccurrence) (suffix : List SuffixOccurrence) (w : SpendWitness) : Prop :=
  ∃ leaves, leaves.map encodeBase = commitments old suffix ∧
    PathCollision tree Concrete.primitives leaves w.path w.oldCommitment.u

theorem AnchorCut.physicalOriginOrDiscrepancy {m past recent s anchor old suffix inputs w}
    (parent : Parent m past recent s) (cut : AnchorCut m past recent anchor old suffix)
    (decoded : decodeBase anchor = some inputs.anchor)
    (meaning : SpendMeaning Coordinates.group Concrete.primitives inputs w) (positive : w.value ≠ 0) :
    PhysicalOutput m past old suffix w.path.position.toNat w.oldCommitment.u ∨ PathDiscrepancy old suffix w := by
  obtain ⟨leaves, encoded, bound, root⟩ := cut.tree
  rw [← root,decodeBase_encodeBase] at decoded
  have valid := meaning.2.2.pathValidity.resolve_left positive
  rw [← Option.some.inj decoded] at valid
  rcases Zcash.Pools.Sapling.NoteTree.pathOrigin concreteCompression bound valid with allocated | collision | padding
  · have found : (commitments old suffix)[w.path.position.toNat]? = some (encodeBase w.oldCommitment.u) := by
      rw [← encoded, List.getElem?_map, allocated.leaf, Option.map_some]
    exact .inl (cut.physicalOutput parent found)
  · exact .inr ⟨leaves,encoded,collision⟩
  · exact (onCurve_ne_uncommitted meaning.2.1.2.2.1.1 padding.2).elim

theorem AnchorCut.originOrDiscrepancy {m past recent s anchor old suffix inputs w}
    (parent : Parent m past recent s) (cut : AnchorCut m past recent anchor old suffix)
    (history : Branch.BranchHistory m.sha hash m.sinsemilla Zcash.Primitives.Pedersen.Protocol.tree past)
    (decoded : decodeBase anchor = some inputs.anchor)
    (meaning : SpendMeaning Coordinates.group Concrete.primitives inputs w) (positive : w.value ≠ 0) :
    OutputOrigin m past old suffix w.path.position.toNat w.oldCommitment.u ∨ PathDiscrepancy old suffix w :=
  (cut.physicalOriginOrDiscrepancy parent decoded meaning positive).imp
    (fun physical => physical.nativeOrigin history parent.initial) id

end Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
