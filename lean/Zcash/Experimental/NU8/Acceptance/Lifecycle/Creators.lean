module

public import Zcash.Experimental.NU8.Acceptance.Lifecycle.History

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Lifecycle

open Zcash.Types Zcash.Pools.Orchard Zcash.Chain.Historical Zcash.Validation.Historical UtxoProvenance
open ActionAuthorization (Pool)
open ShieldedState (Events Bundle Site)

/-- Read the original owning component of a modern *block*. Its transaction
can itself be V5, V6, or V7. Absent old tails do not produce events. -/
def originalActions (pool : Pool) (row : Coins.Resolved) : List WireV5.Action.View :=
  let old (v : WireV5.View) := if v.tail.isSome then v.actions else []
  match row.frame.body with
  | .old (.v5 b) => match pool with
    | .orchard => old b.orchard
    | .ironwood => []
  | .old (.v6 b) => match pool with
    | .orchard => old b.orchard
    | .ironwood => old b.ironwood
  | .modern v _ => match pool with
    | .orchard => v.shielded.orchard.elim [] (·.body.effects.actions)
    | .ironwood => v.shielded.ironwood.elim [] (·.body.effects.actions)

private theorem originalCommitments (pool : Pool) (row : Coins.Resolved) :
    ShieldedState.commitments (statePool pool) [ShieldedState.events row] =
      ((originalActions pool row).zipIdx.map fun (a,j) => commitmentSite row.frame.request.ordinal j a) := by
  cases h : row.frame.body with
  | old b =>
    cases b with
    | v5 v =>
      cases pool <;> cases hv : v.orchard.tail <;>
        simp [originalActions,ShieldedState.commitments,ShieldedState.sites,ShieldedState.events,h,statePool,
          Events.bundle,ShieldedState.oldAction,hv,ShieldedState.actionFields,commitmentSite]
    | v6 v =>
      cases ho : v.orchard.tail <;> cases hi : v.ironwood.tail <;> cases pool <;>
        simp [originalActions,ShieldedState.commitments,ShieldedState.sites,ShieldedState.events,h,statePool,
          Events.bundle,ShieldedState.oldAction,ho,hi,ShieldedState.actionFields,commitmentSite]
  | modern v roots =>
    cases ho : v.shielded.orchard <;> cases hi : v.shielded.ironwood <;> cases pool <;>
      simp [originalActions,ShieldedState.commitments,ShieldedState.sites,ShieldedState.events,h,statePool,
        Events.bundle,ShieldedState.modernAction,ho,hi,ShieldedState.actionFields,commitmentSite]

/-- The selected physical Action has both its absolute pool position in the
block and its own transaction/Action ordinals. Equal `cmx` values cannot
identify a source. -/
structure CreationRow (pool : Pool) (occurrence : Acceptance.Occurrence) (index : Nat) (site : Site)
    (txIndex actionIndex : Nat) (effect : WireV5.Action.View) (row : Coins.Resolved) : Prop where
  transaction : occurrence.rows[txIndex]? = some row
  original : (originalActions pool row)[actionIndex]? = some effect
  interval : site = commitmentSite row.frame.request.ordinal actionIndex effect
  position : index = (ShieldedState.commitments (statePool pool) (occurrence.events.take txIndex)).length + actionIndex
  eventAt : occurrence.events[txIndex]? = some (ShieldedState.events row)
  readback : ShieldedState.EventReadback row (ShieldedState.events row)

private theorem locate (pool : Pool) {rows : List Coins.Resolved} {i : Nat} {s : Site}
    (atSite : (ShieldedState.commitments (statePool pool) (rows.map ShieldedState.events))[i]? = some s) :
    ∃ ti ai row effect, rows[ti]? = some row ∧ (originalActions pool row)[ai]? = some effect ∧
      s = commitmentSite row.frame.request.ordinal ai effect ∧
      i = (ShieldedState.commitments (statePool pool) ((rows.map ShieldedState.events).take ti)).length + ai := by
  induction rows generalizing i with
  | nil => simp [ShieldedState.commitments,ShieldedState.sites] at atSite
  | cons row rest ih =>
    let pre := ShieldedState.commitments (statePool pool) [ShieldedState.events row]
    have joined : ShieldedState.commitments (statePool pool) ((row :: rest).map ShieldedState.events) =
        pre ++ ShieldedState.commitments (statePool pool) (rest.map ShieldedState.events) := by
      simp [pre, ShieldedState.commitments, ShieldedState.sites]
    rw [joined] at atSite
    by_cases inHead : i < pre.length
    · rw [List.getElem?_append_left inHead] at atSite
      change (ShieldedState.commitments (statePool pool) [ShieldedState.events row])[i]? = _ at atSite
      rw [originalCommitments pool row, List.getElem?_map, List.getElem?_zipIdx] at atSite
      cases h : (originalActions pool row)[i]? with
      | none => simp [h] at atSite
      | some effect =>
        have hit : commitmentSite row.frame.request.ordinal i effect = s := by simpa [h] using atSite
        exact ⟨0,i,row,effect,rfl,h,hit.symm,by simp [ShieldedState.commitments,ShieldedState.sites]⟩
    · have after := Nat.le_of_not_gt inHead
      rw [List.getElem?_append_right after] at atSite
      obtain ⟨ti,ai,r,e,atRow,hit,eq,position⟩ := ih atSite
      refine ⟨ti+1,ai,r,e,atRow,hit,eq,?_⟩
      have add : (ShieldedState.commitments (statePool pool) (((row :: rest).map ShieldedState.events).take (ti+1))).length =
          pre.length + (ShieldedState.commitments (statePool pool) ((rest.map ShieldedState.events).take ti)).length := by
        simp [pre,ShieldedState.commitments,ShieldedState.sites]
      omega

private theorem Chain.sourceOf {m start xs s e} (trace : Chain m start xs s) (member : e ∈ xs) :
    ∃ build c w r a trees mmr, Transition m e.request e.child build c w r a trees mmr ∧
      e.rows = c.prepared.proposal.rows ∧ e.events = w.effects.rows ∧ e.block = c.prepared.block := by
  induction trace with
  | origin => simp at member
  | next _ step ih =>
    rcases List.mem_cons.mp member with rfl | earlier
    · exact ⟨_,_,_,_,_,_,_,step,rfl,rfl,rfl⟩
    · exact ih earlier

/-- Resolve without replaying private authorization. This readback includes
old-format creators in the NU8 suffix rather than relabeling them as V7. -/
theorem creator_row {m start xs s e pool index site} (trace : Chain m start xs s) (member : e ∈ xs)
    (selected : (ShieldedState.commitments (statePool pool) e.events)[index]? = some site) :
    ∃ build c w r a trees mmr, Transition m e.request e.child build c w r a trees mmr ∧
      e.rows = c.prepared.proposal.rows ∧ e.events = w.effects.rows ∧ e.block = c.prepared.block ∧
      ∃ (i j : Nat) (effect : WireV5.Action.View) (resolved : Coins.Resolved),
        CreationRow pool e index site i j effect resolved := by
  obtain ⟨build,c,w,r,a,trees,mmr,step,rows,events,block⟩ := Chain.sourceOf trace member
  have encoded : e.events = e.rows.map ShieldedState.events := by rw [events, rows, step.events]
  rw [encoded] at selected
  obtain ⟨i,j,resolved,effect,atRow,wire,same,position⟩ := locate pool selected
  obtain ⟨atEvent,read⟩ := ShieldedState.events_index _ atRow
  exact ⟨build,c,w,r,a,trees,mmr,step,rows,events,block,i,j,effect,resolved,
    atRow,wire,same,by rwa [encoded],by rwa [encoded],read⟩

private theorem native_take {m : Meaning} {blocks state}
    (checked : FixedNoteHistory m.sha Zcash.Primitives.Blake2b256.Model.hash m.sinsemilla blocks state) (k : Nat) :
    ∃ prior, FixedNoteHistory m.sha Zcash.Primitives.Blake2b256.Model.hash m.sinsemilla (blocks.take k) prior := by
  induction checked with
  | genesis base =>
    rw [List.take_nil]
    exact ⟨_, .genesis base⟩
  | @step blocks before raw receivedAt result prior last ih =>
    by_cases inside : k ≤ blocks.length
    · rwa [List.take_append_of_le_length inside]
    · rw [List.take_of_length_le (by simp; omega)]
      exact ⟨_, .step prior last⟩

/-- Every old part of an eligible anchor cut is a prefix of this path's
original historical records, regardless of the proof policy at the cut. -/
theorem AnchorCut.oldPrefix {m past recent pool key old suffix}
    (cut : AnchorCut m past recent pool key old suffix) : old <+: Branch.occurrences past := by
  cases cut.source with
  | initial => exact ⟨_,rfl⟩
  | historical records _ _ _ => exact ⟨_,records.symm⟩
  | modern => exact ⟨[],by simp⟩
  | retained => exact List.take_prefix _ _

theorem AnchorCut.modernMember {m past recent pool key old suffix e}
    (cut : AnchorCut m past recent pool key old suffix) (mem : e ∈ suffix) : e ∈ recent := by
  cases cut.source with
  | initial | historical | retained => cases mem
  | modern records _ _ =>
    rw [records]
    exact List.mem_append_right _ mem

/-- The old side comes from the actual checked historical cut. Its existing
`Counterexample.sourceReadback` adapters look up bytes with these same indices. -/
theorem AnchorCut.historical_trace {m past recent s pool key old suffix}
    (parent : Parent m past recent s) (cut : AnchorCut m past recent pool key old suffix)
    (nonempty : old ≠ []) : ∃ state, ShieldedHistory.SourceHistory m.sha
      Zcash.Primitives.Blake2b256.Model.hash old state := by
  cases cut.source with
  | initial => contradiction
  | historical _ _ trace _ => exact ⟨_,trace.mixed.sourceShieldedHistory⟩
  | modern => exact ⟨_,parent.fixed.mixed.sourceShieldedHistory⟩
  | @retained k _ _ _ _ =>
    obtain ⟨_,history⟩ := native_take parent.fixed k
    exact ⟨_,history.mixed.sourceShieldedHistory⟩

theorem AnchorCut.modern_trace {m past recent pool key old suffix}
    (cut : AnchorCut m past recent pool key old suffix) (nonempty : suffix ≠ []) :
    ∃ s, Chain m (embed past.state) suffix s := by
  cases cut.source with
  | initial | historical | retained => contradiction
  | modern _ trace _ => exact ⟨_,trace⟩

end Zcash.Experimental.NU8.Acceptance.Lifecycle
