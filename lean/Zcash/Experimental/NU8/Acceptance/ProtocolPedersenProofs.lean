module

public import Zcash.Experimental.NU8.Acceptance.ProtocolPedersen
public import Zcash.Experimental.NU8.Acceptance.Progress
public import Zcash.Chain.Historical.Pedersen

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ProtocolPedersen

open Zcash.Validation.Historical Zcash.Pools.Sapling ShieldedState
open Zcash.Primitives.Pedersen.Protocol (tree compress compress_eq)

/-- Set only Sapling compression; proof, recovery and other meanings are
unchanged. -/
def meaning (m : Meaning) : Meaning := {m with pedersen := tree}

/-- Reached operations return the independent protocol combine on the exact
associated request. There is no reply at another request or list index. -/
theorem exchange_protocol (observe : Observer Id) (req : SaplingTreeStaged.Request) :
    let c := req.call
    sapling observe req = .ok [⟨req, (Statement.Jubjub.ofAffine
      (Zcash.Primitives.Pedersen.pointSpec (NoteTree.packedBits c.level c.left c.right)
        Zcash.Primitives.Pedersen.Protocol.segmentMeaning)).val.u⟩] := by
  simp only [sapling_id,ConcretePedersen.exchange,compress_eq,
    Zcash.Primitives.Pedersen.Protocol.compressPoint_refines]

/-- The selected profile check establishes the derived empty root and the
empty frontier's actual representation, not an arbitrary nonempty cache. -/
theorem profile {q : Scope} (ok : ConcretePedersen.checkProfile q.before.profile = true) :
    SaplingTreeValidation.InitialRootAgreement tree q.before.profile :=
  (ConcretePedersen.profile_iff _).mp ok

theorem checked {q : Scope} {run : Except Failure α} {out : α}
    (ok : withProfile (m := Id) q run = .ok out) :
    ConcretePedersen.checkProfile q.before.profile = true ∧ run = .ok out := by
  unfold withProfile at ok
  split at ok
  · rename_i h; exact ⟨h,ok⟩
  · split at ok <;> cases ok

structure Providers (m : Meaning) (q : Scope) (b : Backend Id) : Prop where
  hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job b.send)
  header : ∀ request owner, b.header request = Header.Reply.result owner true → m.equihash owner
  observations : ∀ c plan r, b.collect c plan = .ok r → Evidence m b.build plan r
  action : NoteTreeStaged.Truthful m.sinsemilla b.action

private theorem evidence {m build plan r} (h : Evidence m build plan r) :
    Evidence (meaning m) build plan r := ⟨h.transparent,h.shielded,h.binding,h.encoding,h.recovery⟩

theorem Providers.realizes {m q b} (h : Providers m q b) (observe : Observer Id) :
    Faithful (meaning m) q (withLocalTree b observe) :=
  ⟨h.hashes,h.header,fun c plan r ok => evidence (h.observations c plan r ok),
    by simpa only [withLocalTree,sapling_id,meaning] using ConcretePedersen.truthful,h.action⟩

structure Installed (m : Meaning) (q : Scope) (s : State) : Prop where
  source : Source (meaning m) q s
  initial : SaplingTreeValidation.InitialRootAgreement tree q.before.profile

theorem validate_installed {m q build header r out} (prior : Fidelity (meaning m) q.before)
    (honest : ∀ owner, header = Header.Reply.result owner true → m.equihash owner)
    (obs : ∀ c w, Economics.PreparedFrom m.sha q c → beginChecks q c header = .ok w →
      Evidence m build w.plan r)
    (ok : validate m.sha m.sinsemilla build q header r = .ok out) : Installed m q out.after := by
  obtain ⟨base,ran⟩ := checked ok
  exact ⟨validate_sound prior honest (fun c w h p => evidence (obs c w h p)) ran,profile base⟩

theorem validateM_installed {m q b out observe} (prior : Fidelity (meaning m) q.before)
    (other : Providers m q b) (ok : validateM b q observe = .ok out) : Installed m q out.after := by
  obtain ⟨base,ran⟩ := checked ok
  exact ⟨validateM_sound prior (other.realizes observe) ran,profile base⟩

/-- Installed count, frontier and root represent the full extension of the
retained sequence by exactly the ordered original occurrences. If there are
none the byte representation, not just its denotation, is unchanged. -/
theorem Installed.extension {m q s} (ok : Installed m q s) (old : Leaves)
    (prior : Represents (meaning m) q.before old) :
    ∃ build c w r a trees mmr, Transition (meaning m) q s build c w r a trees mmr ∧
      w.effects.inputs.sapling.leaves.map Statement.encodeBase =
        (commitments .sapling (c.prepared.proposal.rows.map events)).map (·.field.value) ∧
      SaplingTreeValidation.TreeRepresents tree (old.sapling ++ w.effects.inputs.sapling.leaves)
        s.sapling.current ∧
      s.sapling.current.leafCount = q.before.sapling.current.leafCount +
        (commitments .sapling (c.prepared.proposal.rows.map events)).length ∧
      (commitments .sapling (c.prepared.proposal.rows.map events) = [] →
        s.sapling.current = q.before.sapling.current) := by
  obtain ⟨build,c,w,r,a,trees,mmr,step⟩ := ok.source
  have encoded := (Trees.prepare_sources step.contextual.trees).1
  have next := (step.extendsTrees old prior).sapling
  have length := congrArg List.length encoded
  simp only [List.length_map] at length
  refine ⟨build,c,w,r,a,trees,mmr,step,by rw [← step.events]; exact encoded,next,?_,?_⟩
  · obtain ⟨_,_,count,_,_⟩ := next
    obtain ⟨_,_,oldCount,_,_⟩ := prior.sapling
    rw [← step.events,count,Leaves.extend,List.length_append,oldCount,length]
  · rw [← step.events]
    exact step.empty.1 ∘ (Trees.prepare_empty step.contextual.trees).1

/-- At one indexed site, the installed append uses the exact canonical node
of that source field, with the original occurrence and absolute position.
The row-by-row source witness separately connects its field inventory to the
original admitted V5/V6/V7 body, including a zero Sapling public balance. -/
theorem output_at {m q s build c w r a trees mmr} (step : Transition (meaning m) q s build c w r a trees mmr)
    {i : Nat} {site : Site}
    (atSite : (commitments .sapling (c.prepared.proposal.rows.map events))[i]? = some site) :
    ∃ node, w.effects.inputs.sapling.leaves[i]? = some node ∧ Statement.encodeBase node = site.field.value ∧
      (Trees.positioned q.before.asState .sapling (c.prepared.proposal.rows.map events))[i]? =
        some (site,q.before.sapling.current.leafCount + i) ∧
      ∃ (k : Nat) (row : Coins.Resolved) (bundle : ShieldedState.Bundle) (output : Nat),
        c.prepared.proposal.rows[k]? = some row ∧ w.effects.rows[k]? = some (events row) ∧
        EventReadback row (events row) ∧ site.ordinal = row.frame.request.ordinal ∧
        (events row).sapling = some bundle ∧ bundle.commitments[output]? = some site.field := by
  have pos := Trees.positioned_of_at q.before.asState .sapling _ i site atSite
  obtain ⟨node,leaf,value⟩ := Trees.decoded_site_at Statement.encodeBase
    (step.events ▸ (Trees.prepare_sources step.contextual.trees).1) atSite
  have reached := List.mem_of_getElem? atSite
  rw [Trees.commitment_sites] at reached
  obtain ⟨e,member,fields⟩ := List.mem_flatMap.mp reached
  obtain ⟨field,inside,rfl⟩ := List.mem_map.mp fields
  obtain ⟨bundle,present,fieldAt⟩ := List.mem_flatMap.mp inside
  obtain ⟨row,original,rfl⟩ := List.mem_map.mp member
  obtain ⟨k,resolved⟩ := List.mem_iff_getElem?.mp original
  obtain ⟨output,outputAt⟩ := List.mem_iff_getElem?.mp fieldAt
  obtain ⟨mapped,read⟩ := events_index _ resolved
  have sapling : (events row).sapling = some bundle := by
    cases h : (events row).sapling <;> simp_all [Events.bundle]
  exact ⟨node,leaf,value,pos,k,row,bundle,output,resolved,step.events.symm ▸ mapped,
    read,read.1,sapling,outputAt⟩

/-- The activation reset affects the append, not the parent root used by
the original header. The new leaf uses the very root stored in the child. -/
theorem history_handoff {m q s build c w r a trees mmr}
    (step : Transition (meaning m) q s build c w r a trees mmr) :
    ∃ p ls, q.before.history = some p.parent ∧
      c.prepared.flight.context.block.history = p.parent.root ∧
      (History.fields q.before c.prepared.block w.effects.rows (roots s.pools)).sapling.root =
        s.sapling.current.root ∧
      History.SourceStep q.before c.prepared.block w.effects.rows (roots s.pools) p ls mmr ∧
      s.history = some mmr := by
  obtain ⟨p,ls,_,_,_,parent,history⟩ := step.history
  have selected := step.original.context.selected.2.2.2.2.2.2.2.2
  have observed : (q.before.deployment q.stop).retained.history = some p.parent.root := by
    simp [State.deployment,parent]
  rw [observed] at selected
  exact ⟨p,ls,parent,by rw [selected]; rfl,rfl,history,step.writes.history⟩

/-- Interpret the actual historical cut under the same local meaning. The
checked branch and residual historical authorization are not inferred from
its imported tree encoding. -/
theorem origin {m pr path}
    (execution : Zcash.Chain.Historical.Branch.BranchHistory m.sha
      Zcash.Primitives.Blake2b256.Model.hash m.sinsemilla tree path)
    (authorized : Zcash.Chain.Historical.Branch.FullSource pr path)
    (cut : ActivationCut (embed path.state)) (configuration : Configured (embed path.state))
    (base : ConcretePedersen.checkProfile path.state.profile = true)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla) : Origin (meaning m) pr path :=
  ⟨execution,authorized,cut,configuration,(ConcretePedersen.profile_iff _).mp base,initialM⟩

/-- The available external channels are demands on the prescribed source,
not the success of the same tree or validation run. -/
structure Available (m : Meaning) (q : Scope) (x : Prescription) (plan : MixedShielded.Plan)
    (r : Answers) (b : Backend Id) : Prop where
  send : b.send = Digest.send m.sha
  header : b.header (Header.request q x.block) = .result (Header.request q x.block) true
  collect : ∀ c, Demanded q x c → b.collect c plan = .ok r
  action : b.action = NoteTreeStaged.idealExchange m.sinsemilla
  job : b.treeJob < 2 ^ 64
  compare : b.compare x.mmr = .ok none

theorem complete {m q x plan r b} (source : Admitted (meaning m) q x plan b.build r)
    (prior : Fidelity (meaning m) q.before)
    (base : ConcretePedersen.checkProfile q.before.profile = true)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (time : Header.Eligible q x.block) (available : Available m q x plan r b) (observe : Observer Id) :
    ∃ out : Ready q, validateM b q observe = .ok out ∧ out.after = x.after q.before := by
  have realizes : Realizes (meaning m) q x plan r (withLocalTree b observe) :=
    ⟨available.send,available.header,available.collect,(sapling_id observe).trans ConcretePedersen.exchange_eq,
      available.action,available.job,available.compare⟩
  obtain ⟨out,_,staged,post⟩ := scoped_complete (b := withLocalTree b observe)
    source prior (profile base) initialM time realizes
  exact ⟨out,by simpa only [validateM,withProfile,base,↓reduceIte] using staged,post⟩

end Zcash.Experimental.NU8.Acceptance.ProtocolPedersen
