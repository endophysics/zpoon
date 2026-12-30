module

import all Zcash.Experimental.NU8.Acceptance.Proofs
import all Zcash.Experimental.NU8.Acceptance.BatchProofs
public import Zcash.Experimental.NU8.Acceptance.ActionLocal
public import Zcash.Experimental.NU8.Acceptance.ActionLocalSelection
import all Zcash.Experimental.NU8.Acceptance.LocalSaplingCheck

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Batch

open Parallel.SpendBatch
open Authorization.Shielded (Receipt)

theorem Reply.observed_local (r : Reply p) : r.observed.local? = r.local? := by
  cases r <;> rfl

theorem Reply.observed_action (r : Reply p) : r.observed.action? = r.action? := by
  cases r <;> rfl

theorem localOwnerReply_strict {p : Parallel.Plan} {g : Group p} {a : LocalActionCheck.Residual}
    {actual : {rs : List Receipt // rs = serialReceipts Member.individual g.members}} {r : Reply p}
    (ok : localOwnerReply g a (.inl actual) = .ok r) :
    ∃ checked, r = .individual (.localAction checked) true ∧ checked.residual = a ∧
      (MixedShielded.Evidence.localAction checked).receipts =
        ⟨a.proofCall,true⟩ :: actual.val ++ [⟨a.bindingCall,true⟩] := by
  simp only [localOwnerReply] at ok
  split at ok
  · split at ok
    · rename_i same
      split at ok
      · rename_i accepted
        cases ok
        refine ⟨_,rfl,rfl,?_⟩
        have exactRows : a.spendCalls.map (fun c => (⟨c,true⟩ : Receipt)) = actual.val := by
          rw [same,actual.property,List.map_map]
          apply List.map_congr_left
          intro member seen
          have seenReceipt : member.receipt member.individual ∈ actual.val := by
            rw [actual.property]
            exact List.mem_map_of_mem seen
          have yes : member.individual = true := List.all_eq_true.mp accepted _ seenReceipt
          simp [Member.receipt,yes]
        simp only [MixedShielded.Evidence.receipts,LocalActionCheck.Evidence.calls,
          LocalActionCheck.Residual.calls,List.map_cons,List.map_append,List.map_nil,List.cons_append,exactRows]
      · contradiction
    · contradiction
  · contradiction

end Zcash.Experimental.NU8.Acceptance.Batch

namespace Zcash.Experimental.NU8.Acceptance.ActionLocalSelection

open Zcash.Validation.Historical
open Zcash.Transaction.V7.Shielded.Laws (bind_ok pure_ok)

private theorem checked_owner {k owner j a}
    (checked : LocalSaplingCheck.run k owner j = .ok (some a)) : a.owner = owner := by
  unfold LocalSaplingCheck.run at checked
  rw [bind_ok] at checked
  obtain ⟨site,_,checked⟩ := checked
  cases site with
  | none => simp [pure,Except.pure] at checked
  | some site =>
    simp only [bind_ok,pure_ok,Option.some.injEq] at checked
    obtain ⟨_,_,rfl⟩ := checked
    rfl

/-- Local Sapling's inventory and live session on the same ordered answers
as the Action projection. -/
def UsedSapling {q : Scope} (out : Ready q) (keys : Option SaplingGroth16.Keys)
    (session : Nat) (p : MixedShielded.Plan) (es : List MixedShielded.Evidence) : Prop :=
  ∀ k, keys = some k → SaplingLocal.Used out p es ∧
    ∀ a ∈ out.localSapling, a.owner.session = session

theorem SaplingSource.used {q out keys session p es} (source : SaplingSource keys session p es)
    (retained : (out : Ready q).localSapling = es.filterMap MixedShielded.Evidence.local?)
    (done : MixedShielded.finish p es = .ok ()) : UsedSapling out keys session p es := by
  intro k selected
  have covered := MixedShielded.finish_sound done
  refine ⟨⟨retained,covered,MixedShielded.finish_owners done,?_⟩,?_⟩
  · intro i j e jobAt rowAt pool
    have read := source i j e jobAt rowAt
    cases e with
    | localSapling a => exact ⟨a,rfl⟩
    | mk | localAction | conditionalAction =>
      exact (read (by simp [selected]) pool).elim
  · intro a h
    obtain ⟨e,mem,localAt⟩ := List.mem_filterMap.mp (retained ▸ h)
    obtain ⟨i,rowAt⟩ := List.mem_iff_getElem?.mp mem
    have within := (List.getElem?_eq_some_iff.mp rowAt).1
    rw [← covered.length] at within
    have read := source i _ e (List.getElem?_eq_getElem within) rowAt
    rw [localAt] at read
    obtain ⟨_,_,checked⟩ := read
    exact congrArg LocalSaplingCheck.Owner.session (checked_owner checked)

theorem SaplingSource.local_keys {keys session p} {es : List MixedShielded.Evidence}
    (source : SaplingSource keys session p es) {i : Nat} {j : MixedShielded.Job} {a}
    (jobAt : (MixedShielded.jobs p)[i]? = some j)
    (rowAt : es[i]? = some (MixedShielded.Evidence.localSapling a)) : ∃ k, keys = some k := by
  obtain ⟨k,selected,_⟩ := source i j _ jobAt rowAt
  exact ⟨k,selected⟩

theorem SaplingSource.native_mode {keys session p} {es : List MixedShielded.Evidence}
    (source : SaplingSource keys session p es) {i : Nat} {j : MixedShielded.Job} {key receipts}
    (jobAt : (MixedShielded.jobs p)[i]? = some j)
    (rowAt : es[i]? = some (MixedShielded.Evidence.mk key receipts)) (pool : j.pool = .sapling) : keys = none := by
  cases keys with
  | none => rfl
  | some k => exact (source i j _ jobAt rowAt rfl pool).elim

theorem SaplingSource.counterfactual {keys session} {p : Parallel.Plan} {r : Batch.Answers p}
    (source : SaplingSource keys session p.mixed (r.shielded.map Batch.Reply.observed)) :
    SaplingSource keys session p.mixed r.counterfactual.shielded := by
  intro i j e jobAt rowAt
  obtain ⟨row,atRow,rfl⟩ := Batch.reply_at rowAt
  simpa only [Batch.Reply.observed_local,Batch.Reply.counterfactual_local] using
    source i j row.observed jobAt (Batch.observed_at atRow)

end Zcash.Experimental.NU8.Acceptance.ActionLocalSelection

namespace Zcash.Experimental.NU8.Acceptance.ActionLocal

open Zcash.Validation.Historical

structure WireBoundary (check : LocalActionCheck.Checker) (keys : Option SaplingGroth16.Keys)
    (m : Meaning) (build : Authorization.PQ.Build) (plan : MixedShielded.Plan) (r : Answers) : Prop where
  scripts : Transparent.Truthful m.transparent build r.scripts r.old
  shielded : Interpretation check keys m.shielded (MixedShielded.jobs plan) r.shielded
  recovery : Economics.truthful m.recovery r.recovery

structure BatchWireBoundary (check : LocalActionCheck.Checker) (keys : Option SaplingGroth16.Keys)
    (m : Meaning) (build : Authorization.PQ.Build) (p : Parallel.Plan) (r : Batch.Answers p) : Prop where
  scripts : Transparent.Truthful m.transparent build r.scripts r.old
  shielded : Interpretation check keys m.shielded p.shielded (r.shielded.map Batch.Reply.observed)
  recovery : Economics.truthful m.recovery r.recovery

structure IOContext (m : Meaning) (b : Backend IO) (q : Scope) : Prop where
  hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job b.send)
  header : ∀ request owner, Returned (b.header request) (.result owner true) → m.equihash owner
  trees : ∀ (c : Economics.Candidate) (w : Work) (x : TreesAt), Returned (ShieldedState.Trees.run b.sapling b.action
    (saplingContext q b.treeJob c) (actionContext q b.treeJob c) w.effects.inputs) (.ok x) →
      ShieldedState.Trees.construct m.pedersen m.sinsemilla w.effects.inputs = .ok x

/-- The issued ordinary ticket uses the actual ordered collection, not an
    interpretation obtained by asking the checker to verify a second time. -/
theorem installedIO {b : Backend IO} {q out check keys m}
    (ok : Returned (validateM b q) (.ok out)) (prior : Fidelity (meaning check keys m) q.before)
    (context : IOContext m b q)
    (boundary : ∀ c plan r, Returned (b.collect c plan) (.ok r) → WireBoundary check keys m b.build plan r) :
    ∃ c w r a trees mmr, Returned (b.collect c w.plan) (.ok r) ∧
      out.localActions = r.shielded.filterMap MixedShielded.Evidence.action? ∧
      Transition (meaning check keys m) q out.after b.build c w r a trees mmr := by
  obtain ⟨s,t,ran⟩ := ok
  obtain ⟨c,w,r,reply,a,tree,mmr,observed⟩ := validateIO_steps ran
  have work := observed.execution context.hashes (context.trees c w tree)
  have wire := boundary _ _ _ observed.collected
  have done := (authorized_exact observed.authorized).2.1
  refine ⟨c,w,r,a,tree,mmr,observed.collected,observed.actions.trans (authorize_actions observed.authorized),?_⟩
  apply work.sound (m := meaning check keys m) prior _ (interpreted done wire.shielded wire.scripts wire.recovery)
  intro owner h
  exact context.header _ _ (h ▸ observed.observedHeader)

/-- Conditional interpretation is indexed by the actual retained assurance.
    The `Transition` uses an ordered logical projection; the ticket and
    collected reply keep the real proof, binding and owner journal. -/
theorem installedBatchIO {b : BatchBackend IO} {q out check keys m}
    (ok : Returned (validateBatchM b q) (.ok out)) (prior : Fidelity (meaning check keys m) q.before)
    (context : IOContext m b.ordinary q)
    (boundary : ∀ p r, Returned (b.collect p) (.ok r) → BatchWireBoundary check keys m b.ordinary.build p r)
    (safe : ¬ Parallel.SpendBatch.TranscriptBad out.batch) :
    ∃ c w a trees mmr, let p := Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan
      ∃ (r : Batch.Answers p), Returned (b.collect p) (.ok r) ∧
      out.localActions = r.shielded.filterMap Batch.Reply.action? ∧
      out.assurance = ⟨r.entries,r.audited,r.entries_positive⟩ ∧
      Transition (meaning check keys m) q out.after b.ordinary.build c w r.counterfactual a trees mmr := by
  obtain ⟨c,w,reply,a,tree,mmr,r,stages,collected,authorized,assurance⟩ := validateBatchIO_steps ok
  have safe' : ¬ Parallel.SpendBatch.TranscriptBad r.observations := by
    simpa [Ready.batch,Assurance.batch,assurance,r.entries_exact] using safe
  have wire := boundary _ _ collected
  have work : Execution m.sha m.pedersen m.sinsemilla b.ordinary.build q reply
      r.counterfactual out c w a tree mmr :=
    ⟨stages.domain,Economics.staged_sound context.hashes stages.prepared,stages.plan,
      Batch.authorize_counterfactual authorized safe',context.trees c w tree stages.built,
      stages.history,stages.same,stages.result,stages.charges⟩
  refine ⟨c,w,a,tree,mmr,r,collected,stages.actions.trans (authorizeBatch_actions authorized),assurance,?_⟩
  apply work.sound (m := meaning check keys m) prior _ (interpretedBatch (Batch.authorize_checked authorized) safe'
    wire.shielded wire.scripts wire.recovery)
  intro owner h
  exact context.header _ _ (h ▸ stages.observedHeader)

end Zcash.Experimental.NU8.Acceptance.ActionLocal
