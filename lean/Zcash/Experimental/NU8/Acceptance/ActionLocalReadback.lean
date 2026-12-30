module

import all Zcash.Experimental.NU8.Acceptance.Proofs
import all Zcash.Experimental.NU8.Acceptance.BatchProofs
public import Zcash.Experimental.NU8.Acceptance.ActionLocal

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Batch

open Parallel.SpendBatch
open Authorization.Shielded (Receipt)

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
