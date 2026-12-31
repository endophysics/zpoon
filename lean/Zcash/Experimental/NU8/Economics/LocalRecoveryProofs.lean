module

public import Zcash.Experimental.NU8.Economics.LocalRecovery
public import Zcash.Experimental.NU8.Economics.Proofs
public import Zcash.Pools.Orchard.Recovery.LocalExecProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Economics.LocalRecovery
open Zcash.Pools.Orchard Recovery Recovery.LocalExec

private theorem concrete_keys (p : Primitives) : concretePrimitives (keyPrimitives p) = keyPrimitives p := by
  unfold concretePrimitives keyPrimitives
  congr 1 <;> funext pers msg <;> (by_cases domain : pers.size = 16) <;>
    simp only [concretePrimitives, domain, ↓reduceDIte]

private theorem eval_hashProfile (op : Operation) :
    op.eval (Economics.localPrimitives primitives) = op.eval primitives := by
  change op.eval (concretePrimitives (keyPrimitives _)) = op.eval (keyPrimitives _)
  rw [concrete_keys]

theorem exact_replay {program : Recovery.Plan α} {a : α} {calls : List Call}
    (exactTrace : program.ExactTrace primitives a calls) :
    TraceRuns primitives program calls a ∧ Truthful (Economics.localPrimitives primitives) calls := by
  induction program generalizing calls with
  | done b =>
    cases calls with
    | nil =>
      have same : b = a := exactTrace
      subst b
      exact ⟨.done a, by simp [Truthful]⟩
    | cons hd tl => contradiction
  | failed e => cases calls <;> contradiction
  | request op next ih =>
    cases calls with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨⟨valid,role,original,width⟩,answer,rest⟩ := exactTrace
      obtain ⟨trace,truth⟩ := ih c.output rest
      refine ⟨.request op next c cs a valid role original (by rwa [eval_hashProfile]) width trace, ?_⟩
      intro call mem
      rcases List.mem_cons.mp mem with rfl | later
      · intro other otherValid sameRole sameInput
        have eq := operation_of_wire valid otherValid (role.symm.trans sameRole) (original.symm.trans sameInput)
        subst other
        rwa [eval_hashProfile]
      · exact truth _ later

private theorem rows_complete (j : RecoveryJob) (start : Nat) (as : List WireV5.Action.View)
    (ok : (runRows j start as).refused = none) :
    CompleteRows primitives j.source.bytes j.rawSha256 j.branchId start as
      ((runRows j start as).rows.map (Output.replayTrace j)) ((runRows j start as).rows.map Output.project) ∧
    ∀ t ∈ (runRows j start as).rows.map (Output.replayTrace j),
      Truthful (Economics.localPrimitives primitives) t.calls := by
  induction as generalizing start with
  | nil => exact ⟨.nil start, by simp [runRows]⟩
  | cons a as ih =>
    by_cases domain : InCoinbase j a
    · cases recovered : recover (a.materialize j.source.bytes) with
      | error e => simp [runRows,domain,recovered] at ok
      | ok pair =>
        obtain ⟨n,cs⟩ := pair
        simp only [runRows, domain, not_true_eq_false, ↓reduceIte, recovered] at ok ⊢
        obtain ⟨tail,truth⟩ := ih (start+1) ok
        obtain ⟨trace,meaning⟩ := exact_replay (recover_trace outsideProfile recovered)
        refine ⟨.cons start a as _ _ _ _ n rfl rfl rfl rfl domain.2.1 trace rfl rfl tail, ?_⟩
        intro t mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact meaning
        · exact truth t rest
    · simp [runRows,domain] at ok

theorem collected {j r} (ok : collect j = .ok r) :
    r.job = j ∧ j.ready = true ∧
    CompleteRows primitives j.source.bytes j.rawSha256 j.branchId 0 j.actions
      r.ironwoodRecovery r.recoveredOutputs ∧ Economics.truthful primitives r := by
  unfold collect run at ok
  split at ok
  · rename_i ready
    unfold Run.replies at ok
    cases completion : (runRows j 0 j.actions).refused with
    | some e => simp [completion] at ok
    | none =>
      simp only [completion] at ok
      cases ok
      obtain ⟨rows,meaning⟩ := rows_complete j 0 j.actions completion
      exact ⟨rfl,(Bool.and_eq_true_iff.mp ready).1,rows,fun t mem c atCall op _ => meaning t mem c atCall op⟩
  · cases ok

theorem collected_source {j r} (ok : collect j = .ok r) : RecoverySource primitives j r := by
  obtain ⟨owner,ready,rows,truth⟩ := collected ok
  exact checkRecovery_sound truth (checkRecovery_complete owner ready rows)

theorem collected_settlement {sha s c r x} (source : PreparedFrom sha s c)
    (solved : collect c.job = .ok r) (finished : finish c r = .ok x) :
    Economics.Source sha primitives s c r x ∧ Settlement s.before.profile s.before.parent.economics
      c.schedule c.prepared.proposal.rows c.prepared.proposal.economics := by
  have proof := finish_sound source (collected solved).2.2.2 finished
  exact ⟨proof,proof.settlement⟩

/-- Valid original intervals and mathematical recovery suffice, without
assuming any provider answers, transcripts, or verdict from the finisher. -/
def Recoverable (j : RecoveryJob) : Prop :=
  j.ready = true ∧ j.source.Valid ∧
    ∀ a ∈ j.actions, InCoinbase j a ∧ ∃ n, Related primitives (a.materialize j.source.bytes) n

theorem recovery_progress {j} (valid : Recoverable j) : ∃ r, collect j = .ok r := by
  obtain ⟨ready,cursor,source⟩ := valid
  have existsRows (as : List WireV5.Action.View) (i : Nat)
      (source : ∀ a ∈ as, InCoinbase j a ∧ ∃ n, Related primitives (a.materialize j.source.bytes) n) :
      (runRows j i as).refused = none := by
    induction as generalizing i with
    | nil => rfl
    | cons a as ih =>
      obtain ⟨owned,n,rel⟩ := source a (by simp)
      obtain ⟨cs,ok⟩ := (recover_iff outsideProfile _ _).mpr rel
      simp only [runRows,owned,not_true_eq_false,↓reduceIte,ok]
      exact ih (i + 1) (fun b mem => source b (List.mem_cons_of_mem _ mem))
  unfold collect run Run.replies
  simp [ready,cursor,existsRows _ 0 source]

theorem economic_progress {j c} (owner : c.job = j) (valid : Recoverable j)
    (paid : Payouts c.schedule.required c.prepared.proposal.rows) :
    ∃ r x, collect c.job = .ok r ∧ finish c r = .ok x := by
  obtain ⟨r,ran⟩ := recovery_progress valid
  have same : collect c.job = .ok r := by rwa [owner]
  obtain ⟨associated,ready,rows,_⟩ := collected same
  obtain ⟨x,done⟩ := finish_complete (checkRecovery_complete associated ready rows) paid
  exact ⟨r,x,same,done⟩

theorem no_actions {j} (ready : j.ready = true) (cursor : j.source.Valid) (absent : j.actions = []) :
    collect j = .ok ⟨j, [], []⟩ := by
  simp [collect, run, Run.replies, ready, cursor, absent, runRows]

theorem rows_refusal {j start as index stop}
    (h : (runRows j start as).refused = some (.note index stop)) :
    ∃ i a, as[i]? = some a ∧ index = start + i ∧ InCoinbase j a ∧
      (runRows j start as).rows.length = i ∧ recover (a.materialize j.source.bytes) = .error stop := by
  induction as generalizing start with
  | nil => cases h
  | cons a as ih =>
    by_cases domain : InCoinbase j a
    · cases ok : recover (a.materialize j.source.bytes) with
      | error error =>
        simp only [runRows,domain,not_true_eq_false,↓reduceIte,ok] at h
        cases h
        exact ⟨0,a,rfl,by simp,domain,by simp [runRows,domain,ok],ok⟩
      | ok pair =>
        obtain ⟨n,cs⟩ := pair
        simp only [runRows,domain,not_true_eq_false,↓reduceIte,ok] at h
        obtain ⟨i,out,atIndex,ordinal,within,users,failed⟩ := ih h
        exact ⟨i+1,out,by simpa using atIndex,by omega,within,
          by simp [runRows,domain,ok,users],failed⟩
    · simp [runRows,domain] at h

/-- A semantic local refusal names the first original failing occurrence.
No unstarted Action or provider reply can supply this result. -/
theorem run_refusal {j i stop} (h : (run j).refused = some (.note i stop)) :
    ∃ a, j.actions[i]? = some a ∧ InCoinbase j a ∧ (run j).rows.length = i ∧
      (∀ p, Recovery.run (Recovery.localPrimitives p) (a.materialize j.source.bytes) = .error stop.stage) := by
  unfold run at h ⊢
  split at h
  · rename_i ready
    obtain ⟨k,a,atIndex,ordinal,within,count,denied⟩ := rows_refusal h
    have same : i = k := by simpa using ordinal
    rw [same]
    exact ⟨a,atIndex,within,by simp only [ready,↓reduceIte]; exact count,(Recovery.LocalExec.failed denied).1⟩
  · cases h

end Zcash.Experimental.NU8.Economics.LocalRecovery
