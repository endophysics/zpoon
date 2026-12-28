module

public import Zcash.Experimental.NU8.Economics.LocalRecovery
public import Zcash.Experimental.NU8.Economics.Proofs
public import Zcash.Pools.Orchard.Recovery.LocalProofs
public import Zcash.Pools.Orchard.Recovery.Proofs
import all Zcash.Pools.Orchard.Recovery.KeysProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Economics.LocalRecovery
open Zcash.Pools.Orchard Recovery
open Zcash.Encoding.Fields

/-- The selected domain is independent of every supplied out-of-domain
interpretation, including when a locally owned operation refuses. -/
theorem answer_eval (p : Primitives) (op : Operation) (valid : op.Valid) :
    answer op = op.eval (Recovery.localPrimitives p) := by
  unfold answer selectedAnswer
  by_cases site : op.residual = true
  · simp only [site, ↓reduceIte, localAnswer_eval p op site valid, Option.getD_some]
  · simp only [site]
    cases owned : keyAnswer op with
    | some ans => exact (owned_eval _ op owned).symm
    | none =>
      cases hashed : concreteAnswer op with
      | some b => exact (hash_eval_keys _ op hashed).symm
      | none => cases op <;> simp_all [Operation.residual, keyAnswer, concreteAnswer]

theorem owned_failure {op} (h : selectedAnswer Recovery.localAnswer op = some none) : answer op = none := by
  simp [answer, h]

/-- Check the typed request domain before every continuation, including on
non-successful notes. The domain depends on widths, not on provider answers. -/
def Domained : Recovery.Plan α → Prop
  | .done _ | .failed _ => True
  | .request op next => op.Valid ∧ ∀ b, b.size = op.width → Domained (next b)

private theorem wire_width (w : Zcash.Types.Hash32) : (wire w).size = 32 := by
  simp [wire, le, appendLE_size]

private theorem domain_guard (condition : Bool) (e : Error) (next : Unit → Recovery.Plan α) :
    Domained ((Recovery.Plan.require condition e).bind next) ↔
      (condition = true → Domained (next ())) := by
  cases condition <;> simp [Recovery.Plan.require, Recovery.Plan.bind, Domained]

set_option maxHeartbeats 600000 in
theorem plan_domained (input : Input) : Domained (Recovery.plan input) := by
  simp only [Recovery.plan, Recovery.Plan.ask, Bind.bind, Pure.pure, Recovery.Plan.bind, domain_guard,
    Domained, Operation.Valid, Operation.width, wire_width, true_and, and_true]
  intro widths
  obtain ⟨noteWidth, outgoingWidth⟩ := Bool.and_eq_true_iff.mp widths
  have noteWidth : input.encCiphertext.size = 580 := eq_of_beq noteWidth
  have outgoingWidth : input.outCiphertext.size = 80 := eq_of_beq outgoingWidth
  intro ock ockWidth
  refine ⟨⟨ockWidth,outgoingWidth⟩,?_⟩
  intro out outWidth _
  have pkd : (part out 0 32).size = 32 := by simp [part,outWidth]
  have esk : (part out 32 32).size = 32 := by simp [part,outWidth]
  refine ⟨pkd,?_⟩
  intro _ _ _
  refine ⟨⟨esk,pkd⟩,?_⟩
  intro shared sharedWidth
  refine ⟨sharedWidth,?_⟩
  intro kdf kdfWidth
  refine ⟨⟨kdfWidth,noteWidth⟩,?_⟩
  intro plain plainWidth _
  have seed : (part plain 20 32).size = 32 := by simp [part,plainWidth]
  have d : (part plain 1 11).size = 11 := by simp [part,plainWidth]
  have value : (part plain 12 8).size = 8 := by simp [part,plainWidth]
  have le32 (x : Nat) : (le 32 x).size = 32 := by simp [le,appendLE_size]
  refine ⟨seed,?_⟩
  intro _ _ _
  refine ⟨d,?_⟩
  intro gd gdWidth
  refine ⟨seed,?_⟩
  intro psi _
  refine ⟨⟨seed,gdWidth,pkd,value,le32 _⟩,?_⟩
  intro rcm _
  refine ⟨⟨le32 _,gdWidth,pkd,value,le32 _⟩,?_⟩
  intro _ _ _
  exact ⟨⟨esk,gdWidth⟩,fun _ _ _ => trivial⟩

def verdict : Except Stop (α × List Call) → Except Error α
  | .ok (a, _) => .ok a
  | .error e => .error e.stage

theorem execute_eval (p : Primitives) {program : Recovery.Plan α} (d : Domained program) (before : List Call) :
    verdict (execute program before) = program.eval (Recovery.localPrimitives p) := by
  induction program generalizing before with
  | done a => rfl
  | failed e => rfl
  | request op next ih =>
    obtain ⟨valid,domain⟩ := d
    simp only [execute, decide_eq_true valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Recovery.Plan.eval,
      ← answer_eval p op valid]
    cases answer op with
    | none => rfl
    | some bytes =>
      by_cases width : bytes.size = op.width
      · simpa [width] using ih bytes (domain bytes width) (⟨op.role,op.input,bytes⟩ :: before)
      · simp [width, verdict]

theorem recover_eval (p : Primitives) (i : Input) :
    verdict (recover i) = Recovery.run (Recovery.localPrimitives p) i :=
  execute_eval p (plan_domained i) []

/-- Unlike a transcript refusal, a semantic failure is an actual first
failure of the shared interpreter on those exact input bytes. -/
theorem failed {input stop} (h : recover input = .error stop) :
    (∀ p, Recovery.run (Recovery.localPrimitives p) input = .error stop.stage) ∧
      ∀ p n, ¬ Related (Recovery.localPrimitives p) input n := by
  have failed p : Recovery.run (Recovery.localPrimitives p) input = .error stop.stage := by
    rw [← recover_eval, h]; rfl
  exact ⟨failed, fun p _ rel => by cases (failed p).symm.trans (related_complete rel)⟩

theorem recover_iff (p : Primitives) (i : Input) (n : Note) :
    (∃ cs, recover i = .ok (n, cs)) ↔ Related (Recovery.localPrimitives p) i n := by
  rw [← run_iff_related, ← recover_eval]
  cases recover i with
  | error e => simp [verdict]
  | ok pair => rcases pair with ⟨a,cs⟩; simp [verdict]

theorem execute_trace (p : Primitives) {program : Recovery.Plan α} {a : α} {calls : List Call}
    {before : List Call} (ok : execute program before = .ok (a,calls)) :
    ∃ cs, calls = before.reverse ++ cs ∧ program.ExactTrace (Recovery.localPrimitives p) a cs := by
  induction program generalizing calls before with
  | done b => cases ok; exact ⟨[], by simp, rfl⟩
  | failed e => cases ok
  | request op next ih =>
    by_cases valid : op.Valid
    · cases h : answer op with
      | none => simp [execute, valid, h] at ok
      | some b =>
        by_cases width : b.size = op.width
        · have rest : execute (next b) (⟨op.role,op.input,b⟩ :: before) = .ok (a,calls) := by
            simpa [execute, valid, h, width] using ok
          obtain ⟨cs, eq, tail⟩ := ih b rest
          exact ⟨⟨op.role,op.input,b⟩ :: cs, by simpa [List.reverse_cons, List.append_assoc] using eq,
            ⟨⟨valid,rfl,rfl,width⟩, (answer_eval p op valid).symm.trans h,tail⟩⟩
        · simp [execute, valid, h, width] at ok
    · simp [execute, valid] at ok

theorem recover_trace (p : Primitives) {input note calls} (h : recover input = .ok (note,calls)) :
    (Recovery.plan input).ExactTrace (Recovery.localPrimitives p) note calls := by
  obtain ⟨cs,eq,trace⟩ := execute_trace p h
  cases eq
  exact trace

theorem trace_independent (p q : Primitives) (input : Input) (note : Note) (calls : List Call) :
    (Recovery.plan input).ExactTrace (Recovery.localPrimitives p) note calls ↔
      (Recovery.plan input).ExactTrace (Recovery.localPrimitives q) note calls :=
  Recovery.local_independent p q

private theorem append_wire {a b c d : ByteArray} (same : a ++ b = c ++ d) (width : a.size = c.size) :
    a = c ∧ b = d := by
  have bytes := congrArg (fun x : ByteArray => x.data.toList) same
  simp only [ByteArray.toList_data_append] at bytes
  obtain ⟨left,right⟩ := List.append_inj bytes (by simpa using width)
  exact ⟨ByteArray.ext_iff.mpr (Array.toList_inj.mp left), ByteArray.ext_iff.mpr (Array.toList_inj.mp right)⟩

set_option maxHeartbeats 1300000 in
theorem operation_of_wire {a b : Operation} (va : a.Valid) (vb : b.Valid)
    (role : a.role = b.role) (wireEq : a.input = b.input) : a = b := by
  cases a <;> cases b <;> simp [Operation.role] at role
  all_goals simp only [Operation.input, Operation.Valid, ByteArray.append_assoc] at wireEq va vb
  case Ock.Ock =>
    obtain ⟨_,h⟩ := append_wire wireEq rfl
    obtain ⟨_,h⟩ := append_wire h rfl
    obtain ⟨cv,h⟩ := append_wire h (va.1.trans vb.1.symm)
    obtain ⟨cmx,epk⟩ := append_wire h (va.2.1.trans vb.2.1.symm)
    cases cv; cases cmx; cases epk; rfl
  case Out.Out | Note.Note =>
    obtain ⟨key,h⟩ := append_wire wireEq (va.1.trans vb.1.symm)
    obtain ⟨_,cipher⟩ := append_wire h rfl
    cases key; cases cipher; rfl
  case Pkd.Pkd => cases wireEq; rfl
  case Shared.Shared | Epk.Epk =>
    obtain ⟨esk,point⟩ := append_wire wireEq (va.1.trans vb.1.symm)
    cases esk; cases point; rfl
  case Kdf.Kdf =>
    obtain ⟨_,h⟩ := append_wire wireEq rfl
    obtain ⟨shared,epk⟩ := append_wire h (va.1.trans vb.1.symm)
    cases shared; cases epk; rfl
  case Esk.Esk | Psi.Psi =>
    obtain ⟨_,h⟩ := append_wire wireEq rfl
    obtain ⟨seed,h⟩ := append_wire h (va.1.trans vb.1.symm)
    obtain ⟨_,rho⟩ := append_wire h rfl
    cases seed; cases rho; rfl
  case Gd.Gd =>
    obtain ⟨_,diversifier⟩ := append_wire wireEq rfl
    cases diversifier; rfl
  case Rcm.Rcm =>
    obtain ⟨_,h⟩ := append_wire wireEq rfl
    obtain ⟨seed,h⟩ := append_wire h (va.1.trans vb.1.symm)
    obtain ⟨_,h⟩ := append_wire h rfl
    obtain ⟨gd,h⟩ := append_wire h (va.2.1.trans vb.2.1.symm)
    obtain ⟨pkd,h⟩ := append_wire h (va.2.2.1.trans vb.2.2.1.symm)
    obtain ⟨value,h⟩ := append_wire h (va.2.2.2.1.trans vb.2.2.2.1.symm)
    obtain ⟨rho,psi⟩ := append_wire h (va.2.2.2.2.1.trans vb.2.2.2.2.1.symm)
    cases seed; cases gd; cases pkd; cases value; cases rho; cases psi; rfl
  case Commit.Commit =>
    obtain ⟨_,h⟩ := append_wire wireEq rfl
    obtain ⟨rcm,h⟩ := append_wire h (va.1.trans vb.1.symm)
    obtain ⟨gd,h⟩ := append_wire h (va.2.1.trans vb.2.1.symm)
    obtain ⟨pkd,h⟩ := append_wire h (va.2.2.1.trans vb.2.2.1.symm)
    obtain ⟨value,h⟩ := append_wire h (va.2.2.2.1.trans vb.2.2.2.1.symm)
    obtain ⟨rho,psi⟩ := append_wire h (va.2.2.2.2.1.trans vb.2.2.2.2.1.symm)
    cases rcm; cases gd; cases pkd; cases value; cases rho; cases psi; rfl

/-- The excluded interpretations are not used by any operation of the
recovery plan. Fix them here so installed source certificates do not
carry a parameter for a putative native recovery interpretation. -/
def outsideProfile : Primitives :=
  ⟨fun _ _ => .empty, fun _ _ => .empty, fun _ _ _ _ => none,
   fun _ => none, fun _ _ => none, fun _ _ => .empty, fun _ _ => none,
   fun _ _ => none, fun _ _ => none, fun _ => none⟩

def primitives : Primitives := Recovery.localPrimitives outsideProfile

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
    exact ⟨a,atIndex,within,by simp only [ready,↓reduceIte]; exact count,(failed denied).1⟩
  · cases h

end Zcash.Experimental.NU8.Economics.LocalRecovery
