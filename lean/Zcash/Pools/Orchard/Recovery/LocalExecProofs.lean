module

public import Zcash.Pools.Orchard.Recovery.LocalExec
public import Zcash.Pools.Orchard.Recovery.LocalProofs
public import Zcash.Pools.Orchard.Recovery.Proofs
import all Zcash.Pools.Orchard.Recovery.KeysProofs

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery.LocalExec
open Zcash.Encoding.Fields

/-- The selected domain is independent of every supplied out-of-domain
interpretation, including when a locally owned operation refuses. -/
theorem answer_eval (p : Primitives) (op : Operation) (valid : op.Valid) :
    answer op = op.eval (Recovery.localPrimitives p) := by
  unfold answer selectedAnswer
  by_cases site : op.residual = true
  · simp only [site, ↓reduceIte, localAnswer_eval p op site valid]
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

/-- The exact reached successful calls before a first stop. A refused
request records its role but cannot contribute an invented answer. -/
inductive Stops (p : Primitives) : Recovery.Plan α → Stop → Prop
  | failed (e : Error) : Stops p (.failed e) ⟨e, none, []⟩
  | domain (op : Operation) (next : ByteArray → Recovery.Plan α) (h : ¬ op.Valid) :
      Stops p (.request op next) ⟨.transcript, some op.role, []⟩
  | refused (op : Operation) (next : ByteArray → Recovery.Plan α)
      (valid : op.Valid) (h : op.eval p = none) :
      Stops p (.request op next) ⟨Recovery.Plan.failure op, some op.role, []⟩
  | width (op : Operation) (next : ByteArray → Recovery.Plan α) (valid : op.Valid)
      (b : ByteArray) (h : op.eval p = some b) (bad : b.size ≠ op.width) :
      Stops p (.request op next) ⟨.transcript, some op.role, []⟩
  | request (op : Operation) (next : ByteArray → Recovery.Plan α) (valid : op.Valid)
      (b : ByteArray) (h : op.eval p = some b) (width : b.size = op.width)
      (tail : Stops p (next b) stop) :
      Stops p (.request op next) {stop with calls := ⟨op.role, op.input, b⟩ :: stop.calls}

theorem execute_prefix (p : Primitives) {program : Recovery.Plan α} {stop : Stop}
    {before : List Call} (h : execute program before = .error stop) :
    ∃ tail, stop = {tail with calls := before.reverse ++ tail.calls} ∧
      Stops (localPrimitives p) program tail := by
  induction program generalizing stop before with
  | done a => cases h
  | failed e =>
    cases h
    exact ⟨_, by simp, .failed e⟩
  | request op next ih =>
    by_cases valid : op.Valid
    · have eq := answer_eval p op valid
      cases out : answer op with
      | none =>
        simp [execute, valid, out] at h
        subst stop
        exact ⟨_, by simp, .refused op next valid (eq.symm.trans out)⟩
      | some b =>
        by_cases width : b.size = op.width
        · have rest : execute (next b) (⟨op.role, op.input, b⟩ :: before) = .error stop := by
            simpa [execute, valid, out, width] using h
          obtain ⟨tail, reached, stopped⟩ := ih b rest
          exact ⟨_, by simpa [List.reverse_cons, List.append_assoc] using reached,
            .request op next valid b (eq.symm.trans out) width stopped⟩
        · simp [execute, valid, out, width] at h
          subst stop
          exact ⟨_, by simp, .width op next valid b (eq.symm.trans out) width⟩
    · simp [execute, valid] at h
      subst stop
      exact ⟨_, by simp, .domain op next valid⟩

theorem recover_prefix (p : Primitives) {input : Input} {stop : Stop} (h : recover input = .error stop) :
    Stops (localPrimitives p) (Recovery.plan input) stop := by
  obtain ⟨tail, eq, reached⟩ := execute_prefix p (before := []) h
  cases tail
  simpa using eq ▸ reached

end Zcash.Pools.Orchard.Recovery.LocalExec
