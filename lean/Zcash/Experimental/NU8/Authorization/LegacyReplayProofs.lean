module
import all Init.Data.String.Defs

public import Zcash.Experimental.NU8.Authorization.LegacyExec
public import Zcash.Experimental.NU8.Authorization.ScopeProofs
public import Zcash.Pools.Transparent.Script.VM.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Legacy
open Zcash.Pools.Transparent.Script Zcash.Network.Historical

/-- Replay is exact for errors too; a well-associated false trial is not
itself a protocol failure or necessarily a failed Script. -/
theorem replay_iff (r result) : replay r = .ok result ↔ Execution r result := by
  unfold replay Execution program
  split
  next messages =>
    rw [VM.replay_iff, VM.execute_iff]
    refine ⟨fun run => ⟨run, ?_⟩, And.left⟩
    intro trial digest b member
    simpa using List.all_eq_true.mp messages _ member
  next mismatch =>
    refine ⟨by intro h; contradiction, fun h => ?_⟩
    apply False.elim
    apply mismatch
    apply List.all_eq_true.mpr
    intro event member
    cases event with
    | verify trial digest b => simpa using h.2 trial digest b member
    | _ => rfl

/-- Construction needs a meaning for primitives, not an oracle for Script. -/
theorem construct (p : VM.Primitives) (input : Job) :
    ∃ events result, replay ⟨input, events⟩ = .ok result ∧
      (∀ e ∈ events, VM.Meaning p e) ∧ Execution ⟨input, events⟩ result := by
  obtain ⟨events, result, path, truth, messages⟩ :=
    VM.realize p (fun _ => input.message) (program input)
  have executed : Execution ⟨input, events⟩ result :=
    ⟨(VM.execute_iff ..).mp ((VM.replay_iff ..).mp path), messages⟩
  exact ⟨events, result, (replay_iff ..).mpr executed, truth, executed⟩

theorem scan_success (js : List Job) (rs : List Record) :
    scan js rs = .ok () ↔ rs.map Record.input = js ∧
      ∀ r ∈ rs, Execution r (.ok ()) := by
  induction js generalizing rs with
  | nil =>
    cases rs with
    | nil => simp [scan]
    | cons r rs => simp [scan]
  | cons j js ih =>
    cases rs with
    | nil => simp [scan]
    | cons r rs =>
      simp only [scan, List.map_cons, List.cons.injEq, List.mem_cons,
        forall_eq_or_imp, ← replay_iff]
      by_cases eq : r.input = j
      · simp only [eq, ↓reduceIte, true_and]
        cases replay r with
        | error e => simp
        | ok result =>
          cases result with
          | error e => cases rs <;> simp
          | ok u =>
            cases u
            simp [ih, ← replay_iff]
      · simp [eq]

/-- A checked Script rejection contains exactly the successful records before
the failing final record and a remaining (possibly empty) job suffix. -/
theorem scan_script (js : List Job) (rs : List Record) (occ idx : Nat) (reason : VM.Failure) :
    scan js rs = .error (.script occ idx reason) ↔
      ∃ before failed remaining,
        rs = before ++ [failed] ∧
        js = before.map Record.input ++ failed.input :: remaining ∧
        (∀ r ∈ before, Execution r (.ok ())) ∧
        failed.input.occurrence = occ ∧ failed.input.context.inputIndex = idx ∧
        Execution failed (.error reason) := by
  induction js generalizing rs with
  | nil =>
    cases rs <;> simp [scan]
  | cons j js ih =>
    cases rs with
    | nil => simp [scan]
    | cons r rs =>
      constructor
      · intro h
        simp only [scan] at h
        split at h
        next eq =>
          cases hr : replay r with
          | error e => simp [hr] at h
          | ok result =>
            cases result with
            | error e =>
              cases rs with
              | nil =>
                simp [hr] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                exact ⟨[], r, js, rfl, by simp [eq], by simp, rfl, rfl,
                  (replay_iff ..).mp hr⟩
              | cons x xs => simp [hr] at h
            | ok u =>
              cases u
              simp only [hr] at h
              obtain ⟨before, failed, remaining, rows, jobs, success, ho, hi, failure⟩ :=
                (ih rs).mp h
              exact ⟨r :: before, failed, remaining, by simp [rows],
                by simp [eq, jobs], by simpa [← replay_iff, hr] using success,
                ho, hi, failure⟩
        next ne => simp at h
      · rintro ⟨before, failed, remaining, rows, jobs, success, ho, hi, failure⟩
        cases before with
        | nil =>
          simp only [List.nil_append, List.map_nil] at rows jobs
          cases rows
          simp only [List.cons.injEq] at jobs
          obtain ⟨eq, rfl⟩ := jobs
          simp [scan, eq, (replay_iff ..).mpr failure, ho, hi]
        | cons first before =>
          simp only [List.cons_append, List.map_cons, List.cons.injEq] at rows jobs
          obtain ⟨rfl, rows⟩ := rows
          obtain ⟨eq, jobs⟩ := jobs
          have head := success r (by simp)
          have tail : ∀ r ∈ before, Execution r (.ok ()) := by
            intro r member
            exact success r (by simp [member])
          have next := (ih _).mpr ⟨before, failed, remaining, rows, jobs, tail, ho, hi, failure⟩
          simp [scan, ← eq, (replay_iff ..).mpr head, next]

structure Authorized (p : Profile) (q : Coins.Request) (t : Transcript) (c : Coverage) : Prop where
  epoch : q.parameters.epoch = Zcash.Network.NU8.branchId.toNat
  registered : Registered
  resolved : Coins.Component p (normalize q) c.proposal
  scope : t.scope = binding p q
  records : c.legacy = t.records
  order : c.legacy.map Record.input = jobs c.proposal
  execution : ∀ r ∈ c.legacy, Execution r (.ok ())

theorem check_iff (p q t c) : (check p q t).2 = .ok c ↔ Authorized p q t c := by
  change (match (Authorization.submit p q).2 with
    | .error reason => Except.error (Error.source reason)
    | .ok out => finish p q out t) = .ok c ↔ _
  constructor
  · intro ok
    cases h : (Authorization.submit p q).2 with
    | error => simp [h] at ok
    | ok out =>
      simp only [h, finish] at ok
      split at ok <;> try contradiction
      rename_i scope
      cases hs : scan (jobs out) t.records with
      | error e => simp [hs] at ok
      | ok u =>
        cases u
        simp only [hs] at ok
        cases ok
        obtain ⟨order, execution⟩ := (scan_success ..).mp hs
        obtain ⟨epoch, registry, done⟩ := (Authorization.submit_iff ..).mp h
        exact ⟨epoch, registry, done, scope, rfl, order, execution⟩
  · intro h
    have ok := (Authorization.submit_iff p q c.proposal).mpr ⟨h.epoch, h.registered, h.resolved⟩
    have success := (scan_success (jobs c.proposal) t.records).mpr
      ⟨by simpa [← h.records] using h.order, by simpa [← h.records] using h.execution⟩
    simp only [ok, finish, h.scope, ite_true, success]
    cases c
    simp only [Except.ok.injEq, Coverage.mk.injEq, true_and]
    exact h.records.symm

theorem finish_script_iff (p q out t occ idx reason) :
    finish p q out t = .error (.script occ idx reason) ↔
      t.scope = binding p q ∧
      ∃ before failed remaining,
        t.records = before ++ [failed] ∧
        jobs out = before.map Record.input ++ failed.input :: remaining ∧
        (∀ r ∈ before, Execution r (.ok ())) ∧
        failed.input.occurrence = occ ∧ failed.input.context.inputIndex = idx ∧
        Execution failed (.error reason) := by
  unfold finish
  split
  next scope =>
    simp only [scope, true_and]
    cases h : scan (jobs out) t.records with
    | error e => simpa [h] using (scan_script (jobs out) t.records occ idx reason)
    | ok u => cases u; simpa [h] using (scan_script (jobs out) t.records occ idx reason)
  next scope => simp [scope]

theorem check_script_iff (p q t occ idx reason) :
    (check p q t).2 = .error (.script occ idx reason) ↔
      ∃ out, (Authorization.submit p q).2 = .ok out ∧
        finish p q out t = .error (.script occ idx reason) := by
  unfold check
  cases (Authorization.submit p q).2 <;> simp

theorem check_script_ne_ok {p q t occ idx reason c}
    (failure : (check p q t).2 = .error (.script occ idx reason)) :
    (check p q t).2 ≠ .ok c := by rw [failure]; simp

theorem failure_preserves {p q t e} (failure : (check p q t).2 = .error e)
    (next : Coins.Request) (fresh : Transcript) :
    check p q t = (q.parent, .error e) ∧
    check p {next with parent := (check p q t).1} fresh =
      check p {next with parent := q.parent} fresh := ⟨Prod.ext rfl failure, rfl⟩

/-- Exact location in the suspension tree before the next operation. -/
inductive Consumed : VM.Plan Unit → List VM.Event → VM.Plan Unit → Prop where
  | nil : Consumed plan [] plan
  | attempt : Consumed next xs rest → Consumed (.attempt c next) (.attempt c :: xs) rest
  | hash {output : ByteArray} {a : VM.Algorithm} : output.size = a.width → Consumed (k output) xs rest →
      Consumed (.hash site a input k) (.hash site a input output :: xs) rest
  | verify {digest : ByteArray} : digest.size = 32 → Consumed (k b) xs rest →
      Consumed (.verify trial k) (.verify trial digest b :: xs) rest

private theorem cut_verify {plan : VM.Plan Unit} {before after trial digest b result}
    (run : VM.Runs plan (before ++ VM.Event.verify trial digest b :: after) result) :
    ∃ k, Consumed plan before (.verify trial k) ∧ VM.Runs (k b) after result := by
  induction before generalizing plan with
  | nil => cases run with | verify _ tail => exact ⟨_, .nil, tail⟩
  | cons event xs ih =>
    cases run with
    | attempt tail => obtain ⟨k, h, r⟩ := ih tail; exact ⟨k, .attempt h, r⟩
    | hash w tail => obtain ⟨k, h, r⟩ := ih tail; exact ⟨k, .hash w h, r⟩
    | verify w tail => obtain ⟨k, h, r⟩ := ih tail; exact ⟨k, .verify w h, r⟩

/-- The suffix starts at the continuation selected by this very Boolean,
even when another event has equal bytes. -/
theorem Execution.trial {r result before after trial digest b}
    (run : Execution r result) (v7 : r.input.context.requireAll = true)
    (atEvent : r.events = before ++ VM.Event.verify trial digest b :: after) :
    digest = r.input.message.val ∧ VM.VerifyOrigin (.verify trial digest b) ∧
    ∃ k, Consumed (program r.input) before (.verify trial k) ∧ VM.Runs (k b) after result := by
  have member : VM.Event.verify trial digest b ∈ r.events := by simp [atEvent]
  have path := (VM.execute_iff ..).mpr run.1
  rw [atEvent] at path
  exact ⟨run.2 _ _ _ member, VM.evaluation_verify_origin run.1 v7 _ member, cut_verify path⟩

end Zcash.Experimental.NU8.Authorization.Legacy
