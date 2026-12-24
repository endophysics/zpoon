module

public import Zcash.Experimental.NU8.Resources.OldDigest

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.LegacyWalk

open Zcash.Pools.Transparent.Script
open Zcash.Experimental.NU8

/-- One unit for each framed instruction submitted to the actual VM
instruction relation, including the failing instruction. End-of-program,
malformed framing and the oversized-program guard do not advance it. -/
inductive PhaseCount (ctx : VM.Context) (phase : VM.Phase) (program : ByteArray) :
    VM.State → List VM.Event → Except VM.Failure VM.Stack → Nat → Prop where
  | done (endOfProgram : s.pc = program.size) (balanced : s.branches = []) :
      PhaseCount ctx phase program s [] (.ok s.stack) 0
  | unbalanced (endOfProgram : s.pc = program.size) (unbalanced : s.branches ≠ []) :
      PhaseCount ctx phase program s [] (.error .conditional) 0
  | malformed (notEnd : s.pc ≠ program.size) (noFrame : ¬ ∃ ins, InstructionSpec program s.pc ins) :
      PhaseCount ctx phase program s [] (.error .malformed) 0
  | failure (frame : InstructionSpec program s.pc ins)
      (step : VM.InstructionRun ctx phase program s ins events (.error e)) :
      PhaseCount ctx phase program s events (.error e) 1
  | next (frame : InstructionSpec program s.pc ins)
      (step : VM.InstructionRun ctx phase program s ins first (.ok next))
      (tail : PhaseCount ctx phase program next rest result n) :
      PhaseCount ctx phase program s (first ++ rest) result (n + 1)

theorem phase_exists (run : VM.PhaseRun ctx phase program state events result) :
    ∃ n, PhaseCount ctx phase program state events result n := by
  induction run with
  | done a b => exact ⟨0, .done a b⟩
  | unbalanced a b => exact ⟨0, .unbalanced a b⟩
  | malformed a b => exact ⟨0, .malformed a b⟩
  | failure a b => exact ⟨1, .failure a b⟩
  | next a b c ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .next a b h⟩

private theorem instruction_pc_aux
    (h : VM.InstructionRun ctx phase program s ins events result) :
    ∀ next, result = .ok next → next.pc = ins.stop := by
  cases h with
  | effect _ _ _ _ effect =>
    intro next eq
    cases effect <;> simp_all [VM.stackBound, VM.charged] <;>
      repeat' first | split at eq | subst next | simp_all
  | _ => simp

theorem phase_bound (run : PhaseCount ctx phase program state events result n) :
    n ≤ program.size - state.pc := by
  induction run with
  | done | unbalanced | malformed => simp
  | failure frame step =>
    have progress := instruction_progress frame
    omega
  | next frame step tail ih =>
    have progress := instruction_progress frame
    have pc := instruction_pc_aux step _ rfl
    omega

/-- An oversized program does no instruction advances. -/
inductive ProgramCount (ctx : VM.Context) (phase : VM.Phase)
    (program : ByteArray) (stack : VM.Stack) :
    List VM.Event → Except VM.Failure VM.Stack → Nat → Prop where
  | oversized (large : 10000 < program.size) :
      ProgramCount ctx phase program stack [] (.error .scriptSize) 0
  | run (size : program.size ≤ 10000)
      (execution : PhaseCount ctx phase program { stack := stack } events result n) :
      ProgramCount ctx phase program stack events result n

theorem program_exists (run : VM.ProgramRun ctx phase program stack events result) :
    ∃ n, ProgramCount ctx phase program stack events result n := by
  cases run with
  | oversized large => exact ⟨0, .oversized large⟩
  | run size phase =>
    obtain ⟨n, count⟩ := phase_exists phase
    exact ⟨n, .run size count⟩

theorem program_bound (run : ProgramCount ctx phase program stack events result n) :
    n ≤ program.size ∧ n ≤ 10000 := by
  cases run with
  | oversized _ => simp
  | run size run =>
    have h := phase_bound run
    simp only [Nat.sub_zero] at h
    exact ⟨h, Nat.le_trans h size⟩

/-- Counted phase paths with the original evaluation and ordered event
segments. The existence theorem constructs the phase paths from the
evaluation derivation; this relation alone does not assert uniqueness. -/
inductive EvaluationCount (ctx : VM.Context) (unlock lock : ByteArray) :
    List VM.Event → Except VM.Failure Unit → Nat → Prop where
  | one (evaluation : VM.Evaluation ctx unlock lock events result)
      (u : ProgramCount ctx .unlock unlock [] events (.error e) a) :
      EvaluationCount ctx unlock lock events result a
  | two (evaluation : VM.Evaluation ctx unlock lock (first ++ second) result)
      (u : ProgramCount ctx .unlock unlock [] first (.ok saved) a)
      (l : ProgramCount ctx .lock lock saved second lr b) :
      EvaluationCount ctx unlock lock (first ++ second) result (a + b)
  | three (evaluation : VM.Evaluation ctx unlock lock (first ++ second ++ third) result)
      (u : ProgramCount ctx .unlock unlock [] first (.ok (redeem :: saved)) a)
      (l : ProgramCount ctx .lock lock (redeem :: saved) second (.ok outer) b)
      (r : ProgramCount ctx .redeem redeem saved third rr c) :
      EvaluationCount ctx unlock lock (first ++ second ++ third) result (a + b + c)

theorem evaluation_exists (run : VM.Evaluation ctx unlock lock events result) :
    ∃ n, EvaluationCount ctx unlock lock events result n := by
  cases run with
  | unlockFailure u =>
    obtain ⟨a, au⟩ := program_exists u
    exact ⟨a, .one (.unlockFailure u) au⟩
  | lockFailure u l =>
    obtain ⟨a, au⟩ := program_exists u
    obtain ⟨b, bl⟩ := program_exists l
    exact ⟨a+b, .two (.lockFailure u l) au bl⟩
  | outerFalse u l t =>
    obtain ⟨a, au⟩ := program_exists u
    obtain ⟨b, bl⟩ := program_exists l
    exact ⟨a+b, .two (.outerFalse u l t) au bl⟩
  | ordinary u l t o =>
    obtain ⟨a, au⟩ := program_exists u
    obtain ⟨b, bl⟩ := program_exists l
    exact ⟨a+b, .two (.ordinary u l t o) au bl⟩
  | pushOnlyFailure u l t p q =>
    obtain ⟨a, au⟩ := program_exists u
    obtain ⟨b, bl⟩ := program_exists l
    exact ⟨a+b, .two (.pushOnlyFailure u l t p q) au bl⟩
  | savedEmpty u l t p q =>
    obtain ⟨a, au⟩ := program_exists u
    obtain ⟨b, bl⟩ := program_exists l
    exact ⟨a+b, .two (.savedEmpty u l t p q) au bl⟩
  | redeemFailure u l t p q r =>
    obtain ⟨a, au⟩ := program_exists u
    obtain ⟨b, bl⟩ := program_exists l
    obtain ⟨c, cr⟩ := program_exists r
    exact ⟨a+b+c, .three (.redeemFailure u l t p q r) au bl cr⟩
  | redeemFalse u l t p q r f =>
    obtain ⟨a, au⟩ := program_exists u
    obtain ⟨b, bl⟩ := program_exists l
    obtain ⟨c, cr⟩ := program_exists r
    exact ⟨a+b+c, .three (.redeemFalse u l t p q r f) au bl cr⟩
  | redeemSuccess u l t p q r f =>
    obtain ⟨a, au⟩ := program_exists u
    obtain ⟨b, bl⟩ := program_exists l
    obtain ⟨c, cr⟩ := program_exists r
    exact ⟨a+b+c, .three (.redeemSuccess u l t p q r f) au bl cr⟩

theorem evaluation_bound (run : EvaluationCount ctx unlock lock events result n) :
    n ≤ unlock.size + lock.size + 10000 := by
  cases run with
  | one _ u => have a := (program_bound u).1; omega
  | two _ u l =>
    have a := (program_bound u).1
    have b := (program_bound l).1
    omega
  | three _ u l r =>
    have a := (program_bound u).1
    have b := (program_bound l).1
    have c := (program_bound r).2
    omega

/-- Counted witness for either a successful or failing actual legacy plan. -/
theorem legacy_runs {job : Authorization.Legacy.Job} {events result}
    (run : VM.Runs (Authorization.Legacy.program job) events result) :
    ∃ n, EvaluationCount job.context job.unlock job.lock events result n ∧
      n ≤ job.unlock.size + job.lock.size + 10000 := by
  obtain ⟨n, count⟩ := evaluation_exists ((VM.execute_iff ..).mp run)
  exact ⟨n, count, evaluation_bound count⟩

/-- Old-format uses the exact same VM, with context and scripts selected
from the original transaction and resolved coin. -/
theorem old_runs (j : Acceptance.OldScript.Job) {events result}
    (run : VM.Runs (Acceptance.OldScript.program j) events result) :
    ∃ n, EvaluationCount (Zcash.Validation.Historical.ScriptExecution.context j.signing j.input j.wire)
      (j.wire.scriptSig.extract j.tx.bytes) j.coin.scriptPubKey events result n ∧
      n ≤ (j.wire.scriptSig.extract j.tx.bytes).size + j.coin.scriptPubKey.size + 10000 := by
  have eval := (VM.execute_iff ..).mp (by
    simpa [Acceptance.OldScript.program, Zcash.Validation.Historical.ScriptExecution.program,
      Acceptance.OldScript.Job.signing_bytes] using run)
  obtain ⟨n, count⟩ := evaluation_exists eval
  exact ⟨n, count, evaluation_bound count⟩

/-- Provider interruption may occur after a retained prefix and while the
next operation is pending. A candidate attempt is retained immediately;
hash and verify need provider answers. -/
inductive Pending : VM.Plan Unit → Prop where
  | hash : Pending (.hash site alg input resume)
  | verify : Pending (.verify trial resume)

/-- A finite continuation is constructed from primitive interpretations;
no successful future Script result or provider availability is assumed.
It witnesses an upper bound, not an exact prefix advance count. -/
theorem legacy_prefix_bound (job : Authorization.Legacy.Job)
    (prim : VM.Primitives) {pre rest}
    (cut : Authorization.Legacy.Consumed (Authorization.Legacy.program job) pre rest) :
    pre.length ≤ Legacy.jobEventBudget job := by
  obtain ⟨suffix, result, replay, _, _⟩ :=
    VM.realize prim (fun _ => job.message) rest
  exact Legacy.prefix_length cut ((VM.replay_iff rest suffix result).mp replay)

private theorem append_runs {plan rest : VM.Plan Unit} {pre suffix result}
    (cut : Authorization.Legacy.Consumed plan pre rest)
    (tail : VM.Runs rest suffix result) :
    VM.Runs plan (pre ++ suffix) result := by
  induction cut generalizing suffix result with
  | nil => simpa using tail
  | attempt _ ih => simpa using VM.Runs.attempt (ih tail)
  | hash width _ ih => simpa using VM.Runs.hash width (ih tail)
  | verify width _ ih => simpa using VM.Runs.verify width (ih tail)

/-- An interrupted path is embedded in an actual counted completion, with
no premise that this completion succeeds. The completion count bounds the
completed path, not an independently measured interruption count. -/
theorem legacy_prefix_completion (job : Authorization.Legacy.Job)
    (prim : VM.Primitives) {pre rest}
    (cut : Authorization.Legacy.Consumed (Authorization.Legacy.program job) pre rest) :
    ∃ suffix result n,
      VM.Runs (Authorization.Legacy.program job) (pre ++ suffix) result ∧
      EvaluationCount job.context job.unlock job.lock (pre ++ suffix) result n ∧
      n ≤ job.unlock.size + job.lock.size + 10000 ∧
      pre.length ≤ Legacy.jobEventBudget job := by
  obtain ⟨suffix, result, replay, _, _⟩ :=
    VM.realize prim (fun _ => job.message) rest
  have full := append_runs cut ((VM.replay_iff rest suffix result).mp replay)
  obtain ⟨n, counted, bound⟩ := legacy_runs full
  exact ⟨suffix, result, n, full, counted, bound, legacy_prefix_bound job prim cut⟩

/-- At most one extra event is attempted but not retained at a provider
suspension. This is separate from the retained event count. -/
theorem legacy_pending_events (job : Authorization.Legacy.Job)
    (prim : VM.Primitives) {pre rest}
    (cut : Authorization.Legacy.Consumed (Authorization.Legacy.program job) pre rest)
    (_pending : Pending rest) :
    pre.length ≤ Legacy.jobEventBudget job ∧
      pre.length + 1 ≤ Legacy.jobEventBudget job + 1 := by
  have h := legacy_prefix_bound job prim cut
  exact ⟨h, Nat.add_le_add_right h 1⟩

theorem old_prefix_events (j : Acceptance.OldScript.Job)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    (prim : VM.Primitives) {pre rest}
    (cut : Authorization.Legacy.Consumed (Acceptance.OldScript.program j) pre rest) :
    pre.length ≤ OldScript.jobEventBudget j := by
  obtain ⟨suffix, result, replay, _, _⟩ := VM.realize prim (fun _ => digest) rest
  exact OldScript.prefix_length j digest cut ((VM.replay_iff rest suffix result).mp replay)

theorem old_prefix_completion (j : Acceptance.OldScript.Job)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    (prim : VM.Primitives) {pre rest}
    (cut : Authorization.Legacy.Consumed (Acceptance.OldScript.program j) pre rest) :
    ∃ suffix result n,
      VM.Runs (Acceptance.OldScript.program j) (pre ++ suffix) result ∧
      EvaluationCount (Zcash.Validation.Historical.ScriptExecution.context j.signing j.input j.wire)
        (j.wire.scriptSig.extract j.tx.bytes) j.coin.scriptPubKey (pre ++ suffix) result n ∧
      n ≤ (j.wire.scriptSig.extract j.tx.bytes).size + j.coin.scriptPubKey.size + 10000 ∧
      pre.length ≤ OldScript.jobEventBudget j := by
  obtain ⟨suffix, result, replay, _, _⟩ := VM.realize prim (fun _ => digest) rest
  have full := append_runs cut ((VM.replay_iff rest suffix result).mp replay)
  obtain ⟨n, counted, bound⟩ := old_runs j full
  exact ⟨suffix, result, n, full, counted, bound, old_prefix_events j digest prim cut⟩

theorem old_pending_events (j : Acceptance.OldScript.Job)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    (prim : VM.Primitives) {pre rest}
    (cut : Authorization.Legacy.Consumed (Acceptance.OldScript.program j) pre rest)
    (_pending : Pending rest) :
    pre.length ≤ OldScript.jobEventBudget j ∧
      pre.length + 1 ≤ OldScript.jobEventBudget j + 1 := by
  have h := old_prefix_events j digest prim cut
  exact ⟨h, Nat.add_le_add_right h 1⟩

/-- Ordered events belonging to each reached framed instruction. Empty
chunks are significant: they represent instructions that emit no events. -/
inductive PhaseTrace (ctx : VM.Context) (phase : VM.Phase) (program : ByteArray) :
    VM.State → List VM.Event → Except VM.Failure VM.Stack →
      List (List VM.Event) → Prop where
  | done (endOfProgram : s.pc = program.size) (balanced : s.branches = []) :
      PhaseTrace ctx phase program s [] (.ok s.stack) []
  | unbalanced (endOfProgram : s.pc = program.size) (unbalanced : s.branches ≠ []) :
      PhaseTrace ctx phase program s [] (.error .conditional) []
  | malformed (notEnd : s.pc ≠ program.size)
      (noFrame : ¬ ∃ ins, InstructionSpec program s.pc ins) :
      PhaseTrace ctx phase program s [] (.error .malformed) []
  | failure (frame : InstructionSpec program s.pc ins)
      (step : VM.InstructionRun ctx phase program s ins events (.error e)) :
      PhaseTrace ctx phase program s events (.error e) [events]
  | next (frame : InstructionSpec program s.pc ins)
      (step : VM.InstructionRun ctx phase program s ins first (.ok next))
      (tail : PhaseTrace ctx phase program next rest result chunks) :
      PhaseTrace ctx phase program s (first ++ rest) result (first :: chunks)

theorem phase_trace (run : PhaseCount ctx phase program state events result n) :
    ∃ chunks, PhaseTrace ctx phase program state events result chunks ∧
      chunks.flatten = events ∧ chunks.length = n := by
  induction run with
  | done a b => exact ⟨[], .done a b, rfl, rfl⟩
  | unbalanced a b => exact ⟨[], .unbalanced a b, rfl, rfl⟩
  | malformed a b => exact ⟨[], .malformed a b, rfl, rfl⟩
  | failure a b => exact ⟨[_], .failure a b, by simp, rfl⟩
  | next a b c ih =>
    obtain ⟨chunks, trace, flat, len⟩ := ih
    exact ⟨_ :: chunks, .next a b trace, by simp [flat], by simp [len]⟩

inductive ProgramTrace (ctx : VM.Context) (phase : VM.Phase)
    (program : ByteArray) (stack : VM.Stack) :
    List VM.Event → Except VM.Failure VM.Stack → List (List VM.Event) → Prop where
  | oversized (large : 10000 < program.size) :
      ProgramTrace ctx phase program stack [] (.error .scriptSize) []
  | run (size : program.size ≤ 10000)
      (execution : PhaseTrace ctx phase program { stack := stack } events result chunks) :
      ProgramTrace ctx phase program stack events result chunks

theorem program_trace (run : ProgramCount ctx phase program stack events result n) :
    ∃ chunks, ProgramTrace ctx phase program stack events result chunks ∧
      chunks.flatten = events ∧ chunks.length = n := by
  cases run with
  | oversized large => exact ⟨[], .oversized large, rfl, rfl⟩
  | run size phase =>
    obtain ⟨chunks, trace, flat, len⟩ := phase_trace phase
    exact ⟨chunks, .run size trace, flat, len⟩

/-- The trace follows the same phase-selection and result rules as
`VM.Evaluation`; every chunk is one actually reached instruction. -/
inductive EvaluationTrace (ctx : VM.Context) (unlock lock : ByteArray) :
    List VM.Event → Except VM.Failure Unit → List (List VM.Event) → Prop where
  | unlockFailure (u : ProgramTrace ctx .unlock unlock [] events (.error e) a) :
      EvaluationTrace ctx unlock lock events (.error e) a
  | lockFailure (u : ProgramTrace ctx .unlock unlock [] first (.ok saved) a)
      (l : ProgramTrace ctx .lock lock saved second (.error e) b) :
      EvaluationTrace ctx unlock lock (first ++ second) (.error e) (a ++ b)
  | outerFalse (u : ProgramTrace ctx .unlock unlock [] first (.ok saved) a)
      (l : ProgramTrace ctx .lock lock saved second (.ok outer) b)
      (f : ¬ VM.StackTrue outer) :
      EvaluationTrace ctx unlock lock (first ++ second) (.error .falseTop) (a ++ b)
  | ordinary (u : ProgramTrace ctx .unlock unlock [] first (.ok saved) a)
      (l : ProgramTrace ctx .lock lock saved second (.ok outer) b)
      (t : VM.StackTrue outer) (ordinary : ¬ IsP2SH lock) :
      EvaluationTrace ctx unlock lock (first ++ second) (.ok ()) (a ++ b)
  | pushOnlyFailure (u : ProgramTrace ctx .unlock unlock [] first (.ok saved) a)
      (l : ProgramTrace ctx .lock lock saved second (.ok outer) b)
      (t : VM.StackTrue outer) (p : IsP2SH lock) (q : ¬ VM.PushOnly unlock) :
      EvaluationTrace ctx unlock lock (first ++ second) (.error .pushOnly) (a ++ b)
  | savedEmpty (u : ProgramTrace ctx .unlock unlock [] first (.ok []) a)
      (l : ProgramTrace ctx .lock lock [] second (.ok outer) b)
      (t : VM.StackTrue outer) (p : IsP2SH lock) (q : VM.PushOnly unlock) :
      EvaluationTrace ctx unlock lock (first ++ second) (.error .falseTop) (a ++ b)
  | redeemFailure (u : ProgramTrace ctx .unlock unlock [] first (.ok (redeem :: saved)) a)
      (l : ProgramTrace ctx .lock lock (redeem :: saved) second (.ok outer) b)
      (t : VM.StackTrue outer) (p : IsP2SH lock) (q : VM.PushOnly unlock)
      (r : ProgramTrace ctx .redeem redeem saved third (.error e) c) :
      EvaluationTrace ctx unlock lock (first ++ second ++ third) (.error e) (a ++ b ++ c)
  | redeemFalse (u : ProgramTrace ctx .unlock unlock [] first (.ok (redeem :: saved)) a)
      (l : ProgramTrace ctx .lock lock (redeem :: saved) second (.ok outer) b)
      (t : VM.StackTrue outer) (p : IsP2SH lock) (q : VM.PushOnly unlock)
      (r : ProgramTrace ctx .redeem redeem saved third (.ok final) c)
      (f : ¬ VM.StackTrue final) :
      EvaluationTrace ctx unlock lock (first ++ second ++ third) (.error .falseTop) (a ++ b ++ c)
  | redeemSuccess (u : ProgramTrace ctx .unlock unlock [] first (.ok (redeem :: saved)) a)
      (l : ProgramTrace ctx .lock lock (redeem :: saved) second (.ok outer) b)
      (t : VM.StackTrue outer) (p : IsP2SH lock) (q : VM.PushOnly unlock)
      (r : ProgramTrace ctx .redeem redeem saved third (.ok final) c)
      (f : VM.StackTrue final) :
      EvaluationTrace ctx unlock lock (first ++ second ++ third) (.ok ()) (a ++ b ++ c)

private theorem phase_trace_count (trace : PhaseTrace ctx phase program state events result chunks) :
    PhaseCount ctx phase program state events result chunks.length := by
  induction trace with
  | done a b => exact .done a b
  | unbalanced a b => exact .unbalanced a b
  | malformed a b => exact .malformed a b
  | failure a b => exact .failure a b
  | next a b c ih => simpa [Nat.add_comm] using PhaseCount.next a b ih

private theorem program_trace_count (trace : ProgramTrace ctx phase program stack events result chunks) :
    ProgramCount ctx phase program stack events result chunks.length := by
  cases trace with
  | oversized large => exact .oversized large
  | run size phase => exact .run size (phase_trace_count phase)

/-- The source budget holds for every trace, not just a constructed witness. -/
theorem trace_length (t : EvaluationTrace ctx unlock lock ev result chunks) :
    chunks.length ≤ unlock.size + lock.size + 10000 := by
  cases t with
  | unlockFailure u =>
    have a := (program_bound (program_trace_count u)).1
    omega
  | lockFailure u l | outerFalse u l _ | ordinary u l _ _
  | pushOnlyFailure u l _ _ _ | savedEmpty u l _ _ _ =>
    have a := (program_bound (program_trace_count u)).1
    have b := (program_bound (program_trace_count l)).1
    simp only [List.length_append]
    omega
  | redeemFailure u l _ _ _ r | redeemFalse u l _ _ _ r _
  | redeemSuccess u l _ _ _ r _ =>
    have a := (program_bound (program_trace_count u)).1
    have b := (program_bound (program_trace_count l)).1
    have c := (program_bound (program_trace_count r)).2
    simp only [List.length_append]
    omega

private theorem program_trace_exists (run : VM.ProgramRun ctx phase program stack events result) :
    ∃ chunks, ProgramTrace ctx phase program stack events result chunks ∧
      chunks.flatten = events ∧ chunks.length ≤ program.size ∧ chunks.length ≤ 10000 := by
  obtain ⟨n, count⟩ := program_exists run
  obtain ⟨chunks, trace, flat, len⟩ := program_trace count
  have bound := program_bound count
  exact ⟨chunks, trace, flat, by omega, by omega⟩

theorem evaluation_trace (run : VM.Evaluation ctx unlock lock events result) :
    ∃ chunks, EvaluationTrace ctx unlock lock events result chunks ∧
      chunks.flatten = events ∧ chunks.length ≤ unlock.size + lock.size + 10000 := by
  cases run with
  | unlockFailure u =>
    obtain ⟨a, au, af, al, _⟩ := program_trace_exists u
    exact ⟨a, .unlockFailure au, af, by omega⟩
  | lockFailure u l =>
    obtain ⟨a, au, af, al, _⟩ := program_trace_exists u
    obtain ⟨b, bl, bf, bn, _⟩ := program_trace_exists l
    exact ⟨a ++ b, .lockFailure au bl, by simp [af, bf], by simp only [List.length_append]; omega⟩
  | outerFalse u l t =>
    obtain ⟨a, au, af, al, _⟩ := program_trace_exists u
    obtain ⟨b, bl, bf, bn, _⟩ := program_trace_exists l
    exact ⟨a ++ b, .outerFalse au bl t, by simp [af, bf], by simp only [List.length_append]; omega⟩
  | ordinary u l t o =>
    obtain ⟨a, au, af, al, _⟩ := program_trace_exists u
    obtain ⟨b, bl, bf, bn, _⟩ := program_trace_exists l
    exact ⟨a ++ b, .ordinary au bl t o, by simp [af, bf], by simp only [List.length_append]; omega⟩
  | pushOnlyFailure u l t p q =>
    obtain ⟨a, au, af, al, _⟩ := program_trace_exists u
    obtain ⟨b, bl, bf, bn, _⟩ := program_trace_exists l
    exact ⟨a ++ b, .pushOnlyFailure au bl t p q, by simp [af, bf], by simp only [List.length_append]; omega⟩
  | savedEmpty u l t p q =>
    obtain ⟨a, au, af, al, _⟩ := program_trace_exists u
    obtain ⟨b, bl, bf, bn, _⟩ := program_trace_exists l
    exact ⟨a ++ b, .savedEmpty au bl t p q, by simp [af, bf], by simp only [List.length_append]; omega⟩
  | redeemFailure u l t p q r =>
    obtain ⟨a, au, af, al, _⟩ := program_trace_exists u
    obtain ⟨b, bl, bf, bn, _⟩ := program_trace_exists l
    obtain ⟨c, cr, cf, _, cn⟩ := program_trace_exists r
    exact ⟨a ++ b ++ c, .redeemFailure au bl t p q cr,
      by simp [af, bf, cf], by simp only [List.length_append]; omega⟩
  | redeemFalse u l t p q r f =>
    obtain ⟨a, au, af, al, _⟩ := program_trace_exists u
    obtain ⟨b, bl, bf, bn, _⟩ := program_trace_exists l
    obtain ⟨c, cr, cf, _, cn⟩ := program_trace_exists r
    exact ⟨a ++ b ++ c, .redeemFalse au bl t p q cr f,
      by simp [af, bf, cf], by simp only [List.length_append]; omega⟩
  | redeemSuccess u l t p q r f =>
    obtain ⟨a, au, af, al, _⟩ := program_trace_exists u
    obtain ⟨b, bl, bf, bn, _⟩ := program_trace_exists l
    obtain ⟨c, cr, cf, _, cn⟩ := program_trace_exists r
    exact ⟨a ++ b ++ c, .redeemSuccess au bl t p q cr f,
      by simp [af, bf, cf], by simp only [List.length_append]; omega⟩

/-- Number of entered instructions through the instruction containing
event ordinal `ordinal` (zero based). Empty chunks are counted; multiple
candidate attempts from one instruction do not count as extra advances. -/
def throughEvent : List (List VM.Event) → Nat → Nat
  | [], _ => 0
  | chunk :: chunks, ordinal =>
    if ordinal < chunk.length then 1
    else 1 + throughEvent chunks (ordinal - chunk.length)

theorem throughEvent_le (chunks : List (List VM.Event)) (ordinal : Nat) :
    throughEvent chunks ordinal ≤ chunks.length := by
  induction chunks generalizing ordinal with
  | nil => simp [throughEvent]
  | cons chunk chunks ih =>
    simp only [throughEvent, List.length_cons]
    split
    · omega
    · have h := ih (ordinal - chunk.length); omega

/-- Exact per-job witness at a pending provider request. `pre.length` is
the ordinal of that request in the actual event sequence, and `steps`
counts the containing instruction once even after earlier candidate events.
The continuation supplies only proof of trace shape, not provider success. -/
def PendingTrace (ctx : VM.Context) (unlock lock : ByteArray)
    (plan : VM.Plan Unit) (pre : List VM.Event) (rest : VM.Plan Unit)
    (steps : Nat) : Prop :=
  Authorization.Legacy.Consumed plan pre rest ∧ Pending rest ∧
  ∃ suffix result chunks,
    VM.Runs plan (pre ++ suffix) result ∧
    EvaluationTrace ctx unlock lock (pre ++ suffix) result chunks ∧
    chunks.flatten = pre ++ suffix ∧ pre.length < (pre ++ suffix).length ∧
    steps = throughEvent chunks pre.length

/-- Every pending trace is bounded, independently of how its witness was
constructed. -/
theorem pending_length (t : PendingTrace ctx unlock lock plan pre rest n) :
    n ≤ unlock.size + lock.size + 10000 := by
  obtain ⟨_, _, suffix, result, chunks, _, trace, _, _, same⟩ := t
  subst n
  exact Nat.le_trans (throughEvent_le chunks pre.length) (trace_length trace)

theorem legacy_pending_trace (job : Authorization.Legacy.Job)
    (prim : VM.Primitives) {pre rest}
    (cut : Authorization.Legacy.Consumed (Authorization.Legacy.program job) pre rest)
    (pending : Pending rest) :
    ∃ steps, PendingTrace job.context job.unlock job.lock
        (Authorization.Legacy.program job) pre rest steps ∧
      steps ≤ job.unlock.size + job.lock.size + 10000 := by
  obtain ⟨suffix, result, replay, _, _⟩ :=
    VM.realize prim (fun _ => job.message) rest
  have tail := (VM.replay_iff rest suffix result).mp replay
  have nonempty : 0 < suffix.length := by
    cases pending <;> cases tail <;> simp
  have full := append_runs cut tail
  obtain ⟨chunks, trace, flat, bound⟩ := evaluation_trace ((VM.execute_iff ..).mp full)
  refine ⟨throughEvent chunks pre.length,
    ⟨cut, pending, suffix, result, chunks, full, trace, flat, ?_, rfl⟩, ?_⟩
  · simp only [List.length_append]; omega
  · have h := throughEvent_le chunks pre.length
    omega

theorem old_pending_trace (j : Acceptance.OldScript.Job)
    (digest : Zcash.Primitives.Blake2b256.Digest)
    (prim : VM.Primitives) {pre rest}
    (cut : Authorization.Legacy.Consumed (Acceptance.OldScript.program j) pre rest)
    (pending : Pending rest) :
    ∃ steps, PendingTrace (Zcash.Validation.Historical.ScriptExecution.context j.signing j.input j.wire)
        (j.wire.scriptSig.extract j.tx.bytes) j.coin.scriptPubKey
        (Acceptance.OldScript.program j) pre rest steps ∧
      steps ≤ (j.wire.scriptSig.extract j.tx.bytes).size + j.coin.scriptPubKey.size + 10000 := by
  obtain ⟨suffix, result, replay, _, _⟩ :=
    VM.realize prim (fun _ => digest) rest
  have tail := (VM.replay_iff rest suffix result).mp replay
  have nonempty : 0 < suffix.length := by
    cases pending <;> cases tail <;> simp
  have full := append_runs cut tail
  have eval := (VM.execute_iff ..).mp (by
    simpa [Acceptance.OldScript.program, Zcash.Validation.Historical.ScriptExecution.program,
      Acceptance.OldScript.Job.signing_bytes] using full)
  obtain ⟨chunks, trace, flat, bound⟩ := evaluation_trace eval
  refine ⟨throughEvent chunks pre.length,
    ⟨cut, pending, suffix, result, chunks, full, trace, flat, ?_, rfl⟩, ?_⟩
  · simp only [List.length_append]; omega
  · have h := throughEvent_le chunks pre.length
    omega

/-- A completed or Script-failing job also has a trace with one chunk per
actual advance. -/
theorem legacy_complete_trace {job : Authorization.Legacy.Job} {events result}
    (run : VM.Runs (Authorization.Legacy.program job) events result) :
    ∃ chunks, EvaluationTrace job.context job.unlock job.lock events result chunks ∧
      chunks.flatten = events ∧
      chunks.length ≤ job.unlock.size + job.lock.size + 10000 ∧
      events.length ≤ Legacy.jobEventBudget job := by
  obtain ⟨chunks, trace, flat, bound⟩ := evaluation_trace ((VM.execute_iff ..).mp run)
  exact ⟨chunks, trace, flat, bound, Legacy.plan_length run⟩

theorem old_complete_trace (j : Acceptance.OldScript.Job)
    (digest : Zcash.Primitives.Blake2b256.Digest) {events result}
    (run : VM.Runs (Acceptance.OldScript.program j) events result) :
    ∃ chunks, EvaluationTrace (Zcash.Validation.Historical.ScriptExecution.context j.signing j.input j.wire)
        (j.wire.scriptSig.extract j.tx.bytes) j.coin.scriptPubKey events result chunks ∧
      chunks.flatten = events ∧
      chunks.length ≤ (j.wire.scriptSig.extract j.tx.bytes).size + j.coin.scriptPubKey.size + 10000 ∧
      events.length ≤ OldScript.jobEventBudget j := by
  have eval := (VM.execute_iff ..).mp (by
    simpa [Acceptance.OldScript.program, Zcash.Validation.Historical.ScriptExecution.program,
      Acceptance.OldScript.Job.signing_bytes] using run)
  obtain ⟨chunks, trace, flat, bound⟩ := evaluation_trace eval
  exact ⟨chunks, trace, flat, bound, OldScript.evaluation_length j digest eval⟩

/-- Pending digest construction is charged independently of event retention. -/
theorem old_pending_work (measure : Zcash.Transaction.Digest.V5.Node → Nat)
    (j : Acceptance.OldScript.Job) (digest : Zcash.Primitives.Blake2b256.Digest)
    (prim : VM.Primitives) {pre rest}
    (cut : Authorization.Legacy.Consumed (Acceptance.OldScript.program j) pre rest)
    (pending : VM.Event) :
    OldDigest.eventsWork measure j pre + OldDigest.eventWork measure j pending ≤
      (OldScript.jobEventBudget j + 1) * OldDigest.tagBudget measure j :=
  OldDigest.prefix_with_pending_unconditional measure j digest prim cut pending

/-- Composable per-job bounds at an interrupted old verification: retained
events, the additional attempted request, instruction advances and signing
tree work are kept in separate units. -/
theorem old_verify_interrupted
    (measure : Zcash.Transaction.Digest.V5.Node → Nat)
    (j : Acceptance.OldScript.Job) (digest : Zcash.Primitives.Blake2b256.Digest)
    (prim : VM.Primitives) {pre trial resume}
    (cut : Authorization.Legacy.Consumed (Acceptance.OldScript.program j) pre (.verify trial resume))
    (message : ByteArray) (answer : Bool) :
    ∃ steps, PendingTrace (Zcash.Validation.Historical.ScriptExecution.context j.signing j.input j.wire)
        (j.wire.scriptSig.extract j.tx.bytes) j.coin.scriptPubKey
        (Acceptance.OldScript.program j) pre (.verify trial resume) steps ∧
      steps ≤ (j.wire.scriptSig.extract j.tx.bytes).size + j.coin.scriptPubKey.size + 10000 ∧
      pre.length ≤ OldScript.jobEventBudget j ∧
      pre.length + 1 ≤ OldScript.jobEventBudget j + 1 ∧
      OldDigest.eventsWork measure j pre +
        OldDigest.eventWork measure j (.verify trial message answer) ≤
          (OldScript.jobEventBudget j + 1) * OldDigest.tagBudget measure j := by
  obtain ⟨steps, trace, bound⟩ := old_pending_trace j digest prim cut .verify
  have events := old_pending_events j digest prim cut .verify
  exact ⟨steps, trace, bound, events.1, events.2,
    old_pending_work measure j digest prim cut (.verify trial message answer)⟩

end Zcash.Experimental.NU8.Resources.LegacyWalk
