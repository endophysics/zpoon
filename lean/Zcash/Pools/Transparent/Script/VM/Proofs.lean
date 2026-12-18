module

public import Zcash.Pools.Transparent.Script.VM.CoreProofs
public import Zcash.Pools.Transparent.Script.VM.LocalProofs
public import Zcash.Pools.Transparent.Script.VM.PushProofs
public import Zcash.Pools.Transparent.Script.VM.SkipProofs
public import Zcash.Pools.Transparent.Script.VM.IfProofs
public import Zcash.Pools.Transparent.Script.VM.EndProofs
public import Zcash.Pools.Transparent.Script.VM.PlainProofs
public import Zcash.Pools.Transparent.Script.VM.TimeProofs
public import Zcash.Pools.Transparent.Script.VM.CryptoProofs

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

private theorem instruction_forbidden_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (forbidden : Disabled ins.opcode ∨ ins.opcode = 101 ∨ ins.opcode = 102) :
    Runs (advance ctx phase program s ins) events result ↔ InstructionRun ctx phase program s ins events result := by
  have disable : Disabled ins.opcode → disabled ins.opcode = true := by
    simp [disabled, Disabled, Bool.or_eq_true, Bool.and_eq_true, or_assoc]
  constructor
  · intro run
    by_cases large : 520 < ins.payloadStop - ins.payloadStart
    · obtain ⟨rfl, rfl⟩ := (advance_element_iff _ _ _ _ _ _ _ large).mp run
      exact .element large
    have size := Nat.le_of_not_gt large
    by_cases high : 201 < (charged s ins).ops
    · obtain ⟨rfl, rfl⟩ := (advance_cost_iff _ _ _ _ _ _ _ size high).mp run
      exact .cost size high
    have cost := Nat.le_of_not_gt high
    rcases forbidden with op | op
    · obtain ⟨rfl, rfl⟩ := (advance_disabled_iff _ _ _ _ _ _ _ size cost (disable op)).mp run
      exact .disabled size cost op
    · obtain ⟨rfl, rfl⟩ := (advance_invalidConditional_iff _ _ _ _ _ _ _ size cost op).mp run
      exact .invalidConditional size cost op
  · intro run
    cases run with
    | element large => exact (advance_element_iff _ _ _ _ _ _ _ large).mpr ⟨rfl, rfl⟩
    | cost size high => exact (advance_cost_iff _ _ _ _ _ _ _ size high).mpr ⟨rfl, rfl⟩
    | disabled size cost op => exact (advance_disabled_iff _ _ _ _ _ _ _ size cost (disable op)).mpr ⟨rfl, rfl⟩
    | invalidConditional size cost op =>
      exact (advance_invalidConditional_iff _ _ _ _ _ _ _ size cost op).mpr ⟨rfl, rfl⟩
    | effect _ _ enabled normal _ => rcases forbidden with op | op; exact (enabled op).elim; omega

/-- Exhaustive dispatch: control is live even in skipped branches. Disabled
and unconditionally invalid operations cannot reach the local transition. -/
theorem instruction_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State) :
    Runs (advance ctx phase program s ins) events result ↔ InstructionRun ctx phase program s ins events result := by
  by_cases branch : ins.opcode = 99 ∨ ins.opcode = 100
  · exact instruction_if_iff _ _ _ _ _ _ _ branch
  by_cases ending : ins.opcode = 103 ∨ ins.opcode = 104
  · exact instruction_end_iff _ _ _ _ _ _ _ ending
  by_cases active : Reached s
  case neg => exact instruction_skipped_iff _ _ _ _ _ _ _ (by omega) active
  by_cases forbidden : Disabled ins.opcode ∨ ins.opcode = 101 ∨ ins.opcode = 102
  · exact instruction_forbidden_iff _ _ _ _ _ _ _ forbidden
  by_cases push : ins.opcode ≤ 78
  · exact instruction_push_iff _ _ _ _ _ _ _ push active
  by_cases time : ins.opcode = 177
  · exact instruction_time_iff _ _ _ _ _ _ _ time active
  by_cases hash : 166 ≤ ins.opcode ∧ ins.opcode ≤ 170
  · exact instruction_hash_iff _ _ _ _ _ _ _ active hash.1 hash.2
  by_cases sign : 172 ≤ ins.opcode ∧ ins.opcode ≤ 175
  · exact instruction_signing_iff _ _ _ _ _ _ _ active sign.1 sign.2
  by_cases localCode : LocalOpcode ins.opcode
  · exact instruction_local_iff _ _ _ _ _ _ _ localCode active
  apply instruction_plain_iff _ _ _ _ _ _ _ _ active
  unfold LocalOpcode at localCode
  unfold Disabled at forbidden
  unfold PlainOpcode
  omega

/-- Both directions cover the entire trace and its result, not just
a successful final stack or the presence of a valid signature. -/
theorem execute_iff (ctx : Context) (unlock lock : ByteArray) (events : List Event)
    (result : Except Failure Unit) :
    Runs (execute ctx unlock lock) events result ↔ Evaluation ctx unlock lock events result :=
  execute_iff_of_instruction instruction_iff ctx unlock lock events result

/-- A signature instruction occurring on a successful phase path. The
observation retains the exact phase trace, state, and consumed layout. -/
inductive PhaseSigning (ctx : Context) (phase : Phase) (program : ByteArray) :
    State → List Event → Stack → Site → Nat → Stack → Prop where
  | here (frame : InstructionSpec program s.pc ins)
      (active : Reached s) (lower : 172 ≤ ins.opcode) (upper : ins.opcode ≤ 175)
      (execution : Signing ctx ⟨phase, program, ins.start, ins.opcode, s.ordinal⟩
        (charged s ins).ops s.stack first (.ok (ops, stack)))
      (size : ins.payloadStop - ins.payloadStart ≤ 520)
      (cost : (charged s ins).ops ≤ 201) (enabled : ¬ Disabled ins.opcode)
      (normal : ins.opcode ≠ 101 ∧ ins.opcode ≠ 102)
      (bounded : stackBound (.ok { charged s ins with ops := ops, stack := stack }) = .ok next)
      (tail : PhaseRun ctx phase program next rest (.ok final)) :
      PhaseSigning ctx phase program s (first ++ rest) final
        ⟨phase, program, ins.start, ins.opcode, s.ordinal⟩ (charged s ins).ops s.stack
  | later (frame : InstructionSpec program s.pc ins)
      (step : InstructionRun ctx phase program s ins first (.ok next))
      (tail : PhaseSigning ctx phase program next rest final site ops stack) :
      PhaseSigning ctx phase program s (first ++ rest) final site ops stack

def ProgramSigning (ctx : Context) (phase : Phase) (program : ByteArray)
    (initial : Stack) (events : List Event) (final : Stack)
    (site : Site) (ops : Nat) (stack : Stack) : Prop :=
  program.size ≤ 10000 ∧ PhaseSigning ctx phase program { stack := initial }
    events final site ops stack

/-- Exact successful-evaluation phase occurrence, including both P2SH phases
and their original ordered event segments. -/
inductive EvaluationSigning (ctx : Context) (unlock lock : ByteArray) :
    List Event → Site → Nat → Stack → Prop where
  | ordinaryUnlock (visit : ProgramSigning ctx .unlock unlock [] first saved site ops stack)
      (locking : ProgramRun ctx .lock lock saved rest (.ok outer))
      (trueTop : StackTrue outer) (ordinary : ¬ IsP2SH lock) :
      EvaluationSigning ctx unlock lock (first ++ rest) site ops stack
  | ordinaryLock (unlocking : ProgramRun ctx .unlock unlock [] first (.ok saved))
      (visit : ProgramSigning ctx .lock lock saved rest outer site ops stack)
      (trueTop : StackTrue outer) (ordinary : ¬ IsP2SH lock) :
      EvaluationSigning ctx unlock lock (first ++ rest) site ops stack
  | redeemUnlock (visit : ProgramSigning ctx .unlock unlock [] first (redeem :: saved) site ops stack)
      (locking : ProgramRun ctx .lock lock (redeem :: saved) second (.ok outer))
      (trueTop : StackTrue outer) (p2sh : IsP2SH lock) (pushOnly : PushOnly unlock)
      (redeeming : ProgramRun ctx .redeem redeem saved third (.ok final))
      (finalTrue : StackTrue final) :
      EvaluationSigning ctx unlock lock (first ++ second ++ third) site ops stack
  | redeemLock (unlocking : ProgramRun ctx .unlock unlock [] first (.ok (redeem :: saved)))
      (visit : ProgramSigning ctx .lock lock (redeem :: saved) second outer site ops stack)
      (trueTop : StackTrue outer) (p2sh : IsP2SH lock) (pushOnly : PushOnly unlock)
      (redeeming : ProgramRun ctx .redeem redeem saved third (.ok final))
      (finalTrue : StackTrue final) :
      EvaluationSigning ctx unlock lock (first ++ second ++ third) site ops stack
  | redeemScript (unlocking : ProgramRun ctx .unlock unlock [] first (.ok (redeem :: saved)))
      (locking : ProgramRun ctx .lock lock (redeem :: saved) second (.ok outer))
      (trueTop : StackTrue outer) (p2sh : IsP2SH lock) (pushOnly : PushOnly unlock)
      (visit : ProgramSigning ctx .redeem redeem saved third final site ops stack)
      (finalTrue : StackTrue final) :
      EvaluationSigning ctx unlock lock (first ++ second ++ third) site ops stack

/-- Each observation embeds into the same successful phase execution. -/
theorem PhaseSigning.phaseRun
    (visit : PhaseSigning ctx phase program initial events final site ops stack) :
    PhaseRun ctx phase program initial events (.ok final) := by
  induction visit with
  | here frame active lower upper execution size cost enabled normal bounded tail =>
    apply PhaseRun.next frame ?_ tail
    rw [← bounded]
    exact .effect size cost enabled normal (.signSuccess active lower upper execution)
  | later frame step _ ih => exact .next frame step ih

theorem ProgramSigning.programRun
    (visit : ProgramSigning ctx phase program initial events final site ops stack) :
    ProgramRun ctx phase program initial events (.ok final) :=
  .run visit.1 visit.2.phaseRun

/-- An observed occurrence belongs to the exact successful full evaluation. -/
theorem EvaluationSigning.evaluation
    (visit : EvaluationSigning ctx unlock lock events site ops stack) :
    Evaluation ctx unlock lock events (.ok ()) := by
  cases visit with
  | ordinaryUnlock visit locking trueTop ordinary =>
    exact .ordinary visit.programRun locking trueTop ordinary
  | ordinaryLock unlocking visit trueTop ordinary =>
    exact .ordinary unlocking visit.programRun trueTop ordinary
  | redeemUnlock visit locking trueTop p2sh pushOnly redeeming finalTrue =>
    exact .redeemSuccess visit.programRun locking trueTop p2sh pushOnly redeeming finalTrue
  | redeemLock unlocking visit trueTop p2sh pushOnly redeeming finalTrue =>
    exact .redeemSuccess unlocking visit.programRun trueTop p2sh pushOnly redeeming finalTrue
  | redeemScript unlocking locking trueTop p2sh pushOnly visit finalTrue =>
    exact .redeemSuccess unlocking locking trueTop p2sh pushOnly visit.programRun finalTrue

private theorem phase_signing_operands
    (visit : PhaseSigning ctx phase program initial events final site ops stack)
    (required : ctx.requireAll = true) :
    ∃ l, Layout site ops stack (.ok l) ∧ OperandPolicy l := by
  induction visit with
  | here _ _ _ _ execution _ _ _ _ _ _ => exact signing_success_operands execution required
  | later _ _ _ ih => exact ih

/-- Every signature layout visited in a successful evaluation obeys the
complete operand policy, whether or not search inspects each operand. -/
theorem evaluation_signing_operands
    (visit : EvaluationSigning ctx unlock lock events site ops stack)
    (required : ctx.requireAll = true) :
    ∃ l, Layout site ops stack (.ok l) ∧ OperandPolicy l := by
  cases visit with
  | ordinaryUnlock visit _ _ _ => exact phase_signing_operands visit.2 required
  | ordinaryLock _ visit _ _ => exact phase_signing_operands visit.2 required
  | redeemUnlock visit _ _ _ _ _ _ => exact phase_signing_operands visit.2 required
  | redeemLock _ visit _ _ _ _ _ => exact phase_signing_operands visit.2 required
  | redeemScript _ _ _ _ _ visit _ => exact phase_signing_operands visit.2 required

theorem evaluation_signing_layout
    (visit : EvaluationSigning ctx unlock lock events site ops stack)
    (required : ctx.requireAll = true)
    (layout : Layout site ops stack (.ok l)) : OperandPolicy l := by
  obtain ⟨actual, observed, policy⟩ := evaluation_signing_operands visit required
  have eq : actual = l := layout_unique observed layout
  subst l
  exact policy

/-- Provenance of an actual verification event, independent of primitive truth. -/
def VerifyOrigin (event : Event) : Prop :=
  ∀ trial digest b, event = .verify trial digest b →
    ∃ c, trial = makeTrial c ∧ StrictDER c.operand ∧ KeySyntax c.key ∧
      c.operand = trial.der.push trial.tag ∧ trial.tag = 1

private theorem signing_events_origin (run : Signing ctx site ops stack events result)
    (required : ctx.requireAll = true) :
    ∀ event ∈ events, VerifyOrigin event := by
  intro event member trial digest b eq
  subst event
  exact signing_verify_origin run required member

private theorem effect_events_origin (run : InstructionEffect ctx phase program s ins events result)
    (required : ctx.requireAll = true) :
    ∀ event ∈ events, VerifyOrigin event := by
  cases run <;> first
    | exact signing_events_origin (by assumption) required
    | simp [VerifyOrigin]

private theorem instruction_events_origin (run : InstructionRun ctx phase program s ins events result)
    (required : ctx.requireAll = true) :
    ∀ event ∈ events, VerifyOrigin event := by
  cases run <;> try simp
  case effect _ _ _ _ effect => exact effect_events_origin effect required

private theorem phase_events_origin (run : PhaseRun ctx phase program s events result)
    (required : ctx.requireAll = true) :
    ∀ event ∈ events, VerifyOrigin event := by
  induction run with
  | done | unbalanced | malformed => simp
  | failure _ step => exact instruction_events_origin step required
  | next _ step tail ih =>
    intro event member
    rcases List.mem_append.mp member with first | rest
    · exact instruction_events_origin step required event first
    · exact ih event rest

private theorem program_events_origin (run : ProgramRun ctx phase program stack events result)
    (required : ctx.requireAll = true) :
    ∀ event ∈ events, VerifyOrigin event := by
  cases run with
  | oversized => simp
  | run _ execution => exact phase_events_origin execution required

/-- All verification events of the actual evaluation are strict, key-admitted
trials with the all-inputs tag, including events in a failing evaluation. -/
theorem evaluation_verify_origin (run : Evaluation ctx unlock lock events result)
    (required : ctx.requireAll = true) :
    ∀ event ∈ events, VerifyOrigin event := by
  cases run <;> intro event member <;> (try simp only [List.mem_append] at member) <;>
    first
    | exact program_events_origin (by assumption) required event member
    | rcases member with h | h
      · first
        | exact program_events_origin (by assumption) required event h
        | rcases h with h | h <;>
            exact program_events_origin (by assumption) required event h
      · exact program_events_origin (by assumption) required event h

theorem execute_verify_origin (run : Runs (execute ctx unlock lock) events result)
    (required : ctx.requireAll = true) :
    ∀ event ∈ events, VerifyOrigin event :=
  evaluation_verify_origin ((execute_iff ..).1 run) required

end Zcash.Pools.Transparent.Script.VM
