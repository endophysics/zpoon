module

public import Zcash.Pools.Transparent.Script.VM.Proofs

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

/-- Extensional regression at every suspension, for arbitrary continuations.
This is the pre-extension V5/V6 candidate equation, also used after the
separate experimental operand-policy guard. -/
theorem modern_candidate (ctx : Context) (modern : ctx.policy = .modern) (c : Candidate)
    (next : Except Failure Bool → Plan α) :
    checkCandidate ctx c next =
      .attempt c (if c.operand.size = 0 then next (.ok false)
        else if ¬ StrictDER c.operand then next (.error .der)
        else if ¬ KeySyntax c.key then next (.ok false)
        else
          let trial := makeTrial c
          if c.operand ≠ trial.der.push trial.tag then next (.error .der)
          else if ¬ AllowedTag trial.tag then next (.error .hashType)
          else if (trial.tag.toNat = 3 ∨ trial.tag.toNat = 131) ∧ ctx.outputCount ≤ ctx.inputIndex
            then next (.error .single)
          else .verify trial (fun b => next (.ok b))) := by
  by_cases valid : AllowedTag (makeTrial c).tag
  · simp [checkCandidate, PolicyTag, MissingSingle, missingResult, modern, valid,
      modern_single_equivalence _ valid]
  · simp [checkCandidate, PolicyTag, modern, valid]

/-- The verification is the exact trial constructed from a reached candidate.
The candidate retains its stack-derived operands, indices and instruction site. -/
def TrialDemand (ctx : Context) (site : Site) (t : Trial) : Prop :=
  t.candidate.site = site ∧ t = makeTrial t.candidate ∧
  t.candidate.operand.size ≠ 0 ∧ StrictDER t.candidate.operand ∧
  KeySyntax t.candidate.key ∧
  t.candidate.operand = t.der.push t.tag ∧ PolicyTag ctx t.tag ∧
  ¬ MissingSingle ctx t.tag

private theorem checked_demand (h : Checked ctx c events result)
    (mem : Event.verify t digest b ∈ events) : TrialDemand ctx c.site t := by
  cases h with
  | verify nonempty der key suffix tag available width =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with impossible | eq
    · cases impossible
    · cases eq
      exact ⟨rfl, rfl, nonempty, der, key, suffix, tag, available⟩
  | _ => simp at mem

private theorem search_demand (h : Search ctx site si ki sigs keys events result)
    (mem : Event.verify t digest b ∈ events) : TrialDemand ctx site t := by
  induction h with
  | complete => simp at mem
  | short => simp at mem
  | fail _ check => exact checked_demand check mem
  | step _ check next ih =>
    simp only [List.mem_append] at mem
    rcases mem with mem | mem
    · exact checked_demand check mem
    · exact ih mem

private theorem signing_demand (h : Signing ctx site ops stack events result)
    (mem : Event.verify t digest b ∈ events) : TrialDemand ctx site t := by
  cases h with
  | bad _ => simp at mem
  | failed _ search => exact search_demand search mem
  | done _ search => exact search_demand search mem

/-- An attempt immediately precedes its verification in the same trace. -/
def AttemptBefore (t : Trial) (digest : ByteArray) (b : Bool) (events : List Event) : Prop :=
  ∃ pre post, events = pre ++ [.attempt t.candidate, .verify t digest b] ++ post

private theorem checked_attempt (h : Checked ctx c events result)
    (mem : Event.verify t digest b ∈ events) : AttemptBefore t digest b events := by
  cases h with
  | verify _ _ _ _ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with impossible | eq
    · cases impossible
    · cases eq
      exact ⟨[], [], rfl⟩
  | _ => simp at mem

private theorem attempt_append_left (h : AttemptBefore t digest b xs) :
    AttemptBefore t digest b (xs ++ ys) := by
  obtain ⟨pre, post, eq⟩ := h
  exact ⟨pre, post ++ ys, by simp only [eq, List.append_assoc]⟩

private theorem attempt_append_right (h : AttemptBefore t digest b ys) :
    AttemptBefore t digest b (xs ++ ys) := by
  obtain ⟨pre, post, eq⟩ := h
  exact ⟨xs ++ pre, post, by simp only [eq, List.append_assoc]⟩

private theorem search_attempt (h : Search ctx site si ki sigs keys events result)
    (mem : Event.verify t digest b ∈ events) : AttemptBefore t digest b events := by
  induction h with
  | complete => simp at mem
  | short => simp at mem
  | fail _ check => exact checked_attempt check mem
  | step _ check next ih =>
    simp only [List.mem_append] at mem
    rcases mem with mem | mem
    · exact attempt_append_left (checked_attempt check mem)
    · exact attempt_append_right (ih mem)

theorem signing_trial_attempt (h : Signing ctx site ops stack events result)
    (mem : Event.verify t digest b ∈ events) : AttemptBefore t digest b events := by
  cases h with
  | bad _ => simp at mem
  | failed _ search => exact search_attempt search mem
  | done _ search => exact search_attempt search mem

inductive SigningEvent : Event → Prop where
  | attempt : SigningEvent (.attempt c)
  | verify : SigningEvent (.verify t digest b)

/-- Attempts are located even when encoding, syntax or missing SINGLE
prevents an ECDSA operation. -/
def LocatedEvent (ctx : Context) (phase : Phase) (program : ByteArray) (event : Event) : Prop :=
  ∃ s ins events result, InstructionSpec program s.pc ins ∧
    Reached s ∧ 172 ≤ ins.opcode ∧ ins.opcode ≤ 175 ∧
    Signing ctx ⟨phase, program, ins.start, ins.opcode, s.ordinal⟩
      (charged s ins).ops s.stack events result ∧
    event ∈ events

abbrev LocatedDemand (ctx : Context) (phase : Phase) (program : ByteArray)
    (t : Trial) (digest : ByteArray) (b : Bool) :=
  LocatedEvent ctx phase program (.verify t digest b)

private theorem effect_located (frame : InstructionSpec program s.pc ins)
    (effect : InstructionEffect ctx phase program s ins events result)
    (kind : SigningEvent event) (mem : event ∈ events) : LocatedEvent ctx phase program event := by
  cases effect with
  | signFailure active lower upper execution =>
    exact ⟨s, ins, _, _, frame, active, lower, upper, execution, mem⟩
  | signSuccess active lower upper execution =>
    exact ⟨s, ins, _, _, frame, active, lower, upper, execution, mem⟩
  | _ => cases kind <;> simp_all

private theorem instruction_located (frame : InstructionSpec program s.pc ins)
    (run : InstructionRun ctx phase program s ins events result)
    (kind : SigningEvent event) (mem : event ∈ events) : LocatedEvent ctx phase program event := by
  cases run with
  | effect _ _ _ _ effect => exact effect_located frame effect kind mem
  | _ => simp_all

private theorem phase_located (run : PhaseRun ctx phase program s events result)
    (kind : SigningEvent event) (mem : event ∈ events) : LocatedEvent ctx phase program event := by
  induction run with
  | done | unbalanced | malformed => simp at mem
  | failure frame step => exact instruction_located frame step kind mem
  | next frame step tail ih =>
    simp only [List.mem_append] at mem
    rcases mem with mem | mem
    · exact instruction_located frame step kind mem
    · exact ih mem

private theorem program_located (run : ProgramRun ctx phase program stack events result)
    (kind : SigningEvent event) (mem : event ∈ events) : LocatedEvent ctx phase program event := by
  cases run with
  | oversized => simp at mem
  | run _ execution => exact phase_located execution kind mem

/-- In a redeem phase the program is the saved unlocking-stack operand. -/
theorem evaluation_event_location (run : Evaluation ctx unlock lock events result)
    (kind : SigningEvent event) (mem : event ∈ events) :
    LocatedEvent ctx .unlock unlock event ∨ LocatedEvent ctx .lock lock event ∨
      ∃ redeem saved first, ProgramRun ctx .unlock unlock [] first (.ok (redeem :: saved)) ∧
        LocatedEvent ctx .redeem redeem event := by
  cases run <;> try simp only [List.mem_append] at mem
  all_goals first
    | exact Or.inl (program_located ‹_› kind mem)
    | rcases mem with mem | mem
      · first
        | rcases mem with mem | mem
          · exact Or.inl (program_located ‹_› kind mem)
          · exact Or.inr (Or.inl (program_located ‹_› kind mem))
        | exact Or.inl (program_located ‹_› kind mem)
      · first
        | exact Or.inr (Or.inl (program_located ‹_› kind mem))
        | exact Or.inr (Or.inr ⟨_, _, _, ‹_›, program_located ‹_› kind mem⟩)

theorem evaluation_trial_location (run : Evaluation ctx unlock lock events result)
    (mem : Event.verify t digest b ∈ events) :
    LocatedDemand ctx .unlock unlock t digest b ∨ LocatedDemand ctx .lock lock t digest b ∨
      ∃ redeem saved first, ProgramRun ctx .unlock unlock [] first (.ok (redeem :: saved)) ∧
        LocatedDemand ctx .redeem redeem t digest b :=
  evaluation_event_location run .verify mem

private theorem checked_candidate (h : Checked ctx c es result)
    (mem : Event.attempt candidate ∈ es) : candidate = c := by
  cases h <;> simpa using mem

private theorem search_candidate (h : Search ctx site si ki sigs keys events result)
    (mem : Event.attempt candidate ∈ events) :
    candidate.site = site ∧ ∃ es r, Checked ctx candidate es r := by
  induction h with
  | complete | short => simp at mem
  | fail _ check =>
    cases checked_candidate check mem
    exact ⟨rfl, _, _, check⟩
  | step _ check _ ih =>
    rcases List.mem_append.mp mem with first | rest
    · cases checked_candidate check first
      exact ⟨rfl, _, _, check⟩
    · exact ih rest

theorem located_attempt (located : LocatedEvent ctx phase code (.attempt candidate)) :
    ∃ s ins, InstructionSpec code s.pc ins ∧ Reached s ∧
      candidate.site = ⟨phase, code, ins.start, ins.opcode, s.ordinal⟩ ∧
      ∃ es r, Checked ctx candidate es r := by
  obtain ⟨s, ins, events, result, frame, active, _, _, sign, mem⟩ := located
  refine ⟨s, ins, frame, active, ?_⟩
  cases sign with
  | bad _ => simp at mem
  | failed _ search => exact search_candidate search mem
  | done _ search => exact search_candidate search mem

/-- The location witness also fixes DER, key syntax, suffix and policy. -/
theorem located_trial_demand (h : LocatedDemand ctx phase program t digest b) :
    ∃ s ins, InstructionSpec program s.pc ins ∧ Reached s ∧
      172 ≤ ins.opcode ∧ ins.opcode ≤ 175 ∧
      TrialDemand ctx ⟨phase, program, ins.start, ins.opcode, s.ordinal⟩ t := by
  obtain ⟨s, ins, events, result, frame, active, lower, upper, sign, mem⟩ := h
  exact ⟨s, ins, frame, active, lower, upper, signing_demand sign mem⟩

private theorem effect_attempt (h : InstructionEffect ctx phase program s ins events result)
    (mem : Event.verify t digest b ∈ events) : AttemptBefore t digest b events := by
  cases h with
  | signFailure _ _ _ sign => exact signing_trial_attempt sign mem
  | signSuccess _ _ _ sign => exact signing_trial_attempt sign mem
  | _ => simp_all

private theorem instruction_attempt (h : InstructionRun ctx phase program s ins events result)
    (mem : Event.verify t digest b ∈ events) : AttemptBefore t digest b events := by
  cases h with
  | effect _ _ _ _ effect => exact effect_attempt effect mem
  | _ => simp_all

private theorem phase_attempt (h : PhaseRun ctx phase program s events result)
    (mem : Event.verify t digest b ∈ events) : AttemptBefore t digest b events := by
  induction h with
  | done | unbalanced | malformed => simp at mem
  | failure _ step => exact instruction_attempt step mem
  | next _ step tail ih =>
    simp only [List.mem_append] at mem
    rcases mem with mem | mem
    · exact attempt_append_left (instruction_attempt step mem)
    · exact attempt_append_right (ih mem)

private theorem program_attempt (h : ProgramRun ctx phase program stack events result)
    (mem : Event.verify t digest b ∈ events) : AttemptBefore t digest b events := by
  cases h with
  | oversized => simp at mem
  | run _ execution => exact phase_attempt execution mem

/-- In the complete evaluation transcript the exact candidate attempt is
immediately followed by this verification, including on rejected executions. -/
theorem evaluation_trial_attempt (h : Evaluation ctx unlock lock events result)
    (mem : Event.verify t digest b ∈ events) : AttemptBefore t digest b events := by
  cases h <;> try simp only [List.mem_append] at mem
  all_goals first
    | exact program_attempt ‹_› mem
    | rcases mem with mem | mem
      · first
        | rcases mem with mem | mem
          · exact attempt_append_left (attempt_append_left (program_attempt ‹_› mem))
          · exact attempt_append_left (attempt_append_right (program_attempt ‹_› mem))
        | exact attempt_append_left (program_attempt ‹_› mem)
      · first
        | exact attempt_append_right (program_attempt ‹_› mem)
        | exact attempt_append_right (program_attempt ‹_› mem)

theorem located_trial_attempt (h : LocatedDemand ctx phase program t digest b) :
    ∃ s ins events result, InstructionSpec program s.pc ins ∧
      Signing ctx ⟨phase, program, ins.start, ins.opcode, s.ordinal⟩
        (charged s ins).ops s.stack events result ∧ AttemptBefore t digest b events := by
  obtain ⟨s, ins, events, result, frame, _, _, _, sign, mem⟩ := h
  exact ⟨s, ins, events, result, frame, sign, signing_trial_attempt sign mem⟩

end Zcash.Pools.Transparent.Script.VM
