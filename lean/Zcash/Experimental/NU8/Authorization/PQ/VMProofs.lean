module

public import Zcash.Experimental.NU8.Authorization.PQ.VM
public import Zcash.Pools.Transparent.Script.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.PQ.VM

theorem replay_iff (plan : Plan) (events : List Event) (result : Except Failure Nat) :
    replay plan events = some result ↔ Runs plan events result := by
  constructor
  · induction events generalizing plan with
    | nil => cases plan <;> simp [replay] <;> rintro rfl <;> constructor
    | cons event tail ih =>
      intro h
      cases plan <;> cases event <;> simp only [replay] at h <;> try contradiction
      · split at h <;> try contradiction
        rename_i eq
        obtain ⟨rfl, rfl, rfl, width⟩ := eq
        exact .hash width (ih _ h)
      · split at h <;> try contradiction
        rename_i eq
        obtain ⟨rfl, rfl, rfl⟩ := eq
        exact .verify (ih _ h)
  · intro run
    induction run with
    | done => rfl
    | hash width _ ih => simp [replay, width, ih]
    | verify _ ih => simp [replay, ih]

theorem readPushes_readback (script : ByteArray) (instructions : List Zcash.Pools.Transparent.Script.Instruction)
    {pushes : List Push} (h : readPushes script instructions = .ok pushes) :
    pushes = instructions.map (fun ins => ⟨ins, pushData script ins⟩) := by
  induction instructions generalizing pushes with
  | nil =>
    simp only [readPushes, Except.ok.injEq, List.map_nil] at h ⊢
    exact h.symm
  | cons ins rest ih =>
    simp only [readPushes] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases e : readPushes script rest with
        | error err => simp only [e, reduceCtorEq] at h
        | ok tail =>
          simp only [e, Except.ok.injEq] at h
          subst pushes
          simp only [List.map_cons]
          rw [ih e]

theorem readPushes_instructions (script : ByteArray)
    (instructions : List Zcash.Pools.Transparent.Script.Instruction) {pushes : List Push}
    (h : readPushes script instructions = .ok pushes) :
    pushes.map Push.instruction = instructions := by
  rw [readPushes_readback script instructions h]
  simp [Function.comp_def]

theorem readPushes_valid (script : ByteArray)
    (instructions : List Zcash.Pools.Transparent.Script.Instruction) {pushes : List Push}
    (h : readPushes script instructions = .ok pushes) :
    ∀ p ∈ pushes,
      (p.instruction.opcode ≤ 79 ∨ 81 ≤ p.instruction.opcode ∧ p.instruction.opcode ≤ 96) ∧
      minimalPush p.instruction.opcode p.data = true := by
  induction instructions generalizing pushes with
  | nil =>
    simp only [readPushes, Except.ok.injEq] at h
    subst pushes
    simp
  | cons ins rest ih =>
    simp only [readPushes] at h
    split at h
    · cases h
    · rename_i op
      split at h
      · cases h
      · rename_i minimal
        cases e : readPushes script rest with
        | error err => simp only [e, reduceCtorEq] at h
        | ok tail =>
          simp only [e, Except.ok.injEq] at h
          subst pushes
          intro p mem
          simp only [List.mem_cons] at mem
          rcases mem with rfl | mem
          · constructor
            · have valid : 79 < ins.opcode → 81 ≤ ins.opcode ∧ ins.opcode ≤ 96 := by
                simpa using op
              by_cases small : ins.opcode ≤ 79
              · exact Or.inl small
              · exact Or.inr (valid (by omega))
            · simpa using minimal
          · exact ih e p mem

theorem assemble_spec {pushes : List Push} {input : Input}
    (h : assemble pushes = .ok input) :
    pushes = input.arguments ++ [input.body] ∧
    input.body.data.size ≤ 10000 ∧
    ∀ p ∈ input.arguments, p.data.size ≤ 7812 := by
  unfold assemble at h
  cases rev : pushes.reverse with
  | nil => simp only [rev, reduceCtorEq] at h
  | cons body args =>
    simp only [rev] at h
    split at h
    · cases h
    · rename_i goodArgs
      split at h
      · cases h
      · rename_i goodBody
        cases h
        constructor
        · have eq := congrArg List.reverse rev
          simpa using eq
        constructor
        · change body.data.size ≤ 10000
          omega
        · intro p member
          change p ∈ args.reverse at member
          have good : (args.reverse.any fun p => p.data.size > 7812) = false :=
            Bool.eq_false_iff.mpr goodArgs
          have test := List.any_eq_false.mp good p member
          simpa using test

theorem parseScan_spec {script : ByteArray} {scan : Zcash.Pools.Transparent.Script.Scan}
    {input : Input} (h : parseScan script scan = .ok input) :
    scan.complete = true ∧
    1 ≤ scan.instructions.length ∧ scan.instructions.length ≤ 1000 ∧
    readPushes script scan.instructions = .ok (input.arguments ++ [input.body]) ∧
    input.body.data.size ≤ 10000 ∧
    ∀ p ∈ input.arguments, p.data.size ≤ 7812 := by
  unfold parseScan at h
  split at h
  · cases h
  · rename_i complete
    split at h
    · cases h
    · rename_i count
      cases read : readPushes script scan.instructions with
      | error err => simp only [read, reduceCtorEq] at h
      | ok pushes =>
        simp only [read] at h
        obtain ⟨eq, bodySize, argsSize⟩ := assemble_spec h
        subst pushes
        have pair := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr count)
        refine ⟨?_, ?_, ?_, rfl, bodySize, argsSize⟩
        · simpa using complete
        · exact List.length_pos_iff.mpr (List.isEmpty_eq_false_iff.mp pair.1)
        · have bound : ¬ scan.instructions.length > 1000 := by simpa using pair.2
          omega

theorem parse_commitment {script commitment : ByteArray} {input : Input}
    (h : parse script commitment = .ok input) :
    bodyCommitment input.body.data = commitment := by
  unfold parse at h
  cases e : parseUnchecked script with
  | error err => simp only [e, reduceCtorEq] at h
  | ok parsed =>
    simp only [e] at h
    split at h
    · rename_i check
      cases h
      exact check
    · cases h

theorem parse_unchecked {script commitment : ByteArray} {input : Input}
    (h : parse script commitment = .ok input) :
    parseUnchecked script = .ok input := by
  unfold parse at h
  cases e : parseUnchecked script with
  | error err => simp only [e, reduceCtorEq] at h
  | ok parsed =>
    simp only [e] at h
    split at h
    · cases h
      rfl
    · cases h

theorem scanFrom_complete_trace (script : ByteArray) (fuel pos : Nat)
    (rev : List Zcash.Pools.Transparent.Script.Instruction)
    (h : (Zcash.Pools.Transparent.Script.scanFrom script fuel pos rev).complete = true) :
    ∃ items, Zcash.Pools.Transparent.Script.ScanFrom script pos items script.size true ∧
      (Zcash.Pools.Transparent.Script.scanFrom script fuel pos rev).instructions =
        rev.reverse ++ items := by
  induction fuel generalizing pos rev with
  | zero =>
    simp only [Zcash.Pools.Transparent.Script.scanFrom, beq_iff_eq] at h
    subst pos
    exact ⟨[], .exhausted rfl, by simp [Zcash.Pools.Transparent.Script.scanFrom]⟩
  | succ fuel ih =>
    cases step : Zcash.Pools.Transparent.Script.step script pos with
    | none =>
      simp only [Zcash.Pools.Transparent.Script.scanFrom, step, beq_iff_eq] at h
      subst pos
      exact ⟨[], .exhausted rfl, by simp [Zcash.Pools.Transparent.Script.scanFrom, step]⟩
    | some ins =>
      have next : (Zcash.Pools.Transparent.Script.scanFrom script fuel ins.stop (ins :: rev)).complete = true := by
        simpa only [Zcash.Pools.Transparent.Script.scanFrom, step] using h
      obtain ⟨items, trace, eq⟩ := ih ins.stop (ins :: rev) next
      refine ⟨ins :: items, .next ((Zcash.Pools.Transparent.Script.step_spec script pos ins).mp step) trace, ?_⟩
      simpa only [Zcash.Pools.Transparent.Script.scanFrom, step, List.reverse_cons, List.append_assoc,
        List.cons_append, List.nil_append] using eq

theorem scanBounded_complete_trace (script : ByteArray) (bytes items : Nat)
    (scan : Zcash.Pools.Transparent.Script.Scan)
    (h : Zcash.Pools.Transparent.Script.scanBounded script bytes items = .ok scan)
    (complete : scan.complete = true) :
    Zcash.Pools.Transparent.Script.ScanFrom script 0 scan.instructions script.size true := by
  unfold Zcash.Pools.Transparent.Script.scanBounded at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · cases h
      obtain ⟨xs, trace, eq⟩ := scanFrom_complete_trace script items 0 [] complete
      simp only [List.reverse_nil, List.nil_append] at eq
      rw [eq]
      exact trace

theorem parse_source {script commitment : ByteArray} {input : Input}
    (h : parse script commitment = .ok input) :
    script.size ≤ 174080 ∧
    ∃ scan, Zcash.Pools.Transparent.Script.scanBounded script 174080 1001 = .ok scan ∧
      scan.complete = true ∧
      1 ≤ scan.instructions.length ∧ scan.instructions.length ≤ 1000 ∧
      input.arguments ++ [input.body] =
        scan.instructions.map (fun ins => ⟨ins, pushData script ins⟩) ∧
      input.body.data.size ≤ 10000 ∧
      ∀ p ∈ input.arguments, p.data.size ≤ 7812 := by
  have parsed := parse_unchecked h
  unfold parseUnchecked at parsed
  split at parsed
  · cases parsed
  · rename_i size
    cases framed : Zcash.Pools.Transparent.Script.scanBounded script 174080 1001 with
    | error err => simp only [framed, reduceCtorEq] at parsed
    | ok scan =>
      simp only [framed] at parsed
      obtain ⟨complete, nonempty, count, pushes, bodySize, argsSize⟩ := parseScan_spec parsed
      refine ⟨by omega, scan, rfl, complete, nonempty, count, ?_, bodySize, argsSize⟩
      exact readPushes_readback script scan.instructions pushes

theorem parse_framing {script commitment : ByteArray} {input : Input}
    (h : parse script commitment = .ok input) :
    ∃ instructions,
      Zcash.Pools.Transparent.Script.ScanFrom script 0 instructions script.size true ∧
      Zcash.Pools.Transparent.Script.reconstruct script instructions = script ∧
      input.arguments ++ [input.body] =
        instructions.map (fun ins => ⟨ins, pushData script ins⟩) ∧
      1 ≤ instructions.length ∧ instructions.length ≤ 1000 := by
  obtain ⟨_, scan, framed, complete, nonempty, count, pushes, _, _⟩ := parse_source h
  have trace := scanBounded_complete_trace script 174080 1001 scan framed complete
  refine ⟨scan.instructions, trace, ?_, pushes, nonempty, count⟩
  have reconstruction := trace.reconstruction.2.2
  simpa only [ByteArray.extract_zero_size] using reconstruction

theorem framed_member {script : ByteArray} {pos stop : Nat} {instructions : List Zcash.Pools.Transparent.Script.Instruction}
    {complete : Bool} (trace : Zcash.Pools.Transparent.Script.ScanFrom script pos instructions stop complete)
    {ins : Zcash.Pools.Transparent.Script.Instruction} (member : ins ∈ instructions) :
    ∃ start, Zcash.Pools.Transparent.Script.InstructionSpec script start ins := by
  induction trace with
  | exhausted => simp at member
  | malformed => simp at member
  | next frame tail ih =>
    simp only [List.mem_cons] at member
    rcases member with rfl | later
    · exact ⟨_, frame⟩
    · exact ih later

theorem parse_push_framed {script commitment : ByteArray} {input : Input}
    (h : parse script commitment = .ok input) {p : Push}
    (member : p ∈ input.arguments ++ [input.body]) :
    ∃ start, Zcash.Pools.Transparent.Script.InstructionSpec script start p.instruction ∧
      p.data = pushData script p.instruction := by
  obtain ⟨instructions, trace, _, pushes, _, _⟩ := parse_framing h
  rw [pushes] at member
  obtain ⟨ins, membership, eq⟩ := List.mem_map.mp member
  subst p
  obtain ⟨start, framed⟩ := framed_member trace membership
  exact ⟨start, framed, rfl⟩

theorem parse_push_span {script commitment : ByteArray} {input : Input}
    (h : parse script commitment = .ok input) {p : Push}
    (member : p ∈ input.arguments ++ [input.body]) :
    p.instruction.start < p.instruction.stop ∧
    p.instruction.payloadStart ≤ p.instruction.payloadStop ∧
    p.instruction.payloadStop = p.instruction.stop ∧
    p.instruction.stop ≤ script.size ∧
    (p.instruction.opcode ≤ 78 →
      p.data = script.extract p.instruction.payloadStart p.instruction.payloadStop) := by
  obtain ⟨start, frame, data⟩ := parse_push_framed h member
  have progress := Zcash.Pools.Transparent.Script.instruction_progress frame
  have readback := Zcash.Pools.Transparent.Script.instruction_readback frame
  refine ⟨?_, readback.2.2.2.2.1, readback.2.2.2.1, readback.2.2.2.2.2, ?_⟩
  · rw [readback.1]
    exact progress.1
  · intro literal
    rw [data]
    simp [pushData, literal]

theorem scan_empty_stop {script : ByteArray} {pos stop : Nat} {complete : Bool}
    (trace : Zcash.Pools.Transparent.Script.ScanFrom script pos [] stop complete) :
    pos = stop := by
  cases trace with
  | exhausted _ => rfl
  | malformed _ _ => rfl

theorem scan_last_stop {script : ByteArray} {start : Nat}
    (earlier : List Zcash.Pools.Transparent.Script.Instruction)
    (last : Zcash.Pools.Transparent.Script.Instruction)
    (trace : Zcash.Pools.Transparent.Script.ScanFrom script start (earlier ++ [last]) script.size true) :
    last.stop = script.size := by
  induction earlier generalizing start with
  | nil =>
    simp only [List.nil_append] at trace
    cases trace with
    | next _ tail => exact scan_empty_stop tail
  | cons first rest ih =>
    simp only [List.cons_append] at trace
    cases trace with
    | next _ tail => exact ih tail

theorem parse_body_final_stop {script commitment : ByteArray} {input : Input}
    (h : parse script commitment = .ok input) :
    input.body.instruction.stop = script.size := by
  obtain ⟨instructions, trace, _, pushes, _, _⟩ := parse_framing h
  have order := congrArg (List.map Push.instruction) pushes
  have order' : input.arguments.map Push.instruction ++ [input.body.instruction] = instructions := by
    simpa [Function.comp_def] using order
  rw [← order'] at trace
  exact scan_last_stop _ _ trace

theorem parse_pushes_valid {script commitment : ByteArray} {input : Input}
    (h : parse script commitment = .ok input) :
    ∀ p ∈ input.arguments ++ [input.body],
      (p.instruction.opcode ≤ 79 ∨ 81 ≤ p.instruction.opcode ∧ p.instruction.opcode ≤ 96) ∧
      minimalPush p.instruction.opcode p.data = true := by
  have parsed := parse_unchecked h
  unfold parseUnchecked at parsed
  split at parsed
  · cases parsed
  · cases framed : Zcash.Pools.Transparent.Script.scanBounded script 174080 1001 with
    | error err => simp only [framed, reduceCtorEq] at parsed
    | ok actual =>
      simp only [framed] at parsed
      obtain ⟨_, _, _, read, _, _⟩ := parseScan_spec parsed
      exact readPushes_valid script actual.instructions read

theorem checks_fold (items : List Zcash.Pools.Transparent.Script.Instruction) (start : Nat) :
    items.foldl (fun n ins => if 186 ≤ ins.opcode && ins.opcode ≤ 188 then n + 1 else n) start =
      start + items.countP (fun ins => 186 ≤ ins.opcode && ins.opcode ≤ 188) := by
  induction items generalizing start with
  | nil => simp
  | cons ins rest ih =>
    simp only [List.foldl_cons, List.countP_cons, ih]
    split <;> omega

theorem checks_eq_countP (body : ByteArray) :
    checks body = (Zcash.Pools.Transparent.Script.scan body).instructions.countP
      (fun ins => 186 ≤ ins.opcode && ins.opcode ≤ 188) := by
  unfold checks
  simpa using checks_fold (Zcash.Pools.Transparent.Script.scan body).instructions 0

theorem budget_length (length : Nat) : budget length ≤ length / 7812 :=
  Nat.min_le_left _ _

theorem budget_maximum (length : Nat) : budget length ≤ 20 :=
  Nat.min_le_right _ _

end Zcash.Experimental.NU8.Authorization.PQ.VM
