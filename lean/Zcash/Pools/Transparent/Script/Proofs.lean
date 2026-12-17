module

public import Zcash.Pools.Transparent.Script.Exec
public import Zcash.Encoding.Fields.LocalityProofs

@[expose] public section

namespace Zcash.Pools.Transparent.Script

theorem readLE_eq (s : ByteArray) (i op : Nat) :
    readLE s i (lengthWidth op) = littleLength s i (lengthWidth op) := by
  unfold lengthWidth
  repeat' first | split
  all_goals simp [readLE, littleLength, Nat.add_assoc] <;> omega

theorem step_spec (s : ByteArray) (pos : Nat) (ins : Instruction) :
    step s pos = some ins ↔ InstructionSpec s pos ins := by
  simp [step, InstructionSpec, readLE_eq, and_assoc, eq_comm]

theorem instruction_progress {s : ByteArray} {pos : Nat} {ins : Instruction}
    (h : InstructionSpec s pos ins) : pos < ins.stop ∧ ins.stop ≤ s.size := by
  simp only [InstructionSpec] at h
  rcases h with ⟨_, _, bound, rfl⟩
  simp only
  omega

theorem instruction_readback {s : ByteArray} {pos : Nat} {ins : Instruction}
    (h : InstructionSpec s pos ins) :
    ins.start = pos ∧ ins.opcode = byte s pos ∧
    ins.payloadStart = pos + 1 + lengthWidth ins.opcode ∧
    ins.payloadStop = ins.stop ∧ ins.payloadStart ≤ ins.payloadStop ∧
    ins.stop ≤ s.size := by
  simp only [InstructionSpec] at h
  rcases h with ⟨_, _, bound, rfl⟩
  simp only [true_and]
  omega

theorem instruction_deterministic {s : ByteArray} {pos : Nat} {a b : Instruction}
    (ha : InstructionSpec s pos a) (hb : InstructionSpec s pos b) : a = b := by
  have ha := (step_spec s pos a).2 ha
  have hb := (step_spec s pos b).2 hb
  simp_all

theorem countFrom_spec (mode : Mode) (s : ByteArray) (fuel pos prev total : Nat)
    (bound : pos ≤ s.size) (enough : s.size ≤ pos + fuel) :
    ∃ n, CountFrom mode s pos prev n ∧ countFrom mode s fuel pos prev total = total + n := by
  induction fuel generalizing pos prev total with
  | zero =>
      have eq : pos = s.size := by omega
      exact ⟨0, .done (Or.inl eq), by simp [countFrom]⟩
  | succ fuel ih =>
      cases hs : step s pos with
      | none =>
          have stop : pos = s.size ∨ (pos < s.size ∧ ¬ ∃ ins, InstructionSpec s pos ins) := by
            by_cases h : pos = s.size
            · exact Or.inl h
            · right
              refine ⟨by omega, ?_⟩
              rintro ⟨ins, hi⟩
              have := (step_spec s pos ins).2 hi
              rw [hs] at this
              contradiction
          exact ⟨0, .done stop, by simp [countFrom, hs]⟩
      | some ins =>
          have hi := (step_spec s pos ins).1 hs
          obtain ⟨progress, endBound⟩ := instruction_progress hi
          obtain ⟨n, hn, he⟩ := ih ins.stop ins.opcode
            (total + contribution mode prev ins.opcode) endBound (by omega)
          refine ⟨contribution mode prev ins.opcode + n, .step hi hn, ?_⟩
          simp only [countFrom, hs]
          rw [he]
          omega

theorem count_spec (mode : Mode) (script : ByteArray) : CountSpec mode script (count mode script) := by
  obtain ⟨n, hn, he⟩ := countFrom_spec mode script script.size 0 0 0 (by omega) (by omega)
  simp only [Nat.zero_add] at he
  unfold CountSpec count
  rw [he]
  exact hn

theorem scanFrom_spec (s : ByteArray) (fuel pos : Nat) (rev : List Instruction)
    (bound : pos ≤ s.size) (enough : s.size ≤ pos + fuel) :
    ∃ items stop complete, ScanFrom s pos items stop complete ∧
      scanFrom s fuel pos rev = ⟨rev.reverse ++ items, stop, complete⟩ := by
  induction fuel generalizing pos rev with
  | zero =>
    have eq : pos = s.size := by omega
    subst pos
    exact ⟨[], s.size, true, .exhausted rfl, by simp [scanFrom]⟩
  | succ fuel ih =>
    cases hs : step s pos with
    | none =>
      by_cases endpos : pos = s.size
      · subst pos
        exact ⟨[], s.size, true, .exhausted rfl, by simp [scanFrom, hs]⟩
      · have noStep : ¬ ∃ ins, InstructionSpec s pos ins := by
          rintro ⟨ins, hi⟩
          have := (step_spec s pos ins).2 hi
          rw [hs] at this
          contradiction
        exact ⟨[], pos, false, .malformed (by omega) noStep,
          by simp [scanFrom, hs, endpos]⟩
    | some ins =>
      have hi := (step_spec s pos ins).1 hs
      obtain ⟨progress, endBound⟩ := instruction_progress hi
      obtain ⟨items, stop, complete, trace, equality⟩ :=
        ih ins.stop (ins :: rev) endBound (by omega)
      refine ⟨ins :: items, stop, complete, .next hi trace, ?_⟩
      simpa [scanFrom, hs, List.reverse_cons, List.append_assoc] using equality

theorem scan_spec (s : ByteArray) : ScanSpec s (scan s) := by
  obtain ⟨items, stop, complete, trace, equality⟩ :=
    scanFrom_spec s s.size 0 [] (by omega) (by omega)
  simp only [List.reverse_nil, List.nil_append] at equality
  unfold ScanSpec scan
  rw [equality]
  exact trace

theorem ScanFrom.reconstruction {s : ByteArray} {pos : Nat} {items : List Instruction}
    {stop : Nat} {complete : Bool} (trace : ScanFrom s pos items stop complete) :
    pos ≤ stop ∧ stop ≤ s.size ∧ reconstruct s items = s.extract pos stop := by
  induction trace with
  | exhausted eq =>
    simp [reconstruct, eq]
  | malformed lt _ =>
    simp [reconstruct, Nat.le_of_lt lt]
  | @next pos ins rest stop complete hi tail ih =>
    obtain ⟨progress, bound⟩ := instruction_progress hi
    have start : ins.start = pos := by
      simp only [InstructionSpec] at hi
      obtain ⟨_, _, _, rfl⟩ := hi
      rfl
    refine ⟨by omega, ih.2.1, ?_⟩
    simp only [reconstruct, start, ih.2.2]
    exact (ByteArray.extract_eq_extract_append_extract ins.stop (by omega) ih.1).symm

theorem scan_reconstruction (s : ByteArray) :
    reconstruct s (scan s).instructions = s.extract 0 (scan s).cursor :=
  (scan_spec s).reconstruction.2.2

theorem ScanFrom.complete_stop {s : ByteArray} {pos : Nat} {items : List Instruction}
    {stop : Nat} {complete : Bool} (trace : ScanFrom s pos items stop complete)
    (h : complete = true) : stop = s.size := by
  induction trace with
  | exhausted eq => exact eq
  | malformed => contradiction
  | next _ _ ih => exact ih h

theorem scan_complete_reconstruction (s : ByteArray) (complete : (scan s).complete = true) :
    reconstruct s (scan s).instructions = s := by
  have trace := scan_spec s
  have stop := ScanFrom.complete_stop trace complete
  rw [scan_reconstruction, stop, ByteArray.extract_zero_size]

theorem ScanFrom.deterministic {s : ByteArray} {pos : Nat} {xs ys : List Instruction}
    {stop₁ stop₂ : Nat} {complete₁ complete₂ : Bool}
    (a : ScanFrom s pos xs stop₁ complete₁) (b : ScanFrom s pos ys stop₂ complete₂) :
    xs = ys ∧ stop₁ = stop₂ ∧ complete₁ = complete₂ := by
  induction a generalizing ys stop₂ complete₂ with
  | exhausted eq =>
    cases b with
    | exhausted => simp
    | malformed lt _ => omega
    | next hi _ =>
      have := instruction_progress hi
      omega
  | malformed lt missing =>
    cases b with
    | exhausted eq => omega
    | malformed => simp
    | next hi _ => exact (missing ⟨_, hi⟩).elim
  | next hi tail ih =>
    cases b with
    | exhausted eq =>
      have := instruction_progress hi
      omega
    | malformed _ missing => exact (missing ⟨_, hi⟩).elim
    | next hi' tail' =>
      have equal := instruction_deterministic hi hi'
      subst_vars
      obtain ⟨rfl, rfl, rfl⟩ := ih tail'
      exact ⟨rfl, rfl, rfl⟩

/-- A complete relational trace is constructively recovered by the strict scanner. -/
theorem scanExact_complete (s : ByteArray) (items : List Instruction)
    (trace : ScanFrom s 0 items s.size true) : scanExact s = some items := by
  have actual := scan_spec s
  obtain ⟨hi, _, hc⟩ := ScanFrom.deterministic actual trace
  simp [scanExact, hc, hi]

theorem contribution_bound (mode : Mode) (previous opcode : Nat) :
    contribution mode previous opcode ≤ 20 := by
  unfold contribution
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem CountFrom.bound {mode : Mode} {s : ByteArray} {pos prev n : Nat}
    (h : CountFrom mode s pos prev n) : n ≤ 20 * (s.size - pos) := by
  induction h with
  | done => simp
  | @step pos prev ins n hi rest ih =>
      obtain ⟨progress, bound⟩ := instruction_progress hi
      have hc := contribution_bound mode prev ins.opcode
      omega

theorem count_bound (mode : Mode) (script : ByteArray) :
    count mode script ≤ 20 * script.size := by
  simpa [CountSpec] using (count_spec mode script).bound

/-- Bytes outside the selected source span do not affect its scan or count. -/
theorem interval_locality {span : Zcash.Encoding.Fields.Span} {left right : ByteArray}
    (leftValid : span.ValidFor left) (rightValid : span.ValidFor right)
    (agree : span.Agrees left right) (mode : Mode) :
    scan (span.extract left) = scan (span.extract right) ∧
    count mode (span.extract left) = count mode (span.extract right) := by
  have same := (span.agrees_iff_extract_eq leftValid rightValid).1 agree
  rw [same]
  exact ⟨rfl, rfl⟩

theorem lastPushFrom_spec (s : ByteArray) (fuel pos : Nat) (last : Option Instruction)
    (final : Instruction) (bound : pos ≤ s.size) (enough : s.size ≤ pos + fuel) :
    lastPushFrom s fuel pos last = some final ↔ PushFrom s pos last final := by
  induction fuel generalizing pos last with
  | zero =>
      have eq : pos = s.size := by omega
      subst pos
      simp only [lastPushFrom, ite_true]
      constructor
      · intro h
        cases last with
        | none => contradiction
        | some ins =>
          simp only [Option.some.injEq] at h
          subst ins
          exact .done rfl
      · intro h
        cases h with
        | done => rfl
        | next hi _ _ =>
          have := instruction_progress hi
          omega
  | succ fuel ih =>
      by_cases endpos : pos = s.size
      · subst pos
        simp only [lastPushFrom, ite_true]
        constructor
        · intro h
          cases last with
          | none => contradiction
          | some ins =>
            simp only [Option.some.injEq] at h
            subst ins
            exact .done rfl
        · intro h
          cases h with
          | done => rfl
          | next hi _ _ =>
            have := instruction_progress hi
            omega
      · cases hs : step s pos with
        | none =>
          simp only [lastPushFrom, endpos, ite_false, hs, reduceCtorEq, false_iff]
          intro h
          cases h with
          | done eq => exact endpos eq
          | next hi _ _ =>
            have := (step_spec s pos _).2 hi
            rw [hs] at this
            contradiction
        | some ins =>
          have hi := (step_spec s pos ins).1 hs
          obtain ⟨progress, endBound⟩ := instruction_progress hi
          by_cases push : ins.opcode ≤ 96
          · simp only [lastPushFrom, endpos, ite_false, hs, push, ite_true]
            rw [ih ins.stop (some ins) endBound (by omega)]
            constructor
            · exact PushFrom.next hi push
            · intro h
              cases h with
              | done eq => exact (endpos eq).elim
              | next hi' _ tail =>
                have equal := instruction_deterministic hi hi'
                subst ins
                exact tail
          · simp only [lastPushFrom, endpos, ite_false, hs, push, reduceCtorEq, false_iff]
            intro h
            cases h with
            | done eq => exact endpos eq
            | next hi' hp _ =>
              have equal := instruction_deterministic hi hi'
              subst ins
              exact push hp

theorem p2sh_spec (unlock lock : ByteArray) : P2SHSpec unlock lock (p2sh unlock lock) := by
  by_cases hp : IsP2SH lock
  · cases h : lastPushFrom unlock unlock.size 0 none with
    | none =>
      simp only [p2sh, hp, ite_true, h, P2SHSpec]
      right
      rintro ⟨ins, trace⟩
      have := (lastPushFrom_spec unlock unlock.size 0 none ins (by omega) (by omega)).2 trace
      rw [h] at this
      contradiction
    | some ins =>
      simp only [p2sh, hp, ite_true, h, P2SHSpec]
      exact ⟨True.intro, ins, (lastPushFrom_spec unlock unlock.size 0 none ins
        (by omega) (by omega)).1 h, rfl, rfl, count_spec _ _⟩
  · simp [p2sh, hp, P2SHSpec]

theorem PushFrom.final_framed {s : ByteArray} {pos : Nat} {last : Option Instruction}
    {final : Instruction} (trace : PushFrom s pos last final)
    (previous : ∀ ins, last = some ins → ∃ start, InstructionSpec s start ins) :
    ∃ start, InstructionSpec s start final := by
  induction trace with
  | done _ => exact previous _ rfl
  | next hi _ tail ih =>
    apply ih
    intro ins eq
    cases eq
    exact ⟨_, hi⟩

theorem p2sh_span_bounds {unlock lock : ByteArray} {r : Redeem}
    (h : p2sh unlock lock = some r) :
    r.start ≤ r.stop ∧ r.stop ≤ unlock.size := by
  have spec := p2sh_spec unlock lock
  rw [h] at spec
  rcases spec with ⟨_, ins, trace, start, stop, _⟩
  obtain ⟨pos, framed⟩ := trace.final_framed (by intros; contradiction)
  have readback := instruction_readback framed
  omega

theorem p2sh_count_bound {unlock lock : ByteArray} {r : Redeem}
    (h : p2sh unlock lock = some r) :
    r.count ≤ 20 * (slice unlock r.start r.stop).size := by
  have spec := p2sh_spec unlock lock
  rw [h] at spec
  rcases spec with ⟨_, ins, _, start, stop, meaning⟩
  have bound := meaning.bound
  simpa [CountSpec] using bound

theorem p2sh_interval_count_bound {unlock lock : ByteArray} {r : Redeem}
    (h : p2sh unlock lock = some r) :
    r.count ≤ 20 * (r.stop - r.start) := by
  have bounds := p2sh_span_bounds h
  have bound := p2sh_count_bound h
  simpa [slice, Nat.min_eq_left bounds.2] using bound

theorem ScanFrom.malformed_stop {s : ByteArray} {pos stop : Nat} {xs : List Instruction}
    (h : ScanFrom s pos xs stop false) : stop < s.size ∧ step s stop = none := by
  generalize eq : false = flag at h
  induction h with
  | exhausted => contradiction
  | malformed lt missing =>
    refine ⟨lt, ?_⟩
    cases hs : step s _ with
    | none => rfl
    | some ins => exact (missing ⟨ins, (step_spec _ _ _).mp hs⟩).elim
  | next _ _ ih => exact ih eq

/-- No successful scan is assumed. The bound also suffices on malformed
fields; a stop at a truncated push is not an operational refusal. -/
theorem scanBounded_sufficient (s : ByteArray) {bytes items : Nat}
    (fits : s.size ≤ bytes) (fuel : s.size ≤ items) :
    scanBounded s bytes items = .ok (scan s) := by
  obtain ⟨xs, stop, flag, trace, run⟩ := scanFrom_spec s items 0 [] (by omega) (by omega)
  obtain ⟨instructions, cursor, status⟩ := trace.deterministic (scan_spec s)
  have same : (⟨xs, stop, flag⟩ : Scan) = scan s := by rw [instructions, cursor, status]
  rw [← same]
  cases flag with
  | true => simp [scanBounded, Nat.not_lt_of_ge fits, run]
  | false => simp [scanBounded, Nat.not_lt_of_ge fits, run, trace.malformed_stop.2]

theorem CountFrom.unique {mode : Mode} {s : ByteArray} {pos prev n k : Nat}
    (left : CountFrom mode s pos prev n) (right : CountFrom mode s pos prev k) : n = k := by
  induction left generalizing k with
  | done stop =>
    cases right with
    | done => rfl
    | step hi _ =>
      rcases stop with endPos | ⟨_, absent⟩
      · have := instruction_progress hi; omega
      · exact (absent ⟨_, hi⟩).elim
  | step hi _ ih =>
    cases right with
    | done stop =>
      rcases stop with endPos | ⟨_, absent⟩
      · have := instruction_progress hi; omega
      · exact (absent ⟨_, hi⟩).elim
    | step other tail =>
      cases instruction_deterministic hi other
      rw [ih tail]

theorem count_iff (mode : Mode) (s : ByteArray) (n : Nat) :
    count mode s = n ↔ CountSpec mode s n :=
  ⟨fun h => h ▸ count_spec mode s, fun h => CountFrom.unique (count_spec mode s) h⟩

/-- The preceding instruction cannot discount a legacy multisig. -/
theorem legacy_multisig {s : ByteArray} {pos prev n : Nat} {ins : Instruction}
    (frame : InstructionSpec s pos ins) (multi : ins.opcode = 174 ∨ ins.opcode = 175)
    (tail : CountFrom .legacy s ins.stop ins.opcode n) :
    CountFrom .legacy s pos prev (20 + n) := by
  have charge : contribution .legacy prev ins.opcode = 20 := by
    rcases multi with h | h <;> simp [contribution, h]
  simpa only [charge] using CountFrom.step (prev := prev) frame tail

/-- Only the immediate small-integer opcode discounts an accurate multisig,
not an equivalent integer encoded as push data. -/
theorem accurate_multisig {s : ByteArray} {pos prev n : Nat} {ins : Instruction}
    (frame : InstructionSpec s pos ins) (multi : ins.opcode = 174 ∨ ins.opcode = 175)
    (tail : CountFrom .accurate s ins.stop ins.opcode n) :
    CountFrom .accurate s pos prev ((if 81 ≤ prev ∧ prev ≤ 96 then prev - 80 else 20) + n) := by
  have charge : contribution .accurate prev ins.opcode =
      if 81 ≤ prev ∧ prev ≤ 96 then prev - 80 else 20 := by
    rcases multi with h | h <;> simp [contribution, h]
  simpa only [charge] using CountFrom.step (prev := prev) frame tail

/-- The suffix starts *after* the entire framed payload. This equation holds
even if those bytes contain CHECKSIG or CHECKMULTISIG. -/
theorem push_skips_payload {s : ByteArray} {mode : Mode} {pos prev n : Nat} {ins : Instruction}
    (frame : InstructionSpec s pos ins) (push : ins.opcode ≤ 78) :
    CountFrom mode s pos prev n ↔ CountFrom mode s ins.payloadStop ins.opcode n := by
  have stop := (instruction_readback frame).2.2.2.1
  have zero : contribution mode prev ins.opcode = 0 := by
    unfold contribution
    split <;> try omega
    split <;> omega
  rw [stop]
  constructor
  · intro run
    cases run with
    | done ending =>
      rcases ending with eq | ⟨_, absent⟩
      · have := instruction_progress frame; omega
      · exact (absent ⟨_, frame⟩).elim
    | step h tail =>
      cases instruction_deterministic frame h
      simpa [zero] using tail
  · intro suffix
    simpa [zero] using CountFrom.step (prev := prev) frame suffix

/-- Static charging has no branch-execution parameter. In particular an
OP_IF/OP_NOTIF does not select or skip any following instruction. -/
theorem branch_scans_both_arms {s : ByteArray} {mode : Mode} {pos prev n : Nat} {ins : Instruction}
    (frame : InstructionSpec s pos ins)
    (control : ins.opcode = 99 ∨ ins.opcode = 100 ∨ ins.opcode = 103 ∨ ins.opcode = 104)
    (suffix : CountFrom mode s ins.stop ins.opcode n) : CountFrom mode s pos prev n := by
  have zero : contribution mode prev ins.opcode = 0 := by
    unfold contribution
    split <;> try omega
    split <;> omega
  simpa [zero] using CountFrom.step (prev := prev) frame suffix

theorem p2sh_iff (unlock lock : ByteArray) (result : Option Redeem) :
    p2sh unlock lock = result ↔ P2SHSpec unlock lock result := by
  constructor
  · rintro rfl; exact p2sh_spec _ _
  · intro spec
    cases result with
    | none =>
      cases h : p2sh unlock lock with
      | none => rfl
      | some r =>
        have yes := p2sh_spec unlock lock
        rw [h] at yes
        obtain ⟨hp, ins, trace, _⟩ := yes
        exact (spec.elim (· hp) (· ⟨ins, trace⟩)).elim
    | some r =>
      obtain ⟨hp, ins, trace, start, stop, counted⟩ := spec
      have last := (lastPushFrom_spec unlock unlock.size 0 none ins (by omega) (by omega)).2 trace
      have value := (count_iff _ _ _).mpr counted
      simp only [p2sh, hp, ↓reduceIte, last, ← start, ← stop, value]

end Zcash.Pools.Transparent.Script
