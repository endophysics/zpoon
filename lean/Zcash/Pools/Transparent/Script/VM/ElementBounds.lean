module

public import Zcash.Pools.Transparent.Script.VM.Spec
import Init.Data.Range.Lemmas
import all Zcash.Pools.Transparent.Script.VM.Local
import all Zcash.Pools.Transparent.Script.VM.Values

namespace Zcash.Pools.Transparent.Script.VM

private def Elements (stack : Stack) : Prop := ∀ x ∈ stack, x.size ≤ 520

private theorem elements_nil : Elements [] := by simp [Elements]

private theorem elements_cons : Elements (x :: xs) ↔ x.size ≤ 520 ∧ Elements xs := by
  simp [Elements, List.mem_cons, or_imp, forall_and]

private theorem elements_drop (h : Elements xs) : Elements (xs.drop n) :=
  fun x mem => h x (List.mem_of_mem_drop mem)

private theorem elements_take (h : Elements xs) : Elements (xs.take n) :=
  fun x mem => h x (List.mem_of_mem_take mem)

private theorem elements_append (hx : Elements xs) (hy : Elements ys) : Elements (xs ++ ys) :=
  fun x mem => (List.mem_append.mp mem).elim (hx x) (hy x)

private theorem boolean_bound (b : Bool) : (boolean b).size ≤ 520 := by
  cases b <;> decide

private theorem digits_length (fuel n k : Nat) (bound : n < 256 ^ k) :
    (digits fuel n).length ≤ k := by
  induction fuel generalizing n k with
  | zero => simp [digits]
  | succ fuel ih =>
    cases k with
    | zero =>
      have : n = 0 := by omega
      simp [digits, this]
    | succ k =>
      by_cases h : n = 0
      · simp [digits, h]
      · have tail : n / 256 < 256 ^ k := by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          exact bound
        simpa [digits, h] using Nat.succ_le_succ (ih _ _ tail)

private theorem encode_size (n : Int) (bound : n.natAbs < 256 ^ k) :
    (encodeNumber n).size ≤ k + 1 := by
  have len := digits_length (n.natAbs + 1) n.natAbs k bound
  unfold encodeNumber
  by_cases zero : n.natAbs = 0
  · simp [zero, ByteArray.size]
  · simp only [beq_iff_eq, zero, ↓reduceIte, Id.run, pure, ByteArray.size]
    split
    · simpa using Nat.add_le_add_right len 1
    · split <;> simpa using Nat.le_succ_of_le len

private theorem byte_loop (is : List Nat) (byteAt : Nat → UInt8) (acc k : Nat)
    (bound : acc < 256 ^ k) :
    (forIn (m := Id) is acc (fun i a => pure (.yield (a * 256 + (byteAt i).toNat)))).run
      < 256 ^ (k + is.length) := by
  induction is generalizing acc k with
  | nil => simpa using bound
  | cons i is ih =>
    simp only [List.forIn_cons, Id.run, List.length_cons]
    rw [show k + (is.length + 1) = k + 1 + is.length by omega]
    apply ih
    rw [Nat.pow_succ]
    have digit := UInt8.toNat_lt (byteAt i)
    omega

private theorem number_bound (x : ByteArray) (width : x.size ≤ 4) :
    (number x).natAbs < 256 ^ 4 := by
  unfold number
  by_cases zero : x.size = 0
  · simp [zero]
  · simp only [beq_iff_eq, zero, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    have loop := byte_loop (List.range' 0 (x.size - 1)) (fun i => x[x.size - 2 - i]!)
      (x[x.size - 1]!.toNat % 128) 1 (by omega)
    simp only [List.length_range'] at loop
    have power : 256 ^ (1 + (x.size - 1)) ≤ 256 ^ 4 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    apply Nat.lt_of_lt_of_le _ power
    simp only [Id.run, bind, pure]
    split <;> simpa [Id.run, bind, pure] using loop

private theorem unary_bound (op : Nat) (a : Int) (h : a.natAbs < 256 ^ 4) :
    (unary op a).natAbs < 256 ^ 5 := by
  unfold unary
  split
  · have := Int.natAbs_add_le a 1
    omega
  · have := Int.natAbs_sub_le a 1
    omega
  · simpa only [Int.natAbs_neg] using (show a.natAbs < 256 ^ 5 by omega)
  · split
    · rw [Int.natAbs_neg]
      omega
    · omega
  · split <;> decide
  · split <;> decide
  · omega

private theorem binary_bound (op : Nat) (a b : Int) (ha : a.natAbs < 256 ^ 4)
    (hb : b.natAbs < 256 ^ 4) : (binary op a b).natAbs < 256 ^ 5 := by
  unfold binary
  split
  all_goals try (split <;> decide)
  · have := Int.natAbs_add_le b a
    omega
  · have := Int.natAbs_sub_le b a
    omega
  · rw [Int.min_def]
    split <;> omega
  · rw [Int.max_def]
    split <;> omega
  · decide

private theorem numeric1_preserves (h : numeric1 op a rest alt = .ok (xs, ys))
    (hr : Elements rest) (ht : Elements alt) : Elements xs ∧ Elements ys := by
  unfold numeric1 at h
  split at h <;> rename_i width
  · contradiction
  · cases h
    have encoded := encode_size _ (unary_bound op _ (number_bound a (by omega)))
    exact ⟨elements_cons.mpr ⟨by omega, hr⟩, ht⟩

private theorem numeric2_preserves (h : numeric2 op a b rest alt = .ok (xs, ys))
    (hr : Elements rest) (ht : Elements alt) : Elements xs ∧ Elements ys := by
  unfold numeric2 at h
  split at h <;> rename_i width
  · contradiction
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at width
    obtain ⟨aw, bw⟩ := width
    dsimp only at h
    split at h
    · split at h <;> cases h
      exact ⟨hr, ht⟩
    · cases h
      have encoded := encode_size _ (binary_bound op _ _ (number_bound a aw) (number_bound b bw))
      exact ⟨elements_cons.mpr ⟨by omega, hr⟩, ht⟩

private theorem encode_nat_bound (n : Nat) (h : n ≤ 1000) :
    (encodeNumber (Int.ofNat n)).size ≤ 520 := by
  have w := encode_size (Int.ofNat n) (k := 2) (by simp; omega)
  omega

private theorem index_preserves (s t : Stack) (i : Nat) (inRange : i < s.length)
    (hs : Elements s) (ht : Elements t) :
    Elements (s[i]! :: s) ∧ Elements t ∧
      Elements (s[i]! :: (s.take i ++ s.drop (i + 1))) ∧ Elements t := by
  have chosen : s[i]!.size ≤ 520 := by
    rw [getElem!_pos s i inRange]
    exact hs _ (List.getElem_mem (h := inRange))
  exact ⟨elements_cons.mpr ⟨chosen, hs⟩, ht,
    elements_cons.mpr ⟨chosen, elements_append (elements_take hs) (elements_drop hs)⟩, ht⟩

private theorem local_choices (h : LocalOpcode op) :
    op = 105 ∨ op = 106 ∨ op = 107 ∨ op = 108 ∨ op = 109 ∨ op = 110 ∨ op = 111 ∨
    op = 112 ∨ op = 113 ∨ op = 114 ∨ op = 115 ∨ op = 116 ∨ op = 117 ∨ op = 118 ∨
    op = 119 ∨ op = 120 ∨ op = 121 ∨ op = 122 ∨ op = 123 ∨ op = 124 ∨ op = 125 ∨
    op = 130 ∨ op = 135 ∨ op = 136 ∨ op = 139 ∨ op = 140 ∨ op = 143 ∨ op = 144 ∨
    op = 145 ∨ op = 146 ∨ op = 147 ∨ op = 148 ∨ op = 154 ∨ op = 155 ∨ op = 156 ∨
    op = 157 ∨ op = 158 ∨ op = 159 ∨ op = 160 ∨ op = 161 ∨ op = 162 ∨ op = 163 ∨
    op = 164 ∨ op = 165 := by
  unfold LocalOpcode at h
  omega

set_option maxHeartbeats 750000 in
private theorem local_preserves (opcode : LocalOpcode op) (run : localOp op s t = .ok (xs, ys))
    (hs : Elements s) (ht : Elements t) (depth : s.length ≤ 1000) :
    Elements xs ∧ Elements ys := by
  -- Select the equation before reducing it, so Lean need not synthesize the
  -- imported matcher's exhaustive splitting theorem.
  have selected := local_choices opcode
  clear opcode
  repeat' first | subst op | rcases selected with selected | selected
  all_goals try (guard_hyp run :ₛ localOp 108 s t = .ok (xs, ys); cases t)
  all_goals
    repeat'
      first
      | change Except.error _ = _ at run
        contradiction
      | change Except.ok _ = _ at run
        cases run
        try split
        all_goals simp only [elements_cons] at hs ht ⊢
        all_goals grind only [boolean_bound, encode_nat_bound]
        done
      | change numeric1 _ _ _ _ = _ at run
        exact numeric1_preserves run (elements_cons.mp hs).2 ht
      | change numeric2 _ _ _ _ _ = _ at run
        exact numeric2_preserves run (elements_cons.mp (elements_cons.mp hs).2).2 ht
      | change (if _ then _ else _) = _ at run
        split at run <;> try contradiction
        all_goals first
          | change Except.ok _ = _ at run
            cases run
            simp only [elements_cons] at hs ht ⊢
            grind only [boolean_bound]
            done
          | dsimp only at run
            split at run <;> try contradiction
            rename_i index
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at index
            have picked := index_preserves _ _ _ index.2 (elements_cons.mp hs).2 ht
            first
            | change Except.ok _ = _ at run
              cases run
              first | exact ⟨picked.1, picked.2.1⟩ | exact picked.2.2
            | split at run <;> cases run
              · exact ⟨picked.1, picked.2.1⟩
              · exact picked.2.2
        done
      | cases s
        case' cons a s => skip

/-- Only `.hash` events carry a VM hash operand. The signing digest and its
transaction preimage are not such operands. -/
private def HashOperands (events : List Event) : Prop :=
  ∀ ⦃site algorithm input output⦄, Event.hash site algorithm input output ∈ events → input.size ≤ 520

private theorem hashOperands_nil : HashOperands [] := by simp [HashOperands]

private theorem hashOperands_append (h₁ : HashOperands first) (h₂ : HashOperands rest) :
    HashOperands (first ++ rest) := by
  intro _ _ _ _ mem
  exact (List.mem_append.mp mem).elim (fun h => h₁ h) (fun h => h₂ h)

private theorem checked_no_hash (checked : Checked ctx candidate events result) :
    Event.hash site a input output ∉ events := by
  cases checked <;> simp

private theorem search_no_hash (search : Search ctx site si ki sigs keys events result) :
    Event.hash hashSite a input output ∉ events := by
  induction search with
  | complete | short => simp
  | fail _ checked => exact checked_no_hash checked
  | step _ checked _ ih => simp [checked_no_hash checked, ih]

private theorem signing_no_hash (sign : Signing ctx site ops stack events result) :
    Event.hash hashSite a input output ∉ events := by
  cases sign with
  | bad | policy => simp
  | failed _ _ search | done _ _ search => exact search_no_hash search

private theorem layout_tail (layout : Layout site ops stack (.ok l)) (h : Elements stack) :
    Elements l.tail := by
  cases layout with
  | sig => exact (elements_cons.mp (elements_cons.mp h).2).2
  | ready => exact elements_drop (elements_drop (elements_cons.mp h).2)

private theorem signing_preserves (sign : Signing ctx site ops stack events result)
    (h : Elements stack) (eq : result = .ok (ops', stack')) : Elements stack' := by
  cases sign with
  | bad | policy | failed => contradiction
  | @done l _ _ layout _ _ =>
    have tail := layout_tail layout h
    have remaining : Elements (if l.multi then l.tail.drop 1 else l.tail) := by
      split
      · exact elements_drop tail
      · exact tail
    dsimp only [finish] at eq
    split at eq <;> try contradiction
    split at eq
    · split at eq <;> cases eq
      exact remaining
    · cases eq
      exact elements_cons.mpr ⟨boolean_bound _, remaining⟩

private def StateElements (s : State) : Prop := Elements s.stack ∧ Elements s.alt

private def StateBounded (s : State) : Prop := StateElements s ∧ s.stack.length + s.alt.length ≤ 1000

private theorem effect_bounds (effect : InstructionEffect ctx phase program s ins events result)
    (size : ins.payloadStop - ins.payloadStart ≤ 520) (h : StateBounded s) :
    HashOperands events ∧ ∀ next, result = .ok next → StateElements next := by
  have ⟨⟨hs, ht⟩, depth⟩ := h
  cases effect with
  | hash _ _ _ stack width =>
    rw [stack] at hs
    have ⟨inputBound, tail⟩ := elements_cons.mp hs
    have digest := calc
      _ = _ := width
      _ ≤ 520 := by cases DigestAlgorithm ins.opcode <;> decide
    constructor
    · intro _ _ _ _ mem
      simp only [List.mem_singleton] at mem
      cases mem
      exact inputBound
    · intro _ eq
      cases eq
      exact ⟨elements_cons.mpr ⟨digest, tail⟩, ht⟩
  | signFailure _ _ _ execution =>
    exact ⟨fun {_ _ _ _} mem => (signing_no_hash execution mem).elim, by simp⟩
  | signSuccess _ _ _ execution =>
    refine ⟨fun {_ _ _ _} mem => (signing_no_hash execution mem).elim, ?_⟩
    intro _ eq
    cases eq
    exact ⟨signing_preserves execution hs rfl, ht⟩
  | localSuccess _ opcode execution =>
    exact ⟨hashOperands_nil, fun _ eq => by cases eq; exact local_preserves opcode execution hs ht (by omega)⟩
  | branchActive _ _ stack =>
    rw [stack] at hs
    exact ⟨hashOperands_nil, fun _ eq => by cases eq; exact ⟨(elements_cons.mp hs).2, ht⟩⟩
  | push =>
    refine ⟨hashOperands_nil, fun _ eq => ?_⟩
    cases eq
    exact ⟨elements_cons.mpr ⟨by rw [ByteArray.size_extract]; omega, hs⟩, ht⟩
  | minusOne =>
    exact ⟨hashOperands_nil, fun _ eq => by
      cases eq
      exact ⟨elements_cons.mpr ⟨Nat.le_trans (encode_size (-1) (k := 1) (by decide)) (by decide), hs⟩, ht⟩⟩
  | integer _ _ upper =>
    exact ⟨hashOperands_nil, fun _ eq => by
      cases eq
      exact ⟨elements_cons.mpr ⟨encode_nat_bound _ (by omega), hs⟩, ht⟩⟩
  | _ => exact ⟨hashOperands_nil, fun _ eq => by cases eq <;> exact ⟨hs, ht⟩⟩

private theorem instruction_bounds (run : InstructionRun ctx phase program s ins events result)
    (h : StateBounded s) : HashOperands events ∧ ∀ next, result = .ok next → StateBounded next := by
  cases run with
  | effect size _ _ _ effect =>
    obtain ⟨operands, post⟩ := effect_bounds effect size h
    refine ⟨operands, fun _ eq => ?_⟩
    unfold stackBound at eq
    split at eq <;> try contradiction
    split at eq <;> rename_i bound
    · contradiction
    · cases eq
      exact ⟨post _ rfl, by omega⟩
  | _ => exact ⟨hashOperands_nil, by simp⟩

private def StackBounded (stack : Stack) : Prop := Elements stack ∧ stack.length ≤ 1000

private theorem phase_bounds (run : PhaseRun ctx phase program s events result) :
    StateBounded s → HashOperands events ∧ ∀ stack, result = .ok stack → StackBounded stack := by
  induction run with
  | done => exact fun h => ⟨hashOperands_nil, fun _ eq => by cases eq; exact ⟨h.1.1, by have := h.2; omega⟩⟩
  | unbalanced | malformed => exact fun _ => ⟨hashOperands_nil, by simp⟩
  | failure _ step => exact fun h => ⟨(instruction_bounds step h).1, by simp⟩
  | next _ step _ tail =>
    intro h
    obtain ⟨first, next⟩ := instruction_bounds step h
    obtain ⟨rest, post⟩ := tail (next _ rfl)
    exact ⟨hashOperands_append first rest, post⟩

private theorem program_bounds (run : ProgramRun ctx phase program initial events result)
    (h : StackBounded initial) : HashOperands events ∧ ∀ final, result = .ok final → StackBounded final := by
  cases run with
  | oversized => exact ⟨hashOperands_nil, by simp⟩
  | run _ execution => exact phase_bounds execution ⟨⟨h.1, elements_nil⟩, h.2⟩

private theorem unlock_bounds (run : ProgramRun ctx .unlock program [] events result) :
    HashOperands events ∧ ∀ final, result = .ok final → StackBounded final :=
  program_bounds run ⟨elements_nil, by decide⟩

private theorem lock_bounds (unlock : ProgramRun ctx .unlock unlockCode [] first (.ok saved))
    (lock : ProgramRun ctx .lock lockCode saved second result) : HashOperands (first ++ second) := by
  obtain ⟨first, saved⟩ := unlock_bounds unlock
  exact hashOperands_append first (program_bounds lock (saved _ rfl)).1

private theorem redeem_bounds (unlock : ProgramRun ctx .unlock unlockCode [] first (.ok (redeem :: saved)))
    (lock : ProgramRun ctx .lock lockCode (redeem :: saved) second (.ok outer))
    (run : ProgramRun ctx .redeem redeem saved third result) : HashOperands (first ++ second ++ third) := by
  have h := (unlock_bounds unlock).2 _ rfl
  have savedBounded : StackBounded saved := ⟨(elements_cons.mp h.1).2, by
    have := h.2
    simp only [List.length_cons] at this
    omega⟩
  exact hashOperands_append (lock_bounds unlock lock) (program_bounds run savedBounded).1

/-- All hash operands reached by an original-byte evaluation fit the VM's
stack-element limit, even if execution later fails. The starting unlock stack
is empty; the lock and BIP16 redeem phases inherit the bounded saved stack. -/
public theorem Evaluation.hash_operand_size (run : Evaluation ctx unlock lock events result)
    (mem : Event.hash site algorithm input output ∈ events) : input.size ≤ 520 := by
  cases run with
  | unlockFailure unlocking => exact (unlock_bounds unlocking).1 mem
  | lockFailure unlocking locking | outerFalse unlocking locking _
  | ordinary unlocking locking _ _ | pushOnlyFailure unlocking locking _ _ _
  | savedEmpty unlocking locking _ _ _ => exact lock_bounds unlocking locking mem
  | redeemFailure unlocking locking _ _ _ redeeming | redeemFalse unlocking locking _ _ _ redeeming _
  | redeemSuccess unlocking locking _ _ _ redeeming _ => exact redeem_bounds unlocking locking redeeming mem

end Zcash.Pools.Transparent.Script.VM
