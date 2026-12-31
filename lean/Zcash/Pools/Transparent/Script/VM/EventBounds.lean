module

public import Zcash.Pools.Transparent.Script.VM.ElementBounds
public import Zcash.Pools.Transparent.Script.Proofs

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

/-- The actual code (including a resolved locking script or saved redeem script)
only enters an event after the VM's script-size check. -/
def SiteBounded (s : Site) : Prop :=
  s.program.size ≤ 10000 ∧ s.pc < 10000 ∧ s.ordinal < 10000 ∧ s.opcode < 256

/-- The verify serializer carries both the signed operand and its DER prefix.
These are related bytes, not two independently chosen encodings. -/
def VerifyBounded (t : Trial) (digest : ByteArray) : Prop :=
  SiteBounded t.candidate.site ∧ t.candidate.signatureIndex < 20 ∧
  t.candidate.keyIndex < 20 ∧ t.candidate.operand.size ≤ 73 ∧
  t.candidate.key.size ≤ 65 ∧ t.der.size ≤ 72 ∧
  t.candidate.operand = t.der.push t.tag ∧ digest.size = 32

private def EventShape : Event → Prop
  | .attempt _ => True
  | .hash site _ _ _ => SiteBounded site
  | .verify trial digest _ => VerifyBounded trial digest

private theorem checked_shape {site si ki operand key events result}
    (run : Checked ctx ⟨site, si, ki, operand, key⟩ events result)
    (loc : SiteBounded site) (sigIndex : si < 20) (keyIndex : ki < 20) :
    ∀ e ∈ events, EventShape e := by
  cases run with
  | verify _ der keySyntax suffix _ _ width =>
    have operandSize := der.2.1
    have keySize : key.size ≤ 65 := by
      change KeySyntax key at keySyntax
      rcases keySyntax with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have derSize (c : Candidate) (bound : c.operand.size ≤ 73) : (makeTrial c).der.size ≤ 72 := by
      change (c.operand.extract 0 (c.operand.size - 1)).size ≤ 72
      rw [ByteArray.size_extract]
      omega
    intro e mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · trivial
    · exact ⟨loc, sigIndex, keyIndex, operandSize, keySize, derSize _ operandSize, suffix, width⟩
  | _ => intro e mem; simp only [List.mem_singleton] at mem; subst e; trivial

private theorem search_shape (run : Search ctx site si ki sigs keys events result)
    (loc : SiteBounded site) (indices : si ≤ ki) (left : ki + keys.length ≤ 20) :
    ∀ e ∈ events, EventShape e := by
  induction run with
  | complete | short => simp
  | fail enough checked =>
    simp only [List.length_cons] at left
    exact checked_shape checked loc (by omega) (by omega)
  | step enough checked next ih =>
    simp only [List.length_cons] at left
    intro e mem
    rcases List.mem_append.mp mem with mem | mem
    · exact checked_shape checked loc (by omega) (by omega) e mem
    · exact ih (by split <;> omega) (by omega) e mem

private theorem layout_keys (run : Layout site ops stack (.ok l)) : l.keys.length ≤ 20 := by
  cases run with
  | sig => simp
  | ready _ _ range _ _ _ _ _ =>
    simp only [List.length_take]
    exact Nat.le_trans (Nat.min_le_left ..) (by omega)

private theorem signing_shape (run : Signing ctx site ops stack events result)
    (loc : SiteBounded site) : ∀ e ∈ events, EventShape e := by
  cases run with
  | bad | policy => simp
  | failed layout _ search | done layout _ search =>
    exact search_shape search loc (Nat.le_refl _) (by simpa using layout_keys layout)

private theorem instruction_post (run : InstructionRun ctx phase program s ins events result)
    (ok : result = .ok next) : next.pc = ins.stop ∧ next.ordinal = s.ordinal + 1 := by
  cases run with
  | effect _ _ _ _ effect =>
    cases effect <;> simp only [stackBound] at ok <;> try contradiction
    all_goals split at ok <;> cases ok <;> exact ⟨rfl, rfl⟩
  | _ => contradiction

private theorem instruction_shape (run : InstructionRun ctx phase program s ins events result)
    (frame : InstructionSpec program s.pc ins) (size : program.size ≤ 10000)
    (stepOrdinal : s.ordinal ≤ s.pc) : ∀ e ∈ events, EventShape e := by
  have atPc := (instruction_readback frame).1
  have advances := instruction_progress frame
  have loc : SiteBounded ⟨phase, program, ins.start, ins.opcode, s.ordinal⟩ := by
    change program.size ≤ 10000 ∧ ins.start < 10000 ∧ s.ordinal < 10000 ∧ ins.opcode < 256
    refine ⟨size, by omega, by omega, ?_⟩
    rw [(instruction_readback frame).2.1]
    exact UInt8.toNat_lt _
  cases run with
  | effect _ _ _ _ effect =>
    cases effect with
    | hash =>
      intro e mem
      simp only [List.mem_singleton] at mem
      subst e
      exact loc
    | signFailure _ _ _ execution | signSuccess _ _ _ execution => exact signing_shape execution loc
    | _ => simp
  | _ => simp

private theorem phase_shape (run : PhaseRun ctx phase program s events result)
    (size : program.size ≤ 10000) (stepOrdinal : s.ordinal ≤ s.pc) :
    ∀ e ∈ events, EventShape e := by
  induction run with
  | done | unbalanced | malformed => simp
  | failure frame step => exact instruction_shape step frame size stepOrdinal
  | next frame step tail ih =>
    obtain ⟨pc, ordinal⟩ := instruction_post step rfl
    have progress := (instruction_progress frame).1
    intro e mem
    rcases List.mem_append.mp mem with mem | mem
    · exact instruction_shape step frame size stepOrdinal e mem
    · exact ih (by omega) e mem

private theorem program_shape (run : ProgramRun ctx phase program stack events result) :
    ∀ e ∈ events, EventShape e := by
  cases run with
  | oversized => simp
  | run size phase => exact phase_shape phase size (Nat.le_refl _)

private theorem evaluation_shape (run : Evaluation ctx unlock lock events result) :
    ∀ e ∈ events, EventShape e := by
  have append {first rest : List Event} (a : ∀ e ∈ first, EventShape e)
      (b : ∀ e ∈ rest, EventShape e) : ∀ e ∈ first ++ rest, EventShape e :=
    fun e h => (List.mem_append.mp h).elim (a e) (b e)
  cases run with
  | unlockFailure unlocking => exact program_shape unlocking
  | lockFailure unlocking locking | outerFalse unlocking locking _
  | ordinary unlocking locking _ _ | pushOnlyFailure unlocking locking _ _ _
  | savedEmpty unlocking locking _ _ _ => exact append (program_shape unlocking) (program_shape locking)
  | redeemFailure unlocking locking _ _ _ redeeming | redeemFalse unlocking locking _ _ _ redeeming _
  | redeemSuccess unlocking locking _ _ _ redeeming _ =>
    exact append (append (program_shape unlocking) (program_shape locking)) (program_shape redeeming)

theorem Evaluation.hash_shape (run : Evaluation ctx unlock lock events result)
    (mem : Event.hash site algorithm input output ∈ events) : SiteBounded site ∧ input.size ≤ 520 :=
  ⟨evaluation_shape run _ mem, run.hash_operand_size mem⟩

theorem Evaluation.verify_shape (run : Evaluation ctx unlock lock events result)
    (mem : Event.verify trial digest accepted ∈ events) : VerifyBounded trial digest :=
  evaluation_shape run _ mem

end Zcash.Pools.Transparent.Script.VM
