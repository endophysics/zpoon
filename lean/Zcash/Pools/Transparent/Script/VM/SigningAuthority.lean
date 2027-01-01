module

public import Zcash.Pools.Transparent.Script.VM.DemandProofs

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

/-- The reached operand pair is past the non-digest checks. In particular an
empty signature, an invalid key encoding, or an inactive opcode is not a
prohibited digest demand merely because a byte resembles a hash type. Reach is
established separately by membership in the actual evaluation trace. -/
def DigestCandidate (c : Candidate) : Prop :=
  c.operand.size ≠ 0 ∧ StrictDER c.operand ∧ KeySyntax c.key ∧
    c.operand = (makeTrial c).der.push (makeTrial c).tag

/-- ZIP 244 S.2a, inherited by V6 through ZIP 229. `none` is permission to
construct a message, not a successful signature. Do not apply it to ZIP 243. -/
def modernDigestFailure (tag : UInt8) (input outputs : Nat) : Option Failure :=
  if ¬ AllowedTag tag then some .hashType
  else if (tag.toNat = 3 ∨ tag.toNat = 131) ∧ outputs ≤ input then some .single
  else none

/-- The exact dummy-message branch of Zebra 534549fe's callback, when
actually called, with its transaction-version guard and check order. -/
def ComparatorSubstitutes (version : Nat) (tag : UInt8) (input outputs : Nat) : Prop :=
  5 ≤ version ∧ (¬ AllowedTag tag ∨ (isSingle tag ∧ outputs ≤ input))

/-- Agreement on message *availability*, not blanket equivalence of Script
interpreters or a claim that every substitute changes the final verdict. -/
theorem comparator_substitutes_iff (modern : 5 ≤ version) :
    ComparatorSubstitutes version tag input outputs ↔ modernDigestFailure tag input outputs ≠ none := by
  by_cases valid : AllowedTag tag
  · simp [ComparatorSubstitutes, modernDigestFailure, modern, valid, modern_single_equivalence _ valid]
  · simp [ComparatorSubstitutes, modernDigestFailure, modern, valid]

theorem modern_digest_available (modern : ctx.policy = .modern) (demand : TrialDemand ctx site t) :
    modernDigestFailure t.tag ctx.inputIndex ctx.outputCount = none := by
  have allowed : AllowedTag t.tag := by simpa [PolicyTag, modern] using demand.2.2.2.2.2.2.1
  have output := demand.2.2.2.2.2.2.2
  simp [MissingSingle, modern, modern_single_equivalence _ allowed] at output
  simpa [modernDigestFailure, allowed] using output

private theorem checked_prohibited (modern : ctx.policy = .modern)
    (preflight : DigestCandidate c)
    (prohibited : modernDigestFailure (makeTrial c).tag ctx.inputIndex ctx.outputCount = some cause)
    (checked : Checked ctx candidate events result) (mem : Event.attempt c ∈ events) :
    result = .error cause := by
  have same : c = candidate := by cases checked <;> simpa using mem
  subst candidate
  obtain ⟨nonempty, der, key, suffix⟩ := preflight
  have nativeTag : PolicyTag ctx (makeTrial c).tag ↔ AllowedTag (makeTrial c).tag := by
    simp [PolicyTag, modern]
  cases checked with
  | der _ bad => exact (bad der).elim
  | empty empty => exact (nonempty empty).elim
  | key _ _ bad => exact (bad key).elim
  | suffix _ _ _ bad => exact (bad suffix).elim
  | tag _ _ _ _ bad =>
    have invalid : ¬ AllowedTag (makeTrial c).tag := fun legal => bad (nativeTag.mpr legal)
    simpa [modernDigestFailure, invalid, eq_comm] using prohibited
  | single _ _ _ _ tag missing =>
    have legal := nativeTag.mp tag
    have noOutput : ((makeTrial c).tag.toNat = 3 ∨ (makeTrial c).tag.toNat = 131) ∧
        ctx.outputCount ≤ ctx.inputIndex := by
      simpa [MissingSingle, modern, modern_single_equivalence _ legal] using missing
    have same : Failure.single = cause := by
      simpa only [modernDigestFailure, ite_eq_right (not_not_intro legal), ite_eq_left noOutput,
        Option.some.injEq] using prohibited
    simp [missingResult, modern, same]
  | verify _ _ _ _ tag available _ =>
    have legal := nativeTag.mp tag
    have noOutput : ¬ (((makeTrial c).tag.toNat = 3 ∨ (makeTrial c).tag.toNat = 131) ∧
        ctx.outputCount ≤ ctx.inputIndex) := by
      simpa [MissingSingle, modern, modern_single_equivalence _ legal] using available
    simp [modernDigestFailure, legal, noOutput] at prohibited

private theorem search_prohibited (modern : ctx.policy = .modern)
    (preflight : DigestCandidate c)
    (prohibited : modernDigestFailure (makeTrial c).tag ctx.inputIndex ctx.outputCount = some cause)
    (search : Search ctx site si ki sigs keys events result) (mem : Event.attempt c ∈ events) :
    result = .error cause := by
  induction search with
  | complete | short => simp at mem
  | fail _ checked => exact checked_prohibited modern preflight prohibited checked mem
  | step _ checked _ ih =>
    rcases List.mem_append.mp mem with first | rest
    · have impossible := checked_prohibited modern preflight prohibited checked first
      contradiction
    · exact ih rest

private theorem signing_prohibited (modern : ctx.policy = .modern)
    (preflight : DigestCandidate c)
    (prohibited : modernDigestFailure (makeTrial c).tag ctx.inputIndex ctx.outputCount = some cause)
    (sign : Signing ctx site ops stack events result) (mem : Event.attempt c ∈ events) :
    result = .error cause := by
  cases sign with
  | bad _ | policy _ _ _ => simp at mem
  | failed _ _ search =>
    have failure := search_prohibited modern preflight prohibited search mem
    cases failure
    rfl
  | done _ _ search =>
    have impossible := search_prohibited modern preflight prohibited search mem
    contradiction

private theorem instruction_prohibited (modern : ctx.policy = .modern)
    (preflight : DigestCandidate c)
    (prohibited : modernDigestFailure (makeTrial c).tag ctx.inputIndex ctx.outputCount = some cause)
    (run : InstructionRun ctx phase program s ins events result) (mem : Event.attempt c ∈ events) :
    result = .error cause := by
  cases run with
  | effect _ _ _ _ effect =>
    cases effect with
    | signFailure _ _ _ sign =>
      have failure := signing_prohibited modern preflight prohibited sign mem
      cases failure
      rfl
    | signSuccess _ _ _ sign =>
      have impossible := signing_prohibited modern preflight prohibited sign mem
      contradiction
    | _ => simp at mem
  | _ => simp at mem

private theorem phase_prohibited (modern : ctx.policy = .modern)
    (preflight : DigestCandidate c)
    (prohibited : modernDigestFailure (makeTrial c).tag ctx.inputIndex ctx.outputCount = some cause)
    (run : PhaseRun ctx phase program s events result) (mem : Event.attempt c ∈ events) :
    result = .error cause := by
  induction run with
  | done | unbalanced | malformed => simp at mem
  | failure _ step =>
    have failure := instruction_prohibited modern preflight prohibited step mem
    cases failure
    rfl
  | next _ step _ ih =>
    rcases List.mem_append.mp mem with first | rest
    · have impossible := instruction_prohibited modern preflight prohibited step first
      contradiction
    · exact ih rest

private theorem program_prohibited (modern : ctx.policy = .modern)
    (preflight : DigestCandidate c)
    (prohibited : modernDigestFailure (makeTrial c).tag ctx.inputIndex ctx.outputCount = some cause)
    (run : ProgramRun ctx phase program stack events result) (mem : Event.attempt c ∈ events) :
    result = .error cause := by
  cases run with
  | oversized => simp at mem
  | run _ execution => exact phase_prohibited modern preflight prohibited execution mem

/-- A prohibited demand stops the real phase (unlock, lock, or redeem). The
instruction returns a failure, not a Boolean on the stack, so no later NOT,
conditional, or multisignature candidate can turn it into success. -/
theorem evaluation_prohibited (modern : ctx.policy = .modern)
    (preflight : DigestCandidate c)
    (prohibited : modernDigestFailure (makeTrial c).tag ctx.inputIndex ctx.outputCount = some cause)
    (run : Evaluation ctx unlock lock events result) (mem : Event.attempt c ∈ events) :
    result = .error cause := by
  have noSuccess {phase program stack es out} (r : ProgramRun ctx phase program stack es (.ok out))
      (inspected : Event.attempt c ∈ es) : False := by
    have impossible := program_prohibited modern preflight prohibited r inspected
    contradiction
  cases run with
  | unlockFailure u =>
    exact congrArg Except.error (Except.error.inj (program_prohibited modern preflight prohibited u mem))
  | lockFailure u l =>
    rcases List.mem_append.mp mem with first | rest
    · exact (noSuccess u first).elim
    · exact congrArg Except.error (Except.error.inj (program_prohibited modern preflight prohibited l rest))
  | redeemFailure u l _ _ _ r =>
    rcases List.mem_append.mp mem with firstTwo | last
    · rcases List.mem_append.mp firstTwo with first | second
      · exact (noSuccess u first).elim
      · exact (noSuccess l second).elim
    · exact congrArg Except.error (Except.error.inj (program_prohibited modern preflight prohibited r last))
  | outerFalse u l _ | ordinary u l _ _ | pushOnlyFailure u l _ _ _ | savedEmpty u l _ _ _ =>
    rcases List.mem_append.mp mem with first | rest
    · exact (noSuccess u first).elim
    · exact (noSuccess l rest).elim
  | redeemFalse u l _ _ _ r _ | redeemSuccess u l _ _ _ r _ =>
    rcases List.mem_append.mp mem with firstTwo | last
    · rcases List.mem_append.mp firstTwo with first | second
      · exact (noSuccess u first).elim
      · exact (noSuccess l second).elim
    · exact (noSuccess r last).elim

end Zcash.Pools.Transparent.Script.VM
