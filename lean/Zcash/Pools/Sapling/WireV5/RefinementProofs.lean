module

public import Zcash.Pools.Sapling.WireV5.Proofs

@[expose] public section

namespace Zcash.Pools.Sapling.WireV5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

attribute [local simp] bind pure Except.bind Except.pure

private theorem bind_success {ε α β : Type} (action : Except ε α)
    (rest : α → Except ε β) (result : β) :
    (action >>= rest) = .ok result ↔ ∃ value, action = .ok value ∧ rest value = .ok result := by
  cases action <;> simp

private theorem pure_success {ε α : Type} (value result : α) :
    (pure value : Except ε α) = .ok result ↔ value = result := by simp

private theorem span_eq {span : Span} {start stop : Nat}
    (left : span.start = start) (right : span.stop = stop) : span = ⟨start, stop⟩ := by
  cases span
  simp_all

private theorem fixed_iff (width : Nat) (cursor : Cursor) (span : Span) (next : Cursor) :
    readFixed width cursor = .ok (span, next) ↔ BytesSpec width cursor span next :=
  readBytes_iff width cursor span next

private theorem fixedMinimum (width : Nat) :
    ElementMinimum width (fun cursor span next => BytesSpec width cursor span next) := by
  intro cursor span next source
  exact source.1.advances

private theorem stepsAdvance {α : Type} {element : Cursor → α → Cursor → Prop}
    {minimum count : Nat} {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum element) (valid : cursor.Valid)
    (steps : Steps element count cursor values next) : cursor.AdvancesAtLeast next 0 := by
  obtain ⟨bytes, limit, ordered⟩ := steps_preserve_view minimumBound steps
  exact ⟨valid, bytes, limit, by simpa using ordered,
    steps_endpoint_within minimumBound steps valid⟩
/-- The guarded V5 Sapling reader refines the independent source grammar, including
all externally counted authorization arrays and their operational bounds. -/
theorem read_iff (maxSpends maxOutputs : Nat) (cursor : Cursor) (view : View) (next : Cursor) :
    read maxSpends maxOutputs cursor = .ok (view, next) ↔
      ViewWireSpec cursor view next ∧ view.spends.length ≤ maxSpends ∧
        view.outputs.length ≤ maxOutputs := by
  constructor
  · intro parsed
    simp only [read, bind_success, Prod.exists] at parsed
    obtain ⟨spends, afterSpends, spendDecoded, outputs, afterOutputs, outputDecoded, tails⟩ := parsed
    obtain ⟨spendSource, spendBound⟩ := readCounted_sound Spend.wireBytes maxSpends Spend.read _
      Spend.read_iff cursor spends afterSpends spendDecoded
    obtain ⟨outputSource, outputBound⟩ := readCounted_sound Output.wireBytes maxOutputs Output.read _
      Output.read_iff afterSpends outputs afterOutputs outputDecoded
    cases spends with
    | nil =>
      cases outputs with
      | nil =>
        simp only [pure_success, Prod.mk.injEq] at tails
        obtain ⟨rfl, rfl⟩ := tails
        exact ⟨⟨rfl, rfl, afterSpends, afterOutputs, spendSource, outputSource, by simp⟩,
          spendBound, outputBound⟩
      | cons output outputs =>
        simp only [bind_success, Prod.exists, pure_success, Prod.mk.injEq] at tails
        obtain ⟨balance, afterBalance, balanceDecoded, anchor, afterAnchor, anchorDecoded,
          spendProofs, afterSpendProofs, spendProofsDecoded,
          spendAuthSigs, afterSpendAuthSigs, spendAuthSigsDecoded,
          outputProofs, afterOutputProofs, outputProofsDecoded, bindingSig, _, bindingDecoded,
          rfl, rfl⟩ := tails
        have spendProofsSource := (readCountedBody_sound proofBytes maxSpends 0
          (readFixed proofBytes) (fun _ error => error) id _ (fixed_iff proofBytes)
          spendProofsDecoded).1
        have spendAuthSigsSource := (readCountedBody_sound spendAuthSigBytes maxSpends 0
          (readFixed spendAuthSigBytes) (fun _ error => error) id _ (fixed_iff spendAuthSigBytes)
          spendAuthSigsDecoded).1
        have outputProofsSource := (readCountedBody_sound proofBytes maxOutputs (output :: outputs).length
          (readFixed proofBytes) (fun _ error => error) id _ (fixed_iff proofBytes)
          outputProofsDecoded).1
        refine ⟨⟨rfl, rfl, afterSpends, afterOutputs, spendSource, outputSource, ?_⟩,
          spendBound, outputBound⟩
        refine ⟨balance, { start := afterOutputs.position, stop := afterBalance.position }, afterBalance,
          rfl, (readI64_iff _ _ _).mp balanceDecoded, rfl, rfl, ?_⟩
        rcases anchorDecoded with ⟨rfl, rfl⟩
        refine ⟨rfl, ?_⟩
        refine ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
          spendProofsSource.length_eq, spendProofsSource,
          spendAuthSigsSource.length_eq, spendAuthSigsSource,
          outputProofsSource.length_eq, outputProofsSource,
          bindingSig, rfl, (fixed_iff bindingSigBytes _ _ _).mp bindingDecoded⟩
    | cons spend spends =>
      cases outputs with
      | nil =>
        simp only [bind_success, Prod.exists, pure_success, Prod.mk.injEq] at tails
        obtain ⟨balance, afterBalance, balanceDecoded, anchor, afterAnchor, anchorDecoded,
          optionalAnchor, afterOptionalAnchor, optionalAnchorDecoded,
          spendProofs, afterSpendProofs, spendProofsDecoded,
          spendAuthSigs, afterSpendAuthSigs, spendAuthSigsDecoded,
          outputProofs, afterOutputProofs, outputProofsDecoded, bindingSig, _, bindingDecoded,
          rfl, rfl⟩ := tails
        have spendProofsSource := (readCountedBody_sound proofBytes maxSpends (spend :: spends).length
          (readFixed proofBytes) (fun _ error => error) id _ (fixed_iff proofBytes)
          spendProofsDecoded).1
        have spendAuthSigsSource := (readCountedBody_sound spendAuthSigBytes maxSpends (spend :: spends).length
          (readFixed spendAuthSigBytes) (fun _ error => error) id _ (fixed_iff spendAuthSigBytes)
          spendAuthSigsDecoded).1
        have outputProofsSource := (readCountedBody_sound proofBytes maxOutputs 0
          (readFixed proofBytes) (fun _ error => error) id _ (fixed_iff proofBytes)
          outputProofsDecoded).1
        refine ⟨⟨rfl, rfl, afterSpends, afterOutputs, spendSource, outputSource, ?_⟩,
          spendBound, outputBound⟩
        refine ⟨balance, { start := afterOutputs.position, stop := afterBalance.position }, afterBalance,
          rfl, (readI64_iff _ _ _).mp balanceDecoded, rfl, rfl, ?_⟩
        rcases optionalAnchorDecoded with ⟨rfl, rfl⟩
        simp only
        refine ⟨anchor, { start := afterBalance.position, stop := afterAnchor.position }, afterAnchor,
          rfl, (readHash32_iff _ _ _).mp anchorDecoded, rfl, rfl, ?_⟩
        refine ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
          spendProofsSource.length_eq, spendProofsSource,
          spendAuthSigsSource.length_eq, spendAuthSigsSource,
          outputProofsSource.length_eq, outputProofsSource,
          bindingSig, rfl, (fixed_iff bindingSigBytes _ _ _).mp bindingDecoded⟩
      | cons output outputs =>
        simp only [bind_success, Prod.exists, pure_success, Prod.mk.injEq] at tails
        obtain ⟨balance, afterBalance, balanceDecoded, anchor, afterAnchor, anchorDecoded,
          optionalAnchor, afterOptionalAnchor, optionalAnchorDecoded,
          spendProofs, afterSpendProofs, spendProofsDecoded,
          spendAuthSigs, afterSpendAuthSigs, spendAuthSigsDecoded,
          outputProofs, afterOutputProofs, outputProofsDecoded, bindingSig, _, bindingDecoded,
          rfl, rfl⟩ := tails
        have spendProofsSource := (readCountedBody_sound proofBytes maxSpends (spend :: spends).length
          (readFixed proofBytes) (fun _ error => error) id _ (fixed_iff proofBytes)
          spendProofsDecoded).1
        have spendAuthSigsSource := (readCountedBody_sound spendAuthSigBytes maxSpends (spend :: spends).length
          (readFixed spendAuthSigBytes) (fun _ error => error) id _ (fixed_iff spendAuthSigBytes)
          spendAuthSigsDecoded).1
        have outputProofsSource := (readCountedBody_sound proofBytes maxOutputs (output :: outputs).length
          (readFixed proofBytes) (fun _ error => error) id _ (fixed_iff proofBytes)
          outputProofsDecoded).1
        refine ⟨⟨rfl, rfl, afterSpends, afterOutputs, spendSource, outputSource, ?_⟩,
          spendBound, outputBound⟩
        refine ⟨balance, { start := afterOutputs.position, stop := afterBalance.position }, afterBalance,
          rfl, (readI64_iff _ _ _).mp balanceDecoded, rfl, rfl, ?_⟩
        rcases optionalAnchorDecoded with ⟨rfl, rfl⟩
        simp only
        refine ⟨anchor, { start := afterBalance.position, stop := afterAnchor.position }, afterAnchor,
          rfl, (readHash32_iff _ _ _).mp anchorDecoded, rfl, rfl, ?_⟩
        refine ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
          spendProofsSource.length_eq, spendProofsSource,
          spendAuthSigsSource.length_eq, spendAuthSigsSource,
          outputProofsSource.length_eq, outputProofsSource,
          bindingSig, rfl, (fixed_iff bindingSigBytes _ _ _).mp bindingDecoded⟩
  · rintro ⟨source, spendsBound, outputsBound⟩
    rcases source with ⟨spanStart, spanStop, afterSpends, afterOutputs, spendWire, outputWire, tails⟩
    have spendsDecoded := (readCounted_iff Spend.wireBytes maxSpends Spend.read _ Spend.read_iff
      (by decide) Spend.elementMinimum cursor view.spends afterSpends spendsBound).mpr spendWire
    have outputsDecoded := (readCounted_iff Output.wireBytes maxOutputs Output.read _ Output.read_iff
      (by decide) Output.elementMinimum afterSpends view.outputs afterOutputs outputsBound).mpr outputWire
    have viewSpan := span_eq spanStart spanStop
    rcases view with ⟨span, spendViews, outputViews, balance, anchor, spendProofs, spendAuthSigs,
      outputProofs, bindingSig⟩
    change span = _ at viewSpan
    subst span
    cases spendViews with
    | nil =>
      cases outputViews with
      | nil =>
        change balance = none ∧ anchor = none ∧ spendProofs = [] ∧ spendAuthSigs = [] ∧
          outputProofs = [] ∧ bindingSig = none ∧ next = afterOutputs at tails
        rcases tails with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp [read, spendsDecoded, outputsDecoded]
      | cons output outputs =>
        rcases tails with ⟨valueBalance, balanceSpan, afterBalance, balanceEq, balanceWire,
          balanceStart, balanceStop, anchorNone, authorizations⟩
        rcases authorizations with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
          spendProofsLength, spendProofsSteps, spendAuthSigsLength, spendAuthSigsSteps,
          outputProofsLength, outputProofsSteps, signature, bindingEq, bindingWire⟩
        rcases balanceEq with rfl
        rcases anchorNone with rfl
        rcases bindingEq with rfl
        have balanceSpanEq := span_eq balanceStart balanceStop
        subst balanceSpan
        have afterSpendProofsValid :=
          (stepsAdvance (fixedMinimum proofBytes) balanceWire.1.nextValid spendProofsSteps).nextValid
            balanceWire.1.nextValid
        have afterSpendAuthSigsValid :=
          (stepsAdvance (fixedMinimum spendAuthSigBytes) afterSpendProofsValid spendAuthSigsSteps).nextValid
            afterSpendProofsValid
        have afterOutputProofsValid :=
          (stepsAdvance (fixedMinimum proofBytes) afterSpendAuthSigsValid outputProofsSteps).nextValid
            afterSpendAuthSigsValid
        have spendProofsDecoded := readCountedBody_complete proofBytes maxSpends 0
          (readFixed proofBytes) (fun _ error => error) id _ (fixed_iff proofBytes) (by decide)
          (fixedMinimum proofBytes) balanceWire.1.nextValid spendProofsSteps (Nat.zero_le _)
        have spendAuthSigsDecoded := readCountedBody_complete spendAuthSigBytes maxSpends 0
          (readFixed spendAuthSigBytes) (fun _ error => error) id _ (fixed_iff spendAuthSigBytes)
          (by decide) (fixedMinimum spendAuthSigBytes) afterSpendProofsValid spendAuthSigsSteps
          (Nat.zero_le _)
        have outputProofsSteps' : Steps (BytesSpec proofBytes) (outputs.length + 1)
            afterSpendAuthSigs outputProofs afterOutputProofs := by
          simpa only [List.length_cons, Nat.succ_eq_add_one] using outputProofsSteps
        have outputBound' : outputs.length + 1 ≤ maxOutputs := by
          simpa only [List.length_cons, Nat.succ_eq_add_one] using outputsBound
        have outputProofsDecoded := readCountedBody_complete proofBytes maxOutputs (outputs.length + 1)
          (readFixed proofBytes) (fun _ error => error) id _ (fixed_iff proofBytes) (by decide)
          (fixedMinimum proofBytes) afterSpendAuthSigsValid outputProofsSteps' outputBound'
        have bindingDecoded := (fixed_iff bindingSigBytes _ _ _).mpr bindingWire
        simp [read, spendsDecoded, outputsDecoded, (readI64_iff _ _ _).mpr balanceWire,
          spendProofsDecoded, spendAuthSigsDecoded, outputProofsDecoded, bindingDecoded]
    | cons spend spends =>
      rcases tails with ⟨valueBalance, balanceSpan, afterBalance, balanceEq, balanceWire,
        balanceStart, balanceStop, valueAnchor, anchorSpan, afterAnchor, anchorEq, anchorWire,
        anchorStart, anchorStop, authorizations⟩
      rcases authorizations with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
        spendProofsLength, spendProofsSteps, spendAuthSigsLength, spendAuthSigsSteps,
        outputProofsLength, outputProofsSteps, signature, bindingEq, bindingWire⟩
      rcases balanceEq with rfl
      rcases anchorEq with rfl
      rcases bindingEq with rfl
      have balanceSpanEq := span_eq balanceStart balanceStop
      have anchorSpanEq := span_eq anchorStart anchorStop
      subst balanceSpan
      subst anchorSpan
      have afterAnchorValid : afterAnchor.Valid := by
        rcases anchorWire with ⟨raw, wire, valueEq⟩
        exact wire.1.nextValid
      have afterSpendProofsValid :=
        (stepsAdvance (fixedMinimum proofBytes) afterAnchorValid spendProofsSteps).nextValid
          afterAnchorValid
      have afterSpendAuthSigsValid :=
        (stepsAdvance (fixedMinimum spendAuthSigBytes) afterSpendProofsValid spendAuthSigsSteps).nextValid
          afterSpendProofsValid
      have afterOutputProofsValid :=
        (stepsAdvance (fixedMinimum proofBytes) afterSpendAuthSigsValid outputProofsSteps).nextValid
          afterSpendAuthSigsValid
      have spendProofsSteps' : Steps (BytesSpec proofBytes) (spends.length + 1)
          afterAnchor spendProofs afterSpendProofs := by
        simpa only [List.length_cons, Nat.succ_eq_add_one] using spendProofsSteps
      have spendAuthSigsSteps' : Steps (BytesSpec spendAuthSigBytes) (spends.length + 1)
          afterSpendProofs spendAuthSigs afterSpendAuthSigs := by
        simpa only [List.length_cons, Nat.succ_eq_add_one] using spendAuthSigsSteps
      have spendBound' : spends.length + 1 ≤ maxSpends := by
        simpa only [List.length_cons, Nat.succ_eq_add_one] using spendsBound
      have spendProofsDecoded := readCountedBody_complete proofBytes maxSpends (spends.length + 1)
        (readFixed proofBytes) (fun _ error => error) id _ (fixed_iff proofBytes) (by decide)
        (fixedMinimum proofBytes) afterAnchorValid spendProofsSteps' spendBound'
      have spendAuthSigsDecoded := readCountedBody_complete spendAuthSigBytes maxSpends (spends.length + 1)
        (readFixed spendAuthSigBytes) (fun _ error => error) id _ (fixed_iff spendAuthSigBytes)
        (by decide) (fixedMinimum spendAuthSigBytes) afterSpendProofsValid spendAuthSigsSteps' spendBound'
      have outputProofsDecoded := readCountedBody_complete proofBytes maxOutputs outputViews.length
        (readFixed proofBytes) (fun _ error => error) id _ (fixed_iff proofBytes) (by decide)
        (fixedMinimum proofBytes) afterSpendAuthSigsValid outputProofsSteps outputsBound
      have bindingDecoded := (fixed_iff bindingSigBytes _ _ _).mpr bindingWire
      simp [read, spendsDecoded, outputsDecoded, (readI64_iff _ _ _).mpr balanceWire,
        (readHash32_iff _ _ _).mpr anchorWire, spendProofsDecoded, spendAuthSigsDecoded,
        outputProofsDecoded, bindingDecoded]

end Zcash.Pools.Sapling.WireV5
