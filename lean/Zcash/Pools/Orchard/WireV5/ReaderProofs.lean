module

public import Zcash.Pools.Orchard.WireV5.Proofs

@[expose] public section

namespace Zcash.Pools.Orchard.WireV5

open Zcash.Encoding.Fields Zcash.Encoding.Words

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

namespace Tail

private theorem sig_iff (cursor : Cursor) (sig : Span) (next : Cursor) :
    readActionSig cursor = .ok (sig, next) ↔ BytesSpec actionSigBytes cursor sig next :=
  readBytes_iff _ _ _ _

/-- The guarded tail reads the physically declared proof length and the action-count signatures. -/
theorem read_iff (actionBudget proofBudget actionCount : Nat) (cursor : Cursor) (view : View)
    (next : Cursor) (adequate : actionCount ≤ actionBudget) :
    read actionBudget proofBudget actionCount cursor = .ok (view, next) ↔
      ViewWireSpec actionCount cursor view next ∧ view.proof.length ≤ proofBudget := by
  constructor
  · intro parsed
    simp only [read, bind_success, Prod.exists] at parsed
    obtain ⟨rawFlags, af, rf, valueBalance, ab, rb, root, aa, ra, length, al, rl, proof, ap, rp, rest⟩ := parsed
    by_cases allowed : length ≤ proofBudget
    · simp only [allowed, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
        bind_success, Prod.exists, pure_success, Prod.mk.injEq] at rest
      obtain ⟨sigs, asig, rs, binding, _, rbinding, rfl, rfl⟩ := rest
      have physical := (readBytes_iff _ _ _ _).mp rp
      have size := bytesSpec_length physical
      have signatures := (readCountedBody_sound actionSigBytes actionBudget actionCount
        readActionSig (fun _ error => error) id _ sig_iff rs).1
      refine ⟨⟨rfl, rfl, af, ab, aa, al, ap, asig,
        ⟨rawFlags, (readLE_iff _ _ _ _).mp rf, rfl⟩, rfl, rfl,
        (readI64_iff _ _ _).mp rb, rfl, rfl, (readHash32_iff _ _ _).mp ra, rfl, rfl,
        ?_, rfl, rfl, ?_, signatures, (readBytes_iff _ _ _ _).mp rbinding⟩, ?_⟩
      · simpa only [size] using (readCompactSize64_iff _ _ _).mp rl
      · simpa only [size] using physical
      · simpa only [size] using allowed
    · simp [allowed, throw, throwThe, MonadExceptOf.throw] at rest
  · rintro ⟨⟨start, stop, af, ab, aa, al, ap, asig, flags, flagStart, flagStop, balance,
      balanceStart, balanceStop, anchor, anchorStart, anchorStop, length, lengthStart, lengthStop,
      proof, sigs, binding⟩, allowed⟩
    obtain ⟨rawFlags, flagWire, flagEq⟩ := flags
    have flagSpan := span_eq flagStart flagStop
    have balanceSpan := span_eq balanceStart balanceStop
    have anchorSpan := span_eq anchorStart anchorStop
    have lengthSpan := span_eq lengthStart lengthStop
    have viewSpan := span_eq start stop
    have signatures := readCountedBody_complete actionSigBytes actionBudget actionCount
      readActionSig (fun _ error => error) id _ sig_iff (by decide) actionSigMinimum
      proof.1.nextValid sigs adequate
    simp [read, (readLE_iff _ _ _ _).mpr flagWire, (readI64_iff _ _ _).mpr balance,
      (readHash32_iff _ _ _).mpr anchor, (readCompactSize64_iff _ _ _).mpr length, allowed,
      (readBytes_iff _ _ _ _).mpr proof, signatures, (readBytes_iff _ _ _ _).mpr binding]
    cases view
    simp_all

end Tail

/-- Whole-region refinement. The decoded canonical action count determines whether a tail is present. -/
theorem read_iff (actionBudget proofBudget : Nat) (cursor : Cursor) (view : View) (next : Cursor) :
    read actionBudget proofBudget cursor = .ok (view, next) ↔
      ViewWireSpec cursor view next ∧ view.actions.length ≤ actionBudget ∧ view.proofLength ≤ proofBudget := by
  constructor
  · intro parsed
    simp only [read, bind_success, Prod.exists] at parsed
    obtain ⟨actions, afterActions, decoded, tailRead⟩ := parsed
    obtain ⟨source, countBound⟩ := readCounted_sound Action.wireBytes actionBudget Action.read _
      Action.read_iff cursor actions afterActions decoded
    cases actions with
    | nil =>
      simp only [pure_success, Prod.mk.injEq] at tailRead
      obtain ⟨rfl, rfl⟩ := tailRead
      exact ⟨⟨rfl, rfl, _, source, rfl⟩, countBound, Nat.zero_le _⟩
    | cons action rest =>
      simp only [bind_success, Prod.exists, pure_success, Prod.mk.injEq] at tailRead
      obtain ⟨tail, _, found, rfl, rfl⟩ := tailRead
      obtain ⟨tailWire, proofBound⟩ := (Tail.read_iff _ _ _ _ _ _ countBound).mp found
      exact ⟨⟨rfl, rfl, _, source, tailWire⟩, countBound, proofBound⟩
  · rintro ⟨⟨start, stop, afterActions, actions, tail⟩, countBound, proofBound⟩
    have decoded := (readCounted_iff Action.wireBytes _ _ _ Action.read_iff (by decide)
      Action.elementMinimum _ _ _ countBound).mpr actions
    have sourceSpan := span_eq start stop
    rcases view with ⟨region, items, tailOption⟩
    change region = _ at sourceSpan
    subst region
    cases items with
    | nil =>
      cases tailOption with
      | none =>
        change afterActions = next at tail
        subst next
        simp [read, decoded]
      | some present => simp at tail
    | cons action rest =>
      cases tailOption with
      | none => simp at tail
      | some present =>
        have readTail := (Tail.read_iff _ _ _ _ _ _ countBound).2 ⟨tail, proofBound⟩
        change Tail.read actionBudget proofBudget (rest.length + 1) afterActions =
          .ok (present, next) at readTail
        simp [read, decoded, readTail]

end Zcash.Pools.Orchard.WireV5
