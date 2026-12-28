module

public import Zcash.Pools.Sapling.WireV5.Proofs

@[expose] public section

namespace Zcash.Pools.Sapling.WireV5

open Zcash.Encoding.Fields Zcash.Encoding.Words

private theorem fixedSteps {α : Type} {element : Cursor → α → Cursor → Prop} {width count : Nat}
    {cursor next : Cursor} {values : List α}
    (fixed : ∀ {start val stop}, element start val stop → start.Consumes stop width)
    (steps : Steps element count cursor values next) (valid : cursor.Valid) :
    cursor.Consumes next (count * width) := by
  induction steps with
  | nil => exact ⟨valid, by simp [Cursor.advance], valid.1⟩
  | @cons count start after stop val vals first rest ih =>
    have field := fixed first
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (count * width) width]
    exact field.trans (ih field.nextValid)

private theorem fixedCounted {α : Type} {element : Cursor → α → Cursor → Prop} {width : Nat}
    {cursor next : Cursor} {values : List α}
    (fixed : ∀ {start val stop}, element start val stop → start.Consumes stop width)
    (counted : CountedSpec element cursor values next) :
    cursor.Consumes next (compactSizeWidth values.length + values.length * width) := by
  obtain ⟨count, _, prefixWire, eq, steps⟩ := counted
  rw [eq]
  exact prefixWire.consumes.trans (fixedSteps fixed steps prefixWire.consumes.nextValid)

private theorem opaqueSteps {width count : Nat} {cursor next : Cursor} {spans : List Span}
    (steps : Steps (BytesSpec width) count cursor spans next) (valid : cursor.Valid) :
    cursor.Consumes next (count * width) :=
  fixedSteps (fun field => field.1) steps valid

/-- The three vectors have no count bytes of their own; the binding signature is last. -/
theorem AuthorizationWireSpec.consumes {spends outputs : Nat} {cursor next : Cursor} {view : View}
    (wire : AuthorizationWireSpec spends outputs cursor view next) (valid : cursor.Valid) :
    cursor.Consumes next
      (spends * proofBytes + spends * spendAuthSigBytes + outputs * proofBytes + bindingSigBytes) := by
  obtain ⟨_, _, _, _, spendProofs, _, spendSigs, _, outputProofs, _, _, binding⟩ := wire
  have p := opaqueSteps spendProofs valid
  have s := opaqueSteps spendSigs p.nextValid
  have o := opaqueSteps outputProofs s.nextValid
  exact ((p.trans s).trans o).trans binding.1

/-- The signed balance is present on every active bundle; only spends add an anchor. -/
theorem ActiveTailWireSpec.consumes {cursor next : Cursor} {view : View}
    (wire : ActiveTailWireSpec cursor view next) :
    cursor.Consumes next (8 + (if view.spends.length = 0 then 0 else 32) +
      (view.spends.length * proofBytes + view.spends.length * spendAuthSigBytes +
        view.outputs.length * proofBytes + bindingSigBytes)) := by
  obtain ⟨_, _, afterBalance, _, balance, _, _, rest⟩ := wire
  have balanceBytes : cursor.Consumes afterBalance 8 := balance.1
  by_cases empty : view.spends = []
  · rw [ite_eq_left empty] at rest
    rw [ite_eq_left (by simp [empty]), Nat.add_zero]
    have tailBytes := AuthorizationWireSpec.consumes rest.2 balanceBytes.nextValid
    exact balanceBytes.trans tailBytes
  · rw [ite_eq_right empty] at rest
    rw [ite_eq_right (fun length => empty (List.length_eq_zero_iff.mp length))]
    obtain ⟨_, _, _, _, ⟨_, anchor, _⟩, _, _, authorization⟩ := rest
    exact (balanceBytes.trans anchor.1).trans (AuthorizationWireSpec.consumes authorization anchor.1.nextValid)

private theorem finish_active {cursor after next : Cursor} {view : View}
    (effects : cursor.Consumes after (compactSizeWidth view.spends.length + view.spends.length * Spend.wireBytes +
      (compactSizeWidth view.outputs.length + view.outputs.length * Output.wireBytes)))
    (tail : ActiveTailWireSpec after view next) (active : view.spends.length + view.outputs.length ≠ 0) :
    cursor.Consumes next (encodedSize view.spends.length view.outputs.length) := by
  have total := effects.trans tail.consumes
  let s := view.spends.length
  let o := view.outputs.length
  have sizeEq : compactSizeWidth s + s * 96 + (compactSizeWidth o + o * 756) +
      (8 + (if s = 0 then 0 else 32) + (s * 192 + s * 64 + o * 192 + 64)) = encodedSize s o := by
    unfold encodedSize
    rw [ite_eq_right active]
    omega
  rw [← sizeEq]
  exact total

/-- Independently derive both canonical count widths, all fixed-width records,
conditional balance and anchor, and the final binding signature. -/
theorem ViewWireSpec.consumes {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    cursor.Consumes next (encodedSize view.spends.length view.outputs.length) := by
  obtain ⟨_, _, _, afterOutputs, spendSource, outputSource, tail⟩ := wire
  have effects := (fixedCounted Spend.ViewWireSpec.consumes spendSource).trans
    (fixedCounted Output.ViewWireSpec.consumes outputSource)
  rcases view with ⟨span, spends, outputs, balance, anchor, spendProofs, spendAuthSigs, outputProofs, binding⟩
  cases spends with
  | nil =>
    cases outputs with
    | nil =>
      have endEq : next = afterOutputs := tail.2.2.2.2.2.2
      subst next
      simpa only [encodedSize, List.length_nil, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, ite_true] using effects
    | cons output outputs => exact finish_active effects tail (by simp)
  | cons spend spends => exact finish_active effects tail (by simp)

/-- In particular, even an empty Sapling region contains two original count bytes. -/
theorem ViewWireSpec.advances {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : cursor.AdvancesAtLeast next 2 := by
  have consumed := wire.consumes
  have stop := consumed.position_eq
  have spends := compactSizeWidth_positive view.spends.length
  have outputs := compactSizeWidth_positive view.outputs.length
  unfold encodedSize at stop
  have step := consumed.advances
  exact ⟨step.1, step.2.1, step.2.2.1, by omega, step.2.2.2.2⟩

theorem ViewWireSpec.wire_length {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    view.span.length = encodedSize view.spends.length view.outputs.length := by
  have stop := wire.consumes.position_eq
  unfold Span.length
  rw [wire.1, wire.2.1, stop]
  omega

end Zcash.Pools.Sapling.WireV5
