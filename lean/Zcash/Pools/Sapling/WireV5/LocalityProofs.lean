module

public import Zcash.Pools.Sapling.WireV5.ExtentProofs

@[expose] public section

namespace Zcash.Pools.Sapling.WireV5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

private theorem hashAdvance {cursor next : Cursor} {hash : Hash32}
    (source : Hash32WireSpec cursor hash next) : cursor.AdvancesAtLeast next 32 := by
  obtain ⟨_, field, _⟩ := source
  exact field.1.advances

theorem Spend.ViewWireSpec.replace_source {cursor next replacement : Cursor} {view : Spend.View}
    (source : Spend.ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    Spend.ViewWireSpec replacement view { replacement with position := next.position } := by
  obtain ⟨first, last, _, _, cv, nullifier, rk⟩ := source
  have n := (hashAdvance nullifier).position_le
  have r := (hashAdvance rk).position_le
  obtain ⟨cf, rest⟩ := frame.split (hashAdvance cv) (Nat.le_trans n r)
  obtain ⟨nf, rf⟩ := rest.split (hashAdvance nullifier) r
  exact ⟨first.trans frame.start_eq.symm, last, _, _,
    cv.replace_source cf, nullifier.replace_source nf, rk.replace_source rf⟩

theorem Output.ViewWireSpec.replace_source {cursor next replacement : Cursor} {view : Output.View}
    (source : Output.ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    Output.ViewWireSpec replacement view { replacement with position := next.position } := by
  obtain ⟨first, last, _, _, _, _, cv, cmu, ephemeral, encrypted, outgoing⟩ := source
  have out := outgoing.1.advances.position_le
  have enc := Nat.le_trans encrypted.1.advances.position_le out
  have eph := Nat.le_trans (hashAdvance ephemeral).position_le enc
  have com := Nat.le_trans (hashAdvance cmu).position_le eph
  obtain ⟨cvf, rest⟩ := frame.split (hashAdvance cv) com
  obtain ⟨cmuf, rest⟩ := rest.split (hashAdvance cmu) eph
  obtain ⟨ephf, rest⟩ := rest.split (hashAdvance ephemeral) enc
  obtain ⟨encf, outf⟩ := rest.split encrypted.1.advances out
  exact ⟨first.trans frame.start_eq.symm, last, _, _, _, _,
    cv.replace_source cvf, cmu.replace_source cmuf, ephemeral.replace_source ephf,
    encrypted.replace_source encf, outgoing.replace_source outf⟩

private theorem opaqueMinimum (width : Nat) : ElementMinimum width (BytesSpec width) :=
  fun source => source.1.advances

private theorem opaqueAdvance {width count : Nat} {cursor next : Cursor} {spans : List Span}
    (steps : Steps (BytesSpec width) count cursor spans next) (valid : cursor.Valid) :
    cursor.AdvancesAtLeast next 0 := by
  obtain ⟨bytes, limit, order⟩ := steps_preserve_view (opaqueMinimum width) steps
  have fit := steps_endpoint_within (opaqueMinimum width) steps valid
  exact ⟨valid, bytes, limit, by simpa only [Nat.add_zero] using order, fit⟩

private theorem AuthorizationWireSpec.replace_source {spends outputs : Nat}
    {cursor next replacement : Cursor} {view : View}
    (source : AuthorizationWireSpec spends outputs cursor view next)
    (valid : cursor.Valid) (frame : cursor.Replacement next replacement) :
    AuthorizationWireSpec spends outputs replacement view { replacement with position := next.position } := by
  obtain ⟨_, _, _, proofCount, proofs, sigCount, sigs, outCount, outProofs, bindingSpan, present, binding⟩ := source
  have ps := opaqueAdvance proofs valid
  have ss := opaqueAdvance sigs (ps.nextValid valid)
  have os := opaqueAdvance outProofs (ss.nextValid (ps.nextValid valid))
  have endOrder := binding.1.advances.position_le
  obtain ⟨pf, rest⟩ := frame.split ps (Nat.le_trans ss.position_le (Nat.le_trans os.position_le endOrder))
  obtain ⟨sf, rest⟩ := rest.split ss (Nat.le_trans os.position_le endOrder)
  obtain ⟨oframe, bf⟩ := rest.split os endOrder
  exact ⟨_, _, _, proofCount,
    proofs.replace_source (opaqueMinimum _) BytesSpec.replace_source pf, sigCount,
    sigs.replace_source (opaqueMinimum _) BytesSpec.replace_source sf, outCount,
    outProofs.replace_source (opaqueMinimum _) BytesSpec.replace_source oframe,
    bindingSpan, present, binding.replace_source bf⟩

private theorem ActiveTailWireSpec.replace_source {cursor next replacement : Cursor} {view : View}
    (source : ActiveTailWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ActiveTailWireSpec replacement view { replacement with position := next.position } := by
  obtain ⟨balance, span, afterBalance, present, balanceWire, spanStart, spanStop, shape⟩ := source
  have bf : cursor.Consumes afterBalance 8 := balanceWire.1
  by_cases empty : view.spends = []
  · rw [ite_eq_left empty] at shape
    obtain ⟨noAnchor, auth⟩ := shape
    obtain ⟨balanceFrame, rest⟩ := frame.split bf.advances (auth.consumes bf.nextValid).advances.position_le
    refine ⟨balance, span, _, present, balanceWire.replace_source balanceFrame,
      spanStart.trans frame.start_eq.symm, spanStop, ?_⟩
    rw [ite_eq_left empty]
    exact ⟨noAnchor, auth.replace_source bf.nextValid rest⟩
  · rw [ite_eq_right empty] at shape
    obtain ⟨anchor, anchorSpan, afterAnchor, presentAnchor, anchorWire, anchorStart, anchorStop, auth⟩ := shape
    have af : afterBalance.Consumes afterAnchor 32 := by
      obtain ⟨_, field, _⟩ := anchorWire
      exact field.1
    have last := (auth.consumes af.nextValid).advances.position_le
    obtain ⟨balanceFrame, rest⟩ := frame.split bf.advances (Nat.le_trans af.advances.position_le last)
    obtain ⟨anchorFrame, tailFrame⟩ := rest.split af.advances last
    refine ⟨balance, span, _, present, balanceWire.replace_source balanceFrame,
      spanStart.trans frame.start_eq.symm, spanStop, ?_⟩
    rw [ite_eq_right empty]
    exact ⟨anchor, anchorSpan, _, presentAnchor, anchorWire.replace_source anchorFrame,
      anchorStart, anchorStop, auth.replace_source af.nextValid tailFrame⟩

/-- Preserve the original effect and authorization coordinates under agreement
on only this exact Sapling region, including its canonical count bytes. -/
theorem ViewWireSpec.replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement view { replacement with position := next.position } := by
  obtain ⟨start, stop, afterSpends, afterOutputs, spends, outputs, tails⟩ := source
  have spend := spends.advances Spend.elementMinimum
  have output := outputs.advances Output.elementMinimum
  have last : afterOutputs.position ≤ next.position := by
    cases hs : view.spends with
    | nil =>
      cases ho : view.outputs with
      | nil =>
        simp only [hs, ho] at tails
        exact Nat.le_of_eq (congrArg Cursor.position tails.2.2.2.2.2.2.symm)
      | cons =>
        simp only [hs, ho] at tails
        exact tails.consumes.advances.position_le
    | cons =>
      simp only [hs] at tails
      exact tails.consumes.advances.position_le
  obtain ⟨sf, rest⟩ := frame.split spend (Nat.le_trans output.position_le last)
  obtain ⟨oframe, tf⟩ := rest.split output last
  refine ⟨start.trans frame.start_eq.symm, stop, _, _,
    spends.replace_source Spend.elementMinimum Spend.ViewWireSpec.replace_source sf,
    outputs.replace_source Output.elementMinimum Output.ViewWireSpec.replace_source oframe, ?_⟩
  cases hs : view.spends with
  | nil =>
    cases ho : view.outputs with
    | nil =>
      simp only [hs, ho] at tails ⊢
      obtain ⟨b, a, p, s, o, bs, finish⟩ := tails
      exact ⟨b, a, p, s, o, bs, by rw [finish]⟩
    | cons =>
      simp only [hs, ho] at tails ⊢
      exact tails.replace_source tf
  | cons =>
    simp only [hs] at tails ⊢
    exact tails.replace_source tf

end Zcash.Pools.Sapling.WireV5
