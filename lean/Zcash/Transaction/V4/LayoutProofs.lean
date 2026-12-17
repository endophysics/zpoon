module

public import Zcash.Transaction.V4.Proofs

@[expose] public section

namespace Zcash.Transaction.V4

open Zcash.Encoding.Fields
open Zcash.Encoding.Words (UInt32WireSpec)
open Zcash.Pools
open Zcash.Transaction.JoinSplitAuthorization

private theorem sum_fixed {α : Type} (items : List α) (width : Nat) :
    (items.map (fun _ => width)).sum = width * items.length := by
  induction items with
  | nil => simp
  | cons _ rest ih => simp [ih, Nat.mul_succ, Nat.add_comm]

/-- The selected V4 grammar has exactly the canonical count widths, the complete
fixed and variable records, and two independent conditional tails. -/
theorem ViewWireSpec.wire_length {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    view.span.length = 24 + compactSizeWidth view.inputs.length + compactSizeWidth view.outputs.length +
      compactSizeWidth view.spends.length + compactSizeWidth view.saplingOutputs.length +
      compactSizeWidth view.joinSplits.length + (view.inputs.map Transparent.Wire.InputView.wireLength).sum +
      (view.outputs.map Transparent.Wire.OutputView.wireLength).sum + 384 * view.spends.length +
      948 * view.saplingOutputs.length + 1698 * view.joinSplits.length +
      (if 0 < view.joinSplits.length then 96 else 0) +
      (if 0 < view.spends.length + view.saplingOutputs.length then 64 else 0) := by
  obtain ⟨_, start, stop, _, envelope, selected, body⟩ := wire
  obtain ⟨_, _, _, _, _, _, _, _, _, inputs, outputs, lock, _, expiry, _, balance,
    spends, saplingOutputs, joins, auth, binding⟩ := body
  obtain ⟨_, lockWord, _⟩ := lock
  obtain ⟨_, expiryWord, _⟩ := expiry
  have en := envelope.consumes.position_eq
  simp only [selected.1, ite_true] at en
  have i := inputs.position_eq_width _ Transparent.Wire.InputWireSpec.position_eq_wireLength
  have o := outputs.position_eq_width _ Transparent.Wire.OutputWireSpec.position_eq_wireLength
  have l := lockWord.1.position_eq
  have e := expiryWord.1.position_eq
  have v := balance.1.position_eq
  have s := spends.position_eq_width (fun _ => 384) (fun entry =>
    (Sapling.WireV4.Spend.ViewWireSpec.consumes entry).position_eq)
  have so := saplingOutputs.position_eq_width (fun _ => 948) (fun entry =>
    (Sapling.WireV4.Output.ViewWireSpec.consumes entry).position_eq)
  have j := joins.position_eq_width (fun _ => 1698) (fun entry =>
    (Sprout.Groth16Wire.ViewWireSpec.consumes entry).position_eq)
  rw [sum_fixed] at s so j
  have a := auth.position_eq
  have jWidth : (if view.joinSplits.isEmpty then 0 else 96) =
      (if 0 < view.joinSplits.length then 96 else 0) := by cases view.joinSplits <;> simp
  rw [jWidth] at a
  have b := binding.position_eq
  simp only [decide_eq_true_eq, ← Nat.pos_iff_ne_zero] at b
  unfold Span.length
  rw [start, stop]
  omega

/-- The first six empty-transparent shapes, with each fixed record occurring
at most once. The result uses the actual counts, not prescribed offsets. -/
theorem ViewWireSpec.small_shape_lengths {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) (inputs : view.inputs = []) (outputs : view.outputs = []) :
    let S := view.spends.length
    let O := view.saplingOutputs.length
    let J := view.joinSplits.length
    (S = 0 → O = 0 → J = 0 → view.span.length = 29) ∧
    (S = 1 → O = 0 → J = 0 → view.span.length = 477) ∧
    (S = 0 → O = 1 → J = 0 → view.span.length = 1041) ∧
    (S = 1 → O = 1 → J = 0 → view.span.length = 1425) ∧
    (S = 0 → O = 0 → J = 1 → view.span.length = 1823) ∧
    (S = 1 → O = 1 → J = 1 → view.span.length = 3219) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro s o j <;>
    simp [wire.wire_length, inputs, outputs, s, o, j, compactSizeWidth]

/-- The independent grammar identifies the actual signed source word and the
preceding expiry and group fields, including all three original intervals. -/
theorem ViewWireSpec.scalar_footprints {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    ∃ afterVersion afterEnvelope afterLock afterExpiry afterBalance,
      VersionWord.WireSpec cursor view.version afterVersion ∧
      UInt32WireSpec afterVersion view.groupId afterEnvelope ∧
      UInt32WireSpec afterLock view.expiryHeight afterExpiry ∧
      I64Spec afterExpiry view.saplingBalance afterBalance ∧
      view.groupSpan = ⟨afterVersion.position, afterEnvelope.position⟩ ∧
      view.expirySpan = ⟨afterLock.position, afterExpiry.position⟩ ∧
      view.balanceSpan = ⟨afterExpiry.position, afterBalance.position⟩ ∧
      view.groupSpan.ValidFor cursor.bytes ∧ view.groupSpan.Within view.span ∧
      view.groupSpan.stop ≤ view.expirySpan.start ∧
      view.expirySpan.ValidFor cursor.bytes ∧ view.expirySpan.Within view.span ∧
      view.expirySpan.stop = view.balanceSpan.start ∧
      view.balanceSpan.ValidFor cursor.bytes ∧ view.balanceSpan.Within view.span := by
  have total := wire.advances
  obtain ⟨_, start, stop, afterEnvelope, envelope, selected, body⟩ := wire
  obtain ⟨_, _, afterVersion, version, group⟩ := envelope
  have g : UInt32WireSpec afterVersion view.groupId afterEnvelope := by
    simpa [Envelope.GroupWireSpec, selected.1] using group
  obtain ⟨afterInputs, afterOutputs, afterLock, afterExpiry, afterBalance, _, _, _, _,
    inputs, outputs, lock, expiryStart, expiry, balanceStart, balance, spends, saplingOutputs, joins,
    auth, binding⟩ := body
  obtain ⟨_, groupWord, _⟩ := g.raw_eq_toNat
  obtain ⟨_, expiryWord, _⟩ := expiry.raw_eq_toNat
  have groupSpan : view.groupSpan = ⟨afterVersion.position, afterEnvelope.position⟩ := by
    simp [View.groupSpan, start, groupWord.1.position_eq, version.1.1.position_eq]
  have expirySpan : view.expirySpan = ⟨afterLock.position, afterExpiry.position⟩ := by
    simp [View.expirySpan, expiryStart, expiryWord.1.position_eq]
  have balanceSpan : view.balanceSpan = ⟨afterExpiry.position, afterBalance.position⟩ := by
    simp [View.balanceSpan, balanceStart, balance.1.position_eq]
  have endFits : next.position ≤ cursor.bytes.size := Nat.le_trans total.2.2.2.2 total.1.2
  have pv : cursor.position ≤ afterVersion.position := version.1.1.advances.position_le
  have pg := groupWord.1.advances.position_le
  have pi := (inputs.advances Transparent.Wire.inputWireMinimum).position_le
  have po := (outputs.advances Transparent.Wire.outputWireMinimum).position_le
  obtain ⟨_, lockWord, _⟩ := lock
  have pl := lockWord.1.advances.position_le
  have pe := expiryWord.1.advances.position_le
  have pb := balance.1.advances.position_le
  have ps := (spends.advances Sapling.WireV4.Spend.elementMinimum).position_le
  have pso := (saplingOutputs.advances Sapling.WireV4.Output.elementMinimum).position_le
  have j := joins.advances Sprout.Groth16Wire.elementMinimum
  have pj := j.position_le
  have a := authorizationOption_advances (j.nextValid j.1) auth
  have pa := a.position_le
  have pt := (binding.advances (a.nextValid a.1)).position_le
  have encloses {first last : Nat} (fromStart : cursor.position ≤ first)
      (nonnegative : first ≤ last) (toEnd : last ≤ next.position) :
      (Span.mk first last).ValidFor cursor.bytes ∧ (Span.mk first last).Within view.span :=
    ⟨⟨nonnegative, Nat.le_trans toEnd endFits⟩,
      ⟨by simpa only [start] using fromStart, by simpa only [stop] using toEnd⟩⟩
  have groupToLock := Nat.le_trans pi (Nat.le_trans po pl)
  have balanceToEnd := Nat.le_trans ps (Nat.le_trans pso (Nat.le_trans pj (Nat.le_trans pa pt)))
  have expiryToEnd := Nat.le_trans pb balanceToEnd
  have lockFromStart := Nat.le_trans pv (Nat.le_trans pg groupToLock)
  have expiryFromStart := Nat.le_trans lockFromStart pe
  obtain ⟨groupValid, groupInside⟩ :=
    encloses pv pg (Nat.le_trans groupToLock (Nat.le_trans pe expiryToEnd))
  obtain ⟨expiryValid, expiryInside⟩ := encloses lockFromStart pe expiryToEnd
  obtain ⟨balanceValid, balanceInside⟩ := encloses expiryFromStart pb balanceToEnd
  refine ⟨afterVersion, afterEnvelope, afterLock, afterExpiry, afterBalance, version, g, expiry, balance,
    groupSpan, expirySpan, balanceSpan, ?_⟩
  rw [groupSpan, expirySpan, balanceSpan]
  exact ⟨groupValid, groupInside, groupToLock, expiryValid, expiryInside, rfl, balanceValid, balanceInside⟩

private theorem spansOfCounted {α : Type} {element : Cursor → α → Cursor → Prop}
    {before after : Cursor} {items : List α} {minimum : Nat} {outer : Span} {bytes : ByteArray}
    (counted : CountedSpec element before items after) (positive : ElementMinimum minimum element)
    (span : α → Span) (localBounds : ∀ {a b item}, element a item b →
       (span item).ValidFor a.bytes ∧ a.position ≤ (span item).start ∧ (span item).stop ≤ b.position)
    (backing : before.bytes = bytes) (start : outer.start ≤ before.position)
    (stop : after.position ≤ outer.stop) :
    ∀ item ∈ items, (span item).ValidFor bytes ∧ (span item).Within outer := by
  intro item member
  obtain ⟨_, _, entry, data, _, first, last⟩ := counted.member_range positive member
  obtain ⟨valid, begins, ends⟩ := localBounds entry
  exact ⟨(data.trans backing) ▸ valid,
    ⟨Nat.le_trans start (Nat.le_trans first begins), Nat.le_trans ends (Nat.le_trans last stop)⟩⟩

private theorem fixedRecordBounds {a b : Cursor} {span : Span} {width : Nat}
    (consumes : a.Consumes b width) (start : span.start = a.position) (stop : span.stop = b.position) :
    span.ValidFor a.bytes ∧ a.position ≤ span.start ∧ span.stop ≤ b.position := by
  rw [Span.ValidFor, start, stop]
  exact ⟨⟨consumes.advances.position_le, Nat.le_trans consumes.2.2 consumes.1.2⟩,
    Nat.le_refl _, Nat.le_refl _⟩

/-- Every counted record and script is bounded by the transaction's original
span; field-level fixed-record proofs refine these record spans. The two tails
are ordered, and any binding signature ends at the exact transaction endpoint. -/
theorem ViewWireSpec.footprints {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    view.span.ValidFor cursor.bytes ∧
    (∀ input ∈ view.inputs, input.scriptSig.ValidFor cursor.bytes ∧ input.scriptSig.Within view.span) ∧
    (∀ output ∈ view.outputs, output.scriptPubKey.ValidFor cursor.bytes ∧ output.scriptPubKey.Within view.span) ∧
    (∀ spend ∈ view.spends, spend.span.ValidFor cursor.bytes ∧ spend.span.Within view.span) ∧
    (∀ output ∈ view.saplingOutputs, output.span.ValidFor cursor.bytes ∧ output.span.Within view.span) ∧
    (∀ joinSplit ∈ view.joinSplits, joinSplit.span.ValidFor cursor.bytes ∧ joinSplit.span.Within view.span) ∧
    (∀ tail, view.authorization = some tail →
      tail.publicKey.ValidFor cursor.bytes ∧ tail.publicKey.Within view.span ∧
      tail.signature.ValidFor cursor.bytes ∧ tail.signature.Within view.span ∧ tail.publicKey.stop = tail.signature.start) ∧
    (∀ signature, view.bindingSig = some signature →
      signature.ValidFor cursor.bytes ∧ signature.Within view.span ∧ signature.stop = next.position ∧
        ∀ auth, view.authorization = some auth → auth.signature.stop = signature.start) := by
  have total := wire.advances
  obtain ⟨_, start, stop, afterEnvelope, envelope, _, body⟩ := wire
  obtain ⟨afterInputs, afterOutputs, afterLock, afterExpiry, afterBalance, afterSpends, afterSaplingOutputs,
    afterJoins, aa, inputs, outputs, lock, _, expiry, _, balance, spends, saplingOutputs, joins, auth, binding⟩ := body
  obtain ⟨_, lockWord, _⟩ := lock
  obtain ⟨_, expiryWord, _⟩ := expiry
  have j := joins.advances Sprout.Groth16Wire.elementMinimum
  have a := authorizationOption_advances (j.nextValid j.1) auth
  have endPosition := (binding.advances (a.nextValid a.1)).position_le
  have pe := envelope.advances.position_le
  have pi := (inputs.advances Transparent.Wire.inputWireMinimum).position_le
  have po := (outputs.advances Transparent.Wire.outputWireMinimum).position_le
  have pl := lockWord.1.advances.position_le
  have pex := expiryWord.1.advances.position_le
  have pb := balance.1.advances.position_le
  have ps := (spends.advances Sapling.WireV4.Spend.elementMinimum).position_le
  have pso := (saplingOutputs.advances Sapling.WireV4.Output.elementMinimum).position_le
  have pj := j.position_le
  have pa := a.position_le
  have eb := envelope.consumes.bytes_eq
  have ib := (inputs.advances Transparent.Wire.inputWireMinimum).2.1.trans eb
  have ob := (outputs.advances Transparent.Wire.outputWireMinimum).2.1.trans ib
  have bb := balance.1.bytes_eq.trans (expiryWord.1.bytes_eq.trans (lockWord.1.bytes_eq.trans ob))
  have sb := (spends.advances Sapling.WireV4.Spend.elementMinimum).2.1.trans bb
  have sob := (saplingOutputs.advances Sapling.WireV4.Output.elementMinimum).2.1.trans sb
  have jb := j.2.1.trans sob
  have ab := a.2.1.trans jb
  have endFits : next.position ≤ cursor.bytes.size := Nat.le_trans total.2.2.2.2 total.1.2
  refine ⟨⟨by omega, by simpa only [stop] using endFits⟩,
    spansOfCounted inputs Transparent.Wire.inputWireMinimum _ Transparent.Wire.inputWireSpec_script_bounds eb
      (by omega) (by omega),
    spansOfCounted outputs Transparent.Wire.outputWireMinimum _ Transparent.Wire.outputWireSpec_script_bounds ib
      (by omega) (by omega),
    spansOfCounted spends Sapling.WireV4.Spend.elementMinimum (·.span)
      (fun entry => fixedRecordBounds entry.consumes entry.1 entry.2.1) bb (by omega) (by omega),
    spansOfCounted saplingOutputs Sapling.WireV4.Output.elementMinimum (·.span)
      (fun entry => fixedRecordBounds entry.consumes entry.1 entry.2.1) sb (by omega) (by omega),
    spansOfCounted joins Sprout.Groth16Wire.elementMinimum (·.span)
      (fun entry => fixedRecordBounds entry.consumes entry.1 entry.2.1) sob (by omega) (by omega), ?_, ?_⟩
  · intro tail present
    have tailWire : AuthorizationWireSpec afterJoins tail aa := by
      cases js : view.joinSplits <;> simp [AuthorizationOptionWireSpec, js, present] at auth
      exact auth
    obtain ⟨_, key, signature⟩ := tailWire
    have validKey := bytesSpec_span_valid key
    have validSig := bytesSpec_span_valid signature
    have preceding := key.1.advances.position_le
    have through := signature.1.advances.position_le
    rw [jb] at validKey
    rw [key.1.bytes_eq, jb] at validSig
    refine ⟨validKey, ⟨?_, ?_⟩, validSig, ⟨?_, ?_⟩, key.2.2.trans signature.2.1.symm⟩
    all_goals simp only [key.2.1, key.2.2, signature.2.1, signature.2.2] <;> omega
  · intro tail present
    have tailWire : BytesSpec 64 aa tail next := by
      have required := binding.present_iff
      simp only [present, Option.isSome_some] at required
      simpa only [BindingWireSpec, present, ← required] using binding
    refine ⟨ab ▸ bytesSpec_span_valid tailWire, ⟨?_, ?_⟩, tailWire.2.2, ?_⟩
    · rw [tailWire.2.1]; omega
    · simp [tailWire.2.2, stop]
    · intro prior presentPrior
      have priorWire : AuthorizationWireSpec afterJoins prior aa := by
        cases js : view.joinSplits <;> simp [AuthorizationOptionWireSpec, js, presentPrior] at auth
        exact auth
      obtain ⟨_, _, signature⟩ := priorWire
      exact signature.2.2.trans tailWire.2.1.symm

end Zcash.Transaction.V4
