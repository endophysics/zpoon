module

public import Zcash.Transaction.Transparent.Wire.Proofs
public import Zcash.Encoding.Fields.CompositionProofs
public import Zcash.Transaction.EffectiveV2.LayoutProofs
public import Zcash.Transaction.V3.LayoutProofs
public import Zcash.Transaction.V4.LayoutProofs
public import Zcash.Transaction.V6.Proofs
public import Zcash.Block.Supported.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.Sigops

open Zcash.Encoding.Fields
open Zcash.Transaction.Transparent.Wire

def inputBytes (inputs : List InputView) : Nat :=
  (inputs.map (fun input => input.scriptSig.length)).sum

def outputBytes (outputs : List OutputView) : Nat :=
  (outputs.map (fun output => output.scriptPubKey.length)).sum

private theorem input_footprints (inputs : List InputView) :
    inputBytes inputs ≤ (inputs.map InputView.wireLength).sum := by
  induction inputs with
  | nil => simp [inputBytes]
  | cons input rest ih =>
    simp only [inputBytes, List.map_cons, List.sum_cons] at ih ⊢
    simp only [InputView.wireLength]
    omega

private theorem output_footprints (outputs : List OutputView) :
    outputBytes outputs ≤ (outputs.map OutputView.wireLength).sum := by
  induction outputs with
  | nil => simp [outputBytes]
  | cons output rest ih =>
    simp only [outputBytes, List.map_cons, List.sum_cons] at ih ⊢
    simp only [OutputView.wireLength]
    omega

/-- The two serialized vectors occur consecutively; every script's physical
length is charged once inside its containing input or output record. -/
theorem transparent_vectors_bound {first middle last : Cursor}
    {inputs : List InputView} {outputs : List OutputView}
    (ins : CountedSpec InputWireSpec first inputs middle)
    (outs : CountedSpec OutputWireSpec middle outputs last) :
    inputBytes inputs + outputBytes outputs ≤ last.position - first.position := by
  have i := ins.position_eq_width InputView.wireLength InputWireSpec.position_eq_wireLength
  have o := outs.position_eq_width OutputView.wireLength OutputWireSpec.position_eq_wireLength
  have bi := input_footprints inputs
  have bo := output_footprints outputs
  omega

private theorem v1_bound {c n : Cursor} {view : Zcash.Transaction.V1.View}
    (wire : Zcash.Transaction.V1.ViewWireSpec c view n) :
    inputBytes view.inputs + outputBytes view.outputs ≤ view.span.length := by
  obtain ⟨_, start, stop, _, _, _, version, _, ins, outs, lock⟩ := wire
  have v := version.1.1.advances.position_le
  obtain ⟨_, lockLE, _⟩ := lock
  have l := lockLE.1.advances.position_le
  have h := transparent_vectors_bound ins outs
  simp only [Span.length, start, stop]
  omega

private theorem modern_front_bound {c n : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.FrontWireSpec c view n) :
    inputBytes view.inputs + outputBytes view.outputs ≤ view.span.length := by
  obtain ⟨_, start, stop, _, envelope, _, _, _, _, _, _, branch, lock, expiry,
    ins, outs, sapling, orchard⟩ := wire
  have e := envelope.advances.position_le
  obtain ⟨_, branchLE, _⟩ := branch
  obtain ⟨_, lockLE, _⟩ := lock
  obtain ⟨_, expiryLE, _⟩ := expiry
  have b := branchLE.1.advances.position_le
  have l := lockLE.1.advances.position_le
  have x := expiryLE.1.advances.position_le
  have s := sapling.advances.position_le
  have o := orchard.advances.position_le
  have h := transparent_vectors_bound ins outs
  simp only [Span.length, start, stop]
  omega

/-- All supported transaction grammars serialize the two vectors in order,
inside the transaction extent. -/
theorem transaction_fields_bound {c n : Cursor} {view : Zcash.Transaction.Supported.View}
    (wire : Zcash.Transaction.Supported.ViewWireSpec c view n) :
    inputBytes view.inputs + outputBytes view.outputs ≤ view.span.length := by
  cases view with
  | legacy body =>
    cases body with
    | v1 body => exact v1_bound wire
    | effectiveV2 body =>
      have h := Zcash.Transaction.EffectiveV2.ViewWireSpec.wire_length wire
      have i := input_footprints body.inputs
      have o := output_footprints body.outputs
      change inputBytes body.inputs + outputBytes body.outputs ≤ body.span.length
      omega
  | v3 body =>
    have h := Zcash.Transaction.V3.ViewWireSpec.wire_length wire
    have i := input_footprints body.inputs
    have o := output_footprints body.outputs
    change inputBytes body.inputs + outputBytes body.outputs ≤ body.span.length
    omega
  | v4 body =>
    have h := Zcash.Transaction.V4.ViewWireSpec.wire_length wire
    have i := input_footprints body.inputs
    have o := output_footprints body.outputs
    change inputBytes body.inputs + outputBytes body.outputs ≤ body.span.length
    omega
  | v5 body =>
    have front : Zcash.Transaction.V5.FrontWireSpec c body n := by
      obtain ⟨a, b, d, x, e, _, rest⟩ := wire
      exact ⟨a, b, d, x, e, rest⟩
    exact modern_front_bound front
  | v6 body =>
    obtain ⟨middle, front, iron⟩ := Zcash.Transaction.V6.ViewWireSpec.pool_source wire
    have h := modern_front_bound front
    have later := iron.advances.position_le
    have stop := Zcash.Transaction.V6.ViewWireSpec.stop_eq wire
    have commonStop := front.stop_eq
    change inputBytes body.common.inputs + outputBytes body.common.outputs ≤
      body.stop - body.common.span.start
    simp only [Span.length, commonStop] at h
    omega

def blockInputBytes (views : List Zcash.Transaction.Supported.View) : Nat :=
  (views.map (fun view => inputBytes view.inputs)).sum

def blockOutputBytes (views : List Zcash.Transaction.Supported.View) : Nat :=
  (views.map (fun view => outputBytes view.outputs)).sum

private theorem transaction_steps_bound {count : Nat} {first last : Cursor}
    {views : List Zcash.Transaction.Supported.View}
    (steps : Steps Zcash.Transaction.Supported.ViewWireSpec count first views last) :
    first.position + (blockInputBytes views + blockOutputBytes views) ≤ last.position := by
  induction steps with
  | nil => simp [blockInputBytes, blockOutputBytes]
  | cons wire tail ih =>
    have h := transaction_fields_bound wire
    have start := wire.start_eq
    have stop := wire.stop_eq
    have forward := (Zcash.Transaction.Supported.elementMinimum wire).position_le
    simp only [Span.length, start, stop] at h
    simp only [blockInputBytes, blockOutputBytes, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Exact block framing orders the transaction occurrences and their
transparent vectors; repeated byte-identical scripts remain separate fields. -/
theorem block_fields_bound {raw : ByteArray} {view : Zcash.Block.Supported.View}
    (wire : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ view
      ⟨raw, raw.size, raw.size⟩) :
    blockInputBytes view.transactions + blockOutputBytes view.transactions ≤ raw.size := by
  obtain ⟨_, _, _, _, header, count, _⟩ := wire
  obtain ⟨_, _, compact, _, steps⟩ := count
  have h := transaction_steps_bound steps
  have a := header.advances.position_le
  have b := compact.consumes.advances.position_le
  simp only at h a b
  omega

end Zcash.Validation.Historical.Sigops
