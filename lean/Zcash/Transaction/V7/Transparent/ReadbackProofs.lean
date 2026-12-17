module

public import Zcash.Transaction.V7.Transparent.FieldReadbackProofs
public import Zcash.Transaction.V7.Transparent.ReaderProofs

@[expose] public section

namespace Zcash.Transaction.V7.Transparent
open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types
open Zcash.Transaction.Transparent.Wire (appendOutput OutputView OutputWireSpec)

private theorem series_frame {α β : Type} (write : ByteArray → β → ByteArray)
    (materialize : ByteArray → α → β) (R : Cursor → α → Cursor → Prop) (ok : β → Prop)
    (law : AppendElementSpec write (write .empty))
    (one : ∀ out x frame, ok x → InFrame (write out x) frame →
      ∃ s, R (atOut frame out) s (atOut frame (write out x)) ∧ materialize frame s = x)
    (out : ByteArray) (xs : List β) (frame : ByteArray) (valid : ∀ x ∈ xs, ok x)
    (fr : InFrame (appendElements write out xs) frame) :
    ∃ ss, Steps R xs.length (atOut frame out) ss (atOut frame (appendElements write out xs)) ∧
      ss.map (materialize frame) = xs := by
  induction xs generalizing out with
  | nil => exact ⟨[], .nil _, rfl⟩
  | cons x xs ih =>
    obtain ⟨v, h, eq⟩ := one out x frame (valid _ (by simp))
      (fr.before (appendElements_prefix _ _ law (write out x) xs))
    obtain ⟨vs, t, et⟩ := ih (write out x) (fun y m => valid y (.tail _ m)) fr
    exact ⟨v :: vs, .cons h t, by simp [eq, et]⟩

private theorem compact_frame (out frame : ByteArray) (n : Nat)
    (bound : n ≤ maxCompactSize64) (fr : InFrame (appendCompactSize64 out n) frame) :
    CompactSize64Spec (atOut frame out) n (atOut frame (appendCompactSize64 out n)) := by
  obtain ⟨suffix, eq⟩ := fr
  have s := appendCompactSize64_spec_with_suffix out n suffix bound
  rw [eq] at s
  have sizeEq : (appendCompactSize64 out n).size + suffix.size = frame.size := by
    simpa [ByteArray.size_append] using congrArg ByteArray.size eq
  rw [sizeEq] at s
  simpa only [atOut, appendCompactSize64_size] using s

private theorem counted_frame {α β : Type} (write : ByteArray → β → ByteArray)
    (materialize : ByteArray → α → β) (R : Cursor → α → Cursor → Prop) (ok : β → Prop)
    (law : AppendElementSpec write (write .empty))
    (one : ∀ out x frame, ok x → InFrame (write out x) frame →
      ∃ s, R (atOut frame out) s (atOut frame (write out x)) ∧ materialize frame s = x)
    (out : ByteArray) (xs : List β) (frame : ByteArray) (valid : ∀ x ∈ xs, ok x)
    (bound : xs.length ≤ maxCompactSize64) (fr : InFrame (appendCounted out write xs) frame) :
    ∃ ss, CountedSpec R (atOut frame out) ss (atOut frame (appendCounted out write xs)) ∧
      ss.map (materialize frame) = xs := by
  let p := appendCompactSize64 out xs.length
  have fp : InFrame p frame := fr.before (appendElements_prefix _ _ law p xs)
  obtain ⟨ss, steps, eq⟩ := series_frame write materialize R ok law one p xs frame valid fr
  have lengthEq : ss.length = xs.length := by simpa using congrArg List.length eq
  exact ⟨ss, ⟨xs.length, atOut frame p, compact_frame out frame _ bound fp, lengthEq, steps⟩, eq⟩

private theorem output_frame (out : ByteArray) (x : LegacyOutput) (frame : ByteArray)
    (ok : x.WellFormed) (fr : InFrame (appendOutput out x) frame) :
    ∃ v, OutputWireSpec (atOut frame out) v (atOut frame (appendOutput out x)) ∧
      v.materialize frame = x := by
  obtain ⟨suffix, eq⟩ := fr
  have s := Zcash.Transaction.Transparent.Wire.appendOutput_value_spec_with_suffix out suffix x ok.1 ok.2
  rw [← Zcash.Transaction.Transparent.Wire.appendOutput_prefix out x] at s
  rw [eq] at s
  obtain ⟨v, spec, ve, se⟩ := s
  refine ⟨v, ?_, ?_⟩
  · have size : (appendOutput out x).size = out.size + (appendOutput .empty x).size := by
      rw [Zcash.Transaction.Transparent.Wire.appendOutput_prefix, ByteArray.size_append]
    simpa only [atOut, size] using spec
  · cases v; cases x; simp_all [OutputView.materialize]

private theorem effect_source (v : Value) (ok : v.WellFormed) :
    ∃ e, Exact EffectsSpec (Payloads.cursor (appendEffects .empty v)) e ∧
      e.inputs.map (·.data) = v.inputs ∧
      e.outputs.map (fun x => x.materialize (appendEffects .empty v)) = v.outputs ∧
      e.pqInputs.map (·.data) = v.pqInputs ∧ e.pqOutputs.map (·.data) = v.pqOutputs ∧
      e.lockTime = v.lockTime := by
  let p := appendCounted .empty appendInput v.inputs
  let q := appendCounted p appendOutput v.outputs
  let r := appendCounted q appendInput v.pqInputs
  let s := appendCounted r appendPQ v.pqOutputs
  let f := appendEffects .empty v
  have fs : InFrame s f := by
    cases h : v.lockTime with
    | none => exact ⟨.empty, by simp [f, appendEffects, appendLock, s, r, q, p, h]⟩
    | some t =>
      refine ⟨appendUInt32 .empty t, ?_⟩
      change s ++ appendUInt32 .empty t = appendLock s v.lockTime
      rw [h]
      exact (appendUInt32_prefix s t).symm
  have fr := fs.before (appendCounted_prefix _ _ appendPQ_prefix r v.pqOutputs)
  have fq := fr.before (appendCounted_prefix _ _ appendInput_prefix q v.pqInputs)
  have fp := fq.before (appendCounted_prefix _ _ Zcash.Transaction.Transparent.Wire.appendOutput_prefix p v.outputs)
  obtain ⟨ins, hi, ei⟩ := counted_frame appendInput (fun _ x => x.data) InputSpec (fun _ => True)
    appendInput_prefix (fun o x f _ h => input_frame o x f h) .empty v.inputs f (by simp) ok.1 fp
  obtain ⟨outs, ho, eo⟩ := counted_frame appendOutput OutputView.materialize OutputWireSpec Zcash.Transaction.Transparent.Wire.Output.WellFormed
    Zcash.Transaction.Transparent.Wire.appendOutput_prefix output_frame p v.outputs f ok.2.2.2.2.2.1 ok.2.1 fq
  obtain ⟨pins, hp, ep⟩ := counted_frame appendInput (fun _ x => x.data) InputSpec (fun _ => True)
    appendInput_prefix (fun o x f _ h => input_frame o x f h) q v.pqInputs f (by simp) ok.2.2.1 fr
  obtain ⟨pouts, hq, eq⟩ := counted_frame appendPQ (fun _ x => x.data) PQSpec (fun x => I64InRange x.value)
    appendPQ_prefix pq_frame r v.pqOutputs f ok.2.2.2.2.2.2.1 ok.2.2.2.1 fs
  have ni : ins.length = v.inputs.length := by simpa using congrArg List.length ei
  have np : pins.length = v.pqInputs.length := by simpa using congrArg List.length ep
  have lock : LockSpec (ins.length + pins.length) (atOut f s) v.lockTime (atOut f f) := by
    rw [ni, np]
    unfold LockSpec
    split
    next h =>
      have none := (ite_eq_left h ▸ ok.2.2.2.2.2.2.2).1
      refine ⟨none, ?_⟩
      simp [f, appendEffects, appendLock, s, r, q, p, none, atOut]
    next h =>
      have some := (ite_eq_right h ▸ ok.2.2.2.2.2.2.2).1
      cases hl : v.lockTime with
      | none => simp [hl] at some
      | some t =>
        refine ⟨t, rfl, ?_⟩
        have sf : InFrame (appendUInt32 s t) f := by
          refine ⟨.empty, ?_⟩
          simp [f, appendEffects, appendLock, s, r, q, p, hl]
        simpa [f, appendEffects, appendLock, s, r, q, p, hl, atOut] using uint32_frame s f t sf
  exact ⟨⟨ins,outs,pins,pouts,v.lockTime⟩, ⟨atOut f p, atOut f q, atOut f r, atOut f s, hi, ho, hp, hq, lock⟩, ei, eo, ep, eq, rfl⟩

private theorem auth_source (a : Auth ByteArray) (legacy pq : Nat) (ok : a.WellFormed legacy pq) :
    ∃ x, Exact (AuthSpec legacy pq) (Payloads.cursor (appendAuth .empty a)) x ∧
      x.materialize (appendAuth .empty a) = a := by
  let p := appendElements appendRecord .empty a.legacy
  let f := appendAuth .empty a
  have fp : InFrame p f := (InFrame.last f).before (appendElements_prefix _ _ appendRecord_prefix p a.pq)
  obtain ⟨xs, hs, es⟩ := series_frame appendRecord Record.materialize RecordSpec Record.WellFormed
    appendRecord_prefix record_frame .empty a.legacy f ok.2.2.1 fp
  obtain ⟨ys, ht, et⟩ := series_frame appendRecord Record.materialize RecordSpec Record.WellFormed
    appendRecord_prefix record_frame p a.pq f ok.2.2.2 (InFrame.last f)
  rw [ok.1] at hs
  rw [ok.2.1] at ht
  exact ⟨⟨xs,ys⟩, ⟨atOut f p, hs, ht⟩, by
    change Auth.mk (xs.map (Record.materialize f)) (ys.map (Record.materialize f)) = a
    rw [es, et]⟩

theorem encode_wellFormed {v : Value} {out : Payloads} (h : encode v = .ok out) : v.WellFormed := by
  unfold encode at h
  split at h <;> simp_all

theorem encode_source {v : Value} {out : Payloads} (h : encode v = .ok out) :
    ∃ w, BodySpec (Payloads.cursor out.effect) (out.auth.map Payloads.cursor) w ∧
      w.materialize out.effect (out.auth.getD .empty) = v := by
  have ok := encode_wellFormed h
  simp only [encode, ite_eq_left ok, Except.ok.injEq] at h
  subst out
  obtain ⟨e, effect, ei, eo, ep, eq, el⟩ := effect_source v ok
  have ni : e.inputs.length = v.inputs.length := by simpa using congrArg List.length ei
  have no : e.outputs.length = v.outputs.length := by simpa using congrArg List.length eo
  have np : e.pqInputs.length = v.pqInputs.length := by simpa using congrArg List.length ep
  have nq : e.pqOutputs.length = v.pqOutputs.length := by simpa using congrArg List.length eq
  have cost : 0 < e.cost := by simpa [Effects.cost, ni, no, np, nq] using ok.2.2.2.2.1
  by_cases z : v.inputs.length + v.pqInputs.length = 0
  · have az : v.auth = none := (ite_eq_left z ▸ ok.2.2.2.2.2.2.2).2
    refine ⟨⟨e,none⟩, ⟨effect, cost, ?_⟩, ?_⟩
    · simp [PairSpec, ni, np, z, az]
    · cases v; simp_all [View.materialize]
  · cases ha : v.auth with
    | none =>
      have bad := ite_eq_right z ▸ ok.2.2.2.2.2.2.2
      simp [ha] at bad
    | some a =>
      have av : a.WellFormed v.inputs.length v.pqInputs.length := by
        have pair := ite_eq_right z ▸ ok.2.2.2.2.2.2.2
        simpa [ha] using pair.2
      obtain ⟨x, ax, ae⟩ := auth_source a _ _ av
      refine ⟨⟨e,some x⟩, ⟨effect, cost, ?_⟩, ?_⟩
      · simp only [PairSpec, ni, np, z, ite_false, Option.map_some]
        exact ⟨_, _, rfl, rfl, ax⟩
      · cases v; simp_all [View.materialize]

theorem encode_readback {v : Value} {out : Payloads} (h : encode v = .ok out)
    {cap : Nat} (fits : v.inputs.length + v.outputs.length + v.pqInputs.length + v.pqOutputs.length ≤ cap) :
    ∃ w, decode cap (Payloads.cursor out.effect) (out.auth.map Payloads.cursor) = .ok w ∧
      w.materialize out.effect (out.auth.getD .empty) = v := by
  obtain ⟨w, s, rfl⟩ := encode_source h
  exact ⟨w, (decode_iff ..).mpr ⟨s, by simpa [View.materialize, Effects.cost] using fits⟩, rfl⟩

theorem encode_success_iff (v : Value) : (∃ out, encode v = .ok out) ↔ v.WellFormed := by
  constructor
  · rintro ⟨out, h⟩; exact encode_wellFormed h
  · intro h; exact ⟨⟨appendEffects .empty v, v.auth.map (appendAuth .empty)⟩, by simp [encode, h]⟩

theorem encode_rejected_iff (v : Value) : encode v = .error .nonCanonical ↔ ¬ v.WellFormed := by
  simp [encode]

/-- Every structurally valid value has checked output and a budgeted exact readback. -/
theorem wellFormed_readback {v : Value} (valid : v.WellFormed) {cap : Nat}
    (fits : v.inputs.length + v.outputs.length + v.pqInputs.length + v.pqOutputs.length ≤ cap) :
    ∃ out w, encode v = .ok out ∧
      BodySpec (Payloads.cursor out.effect) (out.auth.map Payloads.cursor) w ∧
      decode cap (Payloads.cursor out.effect) (out.auth.map Payloads.cursor) = .ok w ∧
      w.materialize out.effect (out.auth.getD .empty) = v := by
  obtain ⟨out, encoded⟩ := (encode_success_iff v).2 valid
  obtain ⟨w, source, recovered⟩ := encode_source encoded
  have bound : w.effects.cost ≤ cap := by
    simpa [View.materialize, Effects.cost, ← recovered] using fits
  exact ⟨out, w, encoded, source, (decode_iff ..).2 ⟨source, bound⟩, recovered⟩

end Zcash.Transaction.V7.Transparent
