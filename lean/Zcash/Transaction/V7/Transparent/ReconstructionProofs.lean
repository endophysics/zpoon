module

public import Zcash.Transaction.V7.Transparent.Writer
public import Zcash.Transaction.V7.Transparent.ReaderProofs
public import Zcash.Transaction.Transparent.Wire.ValueReadbackProofs
public import Zcash.Pools.Sapling.WireV5.ValueReadbackProofs

@[expose] public section

namespace Zcash.Transaction.V7.Transparent
open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

private theorem replayHash {start c n : Cursor} {out : ByteArray} {h : Hash32}
    (r : AppendReplay start c out) (s : Hash32WireSpec c h n) :
    AppendReplay start n (Hash32.appendWireBytes out h) := by
  have source := Hash32WireSpec.source_extract_eq_toWireBytes s
  obtain ⟨_, field, _⟩ := s
  exact r.fixed field.1 (appendHash32_prefix out h) source

private theorem replayWord {start c n : Cursor} {out : ByteArray} {v : UInt32}
    (r : AppendReplay start c out) (s : UInt32WireSpec c v n) :
    AppendReplay start n (appendUInt32 out v) := by
  have source := (appendUInt32_extract_of_spec s).symm
  obtain ⟨_, field, _⟩ := s
  exact r.fixed field.1 (appendUInt32_prefix out v) source

private theorem replayInput {start c n : Cursor} {out : ByteArray} {v : InputView}
    (r : AppendReplay start c out) (s : InputSpec c v n) :
    AppendReplay start n (appendInput out v.data) := by
  obtain ⟨_, a, b, hash, index, sequence⟩ := s
  exact replayWord (replayWord (replayHash r hash) index) sequence

private theorem replayPQ {start c n : Cursor} {out : ByteArray} {v : PQView}
    (r : AppendReplay start c out) (s : PQSpec c v n) :
    AppendReplay start n (appendPQ out v.data) := by
  obtain ⟨_, a, b, d, value, format, scheme, commitment⟩ := s
  have one := r.fixed value.1 (appendI64_prefix out _) (appendI64_extract_of_spec value)
  have two := one.fixed format.1 (appendLE_prefix _ 1 _) (appendLE_extract_of_spec format)
  have three := two.fixed scheme.1 (appendLE_prefix _ 1 _) (appendLE_extract_of_spec scheme)
  exact replayHash three commitment

private theorem inputPrefix (out : ByteArray) (v : Input) :
    appendInput out v = out ++ appendInput .empty v := by
  simp only [appendInput]
  rw [appendUInt32_prefix (appendUInt32 (Hash32.appendWireBytes out _) _),
    appendUInt32_prefix (Hash32.appendWireBytes out _), appendHash32_prefix out,
    appendUInt32_prefix (appendUInt32 (Hash32.appendWireBytes .empty _) _),
    appendUInt32_prefix (Hash32.appendWireBytes .empty _)]
  simp only [ByteArray.append_assoc]

private theorem pqPrefix (out : ByteArray) (v : PQOutput) :
    appendPQ out v = out ++ appendPQ .empty v := by
  simp only [appendPQ]
  rw [appendHash32_prefix (appendLE (appendLE (appendI64 out _) 1 _) 1 _),
    appendLE_prefix (appendLE (appendI64 out _) 1 _), appendLE_prefix (appendI64 out _),
    appendI64_prefix out,
    appendHash32_prefix (appendLE (appendLE (appendI64 .empty _) 1 _) 1 _),
    appendLE_prefix (appendLE (appendI64 .empty _) 1 _), appendLE_prefix (appendI64 .empty _)]
  simp only [ByteArray.append_assoc]

private theorem inputBytes {c n : Cursor} {v : InputView} (s : InputSpec c v n) :
    c.bytes.extract c.position n.position = appendInput .empty v.data :=
  (replayInput (AppendReplay.initial c) s).original.symm

private theorem pqBytes {c n : Cursor} {v : PQView} (s : PQSpec c v n) :
    c.bytes.extract c.position n.position = appendPQ .empty v.data :=
  (replayPQ (AppendReplay.initial c) s).original.symm

private theorem replayBytes {start c n : Cursor} {out : ByteArray} {span : Span} {width : Nat}
    (r : AppendReplay start c out) (s : BytesSpec width c span n) :
    AppendReplay start n (appendBytes out (span.extract start.bytes)) := by
  apply r.fixed s.1 (field := span.extract start.bytes)
    (by simp [appendBytes, ByteArray.fastAppend_eq])
  simpa [r.sameBytes] using (bytesSpec_extract s).symm

private theorem replayVarBytes {start c n : Cursor} {out : ByteArray} {span : Span}
    (r : AppendReplay start c out) (s : VarBytesSpec c span n) :
    AppendReplay start n (appendVarBytes out (span.extract start.bytes)) := by
  obtain ⟨count, middle, header, payload⟩ := s
  have advance := header.consumes.advances
  have prefixReplay := r.fixed header.consumes (appendCompactSize64_prefix out count)
    (appendCompactSize64_extract_of_spec header)
  have payloadReplay := replayBytes prefixReplay payload
  have size : (span.extract start.bytes).size = count := by
    have valid := bytesSpec_span_valid payload
    rw [advance.2.1, r.sameBytes] at valid
    rw [Span.extract_size valid, bytesSpec_length payload]
  simpa [appendVarBytes, size, appendBytes] using payloadReplay

private theorem replayRecord {start c n : Cursor} {out : ByteArray} {v : AuthView}
    (r : AppendReplay start c out) (s : RecordSpec c v n) :
    AppendReplay start n (appendRecord out (v.materialize start.bytes)) := by
  obtain ⟨⟨middle, info, script⟩, _⟩ := s
  exact replayVarBytes (replayVarBytes r info) script

private theorem replayRecords {start c n : Cursor} {out : ByteArray} {count : Nat}
    {vs : List AuthView} (r : AppendReplay start c out) (s : Steps RecordSpec count c vs n) :
    AppendReplay start n (appendElements appendRecord out (vs.map (Record.materialize start.bytes))) := by
  induction s generalizing out with
  | nil => simpa [appendElements] using r
  | cons first rest ih => simpa [appendElements] using ih (replayRecord r first)

theorem EffectsSpec.reconstruct {c n : Cursor} {e : Effects} (s : EffectsSpec c e n) :
    appendEffects .empty (⟨e.inputs.map (·.data), e.outputs.map (fun x => x.materialize c.bytes),
      e.pqInputs.map (·.data), e.pqOutputs.map (·.data), e.lockTime, none⟩ : Value) =
      c.bytes.extract c.position n.position := by
  obtain ⟨a, b, d, f, ins, outs, pins, pouts, lock⟩ := s
  have one := (AppendReplay.initial c).counted ins inputMinimum (fun _ x => x.data)
    appendInput inputPrefix (fun s => inputBytes s)
  have two := one.counted outs Zcash.Transaction.Transparent.Wire.outputWireMinimum
    (fun bytes x => x.materialize bytes) Zcash.Transaction.Transparent.Wire.appendOutput
    Zcash.Transaction.Transparent.Wire.appendOutput_prefix
    (fun s => Zcash.Transaction.Transparent.Wire.output_append_extract s)
  have three := two.counted pins inputMinimum (fun _ x => x.data)
    appendInput inputPrefix (fun s => inputBytes s)
  have four := three.counted pouts pqMinimum (fun _ x => x.data)
    appendPQ pqPrefix (fun s => pqBytes s)
  by_cases zero : e.inputs.length + e.pqInputs.length = 0
  · simp only [LockSpec, ite_eq_left zero] at lock
    obtain ⟨eq, rfl⟩ := lock
    simpa [appendEffects, appendLock, eq] using four.original
  · simp only [LockSpec, ite_eq_right zero] at lock
    obtain ⟨t, eq, word⟩ := lock
    have last := replayWord four word
    simpa [appendEffects, appendLock, eq] using last.original

theorem AuthSpec.reconstruct {c n : Cursor} {legacy pq : Nat} {a : Auth Span}
    (s : AuthSpec legacy pq c a n) :
    appendAuth .empty (a.materialize c.bytes) = c.bytes.extract c.position n.position := by
  obtain ⟨middle, first, second⟩ := s
  have r := replayRecords (replayRecords (AppendReplay.initial c) first) second
  exact r.original

private theorem recordWellFormed {c n : Cursor} {r : AuthView}
    (s : RecordSpec c r n) : (r.materialize c.bytes).WellFormed := by
  obtain ⟨⟨middle, info, script⟩, shape⟩ := s
  obtain ⟨count, after, header, payload⟩ := info
  obtain ⟨scriptCount, scriptAfter, scriptHeader, scriptPayload⟩ := script
  have infoBytes : after.bytes = c.bytes := header.consumes.bytes_eq
  have middleBytes : middle.bytes = c.bytes := payload.1.bytes_eq.trans infoBytes
  have scriptBytes : scriptAfter.bytes = c.bytes := scriptHeader.consumes.bytes_eq.trans middleBytes
  have valid : r.info.ValidFor c.bytes := by
    simpa [infoBytes] using bytesSpec_span_valid payload
  have scriptValid : r.scriptSig.ValidFor c.bytes := by
    simpa [scriptBytes] using bytesSpec_span_valid scriptPayload
  have size : (r.info.extract c.bytes).size = count := by
    rw [Span.extract_size valid, bytesSpec_length payload]
  have scriptSize : (r.scriptSig.extract c.bytes).size = scriptCount := by
    rw [Span.extract_size scriptValid, bytesSpec_length scriptPayload]
  have first : byteAt (r.info.extract c.bytes) 0 = byteAt c.bytes r.info.start := by
    have positive : 0 < (r.info.extract c.bytes).size := by
      rw [Span.extract_size valid]
      exact shape.1
    have within : r.info.start < c.bytes.size := by
      have positiveLength := shape.1
      unfold Span.length at positiveLength
      rcases valid with ⟨ordered, bounded⟩
      omega
    change (r.info.extract c.bytes)[0]? = c.bytes[r.info.start]?
    rw [getElem?_pos (r.info.extract c.bytes) 0 positive, getElem?_pos c.bytes r.info.start within]
    congr 1
    change (c.bytes.extract r.info.start r.info.stop)[0] = _
    have h := ByteArray.getElem_extract (b := c.bytes)
      (start := r.info.start) (stop := r.info.stop) positive
    simpa only [Nat.add_zero] using h
  unfold Record.WellFormed Record.materialize
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · rw [size]
    exact CompactSize64Spec_value_range header
  · simpa [first, Span.extract_size valid, Record.variant] using shape
  · rw [scriptSize]
    exact CompactSize64Spec_value_range scriptHeader

private theorem recordsWellFormed {count : Nat} {c n : Cursor} {rs : List AuthView}
    (s : Steps RecordSpec count c rs n) :
    ∀ x ∈ rs.map (Record.materialize c.bytes), x.WellFormed := by
  induction s with
  | nil => simp
  | @cons count c middle n r rs field rest ih =>
      intro x member
      simp only [List.map_cons, List.mem_cons] at member
      rcases member with rfl | member
      · exact recordWellFormed field
      · obtain ⟨⟨after, info, script⟩, _⟩ := field
        have bytes := script.advances.2.1.trans info.advances.2.1
        apply ih
        simpa [bytes] using member

theorem AuthSpec.materialize_wellFormed {c n : Cursor} {legacy pq : Nat} {a : Auth Span}
    (s : AuthSpec legacy pq c a n) : (a.materialize c.bytes).WellFormed legacy pq := by
  obtain ⟨middle, first, second⟩ := s
  have bytes := (steps_preserve_view recordMinimum first).1
  have wf := recordsWellFormed second
  rw [bytes] at wf
  exact ⟨by simpa [Auth.materialize] using first.length_eq,
    by simpa [Auth.materialize] using second.length_eq, recordsWellFormed first, wf⟩

theorem BodySpec.materialize_wellFormed {e : Cursor} {a : Option Cursor} {v : View}
    (s : BodySpec e a v) :
    (v.materialize e.bytes (a.elim .empty Cursor.bytes)).WellFormed := by
  obtain ⟨effects, positive, pair⟩ := s
  obtain ⟨p, q, r, t, ins, outs, pins, pouts, lock⟩ := effects
  have pBytes := (ins.advances inputMinimum).2.1
  have qBytes := (outs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).2.1.trans pBytes
  have rBytes := (pins.advances inputMinimum).2.1.trans qBytes
  have outShape := (Zcash.Transaction.Transparent.Wire.outputCounted_materialized outs).2
  rw [pBytes] at outShape
  have pqShape : ∀ x ∈ v.effects.pqOutputs.map (·.data), I64InRange x.value := by
    intro x member
    obtain ⟨item, present, rfl⟩ := List.mem_map.mp member
    obtain ⟨first, last, source, _, _, _, _⟩ := pouts.member_range pqMinimum present
    obtain ⟨_, _, _, _, value, _, _, _⟩ := source
    exact I64Spec_value_range value
  unfold Value.WellFormed View.materialize
  simp only [List.length_map]
  refine ⟨ins.length_bound, outs.length_bound, pins.length_bound, pouts.length_bound,
    positive, outShape, pqShape, ?_⟩
  by_cases zero : v.effects.inputs.length + v.effects.pqInputs.length = 0
  · simp only [PairSpec, ite_eq_left zero] at pair
    simp only [LockSpec, ite_eq_left zero] at lock
    simp [zero, pair.2, lock.1]
  · simp only [PairSpec, ite_eq_right zero] at pair
    simp only [LockSpec, ite_eq_right zero] at lock
    obtain ⟨cursor, auth, rfl, authEq, authWire⟩ := pair
    obtain ⟨word, lockEq, _⟩ := lock
    have wf := AuthSpec.materialize_wellFormed authWire
    simp [authEq, lockEq, wf]
    intro hi hp
    apply zero
    simp [hi, hp]

theorem BodySpec.reconstruct {e : Cursor} {a : Option Cursor} {v : View}
    (s : BodySpec e a v) :
    encode (v.materialize e.bytes (a.elim .empty Cursor.bytes)) =
      .ok ⟨e.bytes.extract e.position e.limit,
        a.map (fun c => c.bytes.extract c.position c.limit)⟩ := by
  have wf := s.materialize_wellFormed
  have effect := EffectsSpec.reconstruct s.1
  have effectEq : appendEffects .empty (v.materialize e.bytes (a.elim .empty Cursor.bytes)) =
      e.bytes.extract e.position e.limit := by
    simpa [View.materialize, appendEffects] using effect
  have pair := s.2.2
  by_cases zero : v.effects.inputs.length + v.effects.pqInputs.length = 0
  · simp only [PairSpec, ite_eq_left zero] at pair
    obtain ⟨rfl, authEq⟩ := pair
    rw [encode, ite_eq_left wf, effectEq]
    simp [View.materialize, authEq]
  · simp only [PairSpec, ite_eq_right zero] at pair
    obtain ⟨cursor, auth, rfl, authEq, authWire⟩ := pair
    have authBytes := AuthSpec.reconstruct authWire
    rw [encode, ite_eq_left wf, effectEq]
    simp [View.materialize, authEq, authBytes]

end Zcash.Transaction.V7.Transparent
