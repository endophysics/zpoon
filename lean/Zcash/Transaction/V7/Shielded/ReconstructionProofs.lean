module

public import Zcash.Transaction.V7.Shielded.Writer
public import Zcash.Pools.Sapling.WireV5.ValueReadbackProofs
public import Zcash.Pools.Orchard.WireV5.SourceBytesProofs

@[expose] public section

namespace Zcash.Transaction.V7.Shielded
open Zcash.Encoding.Fields

private theorem replayBytes {start cursor next : Cursor} {out : ByteArray} {span : Span} {width : Nat}
    (replay : AppendReplay start cursor out) (source : BytesSpec width cursor span next) :
    AppendReplay start next (appendBytes out (span.extract start.bytes)) := by
  apply replay.fixed source.1 (field := span.extract start.bytes)
    (by simp [appendBytes, ByteArray.fastAppend_eq])
  simpa [replay.sameBytes] using (bytesSpec_extract source).symm

private theorem replayVarBytes {start cursor next : Cursor} {out : ByteArray} {span : Span}
    (replay : AppendReplay start cursor out) (source : VarBytesSpec cursor span next) :
    AppendReplay start next (appendVarBytes out (span.extract start.bytes)) := by
  obtain ⟨count, middle, header, payload⟩ := source
  have advance := header.consumes.advances
  have replayPrefix := replay.fixed header.consumes (appendCompactSize64_prefix out count)
    (appendCompactSize64_extract_of_spec header)
  have replayPayload := replayBytes replayPrefix payload
  have size : (span.extract start.bytes).size = count := by
    have valid := bytesSpec_span_valid payload
    rw [advance.2.1, replay.sameBytes] at valid
    rw [Span.extract_size valid, bytesSpec_length payload]
  simpa [appendVarBytes, size, appendBytes] using replayPayload

private theorem replayRecord {start cursor next : Cursor} {out : ByteArray} {r : Record}
    (replay : AppendReplay start cursor out) (source : RecordSpec cursor r next) :
    AppendReplay start next (Signature.append out (r.materialize start.bytes)) := by
  obtain ⟨⟨middle, info, signature⟩, _⟩ := source
  exact replayBytes (replayVarBytes replay info) signature

private theorem replayRecordSteps {start cursor next : Cursor} {out : ByteArray} {count : Nat}
    {rs : List Record} (replay : AppendReplay start cursor out)
    (source : Steps RecordSpec count cursor rs next) :
    AppendReplay start next (appendElements Signature.append out (rs.map (Signature.materialize start.bytes))) := by
  induction source generalizing out with
  | nil => simpa [appendElements] using replay
  | cons first rest ih => simpa [appendElements] using ih (replayRecord replay first)

private theorem replayBytesSteps {start cursor next : Cursor} {out : ByteArray} {width count : Nat}
    {spans : List Span} (replay : AppendReplay start cursor out)
    (source : Steps (BytesSpec width) count cursor spans next) :
    AppendReplay start next (appendElements appendBytes out (spans.map (·.extract start.bytes))) := by
  induction source generalizing out with
  | nil => simpa [appendElements] using replay
  | cons first rest ih => simpa [appendElements] using ih (replayBytes replay first)

private theorem recordWellFormed {cursor next : Cursor} {r : Record}
    (source : RecordSpec cursor r next) : (r.materialize cursor.bytes).WellFormed := by
  obtain ⟨⟨middle, info, signature⟩, shape⟩ := source
  obtain ⟨count, after, header, payload⟩ := info
  have infoBytes : after.bytes = cursor.bytes := header.consumes.bytes_eq
  have middleBytes : middle.bytes = cursor.bytes := payload.1.bytes_eq.trans infoBytes
  have valid : r.info.ValidFor cursor.bytes := by
    simpa [infoBytes] using bytesSpec_span_valid payload
  have size : (r.info.extract cursor.bytes).size = count := by
    rw [Span.extract_size valid, bytesSpec_length payload]
  have sigValid : r.signature.ValidFor cursor.bytes := by
    simpa [middleBytes] using bytesSpec_span_valid signature
  have sigSize : (r.signature.extract cursor.bytes).size = 64 := by
    rw [Span.extract_size sigValid, bytesSpec_length signature]
  have first : byteAt (r.info.extract cursor.bytes) 0 = byteAt cursor.bytes r.info.start := by
    have positive : 0 < (r.info.extract cursor.bytes).size := by
      rw [Span.extract_size valid]
      exact shape.1
    have within : r.info.start < cursor.bytes.size := by
      have positiveLength := shape.1
      unfold Span.length at positiveLength
      rcases valid with ⟨ordered, bounded⟩
      omega
    change (r.info.extract cursor.bytes)[0]? = cursor.bytes[r.info.start]?
    rw [getElem?_pos (r.info.extract cursor.bytes) 0 positive,
      getElem?_pos cursor.bytes r.info.start within]
    congr 1
    change (cursor.bytes.extract r.info.start r.info.stop)[0] = _
    have h := ByteArray.getElem_extract (b := cursor.bytes)
      (start := r.info.start) (stop := r.info.stop) positive
    simpa only [Nat.add_zero] using h
  unfold Signature.WellFormed Signature.materialize
  dsimp
  refine ⟨?_, ?_, sigSize⟩
  · rw [size]
    exact CompactSize64Spec_value_range header
  · simpa [Wrapper, first, Span.extract_size valid, Signature.variant] using shape

private theorem fixedSized {width count : Nat} {cursor next : Cursor} {spans : List Span}
    (source : Steps (BytesSpec width) count cursor spans next) :
    ∀ x ∈ spans.map (·.extract cursor.bytes), x.size = width := by
  intro x member
  obtain ⟨span, spanMember, eq⟩ := List.mem_map.mp member
  subst x
  have minimum : ElementMinimum width (BytesSpec width) := fun h => h.1.advances
  obtain ⟨a, b, field, same, _, _, _⟩ := steps_member_range minimum source span spanMember
  have valid := bytesSpec_span_valid field
  rw [same] at valid
  rw [Span.extract_size valid, bytesSpec_length field]

private theorem recordsWellFormed {count : Nat} {cursor next : Cursor} {rs : List Record}
    (source : Steps RecordSpec count cursor rs next) :
    ∀ x ∈ rs.map (Signature.materialize cursor.bytes), x.WellFormed := by
  induction source with
  | nil => simp
  | @cons count cursor middle next r rs field rest ih =>
      intro x member
      simp only [List.map_cons, List.mem_cons] at member
      rcases member with rfl | member
      · exact recordWellFormed field
      · have same := field.1
        obtain ⟨after, info, sig⟩ := same
        have bytes := sig.1.bytes_eq.trans info.advances.2.1
        apply ih
        simpa [bytes] using member

private theorem recordMinimum : ElementMinimum 0 RecordSpec := by
  intro c record n spec
  obtain ⟨⟨a, info, sig⟩, _⟩ := spec
  have i := info.advances
  have s := sig.1.advances
  have iOrder := i.2.2.2.1
  have sOrder := s.2.2.2.1
  have sBound := s.2.2.2.2
  have limitEq := i.2.2.1
  exact ⟨i.1, s.2.1.trans i.2.1, s.2.2.1.trans limitEq, by omega, by omega⟩

namespace Sapling
open Zcash.Pools.Sapling.WireV5

theorem EffectsSpec.reconstruct {cursor next : Cursor} {effects : Effects}
    (source : EffectsSpec cursor effects next) :
    appendCounted (appendCounted ByteArray.empty Spend.append
      (effects.spends.map (Spend.View.materialize cursor.bytes))) Output.append
      (effects.outputs.map (Output.View.materialize cursor.bytes)) =
      cursor.bytes.extract cursor.position next.position := by
  obtain ⟨middle, spends, outputs⟩ := source
  have first := (AppendReplay.initial cursor).counted spends Spend.elementMinimum
    Spend.View.materialize Spend.append Spend.append_prefix (fun entry => entry.append_reconstruct.symm)
  have second := first.counted outputs Output.elementMinimum Output.View.materialize Output.append
    Output.append_prefix (fun entry => entry.append_reconstruct.symm)
  exact second.original

theorem AuthSpec.reconstruct {cursor next : Cursor} {spends outputs : Nat} {auth : Auth Span}
    (source : AuthSpec spends outputs cursor auth next) :
    appendAuth ByteArray.empty (auth.materialize cursor.bytes) =
      cursor.bytes.extract cursor.position next.position := by
  obtain ⟨p, q, r, s, anchor, proofs, sigs, outputsSource, binding⟩ := source
  have first : AppendReplay cursor p
      (match auth.anchor.map (·.extract cursor.bytes) with
       | none => ByteArray.empty
       | some bytes => appendBytes ByteArray.empty bytes) := by
    by_cases zero : spends = 0
    · simp [AnchorSpec, zero] at anchor
      rcases anchor with ⟨none, eq⟩
      subst p
      simp [none, AppendReplay.initial]
    · simp [AnchorSpec, zero] at anchor
      obtain ⟨span, eq, wire⟩ := anchor
      simpa [eq] using replayBytes (AppendReplay.initial cursor) wire
  have second := replayBytesSteps first proofs
  have third := replayRecordSteps second sigs
  have fourth := replayBytesSteps third outputsSource
  have last := replayRecord fourth binding
  exact last.original

theorem BodySpec.materialize_wellFormed {effect auth : Cursor} {v : View}
    (source : BodySpec effect auth v) :
    (v.materialize effect.bytes auth.bytes).WellFormed := by
  obtain ⟨effects, present, authorization⟩ := source
  obtain ⟨middle, spends, outputs⟩ := effects
  obtain ⟨p, q, r, s, anchor, proofs, sigs, outputProofs, binding⟩ := authorization
  have pBytes : p.bytes = auth.bytes := by
    by_cases zero : v.effects.spends.length = 0
    · simp [AnchorSpec, zero] at anchor
      rw [anchor.2]
    · simp [AnchorSpec, zero] at anchor
      obtain ⟨span, eq, wire⟩ := anchor
      exact wire.1.bytes_eq
  have fixedMin (w : Nat) : ElementMinimum w (BytesSpec w) := fun h => h.1.advances
  have qBytes : q.bytes = auth.bytes := (steps_preserve_view (fixedMin 192) proofs).1.trans pBytes
  have rBytes : r.bytes = auth.bytes := (steps_preserve_view recordMinimum sigs).1.trans qBytes
  have sBytes : s.bytes = auth.bytes := (steps_preserve_view (fixedMin 192) outputProofs).1.trans rBytes
  have proofShapes := fixedSized proofs
  rw [pBytes] at proofShapes
  have sigShapes := recordsWellFormed sigs
  rw [qBytes] at sigShapes
  have outputShapes := fixedSized outputProofs
  rw [rBytes] at outputShapes
  have bindingShape := recordWellFormed binding
  rw [sBytes] at bindingShape
  have anchorShape : if v.effects.spends.length = 0 then v.auth.anchor = none else
      match v.auth.anchor.map (·.extract auth.bytes) with
      | none => False
      | some b => b.size = 32 := by
    by_cases zero : v.effects.spends.length = 0
    · simp [zero, AnchorSpec] at anchor
      simp [zero, anchor.1]
    · simp [zero, AnchorSpec] at anchor
      obtain ⟨span, eq, wire⟩ := anchor
      have valid := bytesSpec_span_valid wire
      have size : (span.extract auth.bytes).size = 32 := by
        rw [Span.extract_size valid, bytesSpec_length wire]
      simp [zero, eq, size]
  have middleBytes := (spends.advances Spend.elementMinimum).2.1
  have outputShape : ∀ x ∈ v.effects.outputs.map (Output.View.materialize effect.bytes),
      x.WellFormed := by
    intro x member
    obtain ⟨view, viewMember, eq⟩ := List.mem_map.mp member
    obtain ⟨c, n, field, same, _, _, _⟩ := outputs.member_range Output.elementMinimum viewMember
    have wf := field.materialize_wellFormed
    rw [same, middleBytes] at wf
    simpa [eq] using wf
  unfold Value.WellFormed View.materialize Auth.materialize
  simp only [List.length_map]
  refine ⟨spends.length_bound, outputs.length_bound, present, outputShape, ?_, proofs.length_eq,
    proofShapes, sigs.length_eq, sigShapes, outputProofs.length_eq, outputShapes, bindingShape⟩
  by_cases zero : v.effects.spends.length = 0
  · have none : v.auth.anchor = none := by simpa [zero] using anchorShape
    simp [zero, none]
  · cases h : v.auth.anchor <;> simp [zero, h] at anchorShape ⊢
    exact anchorShape

theorem BodySpec.reconstruct {effect auth : Cursor} {v : View}
    (source : BodySpec effect auth v) :
    encode (v.materialize effect.bytes auth.bytes) =
      .ok ⟨effect.bytes.extract effect.position effect.limit,
        auth.bytes.extract auth.position auth.limit⟩ := by
  have wf := source.materialize_wellFormed
  have e := EffectsSpec.reconstruct source.1
  have a := AuthSpec.reconstruct source.2.2
  have ee : appendEffects ByteArray.empty (v.materialize effect.bytes auth.bytes) =
      effect.bytes.extract effect.position effect.limit := by
    simpa [appendEffects, View.materialize] using e
  have aa : appendAuth ByteArray.empty (v.materialize effect.bytes auth.bytes).auth =
      auth.bytes.extract auth.position auth.limit := by
    simpa [View.materialize] using a
  simp [encode, wf, ee, aa]

end Sapling

namespace Protocol
open Zcash.Pools.Orchard.WireV5

theorem EffectsSpec.reconstruct {cursor next : Cursor} {effects : Effects} {flags : UInt8}
    (source : EffectsSpec cursor effects next) (positive : 0 < effects.actions.length)
    (flagEq : effects.flags = some flags) :
    appendLE (appendCounted ByteArray.empty Action.append
      (effects.actions.map (Action.View.materialize cursor.bytes))) 1 flags.toNat =
      cursor.bytes.extract cursor.position next.position := by
  obtain ⟨middle, actions, flagSource⟩ := source
  have first := (AppendReplay.initial cursor).counted actions Action.elementMinimum
    Action.View.materialize Action.append Action.append_prefix (fun entry => entry.append_reconstruct.symm)
  simp [FlagsSpec, Nat.ne_of_gt positive, flagEq] at flagSource
  have last := first.fixed flagSource.1 (appendLE_prefix _ 1 flags.toNat)
    (appendLE_extract_of_spec flagSource)
  exact last.original

theorem AuthSpec.reconstruct {cursor next : Cursor} {actions : Nat} {auth : Auth Span}
    (source : AuthSpec actions cursor auth next) :
    appendAuth ByteArray.empty (auth.materialize cursor.bytes) =
      cursor.bytes.extract cursor.position next.position := by
  obtain ⟨p, q, r, anchor, proof, sigs, binding⟩ := source
  have first := replayBytes (AppendReplay.initial cursor) anchor
  have second := replayVarBytes first proof
  have third := replayRecordSteps second sigs
  have last := replayRecord third binding
  exact last.original

theorem BodySpec.materialize_wellFormed {pool : Pool} {effect auth : Cursor} {v : View}
    (source : BodySpec pool effect auth v) :
    (v.materialize effect.bytes auth.bytes).WellFormed pool := by
  obtain ⟨effects, present, authorization, proofLength⟩ := source
  obtain ⟨middle, actions, flagsSource⟩ := effects
  obtain ⟨positive, flagsShape⟩ := present
  cases flagsEq : v.effects.flags with
  | none => simp [flagsEq] at flagsShape
  | some flags =>
    have shape : FlagsShape pool flags := by simpa [flagsEq] using flagsShape
    obtain ⟨p, q, r, anchor, proof, sigs, binding⟩ := authorization
    have pBytes : p.bytes = auth.bytes := anchor.1.bytes_eq
    have qBytes : q.bytes = auth.bytes := proof.advances.2.1.trans pBytes
    have rBytes : r.bytes = auth.bytes :=
      (steps_preserve_view recordMinimum sigs).1.trans qBytes
    have anchorSize : (v.auth.anchor.extract auth.bytes).size = 32 := by
      rw [Span.extract_size (bytesSpec_span_valid anchor), bytesSpec_length anchor]
    obtain ⟨length, after, header, payload⟩ := proof
    have afterBytes : after.bytes = auth.bytes := header.consumes.bytes_eq.trans pBytes
    have proofValid : v.auth.proof.ValidFor auth.bytes := by
      simpa [afterBytes] using bytesSpec_span_valid payload
    have proofSize : (v.auth.proof.extract auth.bytes).size = length := by
      rw [Span.extract_size proofValid, bytesSpec_length payload]
    have sigShape := recordsWellFormed sigs
    rw [qBytes] at sigShape
    have bindingShape := recordWellFormed binding
    rw [rBytes] at bindingShape
    have actionShape : ∀ x ∈ v.effects.actions.map (Action.View.materialize effect.bytes),
        x.WellFormed := by
      intro x member
      obtain ⟨view, viewMember, eq⟩ := List.mem_map.mp member
      obtain ⟨c, n, field, same, _, _, _⟩ := actions.member_range Action.elementMinimum viewMember
      have wf := field.materialize_wellFormed
      rw [same] at wf
      simpa [eq] using wf
    unfold Value.WellFormed View.materialize Auth.materialize
    simp only [List.length_map, flagsEq, Option.getD_some]
    refine ⟨actions.length_bound, positive, actionShape, shape, anchorSize, ?_, ?_, ?_,
      sigShape, bindingShape⟩
    · rw [proofSize]
      exact CompactSize64Spec_value_range header
    · rw [Span.extract_size proofValid, proofLength]
    · exact sigs.length_eq

theorem BodySpec.reconstruct {pool : Pool} {effect auth : Cursor} {v : View}
    (source : BodySpec pool effect auth v) :
    encode pool (v.materialize effect.bytes auth.bytes) =
      .ok ⟨effect.bytes.extract effect.position effect.limit,
        auth.bytes.extract auth.position auth.limit⟩ := by
  have wf := source.materialize_wellFormed
  obtain ⟨effects, present, authorization, _⟩ := source
  obtain ⟨positive, shape⟩ := present
  cases flagsEq : v.effects.flags with
  | none => simp [flagsEq] at shape
  | some flags =>
    have effectEq := EffectsSpec.reconstruct effects positive flagsEq
    have authEq := AuthSpec.reconstruct authorization
    have e : appendEffects ByteArray.empty (v.materialize effect.bytes auth.bytes) =
        effect.bytes.extract effect.position effect.limit := by
      simpa [appendEffects, View.materialize, flagsEq] using effectEq
    have a : appendAuth ByteArray.empty (v.materialize effect.bytes auth.bytes).auth =
        auth.bytes.extract auth.position auth.limit := by
      simpa [View.materialize] using authEq
    simp [encode, wf, e, a]

end Protocol
end Zcash.Transaction.V7.Shielded
