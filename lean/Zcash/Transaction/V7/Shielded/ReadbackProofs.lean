module

public import Zcash.Transaction.V7.Shielded.Writer
public import Zcash.Transaction.V7.Shielded.ReaderProofs
public import Zcash.Encoding.Fields.CompositionProofs
public import Zcash.Pools.Sapling.WireV5.ValueReadbackProofs
public import Zcash.Pools.Orchard.WireV5.ValueReadbackProofs

@[expose] public section

namespace Zcash.Transaction.V7.Shielded
open Zcash.Encoding.Fields

/-- A fixed-width byte writer supplies its source span in any enclosing frame. -/
theorem appendBytes_in_frame (out payload suffix frame : ByteArray)
    (frameEq : appendBytes out payload ++ suffix = frame) :
    BytesSpec payload.size
      { bytes := frame, position := out.size, limit := frame.size }
      { start := out.size, stop := (appendBytes out payload).size }
      { bytes := frame, position := (appendBytes out payload).size, limit := frame.size } := by
  have source := appendBytes_spec_with_suffix out payload suffix
  rw [frameEq] at source
  have sizeEq : (appendBytes out payload).size + suffix.size = frame.size := by
    simpa [ByteArray.size_append] using congrArg ByteArray.size frameEq
  simpa [sizeEq] using source

/-- The span written by an opaque appender extracts exactly its payload. -/
theorem appendBytes_extract_in_frame (out payload suffix frame : ByteArray)
    (frameEq : appendBytes out payload ++ suffix = frame) :
    ({ start := out.size, stop := (appendBytes out payload).size } : Span).extract frame = payload := by
  rw [← frameEq]
  change (appendBytes out payload ++ suffix).extract out.size
    (appendBytes out payload).size = payload
  simp only [appendBytes, ByteArray.fastAppend_eq, ByteArray.size_append, ByteArray.append_assoc]
  calc
    (out ++ (payload ++ suffix)).extract out.size (out.size + payload.size) =
        (payload ++ suffix).extract 0 payload.size := by
          simpa using ByteArray.extract_append_size_add (a := out) (b := payload ++ suffix)
            (i := 0) (j := payload.size)
    _ = payload := ByteArray.extract_append_eq_left (a := payload) (b := suffix) rfl

/-- A canonical length-prefixed byte writer supplies its source span and value. -/
theorem appendVarBytes_in_frame (out payload suffix frame : ByteArray)
    (bounded : payload.size ≤ maxCompactSize64)
    (frameEq : appendVarBytes out payload ++ suffix = frame) :
    ∃ span,
      VarBytesSpec
        { bytes := frame, position := out.size, limit := frame.size }
        span
        { bytes := frame, position := (appendVarBytes out payload).size, limit := frame.size } ∧
      span.extract frame = payload := by
  have source := appendVarBytes_spec_with_suffix out payload suffix bounded
  dsimp at source
  rw [frameEq] at source
  have sizeEq : (appendVarBytes out payload).size + suffix.size = frame.size := by
    simpa [ByteArray.size_append] using congrArg ByteArray.size frameEq
  rw [sizeEq] at source
  exact ⟨_, source⟩

theorem Signature.append_prefix (out : ByteArray) (r : SignatureValue) :
    r.append out = out ++ r.append ByteArray.empty := by
  unfold Signature.append
  rw [appendBytes_prefix (appendVarBytes out r.info),
    appendVarBytes_prefix out r.info,
    appendBytes_prefix (appendVarBytes ByteArray.empty r.info)]
  simp [ByteArray.append_assoc]

private def InFrame (out frame : ByteArray) := ∃ rest, out ++ rest = frame

private theorem InFrame.before {out next frame data : ByteArray}
    (h : InFrame next frame) (written : next = out ++ data) : InFrame out frame := by
  obtain ⟨suffix, eq⟩ := h
  exact ⟨data ++ suffix, by rw [← ByteArray.append_assoc, ← written, eq]⟩

private theorem InFrame.last (frame : ByteArray) : InFrame frame frame :=
  ⟨.empty, by simp⟩

private def atOut (frame out : ByteArray) : Cursor := ⟨frame, out.size, frame.size⟩

private theorem fixed_frame (w : Nat) (out b frame : ByteArray) (size : b.size = w)
    (fr : InFrame (appendBytes out b) frame) :
    ∃ s, BytesSpec w (atOut frame out) s (atOut frame (appendBytes out b)) ∧ s.extract frame = b := by
  obtain ⟨rest, eq⟩ := fr
  exact ⟨_, size ▸ appendBytes_in_frame out b rest frame eq,
    appendBytes_extract_in_frame out b rest frame eq⟩

private theorem signature_frame (out : ByteArray) (x : SignatureValue) (frame : ByteArray)
    (ok : x.WellFormed) (fr : InFrame (x.append out) frame) :
    ∃ s, RecordSpec (atOut frame out) s (atOut frame (x.append out)) ∧ s.materialize frame = x := by
  obtain ⟨sig, ss, sigEq⟩ := fixed_frame 64 (appendVarBytes out x.info) x.signature frame ok.2.2 fr
  obtain ⟨rest, eq⟩ := fr.before (appendBytes_prefix (appendVarBytes out x.info) x.signature)
  obtain ⟨info, ispec, infoEq⟩ := appendVarBytes_in_frame out x.info rest frame ok.1 eq
  have valid : info.ValidFor frame := by
    obtain ⟨k, a, pre, bs⟩ := ispec
    simpa only [pre.consumes.bytes_eq] using bytesSpec_span_valid bs
  have len : info.length = x.info.size := by rw [← infoEq, Span.extract_size valid]
  have first : byteAt frame info.start = byteAt x.info 0 := by
    have pos := ok.2.1.1
    have lt : info.start < frame.size := by
      have := valid.2
      unfold Span.length at len
      omega
    rw [← infoEq] at pos ⊢
    unfold byteAt
    rw [getElem?_pos frame info.start lt, getElem?_pos (info.extract frame) 0 pos]
    congr 1
    symm
    change (frame.extract info.start info.stop)[0] = frame[info.start]
    have atZero := ByteArray.getElem_extract (b := frame) (start := info.start) (stop := info.stop) pos
    simpa only [Nat.add_zero] using atZero
  exact ⟨⟨info, sig⟩, ⟨⟨_, ispec, ss⟩, by
    change Wrapper info.length (byteAt frame info.start)
    rw [len, first]; exact ok.2.1⟩, by simp [Signature.materialize, infoEq, sigEq]⟩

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

private theorem proof_frames (out : ByteArray) (xs : List ByteArray) (frame : ByteArray)
    (ok : ∀ b ∈ xs, b.size = 192) (fr : InFrame (appendElements appendBytes out xs) frame) :
    ∃ ss, Steps (BytesSpec 192) xs.length (atOut frame out) ss
      (atOut frame (appendElements appendBytes out xs)) ∧ ss.map (·.extract frame) = xs :=
  series_frame appendBytes (fun b (s : Span) => s.extract b) (BytesSpec 192)
    (fun b => b.size = 192) appendBytes_prefix (fixed_frame 192) out xs frame ok fr

private theorem signature_frames (out : ByteArray) (xs : List SignatureValue) (frame : ByteArray)
    (ok : ∀ b ∈ xs, b.WellFormed) (fr : InFrame (appendElements Signature.append out xs) frame) :
    ∃ ss, Steps RecordSpec xs.length (atOut frame out) ss
      (atOut frame (appendElements Signature.append out xs)) ∧ ss.map (Signature.materialize frame) = xs :=
  series_frame Signature.append Signature.materialize RecordSpec
    Signature.WellFormed Signature.append_prefix signature_frame out xs frame ok fr

/-- Counted counterpart of ordered source-view construction. -/
theorem appendCounted_views_with_suffix {α β : Type}
    (element : Cursor → α → Cursor → Prop) (represented : Cursor → β → Cursor → Prop)
    (appendElement : ByteArray → β → ByteArray) (materialize : ByteArray → α → β)
    (appends : AppendElementSpec appendElement (appendElement ByteArray.empty))
    {minimum : Nat} (elementMinimum : ElementMinimum minimum element)
    (recover : ∀ {c n value}, represented c value n →
      ∃ view, element c view n ∧ materialize c.bytes view = value)
    (leading suffix : ByteArray) (values : List β)
    (elementForward : ∀ (before after : ByteArray) (value : β), value ∈ values →
      represented
        { bytes := before ++ appendElement ByteArray.empty value ++ after,
          position := before.size,
          limit := (before ++ appendElement ByteArray.empty value ++ after).size }
        value
        { bytes := before ++ appendElement ByteArray.empty value ++ after,
          position := before.size + (appendElement ByteArray.empty value).size,
          limit := (before ++ appendElement ByteArray.empty value ++ after).size })
    (bounded : values.length ≤ maxCompactSize64) :
    ∃ views,
      CountedSpec element
        { bytes := appendCounted leading appendElement values ++ suffix,
          position := leading.size,
          limit := (appendCounted leading appendElement values ++ suffix).size }
        views
        { bytes := appendCounted leading appendElement values ++ suffix,
          position := (appendCounted leading appendElement values).size,
          limit := (appendCounted leading appendElement values ++ suffix).size } ∧
      views.map (materialize (appendCounted leading appendElement values ++ suffix)) = values := by
  apply CountedSpec.unmaterialize _ materialize elementMinimum recover
  exact appendCounted_spec_with_suffix_of_mem represented appendElement
    (appendElement ByteArray.empty) appends leading values suffix elementForward bounded

namespace Sapling

theorem encode_wellFormed {v : Value} {out : Payloads} (h : encode v = .ok out) :
    v.WellFormed := by
  unfold encode at h
  split at h
  · assumption
  · contradiction

open Zcash.Pools.Sapling.WireV5

private theorem effect_source (v : Value) (ok : v.WellFormed) :
    ∃ e, Exact EffectsSpec (Payloads.cursor (appendEffects .empty v)) e ∧
      e.spends.map (Spend.View.materialize (appendEffects .empty v)) = v.spends ∧
      e.outputs.map (Output.View.materialize (appendEffects .empty v)) = v.outputs := by
  let p := appendCounted .empty Spend.append v.spends
  let f := appendEffects .empty v
  obtain ⟨suf, eq⟩ := (InFrame.last f).before
    (appendCounted_prefix _ _ Output.append_prefix p v.outputs)
  obtain ⟨spends, s, es⟩ := appendCounted_views_with_suffix Spend.ViewWireSpec Spend.WireSpec
    Spend.append Spend.View.materialize Spend.append_prefix Spend.elementMinimum (fun h => h)
    .empty suf v.spends (fun l r x _ => Spend.append_value_spec_with_suffix l r x trivial) ok.1
  rw [eq] at s es
  obtain ⟨outputs, o, eo⟩ := appendCounted_views_with_suffix Output.ViewWireSpec Output.WireSpec
    Output.append Output.View.materialize Output.append_prefix Output.elementMinimum (fun h => h)
    p .empty v.outputs (fun l r x m => Output.append_value_spec_with_suffix l r x (ok.2.2.2.1 x m))
    ok.2.1
  rw [ByteArray.append_empty] at o eo
  exact ⟨⟨spends,outputs⟩, ⟨atOut f p, s, o⟩, es, eo⟩

set_option maxHeartbeats 800000 in
private theorem auth_source (v : Value) (ok : v.WellFormed) :
    ∃ a, Exact (AuthSpec v.spends.length v.outputs.length) (Payloads.cursor (appendAuth .empty v.auth)) a ∧
      a.materialize (appendAuth .empty v.auth) = v.auth := by
  obtain ⟨_, _, _, _, anch, np, ps, ns, ss, no, os, bind⟩ := ok
  let p := match v.auth.anchor with | none => ByteArray.empty | some b => appendBytes .empty b
  let q := appendElements appendBytes p v.auth.spendProofs
  let r := appendElements Signature.append q v.auth.spendSigs
  let s := appendElements appendBytes r v.auth.outputProofs
  let f := appendAuth .empty v.auth
  have fs := (InFrame.last f).before (Signature.append_prefix s v.auth.binding)
  have fr := fs.before (appendElements_prefix _ _ appendBytes_prefix r v.auth.outputProofs)
  have fq := fr.before (appendElements_prefix _ _ Signature.append_prefix q v.auth.spendSigs)
  have fp := fq.before (appendElements_prefix _ _ appendBytes_prefix p v.auth.spendProofs)
  have anchor : ∃ a, AnchorSpec v.spends.length (Payloads.cursor f) a (atOut f p) ∧
      a.map (·.extract f) = v.auth.anchor := by
    unfold AnchorSpec
    split
    next h =>
      rw [ite_eq_left h] at anch
      exact ⟨none, ⟨rfl, by simp [p, anch, atOut, Payloads.cursor]⟩, anch.symm⟩
    next h =>
      rw [ite_eq_right h] at anch
      cases ha : v.auth.anchor with
      | none => simp [ha] at anch
      | some b =>
        have pe : p = appendBytes .empty b := by simp [p, ha]
        rw [pe] at fp ⊢
        obtain ⟨a, bs, eq⟩ := fixed_frame 32 .empty b f (by simpa [ha] using anch) fp
        exact ⟨some a, ⟨a,rfl,bs⟩, by simp [eq]⟩
  obtain ⟨a, ah, ae⟩ := anchor
  obtain ⟨sp, sh, se⟩ := proof_frames p _ f ps fq
  obtain ⟨sg, gh, ge⟩ := signature_frames q _ f ss fr
  obtain ⟨op, oh, oe⟩ := proof_frames r _ f os fs
  obtain ⟨b, bh, be⟩ := signature_frame s _ f bind (InFrame.last f)
  rw [np] at sh
  rw [ns] at gh
  rw [no] at oh
  refine ⟨⟨a, sp, sg, op, b⟩, ⟨_,_,_,_,ah, sh, gh, oh, bh⟩, ?_⟩
  simp only [Auth.materialize, show appendAuth .empty v.auth = f from rfl, ae, se, ge, oe, be]

theorem encode_source {v : Value} {out : Payloads} (h : encode v = .ok out) :
    ∃ w, BodySpec (Payloads.cursor out.effect) (Payloads.cursor out.auth) w ∧
      w.materialize out.effect out.auth = v := by
  have ok := encode_wellFormed h
  simp only [encode, ite_eq_left ok, Except.ok.injEq] at h
  subst out
  obtain ⟨e, effect, es, eo⟩ := effect_source v ok
  obtain ⟨a, auth, ea⟩ := auth_source v ok
  have ns : e.spends.length = v.spends.length := by simpa using congrArg List.length es
  have no : e.outputs.length = v.outputs.length := by simpa using congrArg List.length eo
  rw [← ns, ← no] at auth
  refine ⟨⟨e,a⟩, ⟨effect, ?_, auth⟩, by simp [View.materialize, es, eo, ea]⟩
  simpa only [Present, Effects.cost, ns, no] using ok.2.2.1

theorem encode_readback {v : Value} {out : Payloads} (h : encode v = .ok out)
    {cap : Nat} (fits : v.spends.length + v.outputs.length ≤ cap) :
    ∃ w, decode cap (Payloads.cursor out.effect) (Payloads.cursor out.auth) = .ok w ∧
      w.materialize out.effect out.auth = v := by
  obtain ⟨w, s, rfl⟩ := encode_source h
  exact ⟨w, (decode_iff ..).mpr ⟨s, by simpa [View.materialize, Effects.cost] using fits⟩, rfl⟩

end Sapling

namespace Protocol

theorem encode_wellFormed {pool : Pool} {v : Value} {out : Payloads}
    (h : encode pool v = .ok out) : v.WellFormed pool := by
  unfold encode at h
  split at h
  · assumption
  · contradiction

open Zcash.Pools.Orchard.WireV5

private theorem effect_source {pool : Pool} (v : Value) (ok : v.WellFormed pool) :
    ∃ e, Exact EffectsSpec (Payloads.cursor (appendEffects .empty v)) e ∧
      e.actions.map (Action.View.materialize (appendEffects .empty v)) = v.actions ∧
      e.flags = some v.flags := by
  let p := appendCounted .empty Action.append v.actions
  let f := appendEffects .empty v
  obtain ⟨suf, eq⟩ := (InFrame.last f).before (appendLE_prefix p 1 v.flags.toNat)
  obtain ⟨acts, s, es⟩ := appendCounted_views_with_suffix Action.ViewWireSpec Action.WireSpec
    Action.append Action.View.materialize Action.append_prefix Action.elementMinimum (fun h => h)
    .empty suf v.actions (fun l r x m => Action.append_value_spec_with_suffix l r x (ok.2.2.1 x m)) ok.1
  rw [eq] at s es
  have pos : 0 < acts.length := by rw [← List.length_map (f := Action.View.materialize f), es]; exact ok.2.1
  have flags : LESpec 1 (atOut f p) v.flags.toNat (atOut f f) := by
    have bs := appendLE_spec_with_suffix p 1 v.flags.toNat .empty v.flags.toNat_lt
    rw [ByteArray.append_empty] at bs
    simpa only [atOut, f, appendEffects, p, appendLE_size, ByteArray.size_empty, Nat.add_zero] using bs
  exact ⟨⟨acts,some v.flags⟩, ⟨atOut f p, s, by
    simp only [FlagsSpec, ite_eq_right (Nat.ne_of_gt pos)]; exact ⟨v.flags,rfl,flags⟩⟩, es, rfl⟩

set_option maxHeartbeats 800000 in
private theorem auth_source {pool : Pool} (v : Value) (ok : v.WellFormed pool) :
    ∃ a, Exact (AuthSpec v.actions.length) (Payloads.cursor (appendAuth .empty v.auth)) a ∧
      a.materialize (appendAuth .empty v.auth) = v.auth ∧ a.proof.length = proofSize v.actions.length := by
  obtain ⟨_, _, _, _, anch, bound, size, ns, ss, bind⟩ := ok
  let p := appendBytes .empty v.auth.anchor
  let q := appendVarBytes p v.auth.proof
  let r := appendElements Signature.append q v.auth.actionSigs
  let f := appendAuth .empty v.auth
  have fr := (InFrame.last f).before (Signature.append_prefix r v.auth.binding)
  have fq := fr.before (appendElements_prefix _ _ Signature.append_prefix q v.auth.actionSigs)
  have fp := fq.before (appendVarBytes_prefix p v.auth.proof)
  obtain ⟨anchor, ah, ae⟩ := fixed_frame 32 .empty _ f anch fp
  obtain ⟨suf, eq⟩ := fq
  obtain ⟨proof, ph, pe⟩ := appendVarBytes_in_frame p _ suf f bound eq
  obtain ⟨sigs, sh, se⟩ := signature_frames q _ f ss fr
  obtain ⟨b, bh, be⟩ := signature_frame r _ f bind (InFrame.last f)
  rw [ns] at sh
  refine ⟨⟨anchor,proof,sigs,b⟩, ⟨_,_,_,ah,ph,sh,bh⟩, ?_, ?_⟩
  · simp only [Auth.materialize, show appendAuth .empty v.auth = f from rfl, ae, pe, se, be]
  · obtain ⟨_, _, pre, src⟩ := ph
    have valid := bytesSpec_span_valid src
    rw [pre.consumes.bytes_eq] at valid
    exact (Span.extract_size valid).symm.trans ((congrArg ByteArray.size pe).trans size)

theorem encode_source {pool : Pool} {v : Value} {out : Payloads} (h : encode pool v = .ok out) :
    ∃ w, BodySpec pool (Payloads.cursor out.effect) (Payloads.cursor out.auth) w ∧
      w.materialize out.effect out.auth = v := by
  have ok := encode_wellFormed h
  simp only [encode, ite_eq_left ok, Except.ok.injEq] at h
  subst out
  obtain ⟨e, effect, es, ef⟩ := effect_source v ok
  obtain ⟨a, auth, ea, size⟩ := auth_source v ok
  have ns : e.actions.length = v.actions.length := by simpa using congrArg List.length es
  rw [← ns] at auth size
  refine ⟨⟨e,a⟩, ⟨effect, ?_, auth, size⟩, by simp [View.materialize, es, ef, ea]⟩
  simp only [Present, ns, ef]
  exact ⟨ok.2.1, ok.2.2.2.1⟩

theorem encode_readback {pool : Pool} {v : Value} {out : Payloads} (h : encode pool v = .ok out)
    {cap : Nat} (fits : v.actions.length ≤ cap) :
    ∃ w, decode pool cap (Payloads.cursor out.effect) (Payloads.cursor out.auth) = .ok w ∧
      w.materialize out.effect out.auth = v := by
  obtain ⟨w, s, rfl⟩ := encode_source h
  exact ⟨w, (decode_iff ..).mpr ⟨s, by simpa [View.materialize] using fits⟩, rfl⟩

end Protocol
end Zcash.Transaction.V7.Shielded
