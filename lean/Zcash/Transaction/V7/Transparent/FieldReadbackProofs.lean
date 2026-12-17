module

public import Zcash.Transaction.V7.Transparent.Writer
public import Zcash.Transaction.Transparent.Wire.ValueReadbackProofs
public import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Transaction.V7.Transparent
open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

def InFrame (out frame : ByteArray) := ∃ rest, out ++ rest = frame

theorem InFrame.before {out next frame data : ByteArray}
    (h : InFrame next frame) (written : next = out ++ data) : InFrame out frame := by
  obtain ⟨suffix, eq⟩ := h
  exact ⟨data ++ suffix, by rw [← ByteArray.append_assoc, ← written, eq]⟩

theorem InFrame.last (frame : ByteArray) : InFrame frame frame := ⟨.empty, by simp⟩

def atOut (frame out : ByteArray) : Cursor := ⟨frame, out.size, frame.size⟩

theorem hash_frame (out frame : ByteArray) (hash : Hash32)
    (fr : InFrame (hash.appendWireBytes out) frame) :
    Hash32WireSpec (atOut frame out) hash (atOut frame (hash.appendWireBytes out)) := by
  obtain ⟨suffix, eq⟩ := fr
  have bound : hash.toNat < 256 ^ 32 := by
    have power : 2 ^ 256 = 256 ^ 32 := by decide
    rw [← power]
    exact hash.isLt
  have source := appendLE_spec_with_suffix out 32 hash.toNat suffix bound
  have rawEq : appendLE out 32 hash.toNat ++ suffix = frame := by simpa [Hash32.appendWireBytes] using eq
  rw [rawEq] at source
  have sizeEq : out.size + 32 + suffix.size = frame.size := by
    simpa [Hash32.appendWireBytes, appendLE_size, ByteArray.size_append] using congrArg ByteArray.size eq
  exact ⟨hash.toNat, by simpa [atOut, Hash32.appendWireBytes, appendLE_size, sizeEq] using source, by simp⟩

theorem le_frame (out frame : ByteArray) (width value : Nat)
    (bound : value < 256 ^ width) (fr : InFrame (appendLE out width value) frame) :
    LESpec width (atOut frame out) value (atOut frame (appendLE out width value)) := by
  obtain ⟨suffix, eq⟩ := fr
  have source := appendLE_spec_with_suffix out width value suffix bound
  rw [eq] at source
  have sizeEq : (appendLE out width value).size + suffix.size = frame.size := by
    simpa [ByteArray.size_append] using congrArg ByteArray.size eq
  rw [sizeEq] at source
  simpa only [atOut, appendLE_size] using source

theorem i64_frame (out frame : ByteArray) (value : Int)
    (bound : I64InRange value) (fr : InFrame (appendI64 out value) frame) :
    I64Spec (atOut frame out) value (atOut frame (appendI64 out value)) := by
  obtain ⟨suffix, eq⟩ := fr
  have source := appendI64_spec_with_suffix out value suffix bound
  rw [eq] at source
  have sizeEq : (appendI64 out value).size + suffix.size = frame.size := by
    simpa [ByteArray.size_append] using congrArg ByteArray.size eq
  rw [sizeEq] at source
  simpa only [atOut, appendI64_size] using source

theorem uint32_frame (out frame : ByteArray) (value : UInt32)
    (fr : InFrame (appendUInt32 out value) frame) :
    UInt32WireSpec (atOut frame out) value (atOut frame (appendUInt32 out value)) := by
  refine ⟨value.toNat, ?_, UInt32.ofNat_toNat.symm⟩
  exact le_frame out frame 4 value.toNat (by simpa [UInt32.size] using value.toNat_lt_size) fr

theorem appendInput_prefix (out : ByteArray) (x : Input) :
    appendInput out x = out ++ appendInput .empty x := by
  unfold appendInput
  rw [appendUInt32_prefix, appendUInt32_prefix, Hash32.appendWireBytes_eq,
    appendUInt32_prefix, appendUInt32_prefix, Hash32.appendWireBytes_eq]
  simp only [ByteArray.empty_append]
  rw [appendUInt32_prefix (appendUInt32 x.previousOutput.hash.toWireBytes x.previousOutput.index),
    appendUInt32_prefix x.previousOutput.hash.toWireBytes]
  simp [ByteArray.append_assoc]

theorem appendPQ_prefix (out : ByteArray) (x : PQOutput) :
    appendPQ out x = out ++ appendPQ .empty x := by
  unfold appendPQ
  rw [Hash32.appendWireBytes_eq, appendLE_prefix, appendLE_prefix, appendI64_prefix,
    Hash32.appendWireBytes_eq, appendLE_prefix, appendLE_prefix, appendI64_prefix]
  simp only [ByteArray.empty_append]
  rw [appendLE_prefix (appendLE (appendI64 ByteArray.empty x.value) 1 x.format.toNat),
    appendLE_prefix (appendI64 ByteArray.empty x.value)]
  simp [ByteArray.append_assoc]

theorem appendRecord_prefix (out : ByteArray) (x : AuthValue) :
    appendRecord out x = out ++ appendRecord .empty x := by
  unfold appendRecord
  rw [appendVarBytes_prefix, appendVarBytes_prefix,
    appendVarBytes_prefix, appendVarBytes_prefix]
  simp only [ByteArray.empty_append]
  rw [appendVarBytes_prefix (appendVarBytes ByteArray.empty x.info)]
  simp [ByteArray.append_assoc]

theorem input_frame (out : ByteArray) (x : Input) (frame : ByteArray)
    (fr : InFrame (appendInput out x) frame) :
    ∃ view, InputSpec (atOut frame out) view (atOut frame (appendInput out x)) ∧ view.data = x := by
  let a := x.previousOutput.hash.appendWireBytes out
  let b := appendUInt32 a x.previousOutput.index
  have fb : InFrame b frame := fr.before (appendUInt32_prefix b x.sequence)
  have fa : InFrame a frame := fb.before (appendUInt32_prefix a x.previousOutput.index)
  exact ⟨⟨out.size, x⟩, ⟨rfl, atOut frame a, atOut frame b,
    hash_frame out frame _ fa, uint32_frame a frame _ fb, uint32_frame b frame _ fr⟩, rfl⟩

theorem pq_frame (out : ByteArray) (x : PQOutput) (frame : ByteArray)
    (bound : I64InRange x.value) (fr : InFrame (appendPQ out x) frame) :
    ∃ view, PQSpec (atOut frame out) view (atOut frame (appendPQ out x)) ∧ view.data = x := by
  let a := appendI64 out x.value
  let b := appendLE a 1 x.format.toNat
  let d := appendLE b 1 x.scheme.toNat
  have fd : InFrame d frame := fr.before (by change x.commitment.appendWireBytes d = _; rw [Hash32.appendWireBytes_eq])
  have fb : InFrame b frame := fd.before (appendLE_prefix b 1 x.scheme.toNat)
  have fa : InFrame a frame := fb.before (appendLE_prefix a 1 x.format.toNat)
  exact ⟨⟨out.size, x⟩, ⟨rfl, atOut frame a, atOut frame b, atOut frame d,
    i64_frame out frame _ bound fa,
    le_frame a frame 1 _ (by simpa using x.format.toNat_lt) fb,
    le_frame b frame 1 _ (by simpa using x.scheme.toNat_lt) fd,
    hash_frame d frame _ fr⟩, rfl⟩

theorem varbytes_frame (out payload frame : ByteArray)
    (bounded : payload.size ≤ maxCompactSize64) (fr : InFrame (appendVarBytes out payload) frame) :
    ∃ span, VarBytesSpec (atOut frame out) span (atOut frame (appendVarBytes out payload)) ∧
      span.extract frame = payload := by
  obtain ⟨suffix, eq⟩ := fr
  have source := appendVarBytes_spec_with_suffix out payload suffix bounded
  dsimp at source
  rw [eq] at source
  have sizeEq : (appendVarBytes out payload).size + suffix.size = frame.size := by
    simpa [ByteArray.size_append] using congrArg ByteArray.size eq
  rw [sizeEq] at source
  exact ⟨_, source⟩

theorem record_frame (out : ByteArray) (x : AuthValue) (frame : ByteArray)
    (ok : x.WellFormed) (fr : InFrame (appendRecord out x) frame) :
    ∃ s, RecordSpec (atOut frame out) s (atOut frame (appendRecord out x)) ∧ s.materialize frame = x := by
  obtain ⟨script, ss, scriptEq⟩ := varbytes_frame (appendVarBytes out x.info) x.scriptSig frame ok.2.2 fr
  have fi : InFrame (appendVarBytes out x.info) frame := fr.before (appendVarBytes_prefix _ _)
  obtain ⟨info, ispec, infoEq⟩ := varbytes_frame out x.info frame ok.1 fi
  have valid : info.ValidFor frame := by
    obtain ⟨k, a, pre, bs⟩ := ispec
    simpa only [pre.consumes.bytes_eq, atOut] using bytesSpec_span_valid bs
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
  exact ⟨⟨info, script⟩, ⟨⟨_, ispec, ss⟩, by
    change Metadata info.length (byteAt frame info.start)
    rw [len, first]; exact ok.2.1⟩, by cases x; simp [Record.materialize, infoEq, scriptEq]⟩

end Zcash.Transaction.V7.Transparent
