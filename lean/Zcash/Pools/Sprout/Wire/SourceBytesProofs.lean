import Zcash.Encoding.Fields.ReconstructionProofs
import Zcash.Pools.Sprout.Wire.Proofs

namespace Zcash.Pools.Sprout.Wire

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

private theorem appendLE_prepend (prefixBytes out : ByteArray) (width value : Nat) :
    appendLE (prefixBytes ++ out) width value = prefixBytes ++ appendLE out width value := by
  rw [appendLE_prefix (prefixBytes ++ out), appendLE_prefix out, ByteArray.append_assoc]

/-- Appending one record preserves the bytes already written. -/
theorem append_prefix (out : ByteArray) (value : Value) :
    append out value = out ++ append ByteArray.empty value := by
  calc
    append out value = append (out ++ ByteArray.empty) value := by simp
    _ = out ++ append ByteArray.empty value := by
      simp only [append, appendUInt64, Hash32.appendWireBytes, appendLE_prepend,
        ByteArray.fastAppend_eq, ByteArray.append_assoc]

theorem encode_eq_some_iff (value : Value) (bytes : ByteArray) :
    encode value = some bytes ↔ value.WellFormed ∧ append ByteArray.empty value = bytes := by
  by_cases shaped : value.WellFormed <;> simp [encode, shaped]

private theorem replayUInt64 {start cursor next : Cursor} {out : ByteArray} {word : UInt64}
    (replay : AppendReplay start cursor out) (source : UInt64WireSpec cursor word next) :
    AppendReplay start next (appendUInt64 out word) := by
  have original := UInt64WireSpec.source_extract source
  obtain ⟨_, le, _⟩ := source
  exact replay.fixed le.1 (appendLE_prefix out 8 word.toNat) original

private theorem replayHash32 {start cursor next : Cursor} {out : ByteArray} {hash : Hash32}
    (replay : AppendReplay start cursor out) (source : Hash32WireSpec cursor hash next) :
    AppendReplay start next (hash.appendWireBytes out) := by
  have original := Hash32WireSpec.source_extract_eq_appendLE source
  obtain ⟨_, le, _⟩ := source
  exact replay.fixed le.1 (appendHash32_prefix out hash) original

private theorem replayOpaque {start cursor next : Cursor} {out : ByteArray} {span : Span} {width : Nat}
    (replay : AppendReplay start cursor out) (source : BytesSpec width cursor span next) :
    AppendReplay start next (out.fastAppend (span.extract start.bytes)) := by
  apply replay.fixed source.1 (ByteArray.fastAppend_eq ..)
  rw [replay.sameBytes] at ⊢
  exact (replay.sameBytes ▸ bytesSpec_extract source).symm

/-- The writer recovers precisely the consumed 1,802 original bytes, including
all opaque fields and both unsigned words in their original order. -/
theorem ViewWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    append ByteArray.empty (View.materialize cursor.bytes view) =
      cursor.bytes.extract cursor.position next.position := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    old, new, anchor, nullifier0, nullifier1, commitment0, commitment1,
    ephemeral, random, mac0, mac1, proof, ciphertext0, ciphertext1⟩ := source
  have words := replayUInt64 (replayUInt64 (AppendReplay.initial cursor) old) new
  have nullifiers := replayHash32 (replayHash32 (replayHash32 words anchor) nullifier0) nullifier1
  have commitments := replayHash32 (replayHash32 nullifiers commitment0) commitment1
  have keys := replayHash32 (replayHash32 commitments ephemeral) random
  have macs := replayHash32 (replayHash32 keys mac0) mac1
  have allBytes := replayOpaque (replayOpaque (replayOpaque macs proof) ciphertext0) ciphertext1
  exact allBytes.original

/-- Checked re-encoding reconstructs the exact original description, not its
surrounding bytes. -/
theorem ViewWireSpec.encode_original {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    encode (View.materialize cursor.bytes view) = some (view.span.extract cursor.bytes) := by
  refine (encode_eq_some_iff _ _).2 ⟨source.materialize_wellFormed, ?_⟩
  simpa only [Span.extract, source.1, source.2.1] using source.append_reconstruct

end Zcash.Pools.Sprout.Wire
