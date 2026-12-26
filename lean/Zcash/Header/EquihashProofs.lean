module

public import Zcash.Header.Equihash
public import Zcash.Header.Wire.RefinementProofs
public import Zcash.Encoding.Fields.LocalityProofs
public import Zcash.Primitives.Equihash.Proofs

@[expose] public section

namespace Zcash.Header.Equihash

open Zcash.Encoding.Fields
open Zcash.Primitives.Equihash (verifyProfile_iff)

/-- Source geometry for any bounded cursor. `fixedSpan` ends at the original nonce end;
    the solution starts after its canonical CompactSize framing and ends at the header end. -/
theorem original_extents {cursor : Cursor} {view : Wire.View} {next : Cursor}
    (wire : Wire.RawHeaderWireSpec cursor view next) :
    (fixedSpan view).ValidFor cursor.bytes ∧ view.solution.ValidFor cursor.bytes ∧
      (fixedSpan view).start = cursor.position ∧ view.nonce.start = cursor.position + 108 ∧
      (fixedSpan view).stop = view.nonce.stop ∧ (fixedSpan view).stop = cursor.position + 140 ∧
      view.solution.start = cursor.position + 140 + compactSizeWidth view.solution.length ∧
      view.solution.stop = next.position := by
  obtain ⟨afterVersion, afterParent, afterMerkle, afterCommitment, afterTime, afterBits, afterNonce,
    afterLength, _, _, _, _, _, _, nonce, len, sol⟩ := wire.field_preservation
  obtain ⟨inputEnd, input, start⟩ := wire.equihash_input_prefix
  have hstart := input.position_eq
  have hn := nonce.1.position_eq
  have hl := len.consumes.position_eq
  have hnsize := nonce.1.nextValid
  have afterLenBytes : afterLength.bytes = cursor.bytes :=
    sol.1.bytes_eq.symm.trans wire.consumes.bytes_eq
  have afterNonceBytes : afterNonce.bytes = cursor.bytes :=
    len.consumes.bytes_eq.symm.trans afterLenBytes
  have hbpos : afterBits.position = view.nonce.start := nonce.2.1.symm
  have hstop : view.nonce.stop = cursor.position + 140 := by
    rw [nonce.2.2, hn, hbpos, ← start, hstart]
    rfl
  have hfits : view.nonce.stop ≤ cursor.bytes.size := by
    rw [nonce.2.2, ← afterNonceBytes]
    exact hnsize.1.trans hnsize.2
  have hsolution := bytesSpec_span_valid sol
  rw [afterLenBytes] at hsolution
  have hlength : view.solution.start = cursor.position + 140 + compactSizeWidth view.solution.length := by
    rw [sol.2.1, hl, ← nonce.2.2, hstop]
  have fixed : fixedSpan view = ⟨cursor.position, cursor.position + 140⟩ := by
    simp [fixedSpan, wire.start_eq, Wire.fixedPrefixLength]
  rw [fixed]
  exact ⟨⟨Nat.le_add_right _ _, hstop ▸ hfits⟩, hsolution, rfl,
    by simpa [Wire.equihashInputPrefixLength] using start.symm.trans hstart,
    hstop.symm, rfl, hlength, sol.2.2⟩

theorem original_sizes {cursor : Cursor} {view : Wire.View} {next : Cursor}
    (wire : Wire.RawHeaderWireSpec cursor view next) :
    (fixedBytes view).size = 140 ∧ (solutionBytes view).size = view.solution.length := by
  obtain ⟨fixed, solution, _, _, _, _, _, _⟩ := original_extents wire
  have source : view.bytes = cursor.bytes := by rw [Wire.View.bytes, wire.cursor_eq]
  unfold fixedBytes solutionBytes
  rw [source, Span.extract_size fixed, Span.extract_size solution]
  simp [fixedSpan, Span.length, Wire.fixedPrefixLength]

theorem verifyView_iff {p : Profile} {budget : Nat} {cursor : Cursor} {view : Wire.View} {next : Cursor}
    (adequate : p.count ≤ budget) (wire : Wire.RawHeaderWireSpec cursor view next) :
    verifyView p budget view = .ok true ↔ Source p cursor view next := by
  have sizes := original_sizes wire
  have checked := verifyProfile_iff p budget (fixedBytes view) (solutionBytes view) adequate
  unfold verifyView Source
  simp only [Nat.not_lt_of_ge adequate, ↓reduceIte, wire, true_and]
  by_cases length : view.solution.length = p.solutionBytes
  · simp only [length, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [← checked]
    cases Zcash.Primitives.Equihash.verifyProfile p budget (fixedBytes view) (solutionBytes view) <;>
      simp [Except.mapError]
  · rw [ite_eq_left length, ← checked]
    have he : (solutionBytes view).size ≠ p.solutionBytes := sizes.2 ▸ length
    simp [Zcash.Primitives.Equihash.verifyProfile, Nat.not_lt_of_ge adequate, sizes.1, he]

end Zcash.Header.Equihash
