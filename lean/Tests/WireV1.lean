module

import Zcash.Transaction.V1.LocalityProofs
meta import Zcash.Transaction.V1.LocalityProofs

namespace Tests.WireV1

open Zcash.Encoding.Fields
open Zcash.Transaction
open Zcash.Transaction.V1
open Zcash.Types

private def cursor (bytes : ByteArray) : Cursor :=
  { bytes, position := 0, limit := bytes.size }

private def v1 : VersionWord.Word := { original := UInt32.ofNat 1 }

-- Empty transparent vectors are syntactically valid V1 representation.
private def emptyWire : ByteArray :=
  ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def emptyValue : Value :=
  { version := v1, inputs := [], outputs := [], lockTime := 0 }

private def parsesEmpty : Bool :=
  match decodeExact (cursor emptyWire) with
  | .ok view => view.materialize == emptyValue
  | .error _ => false

#guard parsesEmpty
#guard encode emptyValue == some emptyWire

-- Raw grammar intentionally retains a negative i64 output rather than applying
-- monetary validity in the framing codec.
private def negativeOutputWire : ByteArray :=
  ByteArray.mk #[
    1, 0, 0, 0,
    0,
    1,
    255, 255, 255, 255, 255, 255, 255, 255,
    0,
    0, 0, 0, 0]

private def negativeOutputValue : Value :=
  { version := v1
    inputs := []
    outputs := [{ value := -1, scriptPubKey := ByteArray.empty }]
    lockTime := 0 }

private def parsesNegativeOutput : Bool :=
  match decodeExact (cursor negativeOutputWire) with
  | .ok view => view.materialize == negativeOutputValue
  | .error _ => false

#guard parsesNegativeOutput
#guard encode negativeOutputValue == some negativeOutputWire
-- The raw grammar also preserves the most-negative two's-complement i64.
private def minimumI64OutputWire : ByteArray :=
  ByteArray.mk #[
    1, 0, 0, 0,
    0,
    1,
    0, 0, 0, 0, 0, 0, 0, 128,
    0,
    0, 0, 0, 0]

private def minimumI64OutputValue : Value :=
  { version := v1
    inputs := []
    outputs := [{ value := -9_223_372_036_854_775_808, scriptPubKey := ByteArray.empty }]
    lockTime := 0 }

private def parsesMinimumI64Output : Bool :=
  match decodeExact (cursor minimumI64OutputWire) with
  | .ok view => view.materialize == minimumI64OutputValue
  | .error _ => false

#guard parsesMinimumI64Output
#guard encode minimumI64OutputValue == some minimumI64OutputWire


-- A fixed source range witness: the parser stops before this unrelated suffix.
private def prefixAndSuffix : ByteArray :=
  ByteArray.mk #[
    1, 0, 0, 0,
    1,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    2, 0, 0, 0,
    3, 170, 187, 204,
    255, 255, 255, 255,
    1,
    5, 0, 0, 0, 0, 0, 0, 0,
    2, 81, 172,
    0x78, 0x56, 0x34, 0x12,
    153]

private def prefixLocal : Bool :=
  match decodePrefix (cursor prefixAndSuffix) with
  | .ok (view, next) =>
      match view.inputs, view.outputs with
      | [input], [output] =>
          view.span.start == 0 && view.span.stop == 65 && next.position == 65 &&
          input.previousOutput.hash == BitVec.ofNat 256 1 &&
          input.previousOutput.index == UInt32.ofNat 2 &&
          input.sequence == UInt32.ofNat 0xffffffff &&
          Hash32.toWireBytes input.previousOutput.hash == prefixAndSuffix.extract 5 37 &&
          Hash32.ofWireBytes (prefixAndSuffix.extract 5 37) == some input.previousOutput.hash &&
          input.scriptSig.extract view.bytes == ByteArray.mk #[170, 187, 204] &&
          output.scriptPubKey.extract view.bytes == ByteArray.mk #[81, 172]
      | _, _ => false
  | .error _ => false

#guard prefixLocal

private def rejectsTrailingSuffix : Bool :=
  match decodeExact (cursor prefixAndSuffix) with
  | .error (.malformed .trailingBytes) => true
  | _ => false

#guard rejectsTrailingSuffix

-- The same independently authored transaction occupies [3, 68) in both
-- buffers. Bytes on both sides change, and the replacement hides some suffix
-- bytes beyond its (different) limit.
private def localitySource : Cursor :=
  ⟨⟨#[0xde, 0xad, 0xbe]⟩ ++ prefixAndSuffix, 3, 69⟩

private def localityReplacement : Cursor :=
  ⟨⟨#[0x01, 0x23, 0x45]⟩ ++ prefixAndSuffix.extract 0 65 ++
    ⟨#[0xe1, 0xf2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩, 3, 80⟩

private def localityView (source : Cursor) : View :=
  { cursor := source
    span := ⟨3, 68⟩
    version := v1
    inputs := [⟨⟨1, 2⟩, ⟨45, 48⟩, 0xffffffff⟩]
    outputs := [⟨5, ⟨62, 64⟩⟩]
    lockTime := 0x12345678 }

private def localityValue : Value :=
  { version := v1
    inputs := [⟨⟨1, 2⟩, ⟨#[170, 187, 204]⟩, 0xffffffff⟩]
    outputs := [⟨5, ⟨#[81, 172]⟩⟩]
    lockTime := 0x12345678 }

#guard match decodePrefix localitySource, decodePrefix localityReplacement with
  | .ok (old, oldNext), .ok (replacement, next) =>
    old == localityView localitySource && replacement == localityView localityReplacement &&
      old.materialize == localityValue && replacement.materialize == localityValue &&
      oldNext == { localitySource with position := 68 } &&
      next == { localityReplacement with position := 68 }
  | _, _ => false

#guard
  let restricted := { localityReplacement with limit := 68 }
  match decodeExact restricted, decodeExact localityReplacement with
  | .ok view, .error (.malformed .trailingBytes) =>
    view == localityView restricted && view.materialize == localityValue
  | _, _ => false

example (parsed : decodePrefix localitySource =
    .ok (localityView localitySource, { localitySource with position := 68 })) :
    decodeExact { localityReplacement with limit := 68 } =
      .ok (localityView { localityReplacement with limit := 68 }) := by
  have frame : localitySource.Replacement { localitySource with position := 68 } localityReplacement := by
    refine ⟨by decide, rfl, by decide, ?_⟩
    exact (Span.agrees_iff_extract_eq (span := ⟨3, 68⟩)
      (show 3 ≤ 68 ∧ 68 ≤ localitySource.bytes.size by decide)
      (show 3 ≤ 68 ∧ 68 ≤ localityReplacement.bytes.size by decide)).2 (by decide)
  exact (decodeExact_restrict_to_prefix parsed frame).1

-- CompactSize count encodings must be canonical even for empty vectors.
private def nonCanonicalCount : ByteArray :=
  ByteArray.mk #[1, 0, 0, 0, 253, 0, 0, 0, 0, 0, 0]

private def rejectsNonCanonicalCount : Bool :=
  match decodeExact (cursor nonCanonicalCount) with
  | .error (.malformed .nonCanonical) => true
  | _ => false

#guard rejectsNonCanonicalCount

-- The exact decoded original word is returned with an unsupported body result.
private def unsupportedVersion : ByteArray :=
  ByteArray.mk #[2, 0, 0, 0]

private def preservesUnsupportedWord : Bool :=
  match decodePrefix (cursor unsupportedVersion) with
  | .error (.unsupportedVersion word) => word.original == UInt32.ofNat 2
  | _ => false

#guard preservesUnsupportedWord

-- A flagged raw-one header is retained but never interpreted as a V1 body.
private def flaggedRawOne : ByteArray :=
  ByteArray.mk #[1, 0, 0, 128]

private def preservesFlaggedRawOne : Bool :=
  match decodePrefix (cursor flaggedRawOne) with
  | .error (.unsupportedVersion word) => word.original == UInt32.ofNat 0x80000001
  | _ => false

#guard preservesFlaggedRawOne

-- An explicit local resource budget is visibly distinct from malformed bytes.
private def oneMinimalInput : ByteArray :=
  ByteArray.mk #[
    1, 0, 0, 0,
    1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0,
    0,
    0, 0, 0, 0,
    0,
    0, 0, 0, 0]

private def refusesSmallBudget : Bool :=
  match decodePrefixWithBudget { inputs := 0, outputs := 0 } (cursor oneMinimalInput) with
  | .error .resourceRefused => true
  | _ => false

#guard refusesSmallBudget

end Tests.WireV1
