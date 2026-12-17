module

import Zcash.Transaction.Envelope.Exec

namespace Tests.WireEnvelope

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Transaction.Envelope

private def exact (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩

private def failure (result : Except Error α) : Option Error :=
  match result with
  | .error error => some error
  | .ok _ => none

-- Keep arbitrary flagged groups, including zero; don't require a recognized body.
example : (readExact (exact ⟨#[3, 0, 0, 128, 0, 0, 0, 0]⟩)).toOption.map View.value =
    some ⟨⟨0x80000003⟩, some 0⟩ := by decide

example : (readExact (exact ⟨#[3, 0, 0, 128, 0xff, 0x56, 0x34, 0x12]⟩)).toOption.map View.value =
    some ⟨⟨0x80000003⟩, some 0x123456ff⟩ := by decide

example : failure (readExact (exact ⟨#[3, 0, 0, 128, 112, 130, 196]⟩)) =
    some (.group .truncated) := by decide

example : failure (readExact (exact ⟨#[3, 0, 0]⟩)) = some (.version .truncated) := by decide

example : encode ⟨⟨0x80000003⟩, none⟩ = none ∧ encode ⟨⟨3⟩, some 0⟩ = none := by decide

private def offsetEnvelope : ByteArray := ⟨#[0x72, 0x11, 0xff, 0xff, 0xff, 0x7f, 0xae, 0xb2]⟩

example : (read ⟨offsetEnvelope, 2, 8⟩).toOption.map (fun (view, next) =>
    (view.value.version.raw, view.versionSpan, view.groupSpan, next.position)) =
    some (0x7fffffff, ⟨2, 6⟩, none, 6) := by decide

example : failure (readExact ⟨offsetEnvelope, 2, 8⟩) = some .trailingBytes := by decide

end Tests.WireEnvelope
