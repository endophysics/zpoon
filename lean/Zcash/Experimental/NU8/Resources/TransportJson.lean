module

public import Zcash.Experimental.NU8.Resources.Transport
public import Lean.Data.Json

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.Transport

/-- Reference JSONL widths for the generic checked-certificate interface.
The production encoder and its independent selector live in NU8Framing. -/
def jsonLineBytes (j : Lean.Json) : Nat := (j.compress ++ "\n").utf8ByteSize

def jsonLines (jobs : List Lean.Json) : List Nat := jobs.map jsonLineBytes

/-- A schema-specific proof or independent checker must supply each local
rendering bound. This relation does not assume the cumulative frame fits and
is not an external provider assumption. It deliberately exposes the remaining
local encoder obligation instead of identifying an estimate with an encoding. -/
inductive LocalWidths : List Lean.Json → List Shape → Prop where
  | nil : LocalWidths [] []
  | cons {j s js ss} : jsonLineBytes j ≤ s.bound + 1 →
      LocalWidths js ss → LocalWidths (j :: js) (s :: ss)

/-- A per-item checker compares actual local encodings with independently
constructed source bounds. It also checks exact cardinality. This is not a
claim that the source bound is always met by a particular schema. -/
def checkWidths : List Lean.Json → List Shape → Bool
  | [], [] => true
  | j :: js, s :: ss => decide (jsonLineBytes j ≤ s.bound + 1) && checkWidths js ss
  | _, _ => false

theorem checkWidths_sound {jobs : List Lean.Json} {source : List Shape}
    (checked : checkWidths jobs source = true) : LocalWidths jobs source := by
  induction jobs generalizing source with
  | nil =>
    cases source with
    | nil => exact .nil
    | cons s ss => simp [checkWidths] at checked
  | cons j js ih =>
    cases source with
    | nil => simp [checkWidths] at checked
    | cons s ss =>
      simp only [checkWidths, Bool.and_eq_true, decide_eq_true_eq] at checked
      exact .cons checked.1 (ih checked.2)

theorem local_widths_sum {jobs : List Lean.Json} {source : List Shape}
    (widths : LocalWidths jobs source) : (jsonLines jobs).sum ≤ lines source := by
  induction widths with
  | nil => simp [jsonLines, lines]
  | @cons j s js ss h rest ih =>
    simp only [jsonLines, lines, List.map_cons, List.sum_cons] at *
    omega

/-- Once local schema widths are established from the original source, the
finite request guard follows from the source envelope alone. -/
theorem source_fits_request {jobs : List Lean.Json} {source : List Shape} {limit : Nat}
    (widths : LocalWidths jobs source) (fit : lines source ≤ limit) :
    encode limit 0 [] (jsonLines jobs) = .completed (jsonLines jobs) := by
  apply encode_complete_of_fits
  simpa using Nat.le_trans (local_widths_sum widths) fit

theorem checked_source_fits_request {jobs : List Lean.Json} {source : List Shape} {limit : Nat}
    (checked : checkWidths jobs source = true) (fit : lines source ≤ limit) :
    encode limit 0 [] (jsonLines jobs) = .completed (jsonLines jobs) :=
  source_fits_request (checkWidths_sound checked) fit

/-- One LF byte is charged per locally encoded request. -/
theorem actual_line_width (j : Lean.Json) :
    jsonLineBytes j = j.compress.utf8ByteSize + 1 := by
  simp only [jsonLineBytes, String.utf8ByteSize_append]
  rfl

end Zcash.Experimental.NU8.Resources.Transport
