module

public import Zcash.Experimental.NU8.Resources.TransportJson
public import Zcash.Runtime.NU8MixedShieldedWire
public import Zcash.Runtime.V7PQDriver
public import Zcash.Runtime.NU8OldScript

@[expose] public section

namespace Zcash.Runtime.NU8ResourceTransport
open Zcash.Experimental.NU8.Resources.Transport

/-- The selected mixed-shielded request limit is the actual runtime field,
not a consensus limit. LocalWidths remains a separate schema obligation. -/
theorem mixed_request_capacity {jobs : List Lean.Json} {source : List Shape}
    (widths : LocalWidths jobs source)
    (fit : lines source ≤ NU8MixedShieldedWire.productionLimits.requestBytes) :
    encode NU8MixedShieldedWire.productionLimits.requestBytes 0 [] (jsonLines jobs) =
      .completed (jsonLines jobs) :=
  source_fits_request widths fit

theorem mixed_extent_capacity {jobs : List Lean.Json} {source : List Extent}
    (checked : checkWidths jobs (shapes source) = true)
    (fit : requestBytes source ≤ NU8MixedShieldedWire.productionLimits.requestBytes) :
    encode NU8MixedShieldedWire.productionLimits.requestBytes 0 [] (jsonLines jobs) =
      .completed (jsonLines jobs) := by
  apply checked_source_fits_request checked
  simpa only [shapes_lines] using fit

/-- The PQ and old-Script guards run on each fully rendered observation,
without the JSONL newline used by mixed-shielded requests. -/
def observationBytes (j : Lean.Json) : Nat := j.compress.utf8ByteSize

theorem pq_retention_guard {used : Nat} {j : Lean.Json}
    (fit : used + observationBytes j ≤ V7PQ.maxBytes) :
    ¬ V7PQ.maxBytes < used + observationBytes j := Nat.not_lt_of_ge fit

theorem old_retention_guard {used : Nat} {j : Lean.Json}
    (fit : used + observationBytes j ≤ NU8OldScript.maxTranscriptBytes) :
    ¬ NU8OldScript.maxTranscriptBytes < used + observationBytes j := Nat.not_lt_of_ge fit

end Zcash.Runtime.NU8ResourceTransport
