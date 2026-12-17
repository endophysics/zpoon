module

import Zcash.Header.Compact

namespace Tests.HistoricalCompactCoupledCap

open Zcash.Header.Compact

/-- The pinned integer interpretation admits the full unsigned 256-bit
magnitude of 0x2100ffff, independently of the executable refinement. -/
theorem exponent_33_source_target : SourceCompactTarget 0x2100ffff (65535 * 256 ^ 30) := by
  unfold SourceCompactTarget
  decide

end Tests.HistoricalCompactCoupledCap
