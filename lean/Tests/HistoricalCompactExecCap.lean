module

import Zcash.Header.Compact

namespace Tests.HistoricalCompactExecCap

open Zcash.Header.Compact

/-- nBits 0x2100ffff has exponent 33, sign zero and mantissa 65535.
Its target is 65535 · 256^30, which is positive and below 2^256. -/
theorem exponent_33_decodes : decodeCompact 0x2100ffff = some (65535 * 256 ^ 30) := by
  decide

end Tests.HistoricalCompactExecCap
