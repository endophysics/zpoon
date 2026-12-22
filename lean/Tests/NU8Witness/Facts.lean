module

public import Tests.NU8Witness.Header
public import Tests.NU8Witness.Commitments
public import Tests.NU8Witness.Framing
public import Tests.NU8Witness.Resolve
public import Tests.NU8Witness.Component
public import Tests.NU8Witness.Effects
public import Tests.NU8Witness.CacheReady

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical hiding State

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The two original blocks determine all source coordinates. In particular
neither a resolver success nor a completed cache append is an input. -/
theorem facts (book : Book) (b : Bool) {m : Meaning} (calls : Calls m) :
    SourceHistory.Facts m (state book b) (gen b) (raw b) (input b) := by
  constructor
  case within =>
    cases b
    · change Deployment.Within profile 499; decide
    · change Deployment.Within profile 500; decide
  case window =>
    cases b
    · exact window book false
    · exact window book true
  case history => cases b <;> rfl
  case time => cases b <;> decide +kernel
  case framing => exact framing book b valid
  case commitment => exact matchHeader b
  case header => exact headerReady book b calls
  case unchanged => cases b <;> rfl
  case digests => exact constructible b calls (fits b)
  case resolution =>
    exact resolve valid book b (cbId_eq b) spendId_eq
      (component valid book b (cbId_eq b) spendId_eq)
  case coinbase => exact .v5 (cbResolved b) (V5Projection.fields (cb b)) rfl rfl
  case paid => exact paid book b
  case effects => exact effectsReady book b
  case cache =>
    intro trees extension
    rw [extensionEmpty book b trees extension]
    exact cacheReady book b (matchHeader b)

end Tests.NU8Witness
