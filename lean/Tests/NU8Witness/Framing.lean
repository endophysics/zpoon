module

public import Tests.NU8Witness.Data
public import Tests.NU8Witness.FramingOriginal

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem framing (book : Book) (b : Bool) (valid : Zip219.Deployment profile) :
    Framing ((state book b).deployment (state book b).profile.consensus.nu8Stop)
      (job book b).input (flight b) := by
  cases b
  · change Framing (deployment false) ⟨cursor false, 0, 2000000, 2000000⟩ (flight false)
    exact framingOriginal false valid
  · change Framing (deployment true) ⟨cursor true, 1, 2000000, 2000000⟩ (flight true)
    exact framingOriginal true valid

end Tests.NU8Witness
