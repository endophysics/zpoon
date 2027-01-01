module

public import Tests.NU8Witness.Resolution

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Types Zcash.Transaction Zcash.Encoding.Fields Zcash.Primitives
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical hiding State
open Zcash.Chain.Historical Zcash.Network.Historical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem resolve (book : Book) (b : Bool)
    (hc : (Zcash.Transaction.Identity.V5.digest Blake2b256.Model.hash (cb b)).raw = coinId b)
    (hs : (Zcash.Transaction.Identity.V5.digest Blake2b256.Model.hash spend).raw = spendId)
    (component : ResolutionCoins (Coins.Original (resolutionRequest (job book b) (flight b) (block b)).parameters)
      (flight b).context.profile
      (Authorization.normalize (resolutionRequest (job book b) (flight b) (block b))) (proposal b)) :
    Resolution (job book b) (flight b) (block b) (checked b) (proposal b) := by
  constructor
  · exact resolutionFunding book b
  · cases b <;> rfl
  · cases b <;> rfl
  · cases b <;> rfl
  · cases b <;> rfl
  · cases b <;> (exact by decide +kernel)
  · exact rows book b hc hs
  · cases b <;> rfl
  · unfold Authorization.Registered
    decide +kernel
  · exact component

end Tests.NU8Witness
