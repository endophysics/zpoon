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

theorem assessed (book : Book) (b : Bool) :
    let q := Authorization.normalize (resolutionRequest (job book b) (flight b) (block b))
    Coins.Assessed (flight b).context.profile q.parent.economics
      (proposal b).economics.funding (proposal b).rows (proposal b).economics := by
  apply (Coins.assess_iff ..).mp
  cases b
  · change Coins.assess (flight false).context.profile
      (Authorization.normalize (resolutionRequest (job ∅ false) (flight false) (block false))).parent.economics
      (proposal false).economics.funding (proposal false).rows = .ok (proposal false).economics
    rfl
  · change Coins.assess (flight true).context.profile
      (Authorization.normalize (resolutionRequest (job ∅ true) (flight true) (block true))).parent.economics
      (proposal true).economics.funding (proposal true).rows = .ok (proposal true).economics
    rfl

end Tests.NU8Witness
