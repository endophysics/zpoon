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

theorem walked (book : Book) (b : Bool)
    (hc : (Zcash.Transaction.Identity.V5.digest Blake2b256.Model.hash (cb b)).raw = coinId b)
    (hs : (Zcash.Transaction.Identity.V5.digest Blake2b256.Model.hash spend).raw = spendId) :
    let q := Authorization.normalize (resolutionRequest (job book b) (flight b) (block b))
    Coins.Walk (flight b).context.profile.consensus q.parent.economics.cut.height
      (Coins.Original q.parameters) (Coins.retainedIds q.parent) 0 ∅ (loaded b)
      q.transactions (proposal b).rows (proposal b).inventory := by
  have hcb := (Coins.readFrame_iff ..).mp (cb_read book b hc)
  have hsp := (Coins.readFrame_iff ..).mp (spend_read book hs)
  cases b
  · change Coins.Walk (flight false).context.profile.consensus
      (Authorization.normalize (resolutionRequest (job ∅ false) (flight false) (block false))).parent.economics.cut.height
      (Coins.Original (Authorization.normalize (resolutionRequest (job ∅ false) (flight false) (block false))).parameters)
      (Coins.retainedIds (Authorization.normalize (resolutionRequest (job ∅ false) (flight false) (block false))).parent)
      0 ∅ (loaded false)
      (Authorization.normalize (resolutionRequest (job ∅ false) (flight false) (block false))).transactions
      (proposal false).rows (proposal false).inventory
    apply Coins.Walk.cons (r := cbResolved false) (mid := loaded false)
    · rfl
    · exact hcb
    · rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact .nil _
    · decide +kernel
    · apply Coins.Installation.put (by decide)
      · decide +kernel
      · exact .nil
    · exact .nil
  · change Coins.Walk (flight true).context.profile.consensus
      (Authorization.normalize (resolutionRequest (job ∅ true) (flight true) (block true))).parent.economics.cut.height
      (Coins.Original (Authorization.normalize (resolutionRequest (job ∅ true) (flight true) (block true))).parameters)
      (Coins.retainedIds (Authorization.normalize (resolutionRequest (job ∅ true) (flight true) (block true))).parent)
      0 ∅ (loaded true)
      (Authorization.normalize (resolutionRequest (job ∅ true) (flight true) (block true))).transactions
      (proposal true).rows (proposal true).inventory
    apply Coins.Walk.cons (r := cbResolved true) (mid := loaded true)
    · rfl
    · exact hcb
    · rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact .nil _
    · decide +kernel
    · apply Coins.Installation.put (by decide)
      · decide +kernel
      · exact .nil
    · apply Coins.Walk.cons (r := spendResolved)
      · rfl
      · exact hsp
      · rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · apply Coins.Consumption.cons (c := donor)
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · exact Or.inl rfl
        · exact .nil _
      · decide +kernel
      · apply Coins.Installation.put (by decide)
        · decide +kernel
        · exact .nil
      · exact .nil

end Tests.NU8Witness
