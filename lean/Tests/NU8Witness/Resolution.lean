module

public import Tests.NU8Witness.Data
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Fold

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Types Zcash.Transaction Zcash.Encoding.Fields Zcash.Primitives
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical hiding State
open Zcash.Chain.Historical Zcash.Network.Historical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem paid (book : Book) (b : Bool) :
    Economics.Payouts (resolutionSchedule (job book b)).required (proposal b).rows := by
  apply (Economics.paid_iff _ _).mp
  cases b
  · change Economics.paid (resolutionSchedule (job ∅ false)).required (proposal false).rows = true
    decide +kernel
  · change Economics.paid (resolutionSchedule (job ∅ true)).required (proposal true).rows = true
    decide +kernel

def exactCb (b : Bool) : V5.View :=
  { cb b with cursor := (Block.Resolver.occurrence (coinRow b)).source }

theorem cb_decode (b : Bool) :
    V5.decodeExact (Block.Resolver.occurrence (coinRow b)).source = .ok (exactCb b) := by
  cases b <;> rfl

theorem spend_decode :
    V5.decodeExact (Block.Resolver.occurrence spendRow).source = .ok spend := by
  rfl

theorem cb_read (book : Book) (b : Bool)
    (hc : (Zcash.Transaction.Identity.V5.digest Blake2b256.Model.hash (cb b)).raw = coinId b) :
    Coins.readFrame (resolutionRequest (job book b) (flight b) (block b)).parameters
      (Block.Resolver.occurrence (coinRow b)) = .ok (cbResolved b).frame := by
  have he : Blake2b256.hash = Blake2b256.Model.hash :=
    funext fun p => funext (Blake2b256.hash_eq_model p)
  have marker : Coins.modernFrameAt (Block.Resolver.occurrence (coinRow b)).source = false := by
    cases b <;> rfl
  have budget : (Block.Resolver.occurrence (coinRow b)).source.remaining ≤
      (resolutionRequest (job book b) (flight b) (block b)).parameters.budget := by
    cases b <;> (change 80 ≤ 2000000) <;> decide
  have epoch : (resolutionRequest (job book b) (flight b) (block b)).parameters.epoch ≠ 0 ∧
      (exactCb b).branchId.toNat =
      (resolutionRequest (job book b) (flight b) (block b)).parameters.epoch := by
    cases b <;> (change 0x42e13092 ≠ 0 ∧ 0x42e13092 = 0x42e13092) <;> decide
  unfold Coins.readFrame
  rw [marker]
  simp only [Bool.false_eq_true, budget, cb_decode b,
    not_true_eq_false, epoch.1, epoch.2, he, bind, Except.bind,
    pure, Except.pure, ↓reduceIte]
  have hid : (Zcash.Transaction.Identity.V5.digest Blake2b256.Model.hash (exactCb b)).raw =
      (Zcash.Transaction.Identity.V5.digest Blake2b256.Model.hash (cb b)).raw := by
    cases b <;> rfl
  rw [hid, hc]
  cases b <;> rfl

theorem spend_read (book : Book)
    (hs : (Zcash.Transaction.Identity.V5.digest Blake2b256.Model.hash spend).raw = spendId) :
    Coins.readFrame (resolutionRequest (job book true) (flight true) (block true)).parameters
      (Block.Resolver.occurrence spendRow) = .ok spendResolved.frame := by
  have he : Blake2b256.hash = Blake2b256.Model.hash :=
    funext fun p => funext (Blake2b256.hash_eq_model p)
  have marker : Coins.modernFrameAt (Block.Resolver.occurrence spendRow).source = false := by rfl
  have budget : (Block.Resolver.occurrence spendRow).source.remaining ≤
      (resolutionRequest (job book true) (flight true) (block true)).parameters.budget := by
    change 76 ≤ 2000000
    decide
  have epoch : (resolutionRequest (job book true) (flight true) (block true)).parameters.epoch ≠ 0 ∧
      spend.branchId.toNat = (resolutionRequest (job book true) (flight true) (block true)).parameters.epoch := by
    change 0x42e13092 ≠ 0 ∧ 0x42e13092 = 0x42e13092
    decide
  unfold Coins.readFrame
  rw [marker]
  simp only [Bool.false_eq_true, budget, spend_decode, not_true_eq_false, epoch.1, epoch.2,
    he, bind, Except.bind, pure, Except.pure, ↓reduceIte]
  rw [hs]
  rfl

theorem rows (book : Book) (b : Bool)
    (hc : (Zcash.Transaction.Identity.V5.digest Blake2b256.Model.hash (cb b)).raw = coinId b)
    (hs : (Zcash.Transaction.Identity.V5.digest Blake2b256.Model.hash spend).raw = spendId) :
    ResolutionRows (resolutionRequest (job book b) (flight b) (block b)).parameters 0 (block b).rows := by
  have cbOriginal := (Coins.readFrame_iff ..).mp (cb_read book b hc)
  have spendOriginal := (Coins.readFrame_iff ..).mp (spend_read book hs)
  cases b
  · exact .cons 0 _ _ _ rfl rfl cbOriginal rfl rfl (.nil _)
  · exact .cons 0 _ _ _ rfl rfl cbOriginal rfl rfl
      (.cons 1 _ _ _ rfl rfl spendOriginal rfl rfl (.nil _))

theorem selectedContext (valid : Zip219.Deployment profile) (book : Book) (b : Bool) :
    Zip219.Context (flight b).context.profile (job book b).before.cut.candidate true := by
  refine ⟨?_, ?_, ?_⟩
  · cases b <;> exact valid
  · cases b
    · exact ⟨rfl, by change 499 < 2^32; decide⟩
    · exact ⟨rfl, by change 500 < 2^32; decide⟩
  · cases b
    · exact ⟨fun _ => ⟨499, rfl, by change 499 ≤ 498 + 1; decide⟩, fun _ => rfl⟩
    · exact ⟨fun _ => ⟨499, rfl, by change 499 ≤ 499 + 1; decide⟩, fun _ => rfl⟩

theorem resolutionFunding (book : Book) (b : Bool) : ResolutionFunding (job book b).before := by
  exact ⟨by cases b <;> (intro _; rfl), by cases b <;> rfl⟩

def loaded (b : Bool) : Coins.Table :=
  let q := Authorization.normalize (resolutionRequest (job ∅ b) (flight b) (block b))
  (Coins.load (flight b).context.profile.consensus q.parent.economics.cut q.parent.entries).toOption.getD ∅

end Tests.NU8Witness
