module

public import Tests.NU8Witness.Walk
public import Tests.NU8Witness.Assessment
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Fold

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Primitives Zcash.Transaction

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

private theorem funding (b : Bool) :
    (resolutionSchedule (job ∅ b)).subsidy = reward ∧
    (resolutionSchedule (job ∅ b)).funding.deposits = [] := by
  cases b <;> decide +kernel

/-- The selected cut and parent table come from the retained child, not
from the proposed residual inventory. Old-format rows have no V7 roots. -/
theorem component (valid : Zip219.Deployment profile) (book : Book) (b : Bool)
    (hc : (Identity.V5.digest Blake2b256.Model.hash (cb b)).raw = coinId b)
    (hs : (Identity.V5.digest Blake2b256.Model.hash spend).raw = spendId) :
    Coins.Component (flight b).context.profile
      (Authorization.normalize (resolutionRequest (job book b) (flight b) (block b))) (proposal b) := by
  refine ⟨?_,?_,?_,?_,?_,loaded b,?_,walked book b hc hs,?_,assessed book b⟩
  · cases b
    · exact (schedule valid book false).1
    · exact (schedule valid book true).1
  · cases b <;> exact ⟨rfl,rfl,Zcash.Types.Hash32.toWireBytes_size _,rfl,rfl⟩
  · have eq := congrArg (fun p : Int × List (Nat × Int) => Fees.Scope.feesAndFields
        ⟨(resolutionSchedule (job ∅ b)).cut,p.1,p.2⟩)
        (show ((resolutionSchedule (job ∅ b)).subsidy, (resolutionSchedule (job ∅ b)).funding.deposits) =
          (reward,[]) from Prod.ext (funding b).1 (funding b).2)
    cases b <;> exact eq
  · cases b <;> rfl
  · cases b <;> change 0 < 0x42e13092 ∧ 0x42e13092 < 2 ^ 32 <;> decide
  · apply (Coins.load_iff ..).mp
    cases b <;> rfl
  · cases b
    · exact .cons rfl .nil
    · exact .cons rfl (.cons rfl .nil)

end Tests.NU8Witness
