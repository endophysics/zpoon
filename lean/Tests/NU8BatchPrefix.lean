module

import Zcash.Experimental.NU8.Parallel.SpendBatch.PrefixAccounting

namespace Zcash.Experimental.NU8.Parallel.SpendBatch.Tests

open Acceptance

private def two : Width := ⟨2, by decide⟩
private def three : Width := ⟨3, by decide⟩

-- Keep all arguments identical; the occurrence index supplies attribution.
private def slot (same : Member) (i : Nat) : Member := { same with index := i }
private def exceptSlotOne (m : Member) : Bool := m.index != 1

variable {p : Parallel.Plan} (g : Group p) (same : Member)

private def failedAfterNegative : Run g three .conditional 0 6
    [[slot same 0, slot same 1, slot same 2], [slot same 3, slot same 4, slot same 5], [slot same 6]] :=
  .individual ⟨false, 16⟩ rfl (by change 3 ≤ 6; decide)
    ⟨[(slot same 0).receipt true, (slot same 1).receipt false, (slot same 2).receipt false], rfl⟩
    (.aggregateUnavailable .entropy)

private def failedAfterNegativeAccounting : Run.Accounting exceptSlotOne (failedAfterNegative g same) :=
  .individual ⟨rfl, by intro positive; cases positive⟩
    (.aggregateUnavailable (.fillFailed (by change 0 < 3; decide)) (fun _ => trivial))

-- A malformed second member suppresses the third draw, but not the ordered
-- fallback. The later failed fill counts the requested slots, not any draws.
-- The operational error still has precedence over the earlier semantic one.
example :
    let r := failedAfterNegative g same
    let a := failedAfterNegativeAccounting g same
    r.verdict = .error (.aggregate 1 .entropy) ∧ firstRejected r.observedIndividuals = some 1 ∧
      r.attemptedMembers.map Member.index = [0, 1, 2, 3, 4, 5] ∧
      (r.parsedMembersBound exceptSlotOne).map Member.index = [0, 3, 4, 5] ∧
      a.logicalCoefficientBytes = 64 ∧ a.filledCoefficients = 1 ∧ a.drawnCoefficients = 1 ∧
      a.individualMembers.map Member.index = [0, 1, 2] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by change 2 / 2 = 1; decide, rfl⟩

private def quotaStop : Run g two .conditional 0 1
    [[slot same 0, slot same 1], [slot same 2]] :=
  .quotaRefusal ⟨false, 32⟩ rfl (by change 1 < 2; decide)

private def quotaStopAccounting : Run.Accounting (fun _ => true) (quotaStop g same) :=
  .quotaRefusal ⟨rfl, by intro positive; cases positive⟩

example :
    let r := quotaStop g same
    let a := quotaStopAccounting g same
    r.verdict = .error (.quota 0 2 1) ∧ a.aggregateCalls = 1 ∧ a.drawnCoefficients = 2 ∧
      a.individualMembers = [] ∧ r.attemptedMembers.map Member.index = [0, 1] :=
  ⟨rfl, rfl, by change 4 / 2 = 2; decide, rfl, rfl⟩

private def shortIndividual : Run g two .conditional 0 3
    [[slot same 0, slot same 1], [slot same 2]] :=
  .individualUnavailable ⟨false, 32⟩ rfl (by change 2 ≤ 3; decide) .transport

-- A lost individual exchange may have performed only one source call and
-- supplies no receipts, even though its whole chunk was charged in the ceiling.
example :
    let r := shortIndividual g same
    let a : Run.Accounting (fun _ => true) r :=
      .individualUnavailable ⟨rfl, by intro positive; cases positive⟩ ⟨1, by change 1 < 3; decide⟩
    r.verdict = .error (.individuals 0 .transport) ∧ r.observedIndividuals = [] ∧
      a.individualMembers.map Member.index = [0] ∧ r.individualBound = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

private def strictDisagreement : Run g two .strict 0 2 [[slot same 0, slot same 1]] :=
  .individual ⟨true, 32⟩ trivial (by change 2 ≤ 2; decide)
    ⟨[(slot same 0).receipt true, (slot same 1).receipt false], rfl⟩ .done

-- The strict aggregate does not override the individual verdict or trigger
-- an additional charged pass.
example :
    let r := strictDisagreement g same
    let a : Run.Accounting (fun _ => true) r := .individual ⟨rfl, fun _ => rfl⟩ .done
    r.verdict = .ok (some 1) ∧ a.individualMembers.map Member.index = [0, 1] ∧
      a.aggregateCalls = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- Cost consumer at the original Action site: it need not inspect `Run`
constructors or equate matching signature bytes with matching source slots. -/
example {sha q width quota j action} (r : Execution g width .conditional quota)
    (coverage : p.Coverage sha q) (enter : j < r.attemptedMembers.length)
    (selected : g.bundle.actions[j]? = some action) (encodingValid : Member → Bool) :
    ∃ tx, p.owner.candidate.prepared.block.view.transactions[g.occurrence]? = some (.v7 tx) ∧
      r.attemptedMembers[j]? = some (Member.ofAction j action) ∧
      r.logicalCoefficientBytesBound encodingValid ≤ 16 * r.attemptedMembers.length := by
  obtain ⟨tx, _, _, _, _, _, _, original, _⟩ := g.v7_origin coverage
  refine ⟨tx, original, ?_, (r.prefix_call_bounds encodingValid).2.2.2⟩
  rw [Execution.attempted_member r j, ite_eq_left enter, selected]
  rfl

end Zcash.Experimental.NU8.Parallel.SpendBatch.Tests
