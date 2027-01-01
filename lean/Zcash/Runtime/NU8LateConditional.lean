module

public import Zcash.Experimental.NU8.Parallel.SpendBatch

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

/-- An original invalid member cannot occur in an accepted group when the
    concrete individual responses are faithful, and each actual positive
    certificate meets its own trust and no-bad-event conditions. Without
    those last conditions the conditional shortcut is deliberately not
    equivalent to individual validation. -/
theorem Execution.refuses_invalid_member {p : Parallel.Plan} {g : Group p} {width : Width} {mode quota}
    {native : NativeBoundary g width} {individual : Member → Bool}
    (r : Execution g width mode quota) (agrees : r.IndividualsMatch individual)
    (trusted : r.CertificatesTrusted native) (sound : r.NoBadEvents native individual)
    {member : Member} (scheduled : member ∈ g.members) (invalid : individual member = false) :
    r.verdict ≠ .ok none := by
  intro accepted
  have passed : g.members.all individual = true := by
    simpa only [Group.chunks, partition_exact] using r.accepted_members accepted agrees trusted sound
  have atMember := List.all_eq_true.mp passed member scheduled
  rw [invalid] at atMember
  cases atMember

/-- A completed group leaves a real rejected member; a quota, transport or
    cancellation error stays separate (it does not satisfy `complete`). -/
theorem Execution.completed_invalid_member {p : Parallel.Plan} {g : Group p} {width : Width} {mode quota}
    {native : NativeBoundary g width} {individual : Member → Bool}
    (r : Execution g width mode quota) (agrees : r.IndividualsMatch individual)
    (trusted : r.CertificatesTrusted native) (sound : r.NoBadEvents native individual)
    {member : Member} (scheduled : member ∈ g.members) (invalid : individual member = false)
    (complete : ∃ v, r.verdict = .ok v) : ∃ bad, r.verdict = .ok (some bad) := by
  obtain ⟨result,completed⟩ := complete
  cases result with
  | none => exact (r.refuses_invalid_member agrees trusted sound scheduled invalid completed).elim
  | some rejected => exact ⟨rejected,completed⟩

end Zcash.Experimental.NU8.Parallel.SpendBatch
