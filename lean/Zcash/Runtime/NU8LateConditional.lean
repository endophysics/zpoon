module

public import Zcash.Experimental.NU8.Parallel.SpendBatch
public import Zcash.Runtime.NU8LateChargesStrictSource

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

private theorem false_member_of_first {members : List Member} {site}
    (invalid : Zcash.Runtime.NU8LocalBatch.FirstInvalid members site) :
    ∃ m ∈ members, m.index = site ∧ m.individual = false := by
  induction invalid with
  | here invalid => exact ⟨_,List.mem_cons_self,rfl,invalid⟩
  | later _ _ ih =>
    obtain ⟨m,member,index,no⟩ := ih
    exact ⟨m,List.mem_cons_of_mem _ member,index,no⟩

/-- An original invalid signature is transferred via the exact ordered
    SpendAuth calls. For conditional execution this excludes acceptance only
    under the *reached* certificates' trust and bad-event hypotheses. The
    reported site need not be the earliest source-invalid member when the
    premises only identify the existence of a completed refusal. -/
theorem Execution.original_unspent {p : Parallel.Plan} {g : Group p} {width : Width} {mode quota}
    {native : NativeBoundary g width} {actions : List Acceptance.LocalActionCheck.ActionSite}
    (r : Execution g width mode quota)
    (calls : g.members.map Member.call = (actions.zipIdx 0).map (fun (a,i) => a.spendCall i))
    (invalid : Acceptance.LocalActionCheck.Unspent 0 actions site)
    (agrees : r.IndividualsMatch Member.individual)
    (trusted : r.CertificatesTrusted native) (sound : r.NoBadEvents native Member.individual)
    (complete : ∃ v, r.verdict = .ok v) : ∃ bad, r.verdict = .ok (some bad) := by
  obtain ⟨m,member,_,no⟩ := false_member_of_first (Zcash.Runtime.NU8LocalBatch.FirstInvalid.of_unspent invalid calls)
  exact r.completed_invalid_member agrees trusted sound member no complete

end Zcash.Experimental.NU8.Parallel.SpendBatch
