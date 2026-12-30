module

import all Zcash.Experimental.NU8.Acceptance.BatchProofs
import all Zcash.Experimental.NU8.Acceptance.LocalSaplingCheck
import all Zcash.Experimental.NU8.Acceptance.SaplingLocal
public import Zcash.Runtime.NU8LocalSaplingPublication
public import Zcash.Runtime.NU8BatchPublication

public section
namespace Zcash.Runtime.NU8LocalSapling

open Zcash.Experimental.NU8 Acceptance
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

private theorem checked_owner {keys owner j e}
    (checked : LocalSaplingCheck.run keys owner j = .ok (some e)) : e.owner = owner := by
  unfold LocalSaplingCheck.run at checked
  rw [bind_ok] at checked
  obtain ⟨site,_,checked⟩ := checked
  cases site with
  | none => simp [pure,Except.pure] at checked
  | some site =>
    simp only [bind_ok,pure_ok,Option.some.injEq] at checked
    obtain ⟨_,_,rfl⟩ := checked
    rfl

private theorem aligned {js : List MixedShielded.Job} {rs : List α}
    (len : js.length = rs.length) {r} (mem : r ∈ rs) :
    ∃ (i : Nat) (j : MixedShielded.Job), js[i]? = some j ∧ rs[i]? = some r := by
  obtain ⟨i,bound,row⟩ := List.getElem_of_mem mem
  have atJob : i < js.length := len.symm ▸ bound
  exact ⟨i,js[i],List.getElem?_eq_getElem atJob,by rw [List.getElem?_eq_getElem bound,row]⟩

/-- The expected session is the one passed to the actual serial or pooled
collector. The finisher supplies the matched source site, not its session. -/
theorem ordinary_owners {p session keys q out} (a : Entered p session keys q out) :
    ∀ e ∈ out.localSapling, e.owner.session = session := by
  intro e member
  obtain ⟨_,_,ran⟩ := a.returned
  obtain ⟨c,w,r,_,_,_,_,reached⟩ := validateIO_steps ran
  have authorized := reached.authorized
  simp only [authorize,authorizeWith,bind_ok,map_ok,pure_ok] at authorized
  obtain ⟨_,_,⟨⟩,done,_,_,issued⟩ := authorized
  rw [reached.locals, ← issued] at member
  obtain ⟨row,seen,localRow⟩ := List.mem_filterMap.mp member
  obtain ⟨i,j,jobAt,rowAt⟩ := aligned (MixedShielded.finish_sound done).length seen
  have owned := MixedShielded.owners_at (MixedShielded.finish_owners done) jobAt rowAt
  simp only [Nat.zero_add,localRow,MixedShielded.owned,Bool.and_eq_true] at owned
  have pool := SaplingLocal.selected_pool (e.selected owned.2)
  obtain ⟨_,_,checked⟩ := show Returned (collector p session a.log a.observe a.trace keys c w.plan) (.ok r)
    from a.collect ▸ reached.collected
  have indexed : (MixedShielded.jobs w.plan).zipIdx[i]? = some (j,i) := by
    simp [List.getElem?_zipIdx,jobAt]
  obtain ⟨localEvidence,readback,produced⟩ := (collector_ordered checked).at indexed rowAt pool
  have same : localEvidence = e := Option.some.inj
    ((congrArg MixedShielded.Evidence.local? readback).symm.trans localRow)
  subst localEvidence
  exact congrArg LocalSaplingCheck.Owner.session (checked_owner produced)

private theorem batch_scan_length {p : Parallel.Plan} {i js} {rs : List (Batch.Reply p)}
    (done : Batch.scan i js rs = .ok ()) : js.length = rs.length := by
  induction js generalizing i rs with
  | nil => cases rs <;> cases done; rfl
  | cons j js ih =>
    cases rs with
    | nil => cases done
    | cons r rs =>
      simp only [Batch.scan,bind_ok] at done
      obtain ⟨_,_,tail⟩ := done
      simp only [List.length_cons,ih tail]

/-- The batch collector's local gate uses the session of the plan created by
this attempt. This does not depend on any aggregate signature verdict. -/
theorem batch_owners {p session h q out keys} (a : NU8BatchPublication.BatchReadback p session h q out)
    (mode : p.localSapling = some keys) : ∀ e ∈ out.localSapling, e.owner.session = session := by
  intro e member
  obtain ⟨r⟩ := a.reached
  rw [r.locals] at member
  obtain ⟨row,seen,localRow⟩ := List.mem_filterMap.mp member
  have len : (MixedShielded.jobs r.work.plan).length = r.answers.shielded.length :=
    batch_scan_length (Batch.finish_scan (Batch.authorize_checked r.authorization))
  obtain ⟨i,j,jobAt,rowAt⟩ := aligned len seen
  have pool := SaplingLocal.selected_pool (r.local_owner jobAt rowAt localRow).2.2
  obtain ⟨localEvidence,_,readback,produced⟩ := r.localSapling mode jobAt pool
  have same : localEvidence = e := Option.some.inj
    ((congrArg Batch.Reply.local? (Option.some.inj (rowAt.symm.trans readback))).symm.trans localRow)
  subst localEvidence
  exact congrArg LocalSaplingCheck.Owner.session (checked_owner produced)

end Zcash.Runtime.NU8LocalSapling
